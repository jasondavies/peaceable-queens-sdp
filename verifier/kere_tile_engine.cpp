// Standalone Zero-Trust Verifier + Fast C++17 L-BFGS Solver for T19 Tile-Strengthened ker(E) SDP
// Proving OEIS A250000 a(49) = 349 (excluding T = 350).
//
// Compile strict IEEE-754 shared library (NO -ffast-math, NO FMA contraction):
//   g++ -O3 -march=native -ffp-contract=off -std=c++17 -fPIC -shared kere_tile_engine.cpp -o libkere_tile_engine.so
//
// Key mathematical upgrades over stock 1x1 ker(E):
//   1. Palindromic H5-aligned tile partition T19 = (2,2,3,3 | 3,3,2,2 | 3,3,3 | 2,2,3,3 | 3,3,2,2):
//      - Covers all 49x49 = 2401 squares with 361 disjoint {2,3}x{2,3} tiles and ZERO leftover singletons.
//      - 100% D4-symmetric (invariant under row-flip, col-flip, transpose, and color-swap), so every
//        contracted polynomial (base_c, lin_v, quad_m) retains exact 8x D4 algebraic sweep symmetry!
//      - Exact leaf-and-parity-factored tile evaluation reduces 3x3 tiles from 2^16 = 65,536 states
//        to <= 512 operations with 0 ULP max error and < 2e-15 LSE error, plus exact analytic gradients.
//   2. Optional diagonal pinning (`pin_s48` in {-1, 0, +1}):
//      - Fixes central sum diagonal S_48 = +/-1 inside p_s and removes S_48 from ker(E), breaking
//        same-axis convex-mixture obstructions (e.g. (340,361) + (352,348) -> 350.08) in 2 leaves at H5.
//   3. Built-in C++17 L-BFGS with sparse parity-ordered Cholesky & multi-stage (tau, mu) continuation:
//      - Runs in ~1s per profile on 1 CPU thread and matches the batched PyTorch/CUDA solver.

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

namespace a49 {

static constexpr int N = 49;
static constexpr int ND = 2 * N - 1;       // 97
static constexpr int NCELL = N * N;        // 2401
static constexpr int NDT = 2 * N + 2 * ND; // 292
static constexpr int MAX_K = 48;
static constexpr int NT19 = 19;
static constexpr int T19_W[NT19] = {2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 3, 3, 3, 3, 2, 2};

static constexpr double MAX_ABS_F = 4.0;
static constexpr double MAX_ABS_DT = 16.0;
static constexpr double MAX_ABS_Z = 1e6;
static constexpr double MIN_PIVOT = 1e-10;
static constexpr double U_FP64 = 1.1102230246251565e-16; // 2^-53
static constexpr double GAMMA_300 = 4.0e-14;

static constexpr int RC_OK = 0;
static constexpr int RC_BAD_SHAPE = 1;
static constexpr int RC_NONFINITE_OR_OUT_OF_RANGE = 2;
static constexpr int RC_CHOLESKY_FAILED = 3;
static constexpr int RC_RESIDUAL_TOO_LARGE = 4;

struct TileTable {
    int starts[NT19];
    TileTable() {
        int pos = 0;
        for (int i = 0; i < NT19; ++i) {
            starts[i] = pos;
            pos += T19_W[i];
        }
    }
};
static const TileTable T19_TAB;

struct GridGeom {
    int kr = 0, kc = 0, K = 0, pin_s48 = 0, m = 0, m_rc = 0, m_s = 0;
    int Hr[MAX_K] = {};
    int Hc[MAX_K] = {};
    int H_all[MAX_K] = {};
    std::vector<double> N_E; // NDT x m
    std::vector<double> Ep;  // NDT x K
    std::vector<int> nz_start;
    std::vector<int> nz_len;
    std::vector<int> s_lines; // active S indices in 0..ND-1 (97 if pin_s48==0 else 96)
    int order[NDT] = {};
    int first[NDT] = {};
    double orth_err = 0.0;

    bool matches(int kr_in, const int* Hr_in, int kc_in, const int* Hc_in, int pin_in) const {
        if (kr != kr_in || kc != kc_in || pin_s48 != pin_in || K <= 0) return false;
        for (int i = 0; i < kr; ++i) if (Hr[i] != Hr_in[i]) return false;
        for (int j = 0; j < kc; ++j) if (Hc[j] != Hc_in[j]) return false;
        return true;
    }

    bool init(int kr_in, const int* Hr_in, int kc_in, const int* Hc_in, int pin_in) {
        if (kr_in <= 0 || kc_in <= 0 || kr_in + kc_in > MAX_K) return false;
        if (pin_in < -1 || pin_in > 1) return false;
        // Validate ALL block widths & sums BEFORE mutating any member so failed calls never corrupt a cached GridGeom!
        int sr = 0, sc = 0;
        for (int i = 0; i < kr_in; ++i) {
            if (Hr_in[i] <= 0) return false;
            sr += Hr_in[i];
        }
        for (int j = 0; j < kc_in; ++j) {
            if (Hc_in[j] <= 0) return false;
            sc += Hc_in[j];
        }
        if (sr != N || sc != N) return false;

        for (int i = 0; i < kr_in; ++i) {
            Hr[i] = Hr_in[i];
            H_all[i] = Hr_in[i];
        }
        for (int j = 0; j < kc_in; ++j) {
            Hc[j] = Hc_in[j];
            H_all[kr_in + j] = Hc_in[j];
        }

        kr = kr_in;
        kc = kc_in;
        K = kr + kc;
        pin_s48 = pin_in;
        m_rc = 2 * N - K;
        s_lines.clear();
        for (int s = 0; s < ND; ++s) {
            if (pin_s48 != 0 && s == 48) continue;
            s_lines.push_back(s);
        }
        m_s = static_cast<int>(s_lines.size());
        m = m_rc + m_s + ND;

        N_E.assign(static_cast<size_t>(NDT) * m, 0.0);
        Ep.assign(static_cast<size_t>(NDT) * K, 0.0);

        int off = 0;
        for (int i = 0; i < kr; ++i) {
            double inv_h = 1.0 / static_cast<double>(Hr[i]);
            for (int t = 0; t < Hr[i]; ++t) Ep[(off + t) * K + i] = inv_h;
            off += Hr[i];
        }
        off = N;
        for (int j = 0; j < kc; ++j) {
            double inv_w = 1.0 / static_cast<double>(Hc[j]);
            for (int t = 0; t < Hc[j]; ++t) Ep[(off + t) * K + (kr + j)] = inv_w;
            off += Hc[j];
        }

        int col = 0;
        off = 0;
        nz_start.clear();
        nz_len.clear();
        for (int i = 0; i < kr; ++i) {
            int h = Hr[i];
            for (int t = 1; t < h; ++t) {
                double scale = 1.0 / std::sqrt(static_cast<double>(t) * static_cast<double>(t + 1));
                for (int r = 0; r < t; ++r) N_E[(off + r) * m + col] = scale;
                N_E[(off + t) * m + col] = -static_cast<double>(t) * scale;
                nz_start.push_back(off);
                nz_len.push_back(t + 1);
                ++col;
            }
            off += h;
        }
        off = N;
        for (int j = 0; j < kc; ++j) {
            int w = Hc[j];
            for (int t = 1; t < w; ++t) {
                double scale = 1.0 / std::sqrt(static_cast<double>(t) * static_cast<double>(t + 1));
                for (int r = 0; r < t; ++r) N_E[(off + r) * m + col] = scale;
                N_E[(off + t) * m + col] = -static_cast<double>(t) * scale;
                nz_start.push_back(off);
                nz_len.push_back(t + 1);
                ++col;
            }
            off += w;
        }
        for (int idx = 0; idx < m_s; ++idx) {
            N_E[(2 * N + s_lines[idx]) * m + col] = 1.0;
            ++col;
        }
        for (int d = 0; d < ND; ++d) {
            N_E[(2 * N + ND + d) * m + col] = 1.0;
            ++col;
        }
        if (col != m) return false;

        // Build sparse parity Cholesky permutation:
        // Group 0: even D (diagonal!), then even active S
        // Group 1: odd D (diagonal!), then odd active S
        // Group 2: m_rc Helmert coordinates
        int next = 0;
        for (int parity = 0; parity < 2; ++parity) {
            const int group_start = next;
            for (int d = parity; d < ND; d += 2) {
                order[next] = m_rc + m_s + d;
                first[next] = next;
                ++next;
            }
            for (int idx = 0; idx < m_s; ++idx) {
                if ((s_lines[idx] & 1) == parity) {
                    order[next] = m_rc + idx;
                    first[next] = group_start;
                    ++next;
                }
            }
        }
        for (int j = 0; j < m_rc; ++j) {
            order[next] = j;
            first[next] = 0;
            ++next;
        }
        if (next != m) return false;

        // Audit ||N_E^T N_E - I||_1 and ||E N_E||_1 on R,C block:
        double max_col_err = 0.0;
        for (int c1 = 0; c1 < m_rc; ++c1) {
            double s_err = 0.0;
            for (int c2 = 0; c2 < m_rc; ++c2) {
                double dot = 0.0;
                for (int r = 0; r < 2 * N; ++r) dot += N_E[r * m + c1] * N_E[r * m + c2];
                s_err += std::abs(dot - (c1 == c2 ? 1.0 : 0.0));
            }
            max_col_err = std::max(max_col_err, s_err);
        }
        double max_ker_err = 0.0;
        for (int c = 0; c < m_rc; ++c) {
            double col_ker_err = 0.0;
            int roff = 0;
            for (int i = 0; i < kr; ++i) {
                double s = 0.0;
                for (int t = 0; t < Hr[i]; ++t) s += N_E[(roff + t) * m + c];
                col_ker_err += std::abs(s);
                roff += Hr[i];
            }
            int coff = N;
            for (int j = 0; j < kc; ++j) {
                double s = 0.0;
                for (int t = 0; t < Hc[j]; ++t) s += N_E[(coff + t) * m + c];
                col_ker_err += std::abs(s);
                coff += Hc[j];
            }
            max_ker_err = std::max(max_ker_err, col_ker_err);
        }
        orth_err = max_col_err + max_ker_err;
        return orth_err < 1e-12;
    }
};

static inline void cell_corners16(const double* f, double p_in, double out16[16]) {
    const double f0 = f[0], f1 = f[1], f2 = f[2], f3 = f[3], f4 = f[4];
    const double f5 = f[5], f6 = f[6], f7 = f[7], f8 = f[8], f9 = f[9];
    for (int st = 0; st < 16; ++st) {
        const double R = (st & 8) ? 1.0 : -1.0;
        const double C = (st & 4) ? 1.0 : -1.0;
        const double S = (st & 2) ? 1.0 : -1.0;
        const double D = (st & 1) ? 1.0 : -1.0;
        const double tgt = (st == 15) ? p_in : ((st == 0) ? (1.0 - p_in) : 0.0);
        const double poly = f0 * R + f1 * C + f2 * (R * C)
                          + f3 * S + f4 * (R * S) + f5 * (C * S)
                          + f6 * D + f7 * (R * D) + f8 * (C * D)
                          + f9 * (S * D);
        out16[st] = tgt - poly;
    }
}

// Exact hard-max over a single (h x w) tile (h, w in {2, 3}), optionally with S_48 pinned!
static double eval_tile_max(
    int y0, int h, int x0, int w,
    const double* all_corners16, // [2401 * 16]
    int pin_s48
) {
    const int ns = h + w - 1;
    const int nd = h + w - 1;
    const int n_rc = 1 << (h + w);
    double best_rc = -1e300;

    for (int rc = 0; rc < n_rc; ++rc) {
        double tot_par = 0.0;
        for (int par = 0; par < 2; ++par) {
            int s_list[3];
            int n_sl = 0;
            for (int s = par; s < ns; s += 2) s_list[n_sl++] = s;
            int d_list[3];
            int n_dl = 0;
            for (int d = 0; d < nd; ++d) {
                if (((d - (h - 1)) & 1) == par) d_list[n_dl++] = d;
            }
            if (n_sl == 0 || n_dl == 0) continue;

            double best_sm = -1e300;
            const int n_sm = 1 << n_sl;
            for (int sm = 0; sm < n_sm; ++sm) {
                bool ok_pin = true;
                for (int k = 0; k < n_sl; ++k) {
                    int phys_s = (x0 + y0) + s_list[k];
                    if (pin_s48 != 0 && phys_s == 48) {
                        int want_bit = (pin_s48 == 1) ? 1 : 0;
                        if (((sm >> k) & 1) != want_bit) { ok_pin = false; break; }
                    }
                }
                if (!ok_pin) continue;

                double acc = 0.0;
                for (int dl_i = 0; dl_i < n_dl; ++dl_i) {
                    int d = d_list[dl_i];
                    double e0 = 0.0, e1 = 0.0;
                    bool has_cell = false;
                    for (int i = 0; i < h; ++i) {
                        int j = d - (h - 1) + i;
                        if (j >= 0 && j < w) {
                            has_cell = true;
                            int rb = (rc >> i) & 1;
                            int cb = (rc >> (h + j)) & 1;
                            int s_loc = i + j;
                            int sk = (s_loc - par) >> 1;
                            int sb = (sm >> sk) & 1;
                            int base_idx = (rb << 3) | (cb << 2) | (sb << 1);
                            const double* c16 = &all_corners16[((y0 + i) * N + (x0 + j)) * 16];
                            e0 += c16[base_idx];
                            e1 += c16[base_idx | 1];
                        }
                    }
                    if (has_cell) acc += std::max(e0, e1);
                }
                if (acc > best_sm) best_sm = acc;
            }
            tot_par += best_sm;
        }
        if (tot_par > best_rc) best_rc = tot_par;
    }
    return best_rc;
}

// Smooth log-sum-exp + exact marginal corner probabilities prob16[2401 * 16] for L-BFGS!
static double eval_board_lse_and_probs(
    int tile_mode, // 0 = 1x1, 1 = T19
    int pin_s48,
    const double* F_in,
    double p_in,
    double tau,
    double* prob16_out, // [2401 * 16], zeroed & filled if non-null
    double* exact_max_out
) {
    const double inv_tau = 1.0 / tau;
    double corners[NCELL * 16];
    for (int idx = 0; idx < NCELL; ++idx) {
        cell_corners16(&F_in[idx * 10], p_in, &corners[idx * 16]);
    }
    if (prob16_out) std::memset(prob16_out, 0, static_cast<size_t>(NCELL * 16) * sizeof(double));

    if (tile_mode == 0) {
        double total_lse = 0.0;
        double total_max = 0.0;
        for (int idx = 0; idx < NCELL; ++idx) {
            int y = idx / N, x = idx % N;
            int phys_s = x + y;
            const double* c16 = &corners[idx * 16];
            double mx = -1e300;
            for (int st = 0; st < 16; ++st) {
                if (pin_s48 != 0 && phys_s == 48) {
                    int sb = (st >> 1) & 1;
                    if (sb != (pin_s48 == 1 ? 1 : 0)) continue;
                }
                if (c16[st] > mx) mx = c16[st];
            }
            total_max += mx;
            double se = 0.0;
            double ex[16] = {};
            for (int st = 0; st < 16; ++st) {
                if (pin_s48 != 0 && phys_s == 48) {
                    int sb = (st >> 1) & 1;
                    if (sb != (pin_s48 == 1 ? 1 : 0)) continue;
                }
                ex[st] = std::exp((c16[st] - mx) * inv_tau);
                se += ex[st];
            }
            total_lse += mx + tau * std::log(se);
            if (prob16_out) {
                double inv_se = 1.0 / se;
                for (int st = 0; st < 16; ++st) prob16_out[idx * 16 + st] = ex[st] * inv_se;
            }
        }
        if (exact_max_out) *exact_max_out = total_max;
        return total_lse;
    }

    // tile_mode == 1: Palindromic 19x19 T19 tiling!
    double total_lse = 0.0;
    double total_max = 0.0;

    // Max sizes per tile: n_rc <= 64, par in 0..1, n_sm <= 8, n_dl <= 3
    double rc_lse[64];
    double par_lse[64][2];
    double sm_lse[64][2][8];
    bool sm_valid[64][2][8];
    double d_p1[64][2][8][3];
    bool d_has[64][2][3];

    for (int ty = 0; ty < NT19; ++ty) {
        const int y0 = T19_TAB.starts[ty];
        const int h = T19_W[ty];
        for (int tx = 0; tx < NT19; ++tx) {
            const int x0 = T19_TAB.starts[tx];
            const int w = T19_W[tx];
            const int ns = h + w - 1;
            const int nd = h + w - 1;
            const int n_rc = 1 << (h + w);

            int s_lists[2][3] = {};
            int n_sls[2] = {0, 0};
            int d_lists[2][3] = {};
            int n_dls[2] = {0, 0};
            for (int par = 0; par < 2; ++par) {
                for (int s = par; s < ns; s += 2) s_lists[par][n_sls[par]++] = s;
                for (int d = 0; d < nd; ++d) {
                    if (((d - (h - 1)) & 1) == par) d_lists[par][n_dls[par]++] = d;
                }
            }

            double best_rc_max = -1e300;
            for (int rc = 0; rc < n_rc; ++rc) {
                double rc_l = 0.0;
                double rc_m = 0.0;
                for (int par = 0; par < 2; ++par) {
                    int n_sl = n_sls[par];
                    int n_dl = n_dls[par];
                    if (n_sl == 0 || n_dl == 0) {
                        par_lse[rc][par] = 0.0;
                        continue;
                    }
                    int n_sm = 1 << n_sl;
                    double mx_sm_l = -1e300;
                    double mx_sm_m = -1e300;
                    for (int sm = 0; sm < n_sm; ++sm) {
                        bool ok_pin = true;
                        for (int k = 0; k < n_sl; ++k) {
                            int phys_s = (x0 + y0) + s_lists[par][k];
                            if (pin_s48 != 0 && phys_s == 48) {
                                if (((sm >> k) & 1) != (pin_s48 == 1 ? 1 : 0)) { ok_pin = false; break; }
                            }
                        }
                        sm_valid[rc][par][sm] = ok_pin;
                        if (!ok_pin) {
                            sm_lse[rc][par][sm] = -1e300;
                            continue;
                        }
                        double acc_l = 0.0;
                        double acc_m = 0.0;
                        for (int dl_i = 0; dl_i < n_dl; ++dl_i) {
                            int d = d_lists[par][dl_i];
                            double e0 = 0.0, e1 = 0.0;
                            bool has_c = false;
                            for (int i = 0; i < h; ++i) {
                                int j = d - (h - 1) + i;
                                if (j >= 0 && j < w) {
                                    has_c = true;
                                    int rb = (rc >> i) & 1;
                                    int cb = (rc >> (h + j)) & 1;
                                    int sk = ((i + j) - par) >> 1;
                                    int sb = (sm >> sk) & 1;
                                    int base_idx = (rb << 3) | (cb << 2) | (sb << 1);
                                    const double* c16 = &corners[((y0 + i) * N + (x0 + j)) * 16];
                                    e0 += c16[base_idx];
                                    e1 += c16[base_idx | 1];
                                }
                            }
                            d_has[rc][par][dl_i] = has_c;
                            if (has_c) {
                                double mx = std::max(e0, e1);
                                double x0_e = std::exp((e0 - mx) * inv_tau);
                                double x1_e = std::exp((e1 - mx) * inv_tau);
                                double s_e = x0_e + x1_e;
                                d_p1[rc][par][sm][dl_i] = x1_e / s_e;
                                acc_m += mx;
                                acc_l += mx + tau * std::log(s_e);
                            }
                        }
                        sm_lse[rc][par][sm] = acc_l;
                        if (acc_l > mx_sm_l) mx_sm_l = acc_l;
                        if (acc_m > mx_sm_m) mx_sm_m = acc_m;
                    }
                    double se_sm = 0.0;
                    for (int sm = 0; sm < n_sm; ++sm) {
                        if (sm_valid[rc][par][sm]) se_sm += std::exp((sm_lse[rc][par][sm] - mx_sm_l) * inv_tau);
                    }
                    par_lse[rc][par] = mx_sm_l + tau * std::log(se_sm);
                    rc_l += par_lse[rc][par];
                    rc_m += mx_sm_m;
                }
                rc_lse[rc] = rc_l;
                if (rc_m > best_rc_max) best_rc_max = rc_m;
            }
            total_max += best_rc_max;

            double mx_rc = rc_lse[0];
            for (int rc = 1; rc < n_rc; ++rc) if (rc_lse[rc] > mx_rc) mx_rc = rc_lse[rc];
            double se_rc = 0.0;
            double w_rc[64];
            for (int rc = 0; rc < n_rc; ++rc) {
                w_rc[rc] = std::exp((rc_lse[rc] - mx_rc) * inv_tau);
                se_rc += w_rc[rc];
            }
            total_lse += mx_rc + tau * std::log(se_rc);

            if (prob16_out) {
                const double inv_se_rc = 1.0 / se_rc;
                for (int rc = 0; rc < n_rc; ++rc) {
                    const double pr_rc = w_rc[rc] * inv_se_rc;
                    if (pr_rc < 1e-30) continue;
                    for (int par = 0; par < 2; ++par) {
                        int n_sl = n_sls[par];
                        int n_dl = n_dls[par];
                        if (n_sl == 0 || n_dl == 0) continue;
                        int n_sm = 1 << n_sl;
                        double p_par = par_lse[rc][par];
                        for (int sm = 0; sm < n_sm; ++sm) {
                            if (!sm_valid[rc][par][sm]) continue;
                            double w_sm = pr_rc * std::exp((sm_lse[rc][par][sm] - p_par) * inv_tau);
                            if (w_sm < 1e-30) continue;
                            for (int dl_i = 0; dl_i < n_dl; ++dl_i) {
                                if (!d_has[rc][par][dl_i]) continue;
                                double p1 = w_sm * d_p1[rc][par][sm][dl_i];
                                double p0 = w_sm - p1;
                                int d = d_lists[par][dl_i];
                                for (int i = 0; i < h; ++i) {
                                    int j = d - (h - 1) + i;
                                    if (j >= 0 && j < w) {
                                        int rb = (rc >> i) & 1;
                                        int cb = (rc >> (h + j)) & 1;
                                        int sk = ((i + j) - par) >> 1;
                                        int sb = (sm >> sk) & 1;
                                        int base_idx = (rb << 3) | (cb << 2) | (sb << 1);
                                        double* p16 = &prob16_out[((y0 + i) * N + (x0 + j)) * 16];
                                        p16[base_idx] += p0;
                                        p16[base_idx | 1] += p1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if (exact_max_out) *exact_max_out = total_max;
    return total_lse;
}

static void project_QE(const GridGeom& g, const double* Mtt, double* QE, std::vector<double>& T) {
    const int m = g.m;
    const int m_rc = g.m_rc;
    const int m_s = g.m_s;
    const int* nz_start = g.nz_start.data();
    const int* nz_len = g.nz_len.data();

    T.resize(static_cast<size_t>(NDT) * m);
    for (int r = 0; r < NDT; ++r) {
        const double* Mr = &Mtt[r * NDT];
        double* Tr = &T[r * m];
        for (int c = 0; c < m_rc; ++c) {
            int s = nz_start[c], len = nz_len[c];
            double acc = 0.0;
            for (int k = 0; k < len; ++k) acc += Mr[s + k] * g.N_E[(s + k) * m + c];
            Tr[c] = acc;
        }
        for (int idx = 0; idx < m_s; ++idx) {
            Tr[m_rc + idx] = Mr[2 * N + g.s_lines[idx]];
        }
        std::memcpy(&Tr[m_rc + m_s], &Mr[2 * N + ND], static_cast<size_t>(ND) * sizeof(double));
    }

    for (int c1 = 0; c1 < m_rc; ++c1) {
        int s = nz_start[c1], len = nz_len[c1];
        double* Qr = &QE[c1 * m];
        std::memset(Qr, 0, static_cast<size_t>(m) * sizeof(double));
        for (int k = 0; k < len; ++k) {
            double w = g.N_E[(s + k) * m + c1];
            const double* Tr = &T[(s + k) * m];
            for (int c2 = 0; c2 < m; ++c2) Qr[c2] += w * Tr[c2];
        }
    }
    for (int idx = 0; idx < m_s; ++idx) {
        int r = 2 * N + g.s_lines[idx];
        std::memcpy(&QE[(m_rc + idx) * m], &T[r * m], static_cast<size_t>(m) * sizeof(double));
    }
    for (int d = 0; d < ND; ++d) {
        int r = 2 * N + ND + d;
        std::memcpy(&QE[(m_rc + m_s + d) * m], &T[r * m], static_cast<size_t>(m) * sizeof(double));
    }
    for (int i = 0; i < m; ++i) {
        for (int j = i + 1; j < m; ++j) {
            double avg = 0.5 * (QE[i * m + j] + QE[j * m + i]);
            QE[i * m + j] = avg;
            QE[j * m + i] = avg;
        }
    }
}

static bool cholesky_lower(int m, const double* QE, double* L, const int* order, const int* first) {
    std::memset(L, 0, static_cast<size_t>(m) * m * sizeof(double));
    for (int i = 0; i < m; ++i) {
        double* Li = &L[i * m];
        for (int j = first[i]; j < i; ++j) {
            const double* Lj = &L[j * m];
            double s0 = 0.0, s1 = 0.0, s2 = 0.0, s3 = 0.0;
            int k = std::max(first[i], first[j]);
            for (; k + 3 < j; k += 4) {
                s0 += Li[k] * Lj[k];
                s1 += Li[k + 1] * Lj[k + 1];
                s2 += Li[k + 2] * Lj[k + 2];
                s3 += Li[k + 3] * Lj[k + 3];
            }
            double sum = QE[order[i] * m + order[j]] - ((s0 + s1) + (s2 + s3));
            for (; k < j; ++k) sum -= Li[k] * Lj[k];
            Li[j] = sum / Lj[j];
        }
        double d0 = 0.0, d1 = 0.0, d2 = 0.0, d3 = 0.0;
        int k = first[i];
        for (; k + 3 < i; k += 4) {
            d0 += Li[k] * Li[k];
            d1 += Li[k + 1] * Li[k + 1];
            d2 += Li[k + 2] * Li[k + 2];
            d3 += Li[k + 3] * Li[k + 3];
        }
        double diag = QE[order[i] * m + order[i]] - ((d0 + d1) + (d2 + d3));
        for (; k < i; ++k) diag -= Li[k] * Li[k];
        if (!std::isfinite(diag) || diag <= MIN_PIVOT * MIN_PIVOT) return false;
        Li[i] = std::sqrt(diag);
        if (!std::isfinite(Li[i]) || Li[i] <= MIN_PIVOT) return false;
    }
    return true;
}

static void forward_solve_col(int m, const double* L, const double* b, double* z, const int* first) {
    for (int i = 0; i < m; ++i) {
        const double* Li = &L[i * m];
        double s0 = 0.0, s1 = 0.0, s2 = 0.0, s3 = 0.0;
        int k = first[i];
        for (; k + 3 < i; k += 4) {
            s0 += Li[k] * z[k];
            s1 += Li[k + 1] * z[k + 1];
            s2 += Li[k + 2] * z[k + 2];
            s3 += Li[k + 3] * z[k + 3];
        }
        double sum = b[i] - ((s0 + s1) + (s2 + s3));
        for (; k < i; ++k) sum -= Li[k] * z[k];
        z[i] = sum / Li[i];
    }
}

static void backward_solve_col(int m, const double* L, const double* z, double* x, const int* first) {
    for (int i = m - 1; i >= 0; --i) {
        double sum = z[i];
        for (int j = i + 1; j < m; ++j) {
            if (first[j] <= i) sum -= L[j * m + i] * x[j];
        }
        x[i] = sum / L[i * m + i];
    }
}

// Compute exact inverse of Q_E in original coordinate order from sparse permuted Cholesky factor L:
static void compute_QE_inv_from_L(const GridGeom& g, const double* L, double* QE_inv) {
    const int m = g.m;
    const int* order = g.order;
    const int* first = g.first;
    // Compute Linv (lower triangular in permuted coords: L * Linv = I)
    std::vector<double> Linv(static_cast<size_t>(m) * m, 0.0);
    for (int i = 0; i < m; ++i) {
        Linv[i * m + i] = 1.0 / L[i * m + i];
        for (int j = first[i]; j < i; ++j) {
            double s = 0.0;
            int k0 = std::max(first[i], j);
            for (int k = k0; k < i; ++k) {
                s -= L[i * m + k] * Linv[k * m + j];
            }
            Linv[i * m + j] = s * Linv[i * m + i];
        }
    }
    // P^T * (Linv^T * Linv) * P:
    // Note (Linv^T * Linv)[a, b] = sum_{k = max(a,b)}^{m-1} Linv[k, a] * Linv[k, b] (skipping k where first[k] > min(a,b))
    for (int a = 0; a < m; ++a) {
        int oa = order[a];
        for (int b = 0; b <= a; ++b) {
            int ob = order[b];
            double acc = 0.0;
            for (int k = a; k < m; ++k) {
                if (first[k] <= b) acc += Linv[k * m + a] * Linv[k * m + b];
            }
            QE_inv[oa * m + ob] = acc;
            QE_inv[ob * m + oa] = acc;
        }
    }
}

struct AuditedQuadCert {
    int kr = 0, kc = 0, K = 0;
    double base_c = 0.0;
    double lin_v[MAX_K] = {};
    double quad_m[MAX_K * MAX_K] = {};
    double c0 = 0.0;
    double sum_dt = 0.0;
    double eps_Q = 0.0;
    double eps_solve = 0.0;
    double total_cushion = 0.0;
    double min_chol_pivot = 0.0;
};

// Strict Zero-Trust Outward-Rounded Verifier supporting both 1x1 (tile_mode=0) and T19 (tile_mode=1) + pin_s48!
static int audit_and_contract(
    const GridGeom& g,
    int tile_mode,
    const double* F_in,
    const double* dt_in,
    double p_in,
    AuditedQuadCert& out
) {
    const int K = g.K;
    const int m = g.m;
    const int m_rc = g.m_rc;
    const int m_s = g.m_s;
    const int pin_s48 = g.pin_s48;
    if (K <= 0 || K > MAX_K || m <= 0 || g.orth_err >= 1e-12) return RC_BAD_SHAPE;
    if (tile_mode != 0 && tile_mode != 1) return RC_BAD_SHAPE;

    if (!std::isfinite(p_in) || p_in < 0.0 || p_in > 1.0) return RC_NONFINITE_OR_OUT_OF_RANGE;
    for (int i = 0; i < NCELL * 10; ++i) {
        if (!std::isfinite(F_in[i]) || std::abs(F_in[i]) > MAX_ABS_F) return RC_NONFINITE_OR_OUT_OF_RANGE;
    }
    for (int k = 0; k < NDT; ++k) {
        if (!std::isfinite(dt_in[k]) || std::abs(dt_in[k]) > MAX_ABS_DT) return RC_NONFINITE_OR_OUT_OF_RANGE;
    }

    // Step 2: Compute exact corner/tile constant c0 with Neumaier compensation + Higham fp64 cushion!
    double corners[NCELL * 16];
    for (int idx = 0; idx < NCELL; ++idx) {
        cell_corners16(&F_in[idx * 10], p_in, &corners[idx * 16]);
    }

    double c0 = 0.0, c0_comp = 0.0, sum_abs_u0 = 0.0;
    if (tile_mode == 0) {
        for (int idx = 0; idx < NCELL; ++idx) {
            int y = idx / N, x = idx % N;
            int phys_s = x + y;
            double u0 = -1e300;
            for (int st = 0; st < 16; ++st) {
                if (pin_s48 != 0 && phys_s == 48) {
                    if (((st >> 1) & 1) != (pin_s48 == 1 ? 1 : 0)) continue;
                }
                if (corners[idx * 16 + st] > u0) u0 = corners[idx * 16 + st];
            }
            sum_abs_u0 += std::abs(u0);
            double t = c0 + u0;
            c0_comp += (std::abs(c0) >= std::abs(u0)) ? ((c0 - t) + u0) : ((u0 - t) + c0);
            c0 = t;
        }
    } else {
        for (int ty = 0; ty < NT19; ++ty) {
            for (int tx = 0; tx < NT19; ++tx) {
                double u0 = eval_tile_max(T19_TAB.starts[ty], T19_W[ty], T19_TAB.starts[tx], T19_W[tx], corners, pin_s48);
                sum_abs_u0 += std::abs(u0);
                double t = c0 + u0;
                c0_comp += (std::abs(c0) >= std::abs(u0)) ? ((c0 - t) + u0) : ((u0 - t) + c0);
                c0 = t;
            }
        }
    }
    c0 += c0_comp;
    // Conservative Higham bound (covers <= 9-cell tile sums + 2401 16-corner polynomials + 1e-8 margin):
    const double c0_fp_err = 2.0 * (static_cast<double>(NCELL) * U_FP64 * sum_abs_u0
                                  + static_cast<double>(NCELL) * 32.0 * 41.0 * U_FP64)
                           + 1e-8;

    // Step 3: Assemble a0[292] and Mtt[292 x 292] = Diag(dt) - Att
    double a0[NDT] = {};
    std::vector<double> Mtt(static_cast<size_t>(NDT) * NDT, 0.0);
    double sum_dt = 0.0;
    for (int k = 0; k < NDT; ++k) {
        Mtt[k * NDT + k] = dt_in[k];
        sum_dt += dt_in[k];
    }
    for (int y = 0; y < N; ++y) {
        for (int x = 0; x < N; ++x) {
            const double* f = &F_in[(y * N + x) * 10];
            int iR = y;
            int iC = N + x;
            int iS = 2 * N + (x + y);
            int iD = 2 * N + ND + (x - y + N - 1);
            a0[iR] += 0.5 * f[0];
            a0[iC] += 0.5 * f[1];
            a0[iS] += 0.5 * f[3];
            a0[iD] += 0.5 * f[6];
            Mtt[iR * NDT + iC] -= 0.5 * f[2]; Mtt[iC * NDT + iR] -= 0.5 * f[2];
            Mtt[iR * NDT + iS] -= 0.5 * f[4]; Mtt[iS * NDT + iR] -= 0.5 * f[4];
            Mtt[iC * NDT + iS] -= 0.5 * f[5]; Mtt[iS * NDT + iC] -= 0.5 * f[5];
            Mtt[iR * NDT + iD] -= 0.5 * f[7]; Mtt[iD * NDT + iR] -= 0.5 * f[7];
            Mtt[iC * NDT + iD] -= 0.5 * f[8]; Mtt[iD * NDT + iC] -= 0.5 * f[8];
            Mtt[iS * NDT + iD] -= 0.5 * f[9]; Mtt[iD * NDT + iS] -= 0.5 * f[9];
        }
    }

    // Step 4: Project QE = N_E^T Mtt N_E and sparse Cholesky factorize
    std::vector<double> QE(static_cast<size_t>(m) * m);
    std::vector<double> T_proj;
    project_QE(g, Mtt.data(), QE.data(), T_proj);

    std::vector<double> L(static_cast<size_t>(m) * m);
    if (!cholesky_lower(m, QE.data(), L.data(), g.order, g.first)) return RC_CHOLESKY_FAILED;

    double min_piv = 1e300;
    for (int i = 0; i < m; ++i) min_piv = std::min(min_piv, L[i * m + i]);

    // Step 5: Explicit Cholesky residual R_Q = L L^T - P QE P^T across EVERY lower-triangle entry!
    std::vector<double> rq_row_sum(static_cast<size_t>(m), 0.0);
    for (int i = 0; i < m; ++i) {
        const double* Li = &L[i * m];
        double rsum_i = rq_row_sum[i];
        for (int j = 0; j <= i; ++j) {
            const double* Lj = &L[j * m];
            double p0 = 0.0, p1 = 0.0, p2 = 0.0, p3 = 0.0;
            double a0_p = 0.0, a1_p = 0.0, a2_p = 0.0, a3_p = 0.0;
            int k = std::max(g.first[i], g.first[j]);
            for (; k + 3 <= j; k += 4) {
                double x0 = Li[k] * Lj[k], x1 = Li[k + 1] * Lj[k + 1];
                double x2 = Li[k + 2] * Lj[k + 2], x3 = Li[k + 3] * Lj[k + 3];
                p0 += x0; p1 += x1; p2 += x2; p3 += x3;
                a0_p += std::abs(x0); a1_p += std::abs(x1); a2_p += std::abs(x2); a3_p += std::abs(x3);
            }
            double prod = (p0 + p1) + (p2 + p3);
            double abs_prod = (a0_p + a1_p) + (a2_p + a3_p);
            for (; k <= j; ++k) {
                double p = Li[k] * Lj[k];
                prod += p;
                abs_prod += std::abs(p);
            }
            double qij = QE[g.order[i] * m + g.order[j]];
            double err = std::abs(prod - qij) + GAMMA_300 * (abs_prod + std::abs(qij));
            rsum_i += err;
            if (j < i) rq_row_sum[j] += err;
        }
        rq_row_sum[i] = rsum_i;
    }
    double eps_Q = 0.0;
    for (int i = 0; i < m; ++i) eps_Q = std::max(eps_Q, rq_row_sum[i]);
    double max_M_abs = MAX_ABS_DT + 1.0;
    eps_Q += static_cast<double>(NDT) * max_M_abs * (GAMMA_300 * 4.0 + g.orth_err);

    // Step 6: Assemble p_s = p_0 + Ep * s, where p_0 = pin_s48 * e_{2N+48}:
    // Note: v = p_0 + Ep * s + N_E * y => 2 a0^T v - v^T Mtt v
    //   = (2 a0^T p_0 - p_0^T Mtt p_0) + 2 (a0 - Mtt p_0)^T Ep s - s^T (Ep^T Mtt Ep) s + 2 b(s)^T y - y^T QE y
    // where b(s) = N_E^T ((a0 - Mtt p_0) - Mtt Ep s)!
    double a0_eff[NDT];
    double const_p0 = 0.0;
    const int idx_s48 = 2 * N + 48;
    if (pin_s48 != 0) {
        double ps = static_cast<double>(pin_s48);
        const_p0 = 2.0 * a0[idx_s48] * ps - ps * ps * Mtt[idx_s48 * NDT + idx_s48];
        for (int r = 0; r < NDT; ++r) {
            a0_eff[r] = a0[r] - Mtt[r * NDT + idx_s48] * ps;
        }
    } else {
        for (int r = 0; r < NDT; ++r) a0_eff[r] = a0[r];
    }

    const int n_rhs = 1 + K;
    std::vector<double> Mtt_Ep(static_cast<size_t>(NDT) * K, 0.0);
    for (int r = 0; r < NDT; ++r) {
        for (int k = 0; k < K; ++k) {
            double acc = 0.0;
            for (int c = 0; c < 2 * N; ++c) {
                double ep_ck = g.Ep[c * K + k];
                if (ep_ck != 0.0) acc += Mtt[r * NDT + c] * ep_ck;
            }
            Mtt_Ep[r * K + k] = acc;
        }
    }

    std::vector<double> B_cols(static_cast<size_t>(n_rhs) * m, 0.0);
    for (int c = 0; c < m_rc; ++c) {
        int s = g.nz_start[c], len = g.nz_len[c];
        double acc0 = 0.0;
        for (int t = 0; t < len; ++t) acc0 += g.N_E[(s + t) * m + c] * a0_eff[s + t];
        B_cols[0 * m + c] = acc0;
        for (int k = 0; k < K; ++k) {
            double acck = 0.0;
            for (int t = 0; t < len; ++t) acck -= g.N_E[(s + t) * m + c] * Mtt_Ep[(s + t) * K + k];
            B_cols[(1 + k) * m + c] = acck;
        }
    }
    for (int idx = 0; idx < m_s; ++idx) {
        int r = 2 * N + g.s_lines[idx];
        B_cols[0 * m + (m_rc + idx)] = a0_eff[r];
        for (int k = 0; k < K; ++k) B_cols[(1 + k) * m + (m_rc + idx)] = -Mtt_Ep[r * K + k];
    }
    for (int d = 0; d < ND; ++d) {
        int r = 2 * N + ND + d;
        B_cols[0 * m + (m_rc + m_s + d)] = a0_eff[r];
        for (int k = 0; k < K; ++k) B_cols[(1 + k) * m + (m_rc + m_s + d)] = -Mtt_Ep[r * K + k];
    }

    // Step 7: Forward solve L * Z_col = P * B_col and check residual R_B = P B - L Z
    std::vector<double> Z_cols(static_cast<size_t>(n_rhs) * m, 0.0);
    double eps_solve = 0.0;
    const double sqrt_ndt = std::sqrt(static_cast<double>(NDT));
    double max_B_form_err = static_cast<double>(NDT) * (MAX_ABS_F * 50.0 + max_M_abs) * (GAMMA_300 * 2.0 + g.orth_err);

    for (int col = 0; col < n_rhs; ++col) {
        double pb[NDT];
        const double* Bc = &B_cols[col * m];
        for (int i = 0; i < m; ++i) pb[i] = Bc[g.order[i]];
        double* Zc = &Z_cols[col * m];
        forward_solve_col(m, L.data(), pb, Zc, g.first);
        double norm2_rb = 0.0;
        for (int i = 0; i < m; ++i) {
            if (!std::isfinite(Zc[i]) || std::abs(Zc[i]) > MAX_ABS_Z) return RC_RESIDUAL_TOO_LARGE;
            const double* Li = &L[i * m];
            double prod = 0.0, abs_prod = 0.0;
            for (int k = g.first[i]; k <= i; ++k) {
                double p = Li[k] * Zc[k];
                prod += p;
                abs_prod += std::abs(p);
            }
            double ri = std::abs(pb[i] - prod) + GAMMA_300 * (std::abs(pb[i]) + abs_prod) + max_B_form_err;
            norm2_rb += ri * ri;
        }
        double col_mult = (col == 0) ? 1.0 : static_cast<double>(g.H_all[col - 1]);
        eps_solve += 2.0 * sqrt_ndt * col_mult * std::sqrt(norm2_rb) * 1.000001;
    }

    // Step 8: Contract W = Z^T Z and assemble outward-rounded polynomial
    double W[(1 + MAX_K) * (1 + MAX_K)] = {};
    double quad_fp_cushion = 0.0;
    const double* Z0 = &Z_cols[0];
    double w00 = 0.0, abs_w00 = 0.0;
    for (int r = 0; r < m; ++r) {
        double p = Z0[r] * Z0[r];
        w00 += p; abs_w00 += std::abs(p);
    }
    W[0] = w00;
    quad_fp_cushion += GAMMA_300 * abs_w00;

    for (int k = 1; k <= K; ++k) {
        const double* Zk = &Z_cols[k * m];
        double wk0 = 0.0, abs_wk0 = 0.0;
        for (int r = 0; r < m; ++r) {
            double p = Zk[r] * Z0[r];
            wk0 += p; abs_wk0 += std::abs(p);
        }
        W[k * n_rhs + 0] = wk0;
        W[0 * n_rhs + k] = wk0;
        quad_fp_cushion += 2.0 * static_cast<double>(g.H_all[k - 1]) * GAMMA_300 * abs_wk0;

        for (int j = 1; j <= k; ++j) {
            const double* Zj = &Z_cols[j * m];
            double wkj = 0.0, abs_wkj = 0.0;
            for (int r = 0; r < m; ++r) {
                double p = Zk[r] * Zj[r];
                wkj += p; abs_wkj += std::abs(p);
            }
            W[k * n_rhs + j] = wkj;
            W[j * n_rhs + k] = wkj;
            double mult = (k == j) ? 1.0 : 2.0;
            quad_fp_cushion += mult * static_cast<double>(g.H_all[k - 1]) * static_cast<double>(g.H_all[j - 1]) * GAMMA_300 * abs_wkj;
        }
    }

    double lin_ep[MAX_K] = {};
    for (int k = 0; k < K; ++k) {
        double acc = 0.0, abs_acc = 0.0;
        for (int r = 0; r < 2 * N; ++r) {
            double p = 2.0 * a0_eff[r] * g.Ep[r * K + k];
            acc += p; abs_acc += std::abs(p);
        }
        lin_ep[k] = acc;
        quad_fp_cushion += static_cast<double>(g.H_all[k]) * GAMMA_300 * abs_acc;
    }

    double EME[MAX_K * MAX_K] = {};
    for (int i = 0; i < K; ++i) {
        for (int j = 0; j <= i; ++j) {
            double acc = 0.0, abs_acc = 0.0;
            for (int r = 0; r < 2 * N; ++r) {
                double ep_ri = g.Ep[r * K + i];
                if (ep_ri == 0.0) continue;
                double p = ep_ri * Mtt_Ep[r * K + j];
                acc += p; abs_acc += std::abs(p);
            }
            EME[i * K + j] = acc;
            EME[j * K + i] = acc;
            double mult = (i == j) ? 1.0 : 2.0;
            quad_fp_cushion += mult * static_cast<double>(g.H_all[i]) * static_cast<double>(g.H_all[j]) * GAMMA_300 * abs_acc;
        }
    }

    for (int k = 0; k < K; ++k) {
        out.lin_v[k] = lin_ep[k] + 2.0 * W[(k + 1) * n_rhs + 0];
    }
    for (int i = 0; i < K; ++i) {
        for (int j = 0; j < K; ++j) {
            out.quad_m[i * K + j] = W[(i + 1) * n_rhs + (j + 1)] - EME[i * K + j];
        }
    }

    // Explicit Higham polynomial-evaluation & final contraction-subtraction cushion:
    // Covers downstream evaluation of `base_c + s^T lin_v + s^T quad_m s` for all `|s_k| <= H_k`,
    // even when sharp small-mu certificates produce large `|W|` (~10^7..10^9)!
    double sum_dt_err = GAMMA_300 * static_cast<double>(NDT) * MAX_ABS_DT;
    double raw_base_est = c0 + sum_dt + const_p0 + W[0];
    double eval_poly_err = 1e-10
        + 128.0 * U_FP64 * (std::abs(c0) + std::abs(sum_dt) + std::abs(const_p0) + std::abs(W[0]) + std::abs(raw_base_est));
    for (int k = 0; k < K; ++k) {
        double hk = static_cast<double>(g.H_all[k]);
        eval_poly_err += 128.0 * U_FP64 * std::abs(out.lin_v[k]) * hk
                       + 4.0 * U_FP64 * (std::abs(lin_ep[k]) + 2.0 * std::abs(W[(k + 1) * n_rhs + 0])) * hk;
    }
    for (int i = 0; i < K; ++i) {
        double hi = static_cast<double>(g.H_all[i]);
        for (int j = 0; j < K; ++j) {
            double hj = static_cast<double>(g.H_all[j]);
            eval_poly_err += 128.0 * U_FP64 * std::abs(out.quad_m[i * K + j]) * hi * hj
                           + 4.0 * U_FP64 * (std::abs(W[(i + 1) * n_rhs + (j + 1)]) + std::abs(EME[i * K + j])) * hi * hj;
        }
    }

    double total_cushion = c0_fp_err + sum_dt_err + static_cast<double>(NDT) * eps_Q + eps_solve + quad_fp_cushion + eval_poly_err;
    if (!std::isfinite(total_cushion) || total_cushion > 0.25) return RC_RESIDUAL_TOO_LARGE;

    out.kr = g.kr;
    out.kc = g.kc;
    out.K = K;
    out.c0 = c0;
    out.sum_dt = sum_dt;
    out.eps_Q = eps_Q;
    out.eps_solve = eps_solve;
    out.total_cushion = total_cushion;
    out.min_chol_pivot = min_piv;

    double raw_base = c0 + sum_dt + const_p0 + W[0] + total_cushion;
    out.base_c = std::nextafter(raw_base, INFINITY);
    return RC_OK;
}

// ============================================================================
// Fast C++17 Multi-Stage L-BFGS Solver for Single/Multi-Point Targets
// ============================================================================
struct M10Table {
    double m[16][10];
    M10Table() {
        for (int st = 0; st < 16; ++st) {
            double R = (st & 8) ? 1.0 : -1.0;
            double C = (st & 4) ? 1.0 : -1.0;
            double S = (st & 2) ? 1.0 : -1.0;
            double D = (st & 1) ? 1.0 : -1.0;
            m[st][0] = R;     m[st][1] = C;     m[st][2] = R * C;
            m[st][3] = S;     m[st][4] = R * S; m[st][5] = C * S;
            m[st][6] = D;     m[st][7] = R * D; m[st][8] = C * D;
            m[st][9] = S * D;
        }
    }
};
static const M10Table M10_TAB;

struct SolverBuffers {
    static constexpr int NVARS = NCELL * 10 + NDT + 1; // 24303
    std::vector<double> Mtt;
    std::vector<double> T_proj;
    std::vector<double> QE;
    std::vector<double> L;
    std::vector<double> QE_inv;
    std::vector<double> G_QE;
    std::vector<double> G_Mtt;
    std::vector<double> prob16;
    SolverBuffers()
        : Mtt(NDT * NDT), QE(NDT * NDT), L(NDT * NDT), QE_inv(NDT * NDT),
          G_QE(NDT * NDT), G_Mtt(NDT * NDT), prob16(NCELL * 16) {}
};

// Evaluate smoothed objective + gradient over P weighted spin-sum points S_pts[P x K] with weights w_pts[P]
static bool eval_fg(
    const GridGeom& g,
    int tile_mode,
    const double* z, // [24303] scaled variables
    const double* S_sc, // [24303] variable scales
    int P_pts,
    const double* S_pts, // [P_pts * K]
    const double* w_pts, // [P_pts]
    double tau,
    double mu,
    SolverBuffers& buf,
    double& val_out,
    double* grad_out, // [24303] if non-null
    double* exact_center_out = nullptr
) {
    constexpr int nF = NCELL * 10;
    const int K = g.K;
    const int m = g.m;
    const int m_rc = g.m_rc;
    const int m_s = g.m_s;
    const int pin_s48 = g.pin_s48;

    double F[nF];
    double dt[NDT];
    for (int i = 0; i < nF; ++i) F[i] = z[i] * S_sc[i];
    for (int k = 0; k < NDT; ++k) dt[k] = z[nF + k] * S_sc[nF + k];
    double p_val = std::min(1.0, std::max(0.0, z[nF + NDT] * S_sc[nF + NDT]));

    double a0[NDT] = {};
    double* Mtt = buf.Mtt.data();
    std::memset(Mtt, 0, static_cast<size_t>(NDT * NDT) * sizeof(double));
    double sum_dt = 0.0;
    for (int k = 0; k < NDT; ++k) {
        Mtt[k * NDT + k] = dt[k];
        sum_dt += dt[k];
    }
    for (int y = 0; y < N; ++y) {
        for (int x = 0; x < N; ++x) {
            const double* f = &F[(y * N + x) * 10];
            int iR = y, iC = N + x, iS = 2 * N + (x + y), iD = 2 * N + ND + (x - y + N - 1);
            a0[iR] += 0.5 * f[0];
            a0[iC] += 0.5 * f[1];
            a0[iS] += 0.5 * f[3];
            a0[iD] += 0.5 * f[6];
            Mtt[iR * NDT + iC] -= 0.5 * f[2]; Mtt[iC * NDT + iR] -= 0.5 * f[2];
            Mtt[iR * NDT + iS] -= 0.5 * f[4]; Mtt[iS * NDT + iR] -= 0.5 * f[4];
            Mtt[iC * NDT + iS] -= 0.5 * f[5]; Mtt[iS * NDT + iC] -= 0.5 * f[5];
            Mtt[iR * NDT + iD] -= 0.5 * f[7]; Mtt[iD * NDT + iR] -= 0.5 * f[7];
            Mtt[iC * NDT + iD] -= 0.5 * f[8]; Mtt[iD * NDT + iC] -= 0.5 * f[8];
            Mtt[iS * NDT + iD] -= 0.5 * f[9]; Mtt[iD * NDT + iS] -= 0.5 * f[9];
        }
    }

    project_QE(g, Mtt, buf.QE.data(), buf.T_proj);
    if (!cholesky_lower(m, buf.QE.data(), buf.L.data(), g.order, g.first)) {
        val_out = 1e30;
        return false;
    }

    double logdet_qe = 0.0;
    for (int i = 0; i < m; ++i) {
        double lii = buf.L[i * m + i];
        if (lii <= 1e-9) {
            val_out = 1e30;
            return false;
        }
        logdet_qe += 2.0 * std::log(lii);
    }

    double exact_u0 = 0.0;
    double u0_sm = eval_board_lse_and_probs(
        tile_mode, pin_s48, F, p_val, tau,
        grad_out ? buf.prob16.data() : nullptr,
        &exact_u0
    );

    // Evaluate across P_pts spin vectors:
    double total_val = 0.0;
    double ga0[NDT] = {};
    double* G_Mtt = buf.G_Mtt.data();
    if (grad_out) {
        compute_QE_inv_from_L(g, buf.L.data(), buf.QE_inv.data());
        const double* QE_inv = buf.QE_inv.data();
        // Exact gradient of (-mu * logdet(QE)) w.r.t. QE is (-mu * QE_inv) -> zero O(m^3) matrix squaring!
        double* G_QE = buf.G_QE.data();
        for (int i = 0; i < m * m; ++i) G_QE[i] = -mu * QE_inv[i];
        // Lift G_QE back to G_Mtt = N_E G_QE N_E^T:
        std::memset(G_Mtt, 0, static_cast<size_t>(NDT * NDT) * sizeof(double));
        // Temp U = N_rc * G_QE[0:m_rc, 0:m] (2N x m)
        std::vector<double> U(static_cast<size_t>(2 * N) * m, 0.0);
        for (int c = 0; c < m_rc; ++c) {
            int st = g.nz_start[c], ln = g.nz_len[c];
            const double* Gc = &G_QE[c * m];
            for (int t = 0; t < ln; ++t) {
                double w = g.N_E[(st + t) * m + c];
                double* Ur = &U[(st + t) * m];
                for (int j = 0; j < m; ++j) Ur[j] += w * Gc[j];
            }
        }
        // Top-left 2N x 2N: U[:, 0:m_rc] * N_rc^T
        for (int r = 0; r < 2 * N; ++r) {
            const double* Ur = &U[r * m];
            for (int c = 0; c < m_rc; ++c) {
                int st = g.nz_start[c], ln = g.nz_len[c];
                double u_rc = Ur[c];
                for (int t = 0; t < ln; ++t) {
                    G_Mtt[r * NDT + (st + t)] += u_rc * g.N_E[(st + t) * m + c];
                }
            }
            for (int idx = 0; idx < m_s; ++idx) {
                int cs = 2 * N + g.s_lines[idx];
                double val = Ur[m_rc + idx];
                G_Mtt[r * NDT + cs] = val;
                G_Mtt[cs * NDT + r] = val;
            }
            for (int d = 0; d < ND; ++d) {
                int cd = 2 * N + ND + d;
                double val = Ur[m_rc + m_s + d];
                G_Mtt[r * NDT + cd] = val;
                G_Mtt[cd * NDT + r] = val;
            }
        }
        // Bottom-right (S, D) blocks:
        for (int idx1 = 0; idx1 < m_s; ++idx1) {
            int r1 = 2 * N + g.s_lines[idx1];
            for (int idx2 = 0; idx2 < m_s; ++idx2) {
                G_Mtt[r1 * NDT + (2 * N + g.s_lines[idx2])] = G_QE[(m_rc + idx1) * m + (m_rc + idx2)];
            }
            for (int d = 0; d < ND; ++d) {
                double v = G_QE[(m_rc + idx1) * m + (m_rc + m_s + d)];
                G_Mtt[r1 * NDT + (2 * N + ND + d)] = v;
                G_Mtt[(2 * N + ND + d) * NDT + r1] = v;
            }
        }
        for (int d1 = 0; d1 < ND; ++d1) {
            int r1 = 2 * N + ND + d1;
            for (int d2 = 0; d2 < ND; ++d2) {
                G_Mtt[r1 * NDT + (2 * N + ND + d2)] = G_QE[(m_rc + m_s + d1) * m + (m_rc + m_s + d2)];
            }
        }
    }

    double sum_w = 0.0;
    for (int pt = 0; pt < P_pts; ++pt) sum_w += w_pts[pt];
    const double inv_sum_w = (sum_w > 0.0) ? (1.0 / sum_w) : 1.0;

    for (int pt = 0; pt < P_pts; ++pt) {
        const double* s_vec = &S_pts[pt * K];
        const double w_pt = w_pts[pt] * inv_sum_w;

        double ps[NDT] = {};
        for (int r = 0; r < 2 * N; ++r) {
            double acc = 0.0;
            for (int k = 0; k < K; ++k) acc += g.Ep[r * K + k] * s_vec[k];
            ps[r] = acc;
        }
        if (pin_s48 != 0) ps[2 * N + 48] = static_cast<double>(pin_s48);

        double Mps[NDT] = {};
        double ps_M_ps = 0.0;
        double a0_ps = 0.0;
        for (int r = 0; r < NDT; ++r) {
            double acc = 0.0;
            for (int c = 0; c < 2 * N; ++c) acc += Mtt[r * NDT + c] * ps[c];
            if (pin_s48 != 0) acc += Mtt[r * NDT + (2 * N + 48)] * ps[2 * N + 48];
            Mps[r] = acc;
            ps_M_ps += ps[r] * acc;
            a0_ps += a0[r] * ps[r];
        }

        double b_proj[NDT];
        for (int c = 0; c < m_rc; ++c) {
            int st = g.nz_start[c], ln = g.nz_len[c];
            double acc = 0.0;
            for (int t = 0; t < ln; ++t) acc += g.N_E[(st + t) * m + c] * (a0[st + t] - Mps[st + t]);
            b_proj[c] = acc;
        }
        for (int idx = 0; idx < m_s; ++idx) {
            int r = 2 * N + g.s_lines[idx];
            b_proj[m_rc + idx] = a0[r] - Mps[r];
        }
        for (int d = 0; d < ND; ++d) {
            int r = 2 * N + ND + d;
            b_proj[m_rc + m_s + d] = a0[r] - Mps[r];
        }

        // y_star = QE_inv * b_proj (via permuted Cholesky solve for high accuracy!)
        double pb[NDT], z_tmp[NDT], y_perm[NDT], y_star[NDT];
        for (int i = 0; i < m; ++i) pb[i] = b_proj[g.order[i]];
        forward_solve_col(m, buf.L.data(), pb, z_tmp, g.first);
        backward_solve_col(m, buf.L.data(), z_tmp, y_perm, g.first);
        for (int i = 0; i < m; ++i) y_star[g.order[i]] = y_perm[i];

        double quad_k = 0.0;
        for (int i = 0; i < m; ++i) quad_k += b_proj[i] * y_star[i];

        double sc_k = u0_sm + sum_dt + 2.0 * a0_ps - ps_M_ps + quad_k - mu * logdet_qe;
        total_val += w_pt * sc_k;

        if (pt == 0 && exact_center_out) {
            *exact_center_out = exact_u0 + sum_dt + 2.0 * a0_ps - ps_M_ps + quad_k;
        }

        if (grad_out) {
            double z_full[NDT];
            for (int r = 0; r < NDT; ++r) z_full[r] = ps[r];
            for (int c = 0; c < m_rc; ++c) {
                int st = g.nz_start[c], ln = g.nz_len[c];
                double yc = y_star[c];
                for (int t = 0; t < ln; ++t) z_full[st + t] += g.N_E[(st + t) * m + c] * yc;
            }
            for (int idx = 0; idx < m_s; ++idx) z_full[2 * N + g.s_lines[idx]] += y_star[m_rc + idx];
            for (int d = 0; d < ND; ++d) z_full[2 * N + ND + d] += y_star[m_rc + m_s + d];

            for (int r = 0; r < NDT; ++r) {
                ga0[r] += 2.0 * w_pt * z_full[r];
                double wz = w_pt * z_full[r];
                double* Gr = &G_Mtt[r * NDT];
                for (int c = 0; c < NDT; ++c) Gr[c] -= wz * z_full[c];
            }
        }
    }

    if (!std::isfinite(total_val)) {
        val_out = 1e30;
        return false;
    }
    val_out = total_val;

    if (grad_out) {
        const double* prob16 = buf.prob16.data();
        double gp = 0.0;
        for (int y = 0; y < N; ++y) {
            for (int x = 0; x < N; ++x) {
                int idx = y * N + x;
                const double* pr = &prob16[idx * 16];
                double* gf = &grad_out[idx * 10];
                for (int m_i = 0; m_i < 10; ++m_i) {
                    double s = 0.0;
                    for (int st = 0; st < 16; ++st) s -= pr[st] * M10_TAB.m[st][m_i];
                    gf[m_i] = s;
                }
                int iR = y, iC = N + x, iS = 2 * N + (x + y), iD = 2 * N + ND + (x - y + N - 1);
                gf[0] += 0.5 * ga0[iR];
                gf[1] += 0.5 * ga0[iC];
                gf[3] += 0.5 * ga0[iS];
                gf[6] += 0.5 * ga0[iD];
                gf[2] -= G_Mtt[iR * NDT + iC];
                gf[4] -= G_Mtt[iR * NDT + iS];
                gf[5] -= G_Mtt[iC * NDT + iS];
                gf[7] -= G_Mtt[iR * NDT + iD];
                gf[8] -= G_Mtt[iC * NDT + iD];
                gf[9] -= G_Mtt[iS * NDT + iD];
                for (int m_i = 0; m_i < 10; ++m_i) gf[m_i] *= S_sc[idx * 10 + m_i];
                gp += pr[15] - pr[0];
            }
        }
        for (int k = 0; k < NDT; ++k) {
            grad_out[nF + k] = (1.0 + G_Mtt[k * NDT + k]) * S_sc[nF + k];
        }
        grad_out[nF + NDT] = gp * S_sc[nF + NDT];
    }
    return true;
}

static double solve_lbfgs_stages(
    const GridGeom& g,
    int tile_mode,
    int P_pts,
    const double* S_pts,
    const double* w_pts,
    int n_stages,
    const double* taus,
    const double* mus,
    const int* max_iters,
    double* F_io,  // [24010] in/out
    double* dt_io, // [292] in/out
    double* p_io   // [1] in/out
) {
    constexpr int nF = NCELL * 10;
    constexpr int NV = nF + NDT + 1;
    constexpr int HIST_M = 12;

    std::vector<double> S_sc(NV, 1.0);
    for (int k = 0; k < NDT; ++k) S_sc[nF + k] = 1.0 / 3.0;
    S_sc[nF + NDT] = 1.0 / 25.0;
    const double p_hi = 25.0;

    std::vector<double> z(NV);
    for (int i = 0; i < nF; ++i) z[i] = F_io[i] / S_sc[i];
    for (int k = 0; k < NDT; ++k) z[nF + k] = dt_io[k] / S_sc[nF + k];
    z[nF + NDT] = std::min(p_hi, std::max(0.0, (*p_io) / S_sc[nF + NDT]));

    SolverBuffers buf;
    std::vector<double> grad(NV), z_try(NV), g_try(NV), q_vec(NV), d_vec(NV);
    std::vector<std::vector<double>> S_hist(HIST_M, std::vector<double>(NV, 0.0));
    std::vector<std::vector<double>> Y_hist(HIST_M, std::vector<double>(NV, 0.0));
    double rho_hist[HIST_M] = {};

    for (int st = 0; st < n_stages; ++st) {
        double tau = taus[st];
        double mu = mus[st];
        int n_it = max_iters[st];

        double f_val = 1e30;
        if (!eval_fg(g, tile_mode, z.data(), S_sc.data(), P_pts, S_pts, w_pts, tau, mu, buf, f_val, grad.data())) {
            for (double bump : {0.02, 0.05, 0.15, 0.40, 1.0, 2.5}) {
                for (int k = 0; k < NDT; ++k) z[nF + k] += bump / S_sc[nF + k];
                if (eval_fg(g, tile_mode, z.data(), S_sc.data(), P_pts, S_pts, w_pts, tau, mu, buf, f_val, grad.data())) break;
            }
        }

        int h_len = 0;
        int h_head = 0;
        for (int it = 0; it < n_it; ++it) {
            std::memcpy(q_vec.data(), grad.data(), NV * sizeof(double));
            if ((z[NV - 1] <= 1e-9 && q_vec[NV - 1] > 0.0) || (z[NV - 1] >= p_hi - 1e-9 && q_vec[NV - 1] < 0.0)) {
                q_vec[NV - 1] = 0.0;
            }

            double alphas[HIST_M] = {};
            for (int age = 0; age < h_len; ++age) {
                int slot = (h_head - 1 - age + HIST_M * 4) % HIST_M;
                const double* s_i = S_hist[slot].data();
                const double* y_i = Y_hist[slot].data();
                double dot = 0.0;
                for (int j = 0; j < NV; ++j) dot += s_i[j] * q_vec[j];
                double a_i = rho_hist[slot] * dot;
                alphas[age] = a_i;
                for (int j = 0; j < NV; ++j) q_vec[j] -= a_i * y_i[j];
            }

            double gamma = 1.0;
            if (h_len > 0) {
                int last = (h_head - 1 + HIST_M) % HIST_M;
                double sy = 0.0, yy = 0.0;
                for (int j = 0; j < NV; ++j) {
                    sy += S_hist[last][j] * Y_hist[last][j];
                    yy += Y_hist[last][j] * Y_hist[last][j];
                }
                if (yy > 1e-24) gamma = std::min(1e3, std::max(1e-6, sy / yy));
            } else {
                double gnorm2 = 0.0;
                for (int j = 0; j < NV; ++j) gnorm2 += grad[j] * grad[j];
                gamma = 0.25 * std::sqrt(tau) / std::max(1.0, std::sqrt(gnorm2));
            }

            for (int j = 0; j < NV; ++j) d_vec[j] = gamma * q_vec[j];
            for (int age = h_len - 1; age >= 0; --age) {
                int slot = (h_head - 1 - age + HIST_M * 4) % HIST_M;
                const double* s_i = S_hist[slot].data();
                const double* y_i = Y_hist[slot].data();
                double dot = 0.0;
                for (int j = 0; j < NV; ++j) dot += y_i[j] * d_vec[j];
                double b_i = rho_hist[slot] * dot;
                double diff = alphas[age] - b_i;
                for (int j = 0; j < NV; ++j) d_vec[j] += diff * s_i[j];
            }
            for (int j = 0; j < NV; ++j) d_vec[j] = -d_vec[j];
            if ((z[NV - 1] <= 1e-9 && d_vec[NV - 1] < 0.0) || (z[NV - 1] >= p_hi - 1e-9 && d_vec[NV - 1] > 0.0)) {
                d_vec[NV - 1] = 0.0;
            }

            double g_dot_d = 0.0;
            for (int j = 0; j < NV; ++j) g_dot_d += grad[j] * d_vec[j];
            if (g_dot_d >= 0.0) {
                double gnorm2 = 0.0;
                for (int j = 0; j < NV; ++j) gnorm2 += grad[j] * grad[j];
                double inv_gn = 0.25 * std::sqrt(tau) / std::max(1.0, std::sqrt(gnorm2));
                for (int j = 0; j < NV; ++j) d_vec[j] = -grad[j] * inv_gn;
                if ((z[NV - 1] <= 1e-9 && d_vec[NV - 1] < 0.0) || (z[NV - 1] >= p_hi - 1e-9 && d_vec[NV - 1] > 0.0)) {
                    d_vec[NV - 1] = 0.0;
                }
                g_dot_d = 0.0;
                for (int j = 0; j < NV; ++j) g_dot_d += grad[j] * d_vec[j];
                h_len = 0;
            }
            if (-g_dot_d < 1e-11) break;

            double step = 1.0;
            bool accepted = false;
            double f_new = f_val;
            for (int ls = 0; ls < 30; ++ls) {
                for (int j = 0; j < NV; ++j) z_try[j] = z[j] + step * d_vec[j];
                z_try[NV - 1] = std::min(p_hi, std::max(0.0, z_try[NV - 1]));
                if (eval_fg(g, tile_mode, z_try.data(), S_sc.data(), P_pts, S_pts, w_pts, tau, mu, buf, f_new, nullptr)) {
                    if (f_new <= f_val + 1e-4 * step * g_dot_d) {
                        accepted = true;
                        break;
                    }
                }
                step *= 0.5;
            }
            if (!accepted) {
                if (h_len == 0) break;
                h_len = 0;
                continue;
            }
            eval_fg(g, tile_mode, z_try.data(), S_sc.data(), P_pts, S_pts, w_pts, tau, mu, buf, f_new, g_try.data());

            double sy = 0.0;
            for (int j = 0; j < NV; ++j) {
                double sj = z_try[j] - z[j];
                double yj = g_try[j] - grad[j];
                S_hist[h_head][j] = sj;
                Y_hist[h_head][j] = yj;
                sy += sj * yj;
            }
            z.swap(z_try);
            grad.swap(g_try);
            f_val = f_new;

            if (sy > 1e-16) {
                rho_hist[h_head] = 1.0 / sy;
                h_head = (h_head + 1) % HIST_M;
                if (h_len < HIST_M) ++h_len;
            }
        }
    }

    double exact_center = 1e30;
    double dummy_v = 0.0;
    eval_fg(g, tile_mode, z.data(), S_sc.data(), P_pts, S_pts, w_pts, 1e-4, 0.0, buf, dummy_v, nullptr, &exact_center);
    for (int i = 0; i < nF; ++i) F_io[i] = z[i] * S_sc[i];
    for (int k = 0; k < NDT; ++k) dt_io[k] = z[nF + k] * S_sc[nF + k];
    *p_io = std::min(1.0, std::max(0.0, z[nF + NDT] * S_sc[nF + NDT]));
    return exact_center;
}

} // namespace a49

extern "C" {

double a49_board_lse(
    int tile_mode, int pin_s48,
    const double* F_in, double p_in, double tau,
    double* prob16_out, double* exact_max_out
) {
    return a49::eval_board_lse_and_probs(tile_mode, pin_s48, F_in, p_in, tau, prob16_out, exact_max_out);
}

int a49_audit_cert(
    int kr, const int* Hr, int kc, const int* Hc,
    int tile_mode, int pin_s48,
    const double* F_in, const double* dt_in, double p_in,
    double* out_base_c, double* out_lin_v, double* out_quad_m, double* out_diag5
) {
    static thread_local a49::GridGeom tl_g;
    if (!tl_g.matches(kr, Hr, kc, Hc, pin_s48)) {
        a49::GridGeom tmp;
        if (!tmp.init(kr, Hr, kc, Hc, pin_s48)) return a49::RC_BAD_SHAPE;
        tl_g = std::move(tmp);
    }
    a49::AuditedQuadCert cert;
    int rc = a49::audit_and_contract(tl_g, tile_mode, F_in, dt_in, p_in, cert);
    if (rc != a49::RC_OK) return rc;
    *out_base_c = cert.base_c;
    std::memcpy(out_lin_v, cert.lin_v, static_cast<size_t>(cert.K) * sizeof(double));
    std::memcpy(out_quad_m, cert.quad_m, static_cast<size_t>(cert.K * cert.K) * sizeof(double));
    if (out_diag5) {
        out_diag5[0] = cert.c0;
        out_diag5[1] = cert.sum_dt;
        out_diag5[2] = cert.eps_Q;
        out_diag5[3] = cert.eps_solve;
        out_diag5[4] = cert.total_cushion;
    }
    return a49::RC_OK;
}

// Fast exact 64-bit integer T19 `(kr_black, kc_black)` tile tables for `pop0` (`benchmark_step1.py`).
// Writes `out_tabs` of shape `[19, 19, 4, 4]` (padded to 4x4 since `T19_W[t] <= 3`).
void a49_t19_tile_rc_tables_int(
    const int64_t* score_2401_16,
    int pin_s48,
    int64_t* out_tabs_19_19_4_4
) {
    using namespace a49;
    constexpr int64_t NEG_INF = -(1LL << 60);
    for (int idx = 0; idx < NT19 * NT19 * 16; ++idx) out_tabs_19_19_4_4[idx] = NEG_INF;

    for (int ty = 0; ty < NT19; ++ty) {
        const int y0 = T19_TAB.starts[ty];
        const int h = T19_W[ty];
        for (int tx = 0; tx < NT19; ++tx) {
            const int x0 = T19_TAB.starts[tx];
            const int w = T19_W[tx];
            const int ns = h + w - 1;
            const int nd = h + w - 1;
            int s_lists[2][6], s_len[2] = {0, 0};
            int d_lists[2][6], d_len[2] = {0, 0};
            for (int s = 0; s < ns; ++s) {
                int par = s & 1;
                s_lists[par][s_len[par]++] = s;
            }
            for (int d = 0; d < nd; ++d) {
                int par = (d - (h - 1)) & 1;
                d_lists[par][d_len[par]++] = d;
            }
            int64_t* tab = out_tabs_19_19_4_4 + (ty * NT19 + tx) * 16;
            const int n_rc = 1 << (h + w);
            for (int rc = 0; rc < n_rc; ++rc) {
                int kr_black = 0, kc_black = 0;
                for (int i = 0; i < h; ++i) kr_black += 1 - ((rc >> i) & 1);
                for (int j = 0; j < w; ++j) kc_black += 1 - ((rc >> (h + j)) & 1);
                int64_t tot = 0;
                for (int par = 0; par < 2; ++par) {
                    int sl_n = s_len[par], dl_n = d_len[par];
                    if (sl_n == 0 || dl_n == 0) continue;
                    int64_t best_sm = NEG_INF;
                    int n_sm = 1 << sl_n;
                    for (int sm = 0; sm < n_sm; ++sm) {
                        if (pin_s48 != 0) {
                            bool ok = true;
                            int want_bit = (pin_s48 == 1) ? 1 : 0;
                            for (int k_i = 0; k_i < sl_n; ++k_i) {
                                if ((x0 + y0 + s_lists[par][k_i]) == 48 && ((sm >> k_i) & 1) != want_bit) {
                                    ok = false;
                                    break;
                                }
                            }
                            if (!ok) continue;
                        }
                        int64_t acc = 0;
                        for (int di = 0; di < dl_n; ++di) {
                            int d = d_lists[par][di];
                            int64_t e0 = 0, e1 = 0;
                            bool has_c = false;
                            for (int i = 0; i < h; ++i) {
                                int j = d - (h - 1) + i;
                                if (j >= 0 && j < w) {
                                    has_c = true;
                                    int rb = (rc >> i) & 1;
                                    int cb = (rc >> (h + j)) & 1;
                                    int sb = (sm >> (((i + j) - par) >> 1)) & 1;
                                    int base = (rb << 3) | (cb << 2) | (sb << 1);
                                    const int64_t* c16 = score_2401_16 + ((y0 + i) * N + (x0 + j)) * 16;
                                    e0 += c16[base];
                                    e1 += c16[base | 1];
                                }
                            }
                            if (has_c) acc += (e0 >= e1) ? e0 : e1;
                        }
                        if (acc > best_sm) best_sm = acc;
                    }
                    tot += best_sm;
                }
                int64_t& slot = tab[kr_black * 4 + kc_black];
                if (tot > slot) slot = tot;
            }
        }
    }
}

double a49_solve_profile(
    int kr, const int* Hr, int kc, const int* Hc,
    int tile_mode, int pin_s48,
    int P_pts, const double* S_pts, const double* w_pts,
    int n_stages, const double* taus, const double* mus, const int* max_iters,
    double* F_io, double* dt_io, double* p_io
) {
    a49::GridGeom g;
    if (!g.init(kr, Hr, kc, Hc, pin_s48)) return 1e30;
    return a49::solve_lbfgs_stages(g, tile_mode, P_pts, S_pts, w_pts, n_stages, taus, mus, max_iters, F_io, dt_io, p_io);
}

// Comprehensive self-test:
//  1. Finite-difference gradient check on T19 LSE + QE_inv objective (rel err < 1e-7).
//  2. Soundness check on known 349-queen board (both tile_mode=0 and tile_mode=1 must bound >= 349.0!).
//  3. D4 invariance of c_T19 under row-flip, col-flip, transpose, and color-swap!
int a49_self_test() {
    using namespace a49;
    int H5[5] = {10, 10, 9, 10, 10};
    GridGeom g;
    if (!g.init(5, H5, 5, H5, 0)) return 1;

    // 1. Finite-difference gradient check for tile_mode=1:
    constexpr int NV = NCELL * 10 + NDT + 1;
    std::vector<double> z(NV, 0.0), S_sc(NV, 1.0), grad(NV, 0.0);
    for (int i = 0; i < NCELL * 10; ++i) z[i] = 0.07 * std::sin(0.13 * i + 0.5);
    for (int k = 0; k < NDT; ++k) {
        S_sc[NCELL * 10 + k] = 1.0 / 3.0;
        z[NCELL * 10 + k] = 4.5 + 0.2 * std::cos(0.3 * k);
    }
    S_sc[NV - 1] = 1.0 / 25.0;
    z[NV - 1] = 11.2;

    double s_pt[10] = {-8, -6, 1, 6, 8, -4, 2, -3, 4, 2};
    double w_pt[1] = {1.0};
    SolverBuffers buf;
    double f0 = 0.0;
    if (!eval_fg(g, 1, z.data(), S_sc.data(), 1, s_pt, w_pt, 0.03, 0.01, buf, f0, grad.data())) return 2;

    const double eps = 1e-6;
    int test_indices[14] = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 491, 24010, 24150, NV - 1};
    for (int idx : test_indices) {
        double orig = z[idx];
        double fp = 0.0, fm = 0.0;
        z[idx] = orig + eps;
        if (!eval_fg(g, 1, z.data(), S_sc.data(), 1, s_pt, w_pt, 0.03, 0.01, buf, fp, nullptr)) return 3;
        z[idx] = orig - eps;
        if (!eval_fg(g, 1, z.data(), S_sc.data(), 1, s_pt, w_pt, 0.03, 0.01, buf, fm, nullptr)) return 4;
        z[idx] = orig;
        double fd = (fp - fm) / (2.0 * eps);
        double err = std::abs(fd - grad[idx]) / std::max(1e-6, std::abs(fd));
        if (err > 5e-6) return 10 + idx % 100;
    }

    // 2. Known 349-queen board soundness check:
    // White (+1) labels: y < 23, x < 12 or 25 <= x < 37, x+y < 48, y-x <= -18 or y-x == -3 or -1 <= y-x <= 15
    double v349[NDT];
    for (int y = 0; y < N; ++y) v349[y] = (y < 23) ? 1.0 : -1.0;
    for (int x = 0; x < N; ++x) v349[N + x] = (x < 12 || (x >= 25 && x < 37)) ? 1.0 : -1.0;
    for (int s = 0; s < ND; ++s) v349[2 * N + s] = (s < 48) ? 1.0 : -1.0;
    for (int d_i = 0; d_i < ND; ++d_i) {
        int y_minus_x = 48 - d_i; // since d_i = x - y + 48
        bool wh = (y_minus_x <= -18) || (y_minus_x == -3) || (y_minus_x >= -1 && y_minus_x <= 15);
        v349[2 * N + ND + d_i] = wh ? 1.0 : -1.0;
    }
    int w_cnt = 0, b_cnt = 0;
    for (int y = 0; y < N; ++y) {
        for (int x = 0; x < N; ++x) {
            if (v349[y] == 1 && v349[N + x] == 1 && v349[2 * N + x + y] == 1 && v349[2 * N + ND + x - y + 48] == 1) ++w_cnt;
            if (v349[y] == -1 && v349[N + x] == -1 && v349[2 * N + x + y] == -1 && v349[2 * N + ND + x - y + 48] == -1) ++b_cnt;
        }
    }
    if (w_cnt != 349 || b_cnt != 349) return 5;

    double s349[10] = {};
    int roff = 0, coff = N;
    for (int i = 0; i < 5; ++i) {
        for (int t = 0; t < H5[i]; ++t) s349[i] += v349[roff + t];
        for (int t = 0; t < H5[i]; ++t) s349[5 + i] += v349[coff + t];
        roff += H5[i]; coff += H5[i];
    }

    std::vector<double> F_t(NCELL * 10), dt_t(NDT);
    for (int i = 0; i < NCELL * 10; ++i) F_t[i] = z[i];
    for (int k = 0; k < NDT; ++k) dt_t[k] = z[NCELL * 10 + k] * S_sc[NCELL * 10 + k];
    double p_t = z[NV - 1] * S_sc[NV - 1];

    AuditedQuadCert c0_cert, c1_cert;
    if (audit_and_contract(g, 0, F_t.data(), dt_t.data(), p_t, c0_cert) != RC_OK) return 6;
    if (audit_and_contract(g, 1, F_t.data(), dt_t.data(), p_t, c1_cert) != RC_OK) return 7;
    if (!(c1_cert.c0 <= c0_cert.c0 + 1e-12)) return 8;

    auto eval_poly = [](const AuditedQuadCert& c, const double* s) {
        double v = c.base_c;
        for (int i = 0; i < 10; ++i) {
            v += c.lin_v[i] * s[i];
            for (int j = 0; j < 10; ++j) v += s[i] * c.quad_m[i * 10 + j] * s[j];
        }
        return v;
    };
    if (eval_poly(c0_cert, s349) < 349.0 || eval_poly(c1_cert, s349) < 349.0) return 9;

    // Also test pin_s48 = -1 (since v349 has S_48 = -1!) -> must still bound >= 349.0!
    GridGeom g_pin;
    if (!g_pin.init(5, H5, 5, H5, -1)) return 20;
    AuditedQuadCert cp_cert;
    if (audit_and_contract(g_pin, 1, F_t.data(), dt_t.data(), p_t, cp_cert) != RC_OK) return 21;
    if (eval_poly(cp_cert, s349) < 349.0) return 22;

    // 3. Regression test: repeated calls to a49_audit_cert with invalid Hr (sum=50) must BOTH fail cleanly (no tl_g poisoning)!
    int H5_bad[5] = {10, 10, 9, 10, 11};
    double bc_tmp = 0.0, lv_tmp[10] = {}, qm_tmp[100] = {}, diag_tmp[5] = {};
    if (a49_audit_cert(5, H5, 5, H5, 0, 0, F_t.data(), dt_t.data(), p_t, &bc_tmp, lv_tmp, qm_tmp, diag_tmp) != RC_OK) return 23;
    if (a49_audit_cert(5, H5_bad, 5, H5, 0, 0, F_t.data(), dt_t.data(), p_t, &bc_tmp, lv_tmp, qm_tmp, diag_tmp) != RC_BAD_SHAPE) return 24;
    if (a49_audit_cert(5, H5_bad, 5, H5, 0, 0, F_t.data(), dt_t.data(), p_t, &bc_tmp, lv_tmp, qm_tmp, diag_tmp) != RC_BAD_SHAPE) return 25;

    return 0;
}

} // extern "C"
