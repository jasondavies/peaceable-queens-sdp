/*
 * whole_board_h5.cpp
 *
 * Deterministic Whole-Board Canonical H5 = (10, 10, 9, 10, 10) Bitmask Engine,
 * Lean-Verified 1D RankCharge Pre-Filter, 16-Way G16 = D4 x Z2_color Batch Sweeper,
 * Uniform Popcount Sampler, and Reverse-Sweep Set-Cover Pruner for a(49) = 349 (T = 350).
 *
 * Compile (strict IEEE-754 binary64 confirmation, NO -ffast-math / FMA contraction):
 *   g++ -O3 -march=native -ffp-contract=off -std=c++17 -Wall -Wextra -Werror -pthread \
 *       -fPIC -shared whole_board_h5.cpp -o libwhole_board_h5.so
 */

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <condition_variable>
#include <cstdint>
#include <cstring>
#include <functional>
#include <mutex>
#include <numeric>
#include <random>
#include <thread>
#include <unordered_set>
#include <utility>
#include <vector>

namespace {

constexpr int N_SIDE = 49;
constexpr int TARGET_DEFAULT = 350;
constexpr int H5_W[5] = {10, 10, 9, 10, 10};

using Axis5 = std::array<uint8_t, 5>;

inline Axis5 rev_axis5(const Axis5& u) {
    return {u[4], u[3], u[2], u[1], u[0]};
}

inline Axis5 comp_axis5(const Axis5& u) {
    return {
        static_cast<uint8_t>(H5_W[0] - u[0]),
        static_cast<uint8_t>(H5_W[1] - u[1]),
        static_cast<uint8_t>(H5_W[2] - u[2]),
        static_cast<uint8_t>(H5_W[3] - u[3]),
        static_cast<uint8_t>(H5_W[4] - u[4]),
    };
}

// Lean-verified 1D RankCharge inequality (PeaceableQueens/RankCharge.lean):
inline bool axis_charge_excludes_h5(const Axis5& u, int own, int other, int target = TARGET_DEFAULT) {
    const int black = own * other;
    const int white = (N_SIDE - own) * (N_SIDE - other);
    if (black < target || white < target) return true;
    if (own + other > N_SIDE) return false;
    int before = 0;
    int cost = 0;
    const int cap = std::min(other, N_SIDE - own - other);
    for (int i = 0; i < 5; ++i) {
        int wu = H5_W[i] - static_cast<int>(u[i]);
        int after = N_SIDE - own - before - wu;
        int m = std::min({before, after, cap});
        cost += static_cast<int>(u[i]) * m;
        before += wu;
    }
    return (2 * white + black - cost) < 4 * target;
}

// G16-invariant exterior distance E_ext on H5 = (10, 10, 9, 10, 10):
inline int compute_ext_distance(const Axis5& u, const Axis5& v) {
    int best = 999;
    for (int sw = 0; sw < 2; ++sw) {
        const Axis5& a0 = sw ? v : u;
        const Axis5& b0 = sw ? u : v;
        for (int cs = 0; cs < 2; ++cs) {
            Axis5 ar = cs ? comp_axis5(a0) : a0;
            Axis5 bc = cs ? comp_axis5(b0) : b0;
            int rc1 = int(ar[0]) + int(ar[1]) + 20 - int(ar[3]) - int(ar[4]);
            int rc2 = 20 - int(ar[0]) - int(ar[1]) + int(ar[3]) + int(ar[4]);
            int rc = std::min(rc1, rc2);
            int cc1 = int(bc[0]) + std::max(0, 5 - int(bc[1])) + std::max(0, int(bc[3]) - 5) + 10 - int(bc[4]);
            int cc2 = int(bc[4]) + std::max(0, 5 - int(bc[3])) + std::max(0, int(bc[1]) - 5) + 10 - int(bc[0]);
            int cc = std::min(cc1, cc2);
            best = std::min(best, rc + cc);
        }
    }
    return best;
}

struct ClassInfo {
    int r = 0;
    int c = 0;
    int sym_mode = 0;  // 0: general (r < c < 49-r), 1: r == c, 2: r + c == 49
    int r_start = 0;
    int nr = 0;
    int c_start = 0;
    int nc = 0;
    int words_per_row = 0;
    size_t word_offset = 0;
    size_t row_offset = 0;
    uint64_t init_alive = 0;
    std::vector<int> inv_phi;  // length nc, used only when sym_mode == 2 (r + c == 49)
};

struct WBContext {
    // Global canonical H5 axis table (u <= rev(u)), grouped by sum(u) in 0..49:
    std::vector<Axis5> u_can;
    std::vector<std::array<double, 5>> s_can64;
    std::vector<std::array<float, 5>> s_can32;
    std::vector<uint8_t> is_pal;
    std::array<int, 51> r_off{};
    std::array<uint64_t, 50> full_axis_count{};

    std::vector<ClassInfo> classes;
    std::vector<uint64_t> bits;
    std::vector<uint16_t> row_pop;
    uint64_t total_alive = 0;
};

void init_global_axis_table(WBContext& ctx) {
    std::vector<std::vector<Axis5>> by_r(50);
    ctx.full_axis_count.fill(0);
    for (uint8_t u0 = 0; u0 <= 10; ++u0) {
        for (uint8_t u1 = 0; u1 <= 10; ++u1) {
            for (uint8_t u2 = 0; u2 <= 9; ++u2) {
                for (uint8_t u3 = 0; u3 <= 10; ++u3) {
                    for (uint8_t u4 = 0; u4 <= 10; ++u4) {
                        int s = int(u0) + int(u1) + int(u2) + int(u3) + int(u4);
                        ctx.full_axis_count[s] += 1;
                        Axis5 u{u0, u1, u2, u3, u4};
                        Axis5 ur = rev_axis5(u);
                        if (u <= ur) {
                            by_r[s].push_back(u);
                        }
                    }
                }
            }
        }
    }
    ctx.u_can.clear();
    ctx.u_can.reserve(73810);
    ctx.r_off[0] = 0;
    for (int r = 0; r < 50; ++r) {
        std::sort(by_r[r].begin(), by_r[r].end());
        for (const auto& u : by_r[r]) {
            ctx.u_can.push_back(u);
        }
        ctx.r_off[r + 1] = static_cast<int>(ctx.u_can.size());
    }
    const size_t n_ax = ctx.u_can.size();
    ctx.s_can64.resize(n_ax);
    ctx.s_can32.resize(n_ax);
    ctx.is_pal.resize(n_ax);
    for (size_t i = 0; i < n_ax; ++i) {
        const Axis5& u = ctx.u_can[i];
        ctx.is_pal[i] = (u == rev_axis5(u)) ? 1 : 0;
        for (int k = 0; k < 5; ++k) {
            double sv = double(H5_W[k]) - 2.0 * double(u[k]);
            ctx.s_can64[i][k] = sv;
            ctx.s_can32[i][k] = static_cast<float>(sv);
        }
    }
}

inline bool is_pure_cpp_dead_rc(int r, int c) {
    return (r <= 10) || (r == 11 && c >= 35) || (r == 12 && c >= 36);
}

// 16 exact G16 = D4 x Z2_color permutations & signs:
struct Poly10 {
    double bc;
    double lv[10];
    double qm[100];
};

static void expand_d4_polys(double bc, const double* lv, const double* qm, std::vector<Poly10>& out) {
    static constexpr int PERMS[8][10] = {
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9},
        {4, 3, 2, 1, 0, 5, 6, 7, 8, 9},
        {0, 1, 2, 3, 4, 9, 8, 7, 6, 5},
        {4, 3, 2, 1, 0, 9, 8, 7, 6, 5},
        {5, 6, 7, 8, 9, 0, 1, 2, 3, 4},
        {5, 6, 7, 8, 9, 4, 3, 2, 1, 0},
        {9, 8, 7, 6, 5, 0, 1, 2, 3, 4},
        {9, 8, 7, 6, 5, 4, 3, 2, 1, 0},
    };
    out.clear();
    out.reserve(8);
    for (int pi = 0; pi < 8; ++pi) {
        const int* p = PERMS[pi];
        Poly10 q{};
        q.bc = bc;
        for (int i = 0; i < 10; ++i) {
            q.lv[i] = lv[p[i]];
            for (int j = 0; j < 10; ++j) {
                q.qm[i * 10 + j] = qm[p[i] * 10 + p[j]];
            }
        }
        out.push_back(q);
    }
}

}  // namespace

extern "C" {

WBContext* wb_create(int mode_119, const int* filter_rc_pairs, int n_filter_rc) {
    auto* ctx = new WBContext();
    init_global_axis_table(*ctx);

    std::vector<std::pair<int, int>> want_rc;
    if (filter_rc_pairs != nullptr && n_filter_rc > 0) {
        for (int i = 0; i < n_filter_rc; ++i) {
            int r = filter_rc_pairs[2 * i + 0];
            int c = filter_rc_pairs[2 * i + 1];
            if (r < 0 || c < 0 || r > N_SIDE || c > N_SIDE || r > c || c > N_SIDE - r) {
                delete ctx;
                return nullptr;
            }
            if (r * c < TARGET_DEFAULT || (N_SIDE - r) * (N_SIDE - c) < TARGET_DEFAULT) {
                continue;
            }
            if (mode_119 && is_pure_cpp_dead_rc(r, c)) {
                continue;
            }
            want_rc.emplace_back(r, c);
        }
        std::sort(want_rc.begin(), want_rc.end());
        want_rc.erase(std::unique(want_rc.begin(), want_rc.end()), want_rc.end());
    } else {
        for (int r = 0; r <= N_SIDE; ++r) {
            for (int c = r; c <= N_SIDE - r; ++c) {
                if (r * c < TARGET_DEFAULT || (N_SIDE - r) * (N_SIDE - c) < TARGET_DEFAULT) continue;
                if (mode_119 && is_pure_cpp_dead_rc(r, c)) continue;
                want_rc.emplace_back(r, c);
            }
        }
    }

    size_t total_words = 0;
    size_t total_rows = 0;
    ctx->classes.reserve(want_rc.size());

    for (auto [r, c] : want_rc) {
        ClassInfo ci;
        ci.r = r;
        ci.c = c;
        ci.r_start = ctx->r_off[r];
        ci.nr = ctx->r_off[r + 1] - ctx->r_off[r];
        ci.c_start = ctx->r_off[c];
        ci.nc = ctx->r_off[c + 1] - ctx->r_off[c];
        ci.words_per_row = (ci.nc + 63) / 64;
        ci.word_offset = total_words;
        ci.row_offset = total_rows;
        if (r == c) {
            ci.sym_mode = 1;
        } else if (r + c == N_SIDE) {
            ci.sym_mode = 2;
            ci.inv_phi.resize(ci.nc, -1);
            const Axis5* r_beg = ctx->u_can.data() + ci.r_start;
            const Axis5* r_end = r_beg + ci.nr;
            for (int b = 0; b < ci.nc; ++b) {
                Axis5 comp = comp_axis5(ctx->u_can[ci.c_start + b]);
                Axis5 cm = std::min(comp, rev_axis5(comp));
                const Axis5* it = std::lower_bound(r_beg, r_end, cm);
                if (it == r_end || *it != cm) {
                    delete ctx;
                    return nullptr;
                }
                ci.inv_phi[b] = static_cast<int>(it - r_beg);
            }
        } else {
            ci.sym_mode = 0;
        }
        total_words += static_cast<size_t>(ci.nr) * static_cast<size_t>(ci.words_per_row);
        total_rows += static_cast<size_t>(ci.nr);
        ctx->classes.push_back(std::move(ci));
    }

    ctx->bits.assign(total_words, 0ULL);
    ctx->row_pop.assign(total_rows, 0);
    uint64_t grand_alive = 0;

    for (auto& ci : ctx->classes) {
        uint64_t cls_alive = 0;
        for (int a = 0; a < ci.nr; ++a) {
            uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(a) * ci.words_per_row;
            uint16_t rcnt = 0;
            if (ci.sym_mode == 0) {
                for (int wb = 0; wb < ci.words_per_row; ++wb) {
                    int rem = ci.nc - wb * 64;
                    uint64_t mask = (rem >= 64) ? ~0ULL : ((1ULL << rem) - 1ULL);
                    rptr[wb] = mask;
                    rcnt += static_cast<uint16_t>(__builtin_popcountll(mask));
                }
            } else if (ci.sym_mode == 1) {
                for (int b = a; b < ci.nc; ++b) {
                    rptr[b >> 6] |= (1ULL << (b & 63));
                    ++rcnt;
                }
            } else {
                for (int b = 0; b < ci.nc; ++b) {
                    if (ci.inv_phi[b] >= a) {
                        rptr[b >> 6] |= (1ULL << (b & 63));
                        ++rcnt;
                    }
                }
            }
            ctx->row_pop[ci.row_offset + a] = rcnt;
            cls_alive += rcnt;
        }
        ci.init_alive = cls_alive;
        grand_alive += cls_alive;
    }
    ctx->total_alive = grand_alive;
    return ctx;
}

WBContext* wb_clone(const WBContext* src) {
    if (!src) return nullptr;
    return new WBContext(*src);
}

void wb_destroy(WBContext* ctx) {
    delete ctx;
}

uint64_t wb_total_alive(const WBContext* ctx) {
    return ctx ? ctx->total_alive : 0ULL;
}

int wb_num_classes(const WBContext* ctx) {
    return ctx ? static_cast<int>(ctx->classes.size()) : 0;
}

uint64_t wb_bytes_used(const WBContext* ctx) {
    return ctx ? static_cast<uint64_t>(ctx->bits.size() * sizeof(uint64_t)) : 0ULL;
}

void wb_get_state_sizes(const WBContext* ctx, uint64_t* out_n_words, uint64_t* out_n_rows, uint64_t* out_n_ax) {
    if (!ctx) return;
    if (out_n_words) *out_n_words = static_cast<uint64_t>(ctx->bits.size());
    if (out_n_rows) *out_n_rows = static_cast<uint64_t>(ctx->row_pop.size());
    if (out_n_ax) *out_n_ax = static_cast<uint64_t>(ctx->u_can.size());
}

void wb_dump_state(const WBContext* ctx, uint64_t* out_bits) {
    if (!ctx || !out_bits) return;
    std::memcpy(out_bits, ctx->bits.data(), ctx->bits.size() * sizeof(uint64_t));
}

int wb_load_state(WBContext* ctx, const uint64_t* in_bits) {
    if (!ctx || !in_bits) return -1;
    std::memcpy(ctx->bits.data(), in_bits, ctx->bits.size() * sizeof(uint64_t));
    // Recompute exact row_pop and total_alive, masking off any out-of-range tail bits for safety:
    uint64_t grand = 0;
    for (const auto& ci : ctx->classes) {
        for (int a = 0; a < ci.nr; ++a) {
            uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(a) * ci.words_per_row;
            uint16_t rcnt = 0;
            for (int wb = 0; wb < ci.words_per_row; ++wb) {
                int rem = ci.nc - wb * 64;
                uint64_t valid_m = (rem >= 64) ? ~0ULL : ((1ULL << rem) - 1ULL);
                rptr[wb] &= valid_m;
                rcnt += static_cast<uint16_t>(__builtin_popcountll(rptr[wb]));
            }
            ctx->row_pop[ci.row_offset + a] = rcnt;
            grand += rcnt;
        }
    }
    ctx->total_alive = grand;
    return 0;
}

void wb_export_word_map(
    const WBContext* ctx,
    double* out_s64,           // [n_ax * 5]
    int32_t* out_word_a_abs,   // [n_words]
    int32_t* out_word_b_base,  // [n_words]
    int32_t* out_word_nc_rem   // [n_words]
) {
    if (!ctx) return;
    if (out_s64) {
        for (size_t i = 0; i < ctx->s_can64.size(); ++i) {
            for (int k = 0; k < 5; ++k) out_s64[i * 5 + k] = ctx->s_can64[i][k];
        }
    }
    for (const auto& ci : ctx->classes) {
        for (int a = 0; a < ci.nr; ++a) {
            size_t w0 = ci.word_offset + static_cast<size_t>(a) * ci.words_per_row;
            int32_t a_abs = static_cast<int32_t>(ci.r_start + a);
            for (int wb = 0; wb < ci.words_per_row; ++wb) {
                size_t wi = w0 + wb;
                if (out_word_a_abs) out_word_a_abs[wi] = a_abs;
                if (out_word_b_base) out_word_b_base[wi] = static_cast<int32_t>(ci.c_start + wb * 64);
                if (out_word_nc_rem) out_word_nc_rem[wi] = std::min(64, ci.nc - wb * 64);
            }
        }
    }
}

void wb_class_summary(const WBContext* ctx, int32_t* out_rc, uint64_t* out_init, uint64_t* out_alive) {
    if (!ctx) return;
    for (size_t idx = 0; idx < ctx->classes.size(); ++idx) {
        const auto& ci = ctx->classes[idx];
        if (out_rc) {
            out_rc[2 * idx + 0] = ci.r;
            out_rc[2 * idx + 1] = ci.c;
        }
        if (out_init) out_init[idx] = ci.init_alive;
        if (out_alive) {
            uint64_t al = 0;
            for (int a = 0; a < ci.nr; ++a) al += ctx->row_pop[ci.row_offset + a];
            out_alive[idx] = al;
        }
    }
}

uint64_t wb_apply_rank_charge(WBContext* ctx) {
    if (!ctx) return 0ULL;
    uint64_t pruned = 0;
    for (const auto& ci : ctx->classes) {
        std::vector<uint8_t> c_ok(ci.nc, 1);
        std::vector<uint64_t> c_mask(ci.words_per_row, 0ULL);
        bool any_c_dead = false;
        for (int b = 0; b < ci.nc; ++b) {
            if (axis_charge_excludes_h5(ctx->u_can[ci.c_start + b], ci.c, ci.r)) {
                c_ok[b] = 0;
                any_c_dead = true;
            } else {
                c_mask[b >> 6] |= (1ULL << (b & 63));
            }
        }
        for (int a = 0; a < ci.nr; ++a) {
            uint16_t old_pop = ctx->row_pop[ci.row_offset + a];
            if (old_pop == 0) continue;
            uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(a) * ci.words_per_row;
            if (axis_charge_excludes_h5(ctx->u_can[ci.r_start + a], ci.r, ci.c)) {
                std::memset(rptr, 0, static_cast<size_t>(ci.words_per_row) * sizeof(uint64_t));
                ctx->row_pop[ci.row_offset + a] = 0;
                pruned += old_pop;
            } else if (any_c_dead) {
                uint16_t new_pop = 0;
                for (int wb = 0; wb < ci.words_per_row; ++wb) {
                    uint64_t w = rptr[wb] & c_mask[wb];
                    rptr[wb] = w;
                    new_pop += static_cast<uint16_t>(__builtin_popcountll(w));
                }
                ctx->row_pop[ci.row_offset + a] = new_pop;
                pruned += (old_pop - new_pop);
            }
        }
    }
    ctx->total_alive -= pruned;
    return pruned;
}

// Exact IEEE-754 FP64 confirmation matching the dense sweeper's arithmetic order bit-for-bit (-ffp-contract=off).
inline bool eval_poly_fp64_exact(
    const Poly10& poly,
    const std::array<double, 5>& sr,
    const std::array<double, 5>& sc,
    bool check_pos,
    bool check_neg,
    double threshold
) {
    double vr_pos = poly.bc, vc_pos = 0.0;
    double vr_neg = poly.bc, vc_neg = 0.0;
    double qb[5];
    for (int i = 0; i < 5; ++i) {
        vr_pos += poly.lv[i] * sr[i];
        vc_pos += poly.lv[5 + i] * sc[i];
        vr_neg += (-poly.lv[i]) * sr[i];
        vc_neg += (-poly.lv[5 + i]) * sc[i];
        double acc_r = 0.0, acc_c = 0.0, acc_rc = 0.0;
        for (int j = 0; j < 5; ++j) {
            acc_r += poly.qm[i * 10 + j] * sr[j];
            acc_c += poly.qm[(5 + i) * 10 + (5 + j)] * sc[j];
            acc_rc += 2.0 * poly.qm[i * 10 + (5 + j)] * sc[j];
        }
        double qr = sr[i] * acc_r;
        double qc = sc[i] * acc_c;
        vr_pos += qr;
        vc_pos += qc;
        vr_neg += qr;
        vc_neg += qc;
        qb[i] = acc_rc;
    }
    const double t0 = sr[0] * qb[0];
    const double t1 = sr[1] * qb[1];
    const double t2 = sr[2] * qb[2];
    const double t3 = sr[3] * qb[3];
    const double t4 = sr[4] * qb[4];
    if (check_pos) {
        double v64 = vr_pos + vc_pos + t0 + t1 + t2 + t3 + t4;
        if (v64 < threshold) return true;
    }
    if (check_neg) {
        double v64 = vr_neg + vc_neg + t0 + t1 + t2 + t3 + t4;
        if (v64 < threshold) return true;
    }
    return false;
}

class SimpleThreadPool {
public:
    explicit SimpleThreadPool(int n_thr) : n_threads_(n_thr), stop_(false), gen_(0), active_workers_(0) {
        if (n_threads_ > 1) {
            workers_.reserve(static_cast<size_t>(n_threads_ - 1));
            for (int t = 1; t < n_threads_; ++t) {
                workers_.emplace_back([this, t]() { this->worker_loop(t); });
            }
        }
    }
    ~SimpleThreadPool() {
        if (!workers_.empty()) {
            {
                std::lock_guard<std::mutex> lk(mu_);
                stop_ = true;
                ++gen_;
            }
            cv_start_.notify_all();
            for (auto& th : workers_) th.join();
        }
    }
    void run(const std::function<void(int)>& fn) {
        if (n_threads_ <= 1) {
            fn(0);
            return;
        }
        {
            std::lock_guard<std::mutex> lk(mu_);
            task_ = &fn;
            active_workers_ = n_threads_ - 1;
            ++gen_;
        }
        cv_start_.notify_all();
        fn(0);
        std::unique_lock<std::mutex> lk(mu_);
        cv_done_.wait(lk, [this]() { return active_workers_ == 0; });
    }

private:
    void worker_loop(int tid) {
        uint64_t my_gen = 0;
        while (true) {
            const std::function<void(int)>* fn = nullptr;
            {
                std::unique_lock<std::mutex> lk(mu_);
                cv_start_.wait(lk, [this, my_gen]() { return gen_ != my_gen; });
                if (stop_) return;
                my_gen = gen_;
                fn = task_;
            }
            (*fn)(tid);
            {
                std::lock_guard<std::mutex> lk(mu_);
                if (--active_workers_ == 0) cv_done_.notify_one();
            }
        }
    }
    int n_threads_;
    bool stop_;
    uint64_t gen_;
    int active_workers_;
    const std::function<void(int)>* task_ = nullptr;
    std::mutex mu_;
    std::condition_variable cv_start_;
    std::condition_variable cv_done_;
    std::vector<std::thread> workers_;
};

// Exact coupled sparse-slab CSR fast path for `wb_sweep_certs` when `ctx->total_alive <= 25,000,000`.
// Groups live columns into tight 64-lane SoA blocks per `c_val` and live rows into 64-row sparse slabs,
// using the exact coupled bilinear interval culler (`mc_pos/neg + dev`) before scanning only alive bits,
// while preserving exact orientation-priority kill attribution and bit-for-bit identical IEEE-754 FP64 confirmation!
void wb_sweep_certs_sparse(
    WBContext* ctx,
    const double* bc_arr,
    const double* lv_arr,
    const double* qm_arr,
    double threshold,
    int p0_start,
    int P_all,
    std::vector<std::vector<int64_t>>& thr_kills,
    int n_threads
) {
    struct RowBlkRun {
        int blk;
        uint16_t slab_blk_i;
        uint32_t off;
        uint32_t len;
    };
    struct LiveRow {
        int cls_idx;
        int a;
        int r_abs;
        int local_r_idx;
        uint32_t run_off;
        uint32_t run_len;
        uint32_t alive_cnt;
    };
    struct SparseSlab {
        int cls_idx;
        size_t row0;
        size_t row1;
        float sr_mid[5];
        float sr_rad[5];
        uint32_t blk_off;
        uint32_t blk_len;
    };
    struct WordQStats {
        float q_mean[5];
        float q_rad[5];
    };

    const size_t n_ax = ctx->u_can.size();
    std::vector<int> ax_to_lr(n_ax, -1);
    std::vector<int> ax_to_lc(n_ax, -1);
    std::vector<uint8_t> c_seen(n_ax, 0);
    std::vector<int> live_r_ax;
    std::vector<int> live_c_pad_ax;  // length = n_blks * 64, -1 for padding lanes
    std::vector<LiveRow> live_rows;
    std::vector<RowBlkRun> row_runs;
    std::vector<int32_t> col_lc;
    std::vector<uint16_t> col_b;
    std::vector<SparseSlab> slabs;
    std::vector<int> slab_blks_flat;
    size_t n_blks = 0;
    uint64_t alive_at_rebuild = 0;
    uint64_t killed_since_rebuild = 0;

    auto rebuild_csr = [&]() {
        for (int ax : live_r_ax) ax_to_lr[ax] = -1;
        for (int ax : live_c_pad_ax) {
            if (ax >= 0) {
                ax_to_lc[ax] = -1;
                c_seen[ax] = 0;
            }
        }
        live_r_ax.clear();
        live_c_pad_ax.clear();
        live_rows.clear();
        row_runs.clear();
        col_lc.clear();
        col_b.clear();
        slabs.clear();
        slab_blks_flat.clear();

        // Pass 1: discover all currently alive `c_abs` columns across all live rows.
        for (int ci_idx = 0; ci_idx < static_cast<int>(ctx->classes.size()); ++ci_idx) {
            const auto& ci = ctx->classes[ci_idx];
            const int wpr = ci.words_per_row;
            for (int a = 0; a < ci.nr; ++a) {
                if (ctx->row_pop[ci.row_offset + a] == 0) continue;
                const uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(a) * wpr;
                for (int wb = 0; wb < wpr; ++wb) {
                    uint64_t w = rptr[wb];
                    while (w != 0ULL) {
                        int bit = __builtin_ctzll(w);
                        w &= (w - 1ULL);
                        c_seen[static_cast<size_t>(ci.c_start + wb * 64 + bit)] = 1;
                    }
                }
            }
        }

        // Pack live `c_abs` into 64-lane blocks per `c_val` (preserves tight lex `u_can` locality inside each 64-lane block!).
        for (int c_val = 0; c_val < 50; ++c_val) {
            int c0 = ctx->r_off[c_val];
            int c1 = ctx->r_off[c_val + 1];
            size_t cnt_c = 0;
            for (int ax = c0; ax < c1; ++ax) {
                if (c_seen[static_cast<size_t>(ax)]) {
                    ax_to_lc[ax] = static_cast<int>(live_c_pad_ax.size());
                    live_c_pad_ax.push_back(ax);
                    ++cnt_c;
                }
            }
            if (cnt_c > 0) {
                size_t pad = (64 - (cnt_c & 63)) & 63;
                for (size_t k = 0; k < pad; ++k) live_c_pad_ax.push_back(-1);
            }
        }
        n_blks = live_c_pad_ax.size() / 64;
        if (n_blks == 0) {
            alive_at_rebuild = 0;
            killed_since_rebuild = 0;
            return;
        }

        // Pass 2: build compact live_rows, per-row 64-col block runs, and 64-row sparse slabs.
        col_lc.reserve(static_cast<size_t>(ctx->total_alive));
        col_b.reserve(static_cast<size_t>(ctx->total_alive));
        std::vector<int> blk_to_sb(n_blks, -1);
        std::vector<int> cur_slab_blks;

        auto flush_slab = [&](int ci_idx, size_t r0, size_t r1) {
            if (r0 >= r1) return;
            float sr_lo[5] = {1e30f, 1e30f, 1e30f, 1e30f, 1e30f};
            float sr_hi[5] = {-1e30f, -1e30f, -1e30f, -1e30f, -1e30f};
            cur_slab_blks.clear();
            for (size_t ri = r0; ri < r1; ++ri) {
                const auto& lr = live_rows[ri];
                const auto& s = ctx->s_can32[static_cast<size_t>(lr.r_abs)];
                for (int k = 0; k < 5; ++k) {
                    sr_lo[k] = std::min(sr_lo[k], s[k]);
                    sr_hi[k] = std::max(sr_hi[k], s[k]);
                }
                for (uint32_t rui = 0; rui < lr.run_len; ++rui) {
                    auto& run = row_runs[lr.run_off + rui];
                    int sbi = blk_to_sb[static_cast<size_t>(run.blk)];
                    if (sbi < 0) {
                        sbi = static_cast<int>(cur_slab_blks.size());
                        blk_to_sb[static_cast<size_t>(run.blk)] = sbi;
                        cur_slab_blks.push_back(run.blk);
                    }
                    run.slab_blk_i = static_cast<uint16_t>(sbi);
                }
            }
            for (int b_id : cur_slab_blks) blk_to_sb[static_cast<size_t>(b_id)] = -1;
            SparseSlab sl{};
            sl.cls_idx = ci_idx;
            sl.row0 = r0;
            sl.row1 = r1;
            for (int k = 0; k < 5; ++k) {
                sl.sr_mid[k] = 0.5f * (sr_lo[k] + sr_hi[k]);
                sl.sr_rad[k] = 0.5f * (sr_hi[k] - sr_lo[k]);
            }
            sl.blk_off = static_cast<uint32_t>(slab_blks_flat.size());
            sl.blk_len = static_cast<uint32_t>(cur_slab_blks.size());
            slab_blks_flat.insert(slab_blks_flat.end(), cur_slab_blks.begin(), cur_slab_blks.end());
            slabs.push_back(sl);
        };

        constexpr size_t SLAB_LIVE_ROWS = 64;
        for (int ci_idx = 0; ci_idx < static_cast<int>(ctx->classes.size()); ++ci_idx) {
            const auto& ci = ctx->classes[ci_idx];
            const int wpr = ci.words_per_row;
            size_t cls_r0 = live_rows.size();
            for (int a = 0; a < ci.nr; ++a) {
                if (ctx->row_pop[ci.row_offset + a] == 0) continue;
                int r_abs = ci.r_start + a;
                int lr_idx = ax_to_lr[r_abs];
                if (lr_idx < 0) {
                    lr_idx = static_cast<int>(live_r_ax.size());
                    ax_to_lr[r_abs] = lr_idx;
                    live_r_ax.push_back(r_abs);
                }
                uint32_t run_off = static_cast<uint32_t>(row_runs.size());
                uint32_t row_cnt = 0;
                const uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(a) * wpr;
                int cur_blk = -1;
                uint32_t cur_off = 0;
                uint32_t cur_len = 0;
                for (int wb = 0; wb < wpr; ++wb) {
                    uint64_t w = rptr[wb];
                    while (w != 0ULL) {
                        int bit = __builtin_ctzll(w);
                        w &= (w - 1ULL);
                        int b = wb * 64 + bit;
                        int lc = ax_to_lc[ci.c_start + b];
                        int blk = lc >> 6;
                        if (blk != cur_blk) {
                            if (cur_len > 0) row_runs.push_back({cur_blk, 0, cur_off, cur_len});
                            cur_blk = blk;
                            cur_off = static_cast<uint32_t>(col_lc.size());
                            cur_len = 0;
                        }
                        col_lc.push_back(lc);
                        col_b.push_back(static_cast<uint16_t>(b));
                        ++cur_len;
                        ++row_cnt;
                    }
                }
                if (cur_len > 0) row_runs.push_back({cur_blk, 0, cur_off, cur_len});
                uint32_t run_len = static_cast<uint32_t>(row_runs.size()) - run_off;
                if (row_cnt > 0) {
                    live_rows.push_back({ci_idx, a, r_abs, lr_idx, run_off, run_len, row_cnt});
                    if (live_rows.size() - cls_r0 >= SLAB_LIVE_ROWS) {
                        flush_slab(ci_idx, cls_r0, live_rows.size());
                        cls_r0 = live_rows.size();
                    }
                }
            }
            if (live_rows.size() > cls_r0) {
                flush_slab(ci_idx, cls_r0, live_rows.size());
            }
        }
        alive_at_rebuild = col_lc.size();
        killed_since_rebuild = 0;
    };

    constexpr int S_PCHUNK = 64;
    std::vector<Poly10> chunk_polys;
    chunk_polys.reserve(S_PCHUNK);
    std::array<int, S_PCHUNK> chunk_owners{};
    std::vector<Poly10> tmp8;
    std::array<float, S_PCHUNK> thr32_arr{};
    std::vector<float> tr32_pos;
    std::vector<float> tr32_neg;
    std::vector<float> tc_pos_pad;
    std::vector<float> tc_neg_pad;
    std::vector<float> q0_pad, q1_pad, q2_pad, q3_pad, q4_pad;
    std::vector<WordQStats> w_qstats;

    SimpleThreadPool pool(n_threads);
    rebuild_csr();

    for (int p0 = p0_start; p0 < P_all; p0 += S_PCHUNK) {
        if (ctx->total_alive == 0 || slabs.empty()) break;
        if (killed_since_rebuild * 4 >= alive_at_rebuild && killed_since_rebuild > 0) {
            rebuild_csr();
            if (slabs.empty()) break;
        }
        const int Pc = std::min(S_PCHUNK, P_all - p0);
        chunk_polys.clear();
        for (int p = 0; p < Pc; ++p) {
            int gp = p0 + p;
            int m = gp >> 3;
            int k = gp & 7;
            if (k == 0 || p == 0) {
                expand_d4_polys(bc_arr[m], lv_arr + size_t(m) * 10, qm_arr + size_t(m) * 100, tmp8);
            }
            chunk_polys.push_back(tmp8[k]);
            chunk_owners[p] = m;
        }

        const size_t R_live = live_r_ax.size();
        const size_t n_pad_c = n_blks * 64;
        if (tr32_pos.size() < static_cast<size_t>(Pc) * R_live) {
            tr32_pos.resize(static_cast<size_t>(Pc) * R_live);
            tr32_neg.resize(static_cast<size_t>(Pc) * R_live);
        }
        if (tc_pos_pad.size() < static_cast<size_t>(Pc) * n_pad_c) {
            tc_pos_pad.resize(static_cast<size_t>(Pc) * n_pad_c);
            tc_neg_pad.resize(static_cast<size_t>(Pc) * n_pad_c);
            q0_pad.resize(static_cast<size_t>(Pc) * n_pad_c);
            q1_pad.resize(static_cast<size_t>(Pc) * n_pad_c);
            q2_pad.resize(static_cast<size_t>(Pc) * n_pad_c);
            q3_pad.resize(static_cast<size_t>(Pc) * n_pad_c);
            q4_pad.resize(static_cast<size_t>(Pc) * n_pad_c);
            w_qstats.resize(static_cast<size_t>(Pc) * n_blks);
        }

        pool.run([&](int tid) {
            for (int p = tid; p < Pc; p += n_threads) {
                const Poly10& poly = chunk_polys[p];
                float* trp = tr32_pos.data() + static_cast<size_t>(p) * R_live;
                float* trn = tr32_neg.data() + static_cast<size_t>(p) * R_live;
                float* tcpp = tc_pos_pad.data() + static_cast<size_t>(p) * n_pad_c;
                float* tcnp = tc_neg_pad.data() + static_cast<size_t>(p) * n_pad_c;
                float* qp0 = q0_pad.data() + static_cast<size_t>(p) * n_pad_c;
                float* qp1 = q1_pad.data() + static_cast<size_t>(p) * n_pad_c;
                float* qp2 = q2_pad.data() + static_cast<size_t>(p) * n_pad_c;
                float* qp3 = q3_pad.data() + static_cast<size_t>(p) * n_pad_c;
                float* qp4 = q4_pad.data() + static_cast<size_t>(p) * n_pad_c;
                WordQStats* wqp = w_qstats.data() + static_cast<size_t>(p) * n_blks;
                double max_abs_p = 1.0;

                for (size_t ri = 0; ri < R_live; ++ri) {
                    const auto& s = ctx->s_can64[static_cast<size_t>(live_r_ax[ri])];
                    double vr_pos = poly.bc, vr_neg = poly.bc;
                    for (int i = 0; i < 5; ++i) {
                        vr_pos += poly.lv[i] * s[i];
                        vr_neg += (-poly.lv[i]) * s[i];
                        double acc_r = 0.0;
                        for (int j = 0; j < 5; ++j) acc_r += poly.qm[i * 10 + j] * s[j];
                        double qr = s[i] * acc_r;
                        vr_pos += qr;
                        vr_neg += qr;
                    }
                    trp[ri] = static_cast<float>(vr_pos);
                    trn[ri] = static_cast<float>(vr_neg);
                    max_abs_p = std::max({max_abs_p, std::abs(vr_pos), std::abs(vr_neg)});
                }

                for (size_t blk = 0; blk < n_blks; ++blk) {
                    float qlo[5] = {1e30f, 1e30f, 1e30f, 1e30f, 1e30f};
                    float qhi[5] = {-1e30f, -1e30f, -1e30f, -1e30f, -1e30f};
                    size_t base = blk * 64;
                    for (int lane = 0; lane < 64; ++lane) {
                        int ax = live_c_pad_ax[base + lane];
                        if (ax >= 0) {
                            const auto& s = ctx->s_can64[static_cast<size_t>(ax)];
                            double vc_pos = 0.0, vc_neg = 0.0;
                            float qvs[5];
                            for (int i = 0; i < 5; ++i) {
                                vc_pos += poly.lv[5 + i] * s[i];
                                vc_neg += (-poly.lv[5 + i]) * s[i];
                                double acc_c = 0.0, acc_rc = 0.0;
                                for (int j = 0; j < 5; ++j) {
                                    acc_c += poly.qm[(5 + i) * 10 + (5 + j)] * s[j];
                                    acc_rc += 2.0 * poly.qm[i * 10 + (5 + j)] * s[j];
                                }
                                double qc = s[i] * acc_c;
                                vc_pos += qc;
                                vc_neg += qc;
                                qvs[i] = static_cast<float>(acc_rc);
                                max_abs_p = std::max(max_abs_p, 10.0 * std::abs(acc_rc));
                            }
                            tcpp[base + lane] = static_cast<float>(vc_pos);
                            tcnp[base + lane] = static_cast<float>(vc_neg);
                            qp0[base + lane] = qvs[0];
                            qp1[base + lane] = qvs[1];
                            qp2[base + lane] = qvs[2];
                            qp3[base + lane] = qvs[3];
                            qp4[base + lane] = qvs[4];
                            max_abs_p = std::max({max_abs_p, std::abs(vc_pos), std::abs(vc_neg)});
                            for (int k = 0; k < 5; ++k) {
                                if (qvs[k] < qlo[k]) qlo[k] = qvs[k];
                                if (qvs[k] > qhi[k]) qhi[k] = qvs[k];
                            }
                        } else {
                            tcpp[base + lane] = 1e20f;
                            tcnp[base + lane] = 1e20f;
                            qp0[base + lane] = 0.0f;
                            qp1[base + lane] = 0.0f;
                            qp2[base + lane] = 0.0f;
                            qp3[base + lane] = 0.0f;
                            qp4[base + lane] = 0.0f;
                        }
                    }
                    WordQStats st;
                    for (int k = 0; k < 5; ++k) {
                        st.q_mean[k] = 0.5f * (qlo[k] + qhi[k]);
                        st.q_rad[k] = 0.5f * (qhi[k] - qlo[k]);
                    }
                    wqp[blk] = st;
                }
                thr32_arr[p] = static_cast<float>(threshold + std::max(0.5, 1e-4 * max_abs_p));
            }
        });

        std::atomic<size_t> next_slab{0};
        std::atomic<uint64_t> chunk_killed{0};
        const size_t n_slabs = slabs.size();

        pool.run([&](int tid) {
            auto& loc_kills = thr_kills[tid];
            uint64_t loc_tot = 0;
            std::vector<float> sb_min_pos;
            std::vector<float> sb_min_neg;

            while (true) {
                size_t si = next_slab.fetch_add(1, std::memory_order_relaxed);
                if (si >= n_slabs) break;
                const SparseSlab& sl = slabs[si];
                const auto& ci = ctx->classes[sl.cls_idx];
                const int wpr = ci.words_per_row;
                const uint32_t n_sb = sl.blk_len;
                const int* sblks = slab_blks_flat.data() + sl.blk_off;

                bool any_alive = false;
                for (size_t ri = sl.row0; ri < sl.row1; ++ri) {
                    if (live_rows[ri].alive_cnt > 0) { any_alive = true; break; }
                }
                if (!any_alive) continue;

                const float srm0 = sl.sr_mid[0], srm1 = sl.sr_mid[1], srm2 = sl.sr_mid[2], srm3 = sl.sr_mid[3], srm4 = sl.sr_mid[4];
                const float srr0 = sl.sr_rad[0], srr1 = sl.sr_rad[1], srr2 = sl.sr_rad[2], srr3 = sl.sr_rad[3], srr4 = sl.sr_rad[4];

                sb_min_pos.resize(static_cast<size_t>(Pc) * n_sb);
                sb_min_neg.resize(static_cast<size_t>(Pc) * n_sb);
                int active_ps[S_PCHUNK];
                int n_act_p = 0;

                for (int p = 0; p < Pc; ++p) {
                    const float thr32_p = thr32_arr[p];
                    const float* trp = tr32_pos.data() + static_cast<size_t>(p) * R_live;
                    const float* trn = tr32_neg.data() + static_cast<size_t>(p) * R_live;
                    float min_tr_pos = 1e30f, min_tr_neg = 1e30f;
                    for (size_t ri = sl.row0; ri < sl.row1; ++ri) {
                        const auto& lr = live_rows[ri];
                        if (lr.alive_cnt > 0) {
                            float vp = trp[lr.local_r_idx];
                            float vn = trn[lr.local_r_idx];
                            if (vp < min_tr_pos) min_tr_pos = vp;
                            if (vn < min_tr_neg) min_tr_neg = vn;
                        }
                    }
                    const size_t p_off = static_cast<size_t>(p) * n_pad_c;
                    const WordQStats* wqp = w_qstats.data() + static_cast<size_t>(p) * n_blks;
                    float best_slab_lb = 1e30f;

                    for (uint32_t sbi = 0; sbi < n_sb; ++sbi) {
                        const int blk = sblks[sbi];
                        const size_t off_p = p_off + static_cast<size_t>(blk) * 64;
                        const float* __restrict tcp_w = tc_pos_pad.data() + off_p;
                        const float* __restrict tcn_w = tc_neg_pad.data() + off_p;
                        const float* __restrict q0_w = q0_pad.data() + off_p;
                        const float* __restrict q1_w = q1_pad.data() + off_p;
                        const float* __restrict q2_w = q2_pad.data() + off_p;
                        const float* __restrict q3_w = q3_pad.data() + off_p;
                        const float* __restrict q4_w = q4_pad.data() + off_p;
                        alignas(64) float pv[64], nv[64];
                        for (int lane = 0; lane < 64; ++lane) {
                            float q_dot = srm0 * q0_w[lane] + srm1 * q1_w[lane] + srm2 * q2_w[lane]
                                + srm3 * q3_w[lane] + srm4 * q4_w[lane];
                            pv[lane] = tcp_w[lane] + q_dot;
                            nv[lane] = tcn_w[lane] + q_dot;
                        }
                        float mc_pos = pv[0], mc_neg = nv[0];
                        for (int lane = 1; lane < 64; ++lane) {
                            mc_pos = (pv[lane] < mc_pos) ? pv[lane] : mc_pos;
                            mc_neg = (nv[lane] < mc_neg) ? nv[lane] : mc_neg;
                        }
                        sb_min_pos[static_cast<size_t>(p) * n_sb + sbi] = mc_pos;
                        sb_min_neg[static_cast<size_t>(p) * n_sb + sbi] = mc_neg;
                        const auto& qs = wqp[blk];
                        float max_dev = srr0 * (std::fabs(qs.q_mean[0]) + qs.q_rad[0])
                                      + srr1 * (std::fabs(qs.q_mean[1]) + qs.q_rad[1])
                                      + srr2 * (std::fabs(qs.q_mean[2]) + qs.q_rad[2])
                                      + srr3 * (std::fabs(qs.q_mean[3]) + qs.q_rad[3])
                                      + srr4 * (std::fabs(qs.q_mean[4]) + qs.q_rad[4]);
                        float lb = std::min(min_tr_pos + mc_pos, min_tr_neg + mc_neg) - max_dev;
                        if (lb < best_slab_lb) best_slab_lb = lb;
                    }
                    if (best_slab_lb < thr32_p) {
                        active_ps[n_act_p++] = p;
                    }
                }
                if (n_act_p == 0) continue;

                // Sweep ONLY surviving `active_ps` (in ascending `p` order!) and ONLY alive entries in each row:
                for (size_t ri = sl.row0; ri < sl.row1; ++ri) {
                    LiveRow& lr = live_rows[ri];
                    if (lr.alive_cnt == 0) continue;
                    const auto& sr32 = ctx->s_can32[static_cast<size_t>(lr.r_abs)];
                    const float sr0 = sr32[0], sr1 = sr32[1], sr2 = sr32[2], sr3 = sr32[3], sr4 = sr32[4];
                    const float ds0 = sr0 - srm0, ds1 = sr1 - srm1, ds2 = sr2 - srm2, ds3 = sr3 - srm3, ds4 = sr4 - srm4;
                    const float ads0 = std::fabs(ds0), ads1 = std::fabs(ds1), ads2 = std::fabs(ds2),
                                ads3 = std::fabs(ds3), ads4 = std::fabs(ds4);
                    const auto& sr64 = ctx->s_can64[static_cast<size_t>(lr.r_abs)];
                    uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(lr.a) * wpr;
                    uint32_t killed_in_row = 0;

                    for (int pi = 0; pi < n_act_p && lr.alive_cnt > 0; ++pi) {
                        const int p = active_ps[pi];
                        const float thr32_p = thr32_arr[p];
                        const float tr_p = tr32_pos[static_cast<size_t>(p) * R_live + lr.local_r_idx];
                        const float tr_n = tr32_neg[static_cast<size_t>(p) * R_live + lr.local_r_idx];
                        const size_t p_off = static_cast<size_t>(p) * n_pad_c;
                        const WordQStats* wqp = w_qstats.data() + static_cast<size_t>(p) * n_blks;
                        const float* __restrict tcp = tc_pos_pad.data() + p_off;
                        const float* __restrict tcn = tc_neg_pad.data() + p_off;
                        const float* __restrict q0p = q0_pad.data() + p_off;
                        const float* __restrict q1p = q1_pad.data() + p_off;
                        const float* __restrict q2p = q2_pad.data() + p_off;
                        const float* __restrict q3p = q3_pad.data() + p_off;
                        const float* __restrict q4p = q4_pad.data() + p_off;
                        const Poly10& poly = chunk_polys[p];
                        const int owner = chunk_owners[p];

                        for (uint32_t rui = 0; rui < lr.run_len; ++rui) {
                            const RowBlkRun& run = row_runs[lr.run_off + rui];
                            const float mc_pos = sb_min_pos[static_cast<size_t>(p) * n_sb + run.slab_blk_i];
                            const float mc_neg = sb_min_neg[static_cast<size_t>(p) * n_sb + run.slab_blk_i];
                            const WordQStats& qs = wqp[run.blk];
                            const float dev = (ds0 * qs.q_mean[0] + ds1 * qs.q_mean[1] + ds2 * qs.q_mean[2]
                                               + ds3 * qs.q_mean[3] + ds4 * qs.q_mean[4])
                                            - (ads0 * qs.q_rad[0] + ads1 * qs.q_rad[1] + ads2 * qs.q_rad[2]
                                               + ads3 * qs.q_rad[3] + ads4 * qs.q_rad[4]);
                            const bool ok_p = (tr_p + mc_pos + dev) < thr32_p;
                            const bool ok_n = (tr_n + mc_neg + dev) < thr32_p;
                            if (!ok_p && !ok_n) continue;

                            const uint32_t j_end = run.off + run.len;
                            for (uint32_t j = run.off; j < j_end; ++j) {
                                const int32_t lc = col_lc[j];
                                if (lc < 0) continue;
                                const float qd = sr0 * q0p[lc] + sr1 * q1p[lc] + sr2 * q2p[lc]
                                               + sr3 * q3p[lc] + sr4 * q4p[lc];
                                const bool hp = ok_p && ((tr_p + tcp[lc]) + qd < thr32_p);
                                const bool hn = ok_n && ((tr_n + tcn[lc]) + qd < thr32_p);
                                if (hp || hn) {
                                    const auto& sc64 = ctx->s_can64[static_cast<size_t>(live_c_pad_ax[static_cast<size_t>(lc)])];
                                    if (eval_poly_fp64_exact(poly, sr64, sc64, hp, hn, threshold)) {
                                        col_lc[j] = -1;
                                        const uint16_t b = col_b[j];
                                        rptr[b >> 6] &= ~(1ULL << (b & 63));
                                        --lr.alive_cnt;
                                        ++killed_in_row;
                                        loc_kills[owner] += 1;
                                        if (lr.alive_cnt == 0) break;
                                    }
                                }
                            }
                            if (lr.alive_cnt == 0) break;
                        }
                    }
                    if (killed_in_row > 0) {
                        ctx->row_pop[ci.row_offset + lr.a] = static_cast<uint16_t>(ctx->row_pop[ci.row_offset + lr.a] - killed_in_row);
                        loc_tot += killed_in_row;
                    }
                }
            }
            chunk_killed.fetch_add(loc_tot, std::memory_order_relaxed);
        });

        const uint64_t k_chunk = chunk_killed.load(std::memory_order_relaxed);
        ctx->total_alive -= k_chunk;
        killed_since_rebuild += k_chunk;
    }
}

// Sweep M base H5 polynomials across ALL active classes using all 16 G16 = D4 x Z2_color transforms.
// Uses 3-tier conservative culling (row-vs-class interval bound -> 64-col word interval bound ->
// unit-stride SoA AVX-512 FP32 screen -> strict IEEE-754 FP64 confirmation), plus an exact
// sparse-alive CSR fast path once `total_alive <= 25,000,000`.
int64_t wb_sweep_certs(
    WBContext* ctx,
    int M,
    const double* bc_arr,
    const double* lv_arr,  // [M * 10]
    const double* qm_arr,  // [M * 100]
    double threshold,
    int64_t* out_kills_per_cert,  // [M], may be nullptr
    int n_threads
) {
    if (!ctx || M <= 0 || ctx->total_alive == 0) {
        if (out_kills_per_cert && M > 0) std::memset(out_kills_per_cert, 0, size_t(M) * sizeof(int64_t));
        return 0;
    }
    if (out_kills_per_cert) std::memset(out_kills_per_cert, 0, size_t(M) * sizeof(int64_t));
    n_threads = std::max(1, std::min(n_threads, 32));

    // Identify which c-values (0..49) appear in at least one currently alive class, and assign padded 64-col blocks:
    std::array<int, 50> c_wblk_off{};
    c_wblk_off.fill(-1);
    int total_c_wblks = 0;
    std::vector<int> active_c_vals;
    for (int c_val = 0; c_val < 50; ++c_val) {
        bool used = false;
        for (const auto& ci : ctx->classes) {
            if (ci.c == c_val) { used = true; break; }
        }
        if (used) {
            c_wblk_off[c_val] = total_c_wblks;
            int nc = ctx->r_off[c_val + 1] - ctx->r_off[c_val];
            total_c_wblks += (nc + 63) / 64;
            active_c_vals.push_back(c_val);
        }
    }
    if (total_c_wblks == 0) return 0;

    // Stream M base certs in chunks of P_CHUNK = 64 D4 orientations (8 certs/chunk; +/-lv colour-paired!):
    const int P_all = M * 8;

    struct Slab {
        int cls_idx;
        int a0;
        int a1;
    };
    std::vector<Slab> slabs;
    slabs.reserve(8192);
    constexpr int SLAB_ROWS = 64;
    for (int ci_idx = 0; ci_idx < static_cast<int>(ctx->classes.size()); ++ci_idx) {
        const auto& ci = ctx->classes[ci_idx];
        for (int a0 = 0; a0 < ci.nr; a0 += SLAB_ROWS) {
            int a1 = std::min(ci.nr, a0 + SLAB_ROWS);
            bool has_any = false;
            for (int a = a0; a < a1; ++a) {
                if (ctx->row_pop[ci.row_offset + a] != 0) { has_any = true; break; }
            }
            if (has_any) slabs.push_back({ci_idx, a0, a1});
        }
    }
    if (slabs.empty()) return 0;

    const size_t n_ax = ctx->u_can.size();
    const size_t n_pad_cols = static_cast<size_t>(total_c_wblks) * 64;
    constexpr int P_CHUNK = 64;

    struct WordQStats {
        float q_mean[5];
        float q_rad[5];
    };

    std::vector<double> tr64_pos(P_CHUNK * n_ax);
    std::vector<double> tc64_pos(P_CHUNK * n_ax);
    std::vector<double> tr64_neg(P_CHUNK * n_ax);
    std::vector<double> tc64_neg(P_CHUNK * n_ax);
    std::vector<double> q64(P_CHUNK * n_ax * 5);
    std::vector<float> tr32_pos(P_CHUNK * n_ax);
    std::vector<float> tr32_neg(P_CHUNK * n_ax);
    std::array<float, P_CHUNK> thr32_arr{};

    // Padded 64-lane SoA column arrays & per-word q-centroid/radius (q shared across +lv and -lv!):
    std::vector<float> tc_pos_pad(P_CHUNK * n_pad_cols);
    std::vector<float> tc_neg_pad(P_CHUNK * n_pad_cols);
    std::vector<float> q0_pad(P_CHUNK * n_pad_cols);
    std::vector<float> q1_pad(P_CHUNK * n_pad_cols);
    std::vector<float> q2_pad(P_CHUNK * n_pad_cols);
    std::vector<float> q3_pad(P_CHUNK * n_pad_cols);
    std::vector<float> q4_pad(P_CHUNK * n_pad_cols);
    std::vector<WordQStats> w_qstats(P_CHUNK * static_cast<size_t>(total_c_wblks));

    std::vector<std::vector<int64_t>> thr_kills(n_threads, std::vector<int64_t>(M, 0));
    std::vector<Poly10> chunk_polys;
    chunk_polys.reserve(P_CHUNK);
    std::array<int, P_CHUNK> chunk_owners{};
    std::vector<Poly10> tmp8;

    for (int p0 = 0; p0 < P_all; p0 += P_CHUNK) {
        if (ctx->total_alive == 0) break;
        if (ctx->total_alive <= 25000000ULL) {
            wb_sweep_certs_sparse(ctx, bc_arr, lv_arr, qm_arr, threshold, p0, P_all, thr_kills, n_threads);
            break;
        }
        if (p0 > 0) {
            size_t wr = 0;
            for (size_t si = 0; si < slabs.size(); ++si) {
                const Slab& sl = slabs[si];
                const auto& ci = ctx->classes[sl.cls_idx];
                bool any = false;
                for (int a = sl.a0; a < sl.a1; ++a) {
                    if (ctx->row_pop[ci.row_offset + a] != 0) { any = true; break; }
                }
                if (any) slabs[wr++] = sl;
            }
            slabs.resize(wr);
            if (slabs.empty()) break;
        }
        const int Pc = std::min(P_CHUNK, P_all - p0);
        chunk_polys.clear();
        for (int p = 0; p < Pc; ++p) {
            int gp = p0 + p;
            int m = gp >> 3;
            int k = gp & 7;
            if (k == 0 || p == 0) {
                expand_d4_polys(bc_arr[m], lv_arr + size_t(m) * 10, qm_arr + size_t(m) * 100, tmp8);
            }
            chunk_polys.push_back(tmp8[k]);
            chunk_owners[p] = m;
        }

        auto precomp_worker = [&](int tid) {
            for (int p = tid; p < Pc; p += n_threads) {
                const Poly10& poly = chunk_polys[p];
                double* tr64_pp = tr64_pos.data() + static_cast<size_t>(p) * n_ax;
                double* tc64_pp = tc64_pos.data() + static_cast<size_t>(p) * n_ax;
                double* tr64_np = tr64_neg.data() + static_cast<size_t>(p) * n_ax;
                double* tc64_np = tc64_neg.data() + static_cast<size_t>(p) * n_ax;
                double* q64_p = q64.data() + static_cast<size_t>(p) * n_ax * 5;
                float* tr32_pp = tr32_pos.data() + static_cast<size_t>(p) * n_ax;
                float* tr32_np = tr32_neg.data() + static_cast<size_t>(p) * n_ax;
                double max_abs_p = 1.0;

                for (size_t ax = 0; ax < n_ax; ++ax) {
                    const auto& s = ctx->s_can64[ax];
                    double vr_pos = poly.bc, vc_pos = 0.0;
                    double vr_neg = poly.bc, vc_neg = 0.0;
                    for (int i = 0; i < 5; ++i) {
                        vr_pos += poly.lv[i] * s[i];
                        vc_pos += poly.lv[5 + i] * s[i];
                        vr_neg += (-poly.lv[i]) * s[i];
                        vc_neg += (-poly.lv[5 + i]) * s[i];
                        double acc_r = 0.0, acc_c = 0.0, acc_rc = 0.0;
                        for (int j = 0; j < 5; ++j) {
                            acc_r += poly.qm[i * 10 + j] * s[j];
                            acc_c += poly.qm[(5 + i) * 10 + (5 + j)] * s[j];
                            acc_rc += 2.0 * poly.qm[i * 10 + (5 + j)] * s[j];
                        }
                        double qr = s[i] * acc_r;
                        double qc = s[i] * acc_c;
                        vr_pos += qr;
                        vc_pos += qc;
                        vr_neg += qr;
                        vc_neg += qc;
                        q64_p[ax * 5 + i] = acc_rc;
                        max_abs_p = std::max(max_abs_p, 10.0 * std::abs(acc_rc));
                    }
                    tr64_pp[ax] = vr_pos;
                    tc64_pp[ax] = vc_pos;
                    tr64_np[ax] = vr_neg;
                    tc64_np[ax] = vc_neg;
                    tr32_pp[ax] = static_cast<float>(vr_pos);
                    tr32_np[ax] = static_cast<float>(vr_neg);
                    max_abs_p = std::max({max_abs_p, std::abs(vr_pos), std::abs(vc_pos), std::abs(vr_neg), std::abs(vc_neg)});
                }
                thr32_arr[p] = static_cast<float>(threshold + std::max(0.5, 1e-4 * max_abs_p));

                float* tcpp = tc_pos_pad.data() + static_cast<size_t>(p) * n_pad_cols;
                float* tcnp = tc_neg_pad.data() + static_cast<size_t>(p) * n_pad_cols;
                float* qp0 = q0_pad.data() + static_cast<size_t>(p) * n_pad_cols;
                float* qp1 = q1_pad.data() + static_cast<size_t>(p) * n_pad_cols;
                float* qp2 = q2_pad.data() + static_cast<size_t>(p) * n_pad_cols;
                float* qp3 = q3_pad.data() + static_cast<size_t>(p) * n_pad_cols;
                float* qp4 = q4_pad.data() + static_cast<size_t>(p) * n_pad_cols;
                WordQStats* wq_p = w_qstats.data() + static_cast<size_t>(p) * total_c_wblks;

                for (int c_val : active_c_vals) {
                    int c_st = ctx->r_off[c_val];
                    int nc = ctx->r_off[c_val + 1] - c_st;
                    int wpr = (nc + 63) / 64;
                    int w_off = c_wblk_off[c_val];

                    for (int wb = 0; wb < wpr; ++wb) {
                        float qlo[5] = {1e30f, 1e30f, 1e30f, 1e30f, 1e30f};
                        float qhi[5] = {-1e30f, -1e30f, -1e30f, -1e30f, -1e30f};
                        size_t base_col = static_cast<size_t>(w_off + wb) * 64;
                        for (int lane = 0; lane < 64; ++lane) {
                            int b = wb * 64 + lane;
                            if (b < nc) {
                                size_t ax = static_cast<size_t>(c_st + b);
                                tcpp[base_col + lane] = static_cast<float>(tc64_pp[ax]);
                                tcnp[base_col + lane] = static_cast<float>(tc64_np[ax]);
                                float qvs[5] = {
                                    static_cast<float>(q64_p[ax * 5 + 0]),
                                    static_cast<float>(q64_p[ax * 5 + 1]),
                                    static_cast<float>(q64_p[ax * 5 + 2]),
                                    static_cast<float>(q64_p[ax * 5 + 3]),
                                    static_cast<float>(q64_p[ax * 5 + 4]),
                                };
                                qp0[base_col + lane] = qvs[0];
                                qp1[base_col + lane] = qvs[1];
                                qp2[base_col + lane] = qvs[2];
                                qp3[base_col + lane] = qvs[3];
                                qp4[base_col + lane] = qvs[4];
                                for (int k = 0; k < 5; ++k) {
                                    qlo[k] = std::min(qlo[k], qvs[k]);
                                    qhi[k] = std::max(qhi[k], qvs[k]);
                                }
                            } else {
                                tcpp[base_col + lane] = 1e20f;
                                tcnp[base_col + lane] = 1e20f;
                                qp0[base_col + lane] = 0.0f;
                                qp1[base_col + lane] = 0.0f;
                                qp2[base_col + lane] = 0.0f;
                                qp3[base_col + lane] = 0.0f;
                                qp4[base_col + lane] = 0.0f;
                            }
                        }
                        WordQStats st;
                        for (int k = 0; k < 5; ++k) {
                            st.q_mean[k] = 0.5f * (qlo[k] + qhi[k]);
                            st.q_rad[k] = 0.5f * (qhi[k] - qlo[k]);
                        }
                        wq_p[w_off + wb] = st;
                    }
                }
            }
        };
        if (n_threads == 1) {
            precomp_worker(0);
        } else {
            std::vector<std::thread> pool;
            pool.reserve(n_threads);
            for (int t = 0; t < n_threads; ++t) pool.emplace_back(precomp_worker, t);
            for (auto& th : pool) th.join();
        }

        std::atomic<size_t> next_slab{0};
        std::atomic<uint64_t> chunk_killed{0};

        auto sweep_worker = [&](int tid) {
            auto& loc_kills = thr_kills[tid];
            uint64_t loc_tot = 0;
            std::vector<float> slab_word_min_pos;
            std::vector<float> slab_word_min_neg;
            std::vector<uint8_t> wb_has_alive;
            std::vector<int> live_wbs;

            while (true) {
                size_t si = next_slab.fetch_add(1, std::memory_order_relaxed);
                if (si >= slabs.size()) break;
                const Slab& sl = slabs[si];
                const auto& ci = ctx->classes[sl.cls_idx];
                const int w_off = c_wblk_off[ci.c];
                const int wpr = ci.words_per_row;

                // Compute exact row-slab midpoint & radius in R^5 AND which column words `wb` are alive:
                float sr_lo[5] = {1e30f, 1e30f, 1e30f, 1e30f, 1e30f};
                float sr_hi[5] = {-1e30f, -1e30f, -1e30f, -1e30f, -1e30f};
                wb_has_alive.assign(static_cast<size_t>(wpr), 0);
                int live_rows = 0;
                for (int a = sl.a0; a < sl.a1; ++a) {
                    if (ctx->row_pop[ci.row_offset + a] == 0) continue;
                    ++live_rows;
                    const auto& s = ctx->s_can32[ci.r_start + a];
                    for (int k = 0; k < 5; ++k) {
                        sr_lo[k] = std::min(sr_lo[k], s[k]);
                        sr_hi[k] = std::max(sr_hi[k], s[k]);
                    }
                    const uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(a) * wpr;
                    for (int wb = 0; wb < wpr; ++wb) {
                        if (rptr[wb] != 0ULL) wb_has_alive[wb] = 1;
                    }
                }
                if (live_rows == 0) continue;
                live_wbs.clear();
                for (int wb = 0; wb < wpr; ++wb) {
                    if (wb_has_alive[wb]) live_wbs.push_back(wb);
                }
                if (live_wbs.empty()) continue;

                float sr_mid[5], sr_rad[5];
                for (int k = 0; k < 5; ++k) {
                    sr_mid[k] = 0.5f * (sr_lo[k] + sr_hi[k]);
                    sr_rad[k] = 0.5f * (sr_hi[k] - sr_lo[k]);
                }

                // Evaluate coupled column minimum `min_{lane} (tc[b] + sr_mid . q[b])` ONCE per live wb for both colours!
                slab_word_min_pos.resize(static_cast<size_t>(Pc) * wpr);
                slab_word_min_neg.resize(static_cast<size_t>(Pc) * wpr);
                int active_ps[P_CHUNK];
                int n_act_p = 0;

                for (int p = 0; p < Pc; ++p) {
                    const float thr32_p = thr32_arr[p];
                    float min_tr_pos = 1e30f, min_tr_neg = 1e30f;
                    for (int a = sl.a0; a < sl.a1; ++a) {
                        if (ctx->row_pop[ci.row_offset + a] != 0) {
                            size_t idx_ra = static_cast<size_t>(p) * n_ax + ci.r_start + a;
                            min_tr_pos = std::min(min_tr_pos, tr32_pos[idx_ra]);
                            min_tr_neg = std::min(min_tr_neg, tr32_neg[idx_ra]);
                        }
                    }
                    float best_slab_lb = 1e30f;
                    const WordQStats* wq_p = w_qstats.data() + static_cast<size_t>(p) * total_c_wblks + w_off;
                    for (int wb : live_wbs) {
                        const size_t off_p = static_cast<size_t>(p) * n_pad_cols + static_cast<size_t>(w_off + wb) * 64;
                        const float* __restrict tcp_w = tc_pos_pad.data() + off_p;
                        const float* __restrict tcn_w = tc_neg_pad.data() + off_p;
                        const float* __restrict q0_w = q0_pad.data() + off_p;
                        const float* __restrict q1_w = q1_pad.data() + off_p;
                        const float* __restrict q2_w = q2_pad.data() + off_p;
                        const float* __restrict q3_w = q3_pad.data() + off_p;
                        const float* __restrict q4_w = q4_pad.data() + off_p;
                        alignas(64) float pv[64], nv[64];
                        for (int lane = 0; lane < 64; ++lane) {
                            float q_dot = sr_mid[0] * q0_w[lane] + sr_mid[1] * q1_w[lane] + sr_mid[2] * q2_w[lane]
                                + sr_mid[3] * q3_w[lane] + sr_mid[4] * q4_w[lane];
                            pv[lane] = tcp_w[lane] + q_dot;
                            nv[lane] = tcn_w[lane] + q_dot;
                        }
                        float mc_pos = pv[0], mc_neg = nv[0];
                        for (int lane = 1; lane < 64; ++lane) {
                            mc_pos = (pv[lane] < mc_pos) ? pv[lane] : mc_pos;
                            mc_neg = (nv[lane] < mc_neg) ? nv[lane] : mc_neg;
                        }
                        slab_word_min_pos[static_cast<size_t>(p) * wpr + wb] = mc_pos;
                        slab_word_min_neg[static_cast<size_t>(p) * wpr + wb] = mc_neg;
                        const auto& qs = wq_p[wb];
                        float max_dev = 0.0f;
                        for (int k = 0; k < 5; ++k) {
                            max_dev += sr_rad[k] * (std::fabs(qs.q_mean[k]) + qs.q_rad[k]);
                        }
                        best_slab_lb = std::min(best_slab_lb, std::min(min_tr_pos + mc_pos, min_tr_neg + mc_neg) - max_dev);
                    }
                    if (best_slab_lb < thr32_p) {
                        active_ps[n_act_p++] = p;
                    }
                }
                if (n_act_p == 0) continue;

                // Sweep only surviving polynomials & live column words:
                for (int a = sl.a0; a < sl.a1; ++a) {
                    uint16_t rpop = ctx->row_pop[ci.row_offset + a];
                    if (rpop == 0) continue;
                    const size_t a_abs = static_cast<size_t>(ci.r_start + a);
                    const float sr0 = ctx->s_can32[a_abs][0];
                    const float sr1 = ctx->s_can32[a_abs][1];
                    const float sr2 = ctx->s_can32[a_abs][2];
                    const float sr3 = ctx->s_can32[a_abs][3];
                    const float sr4 = ctx->s_can32[a_abs][4];
                    const float ds0 = sr0 - sr_mid[0];
                    const float ds1 = sr1 - sr_mid[1];
                    const float ds2 = sr2 - sr_mid[2];
                    const float ds3 = sr3 - sr_mid[3];
                    const float ds4 = sr4 - sr_mid[4];
                    const float ads0 = std::fabs(ds0), ads1 = std::fabs(ds1), ads2 = std::fabs(ds2),
                                ads3 = std::fabs(ds3), ads4 = std::fabs(ds4);
                    const auto& sr64 = ctx->s_can64[a_abs];

                    uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(a) * wpr;
                    uint16_t killed_in_row = 0;

                    for (int wb : live_wbs) {
                        uint64_t w = rptr[wb];
                        if (!w) continue;
                        const int g_wb = w_off + wb;
                        const size_t pad_base = static_cast<size_t>(g_wb) * 64;
                        const size_t b_base = static_cast<size_t>(ci.c_start + wb * 64);

                        for (int pi = 0; pi < n_act_p && w != 0ULL; ++pi) {
                            const int p = active_ps[pi];
                            const float thr32_p = thr32_arr[p];
                            const size_t idx_ra = static_cast<size_t>(p) * n_ax + a_abs;
                            const float tr_pos_f = tr32_pos[idx_ra];
                            const float tr_neg_f = tr32_neg[idx_ra];
                            const float mc_pos = slab_word_min_pos[static_cast<size_t>(p) * wpr + wb];
                            const float mc_neg = slab_word_min_neg[static_cast<size_t>(p) * wpr + wb];
                            const WordQStats& qs = w_qstats[static_cast<size_t>(p) * total_c_wblks + g_wb];

                            const float dev = (ds0 * qs.q_mean[0] + ds1 * qs.q_mean[1] + ds2 * qs.q_mean[2]
                                               + ds3 * qs.q_mean[3] + ds4 * qs.q_mean[4])
                                            - (ads0 * qs.q_rad[0] + ads1 * qs.q_rad[1] + ads2 * qs.q_rad[2]
                                               + ads3 * qs.q_rad[3] + ads4 * qs.q_rad[4]);
                            const bool ok_pos = (tr_pos_f + mc_pos + dev) < thr32_p;
                            const bool ok_neg = (tr_neg_f + mc_neg + dev) < thr32_p;
                            if (!ok_pos && !ok_neg) continue;

                            const size_t off_p = static_cast<size_t>(p) * n_pad_cols + pad_base;
                            const float* __restrict tcp_w = tc_pos_pad.data() + off_p;
                            const float* __restrict tcnp_w = tc_neg_pad.data() + off_p;
                            const float* __restrict q0_w = q0_pad.data() + off_p;
                            const float* __restrict q1_w = q1_pad.data() + off_p;
                            const float* __restrict q2_w = q2_pad.data() + off_p;
                            const float* __restrict q3_w = q3_pad.data() + off_p;
                            const float* __restrict q4_w = q4_pad.data() + off_p;

                            alignas(64) float cross_vals[64];
                            for (int lane = 0; lane < 64; ++lane) {
                                cross_vals[lane] = sr0 * q0_w[lane] + sr1 * q1_w[lane] + sr2 * q2_w[lane]
                                    + sr3 * q3_w[lane] + sr4 * q4_w[lane];
                            }
                            uint64_t cand_pos = 0ULL, cand_neg = 0ULL;
                            if (ok_pos) {
                                alignas(64) uint8_t hp[64];
                                for (int lane = 0; lane < 64; ++lane) {
                                    hp[lane] = ((tr_pos_f + tcp_w[lane]) + cross_vals[lane] < thr32_p) ? 1 : 0;
                                }
                                for (int lane = 0; lane < 64; ++lane) {
                                    if (hp[lane]) cand_pos |= (1ULL << lane);
                                }
                                cand_pos &= w;
                            }
                            if (ok_neg) {
                                alignas(64) uint8_t hn[64];
                                for (int lane = 0; lane < 64; ++lane) {
                                    hn[lane] = ((tr_neg_f + tcnp_w[lane]) + cross_vals[lane] < thr32_p) ? 1 : 0;
                                }
                                for (int lane = 0; lane < 64; ++lane) {
                                    if (hn[lane]) cand_neg |= (1ULL << lane);
                                }
                                cand_neg &= w;
                            }
                            uint64_t cand_any = cand_pos | cand_neg;
                            if (cand_any != 0ULL) {
                                const double tr_pos_d = tr64_pos[idx_ra];
                                const double tr_neg_d = tr64_neg[idx_ra];
                                const double* tc_pos_d = tc64_pos.data() + static_cast<size_t>(p) * n_ax + b_base;
                                const double* tc_neg_d = tc64_neg.data() + static_cast<size_t>(p) * n_ax + b_base;
                                const double* q_d = q64.data() + (static_cast<size_t>(p) * n_ax + b_base) * 5;
                                const int owner = chunk_owners[p];
                                for (uint64_t m = cand_any; m != 0ULL; m &= (m - 1ULL)) {
                                    int bit = __builtin_ctzll(m);
                                    const double* qb = q_d + bit * 5;
                                    const double t0 = sr64[0] * qb[0];
                                    const double t1 = sr64[1] * qb[1];
                                    const double t2 = sr64[2] * qb[2];
                                    const double t3 = sr64[3] * qb[3];
                                    const double t4 = sr64[4] * qb[4];
                                    bool hit = false;
                                    if ((cand_pos >> bit) & 1ULL) {
                                        double v64 = tr_pos_d + tc_pos_d[bit] + t0 + t1 + t2 + t3 + t4;
                                        if (v64 < threshold) hit = true;
                                    }
                                    if (!hit && ((cand_neg >> bit) & 1ULL)) {
                                        double v64 = tr_neg_d + tc_neg_d[bit] + t0 + t1 + t2 + t3 + t4;
                                        if (v64 < threshold) hit = true;
                                    }
                                    if (hit) {
                                        w &= ~(1ULL << bit);
                                        loc_kills[owner] += 1;
                                        ++killed_in_row;
                                    }
                                }
                            }
                        }
                        rptr[wb] = w;
                    }
                    if (killed_in_row > 0) {
                        ctx->row_pop[ci.row_offset + a] = static_cast<uint16_t>(rpop - killed_in_row);
                        loc_tot += killed_in_row;
                    }
                }
            }
            chunk_killed.fetch_add(loc_tot, std::memory_order_relaxed);
        };

        if (n_threads == 1) {
            sweep_worker(0);
        } else {
            std::vector<std::thread> pool;
            pool.reserve(n_threads);
            for (int t = 0; t < n_threads; ++t) pool.emplace_back(sweep_worker, t);
            for (auto& th : pool) th.join();
        }
        ctx->total_alive -= chunk_killed.load(std::memory_order_relaxed);
    }

    int64_t total_killed = 0;
    for (int m = 0; m < M; ++m) {
        int64_t km = 0;
        for (int t = 0; t < n_threads; ++t) km += thr_kills[t][m];
        if (out_kills_per_cert) out_kills_per_cert[m] = km;
        total_killed += km;
    }
    return total_killed;
}

// Replay M base certificates in `order_perm` order (e.g. reverse discovery order M-1..0) on a fresh
// clone of `template_ctx`, marking `out_keep_mask[m] = 1` iff certificate `m` contributes >= 1 new exclusion!
int64_t wb_prune_set_cover(
    const WBContext* template_ctx,
    int M,
    const double* bc_arr,
    const double* lv_arr,
    const double* qm_arr,
    double threshold,
    const int32_t* order_perm,
    uint8_t* out_keep_mask,
    int64_t* out_kills_ordered,
    int n_threads
) {
    if (!template_ctx || M <= 0) return -1;
    WBContext* work = wb_clone(template_ctx);
    std::vector<double> bc_ord(M);
    std::vector<double> lv_ord(static_cast<size_t>(M) * 10);
    std::vector<double> qm_ord(static_cast<size_t>(M) * 100);
    for (int i = 0; i < M; ++i) {
        int src = order_perm ? order_perm[i] : (M - 1 - i);
        if (src < 0 || src >= M) {
            wb_destroy(work);
            return -2;
        }
        bc_ord[i] = bc_arr[src];
        std::memcpy(lv_ord.data() + size_t(i) * 10, lv_arr + size_t(src) * 10, 10 * sizeof(double));
        std::memcpy(qm_ord.data() + size_t(i) * 100, qm_arr + size_t(src) * 100, 100 * sizeof(double));
    }
    std::vector<int64_t> kills_ord(M, 0);
    int64_t tot = wb_sweep_certs(work, M, bc_ord.data(), lv_ord.data(), qm_ord.data(), threshold, kills_ord.data(), n_threads);
    wb_destroy(work);
    std::memset(out_keep_mask, 0, size_t(M));
    for (int i = 0; i < M; ++i) {
        int src = order_perm ? order_perm[i] : (M - 1 - i);
        if (out_kills_ordered) out_kills_ordered[i] = kills_ord[i];
        if (kills_ord[i] > 0) {
            out_keep_mask[src] = 1;
        }
    }
    return tot;
}

// Uniformly sample up to `k_want` distinct alive canonical H5 orbits in O(num_rows + k_want log num_rows):
int wb_sample_alive(
    const WBContext* ctx,
    int k_want,
    uint64_t seed,
    int32_t* out_rc_ab,     // [k_out * 4]: (r, c, a_local, b_local)
    uint8_t* out_pop10,     // [k_out * 10]: (u_r[0..4], u_c[0..4])
    double* out_spins10,    // [k_out * 10]: (s_r[0..4], s_c[0..4])
    int32_t* out_ext_d      // [k_out]
) {
    if (!ctx || k_want <= 0 || ctx->total_alive == 0) return 0;
    const uint64_t N_al = ctx->total_alive;
    const int k_out = static_cast<int>(std::min<uint64_t>(static_cast<uint64_t>(k_want), N_al));

    // Build sorted list of k_out distinct global alive ranks in [0, N_al):
    std::mt19937_64 rng(seed);
    std::vector<uint64_t> ranks;
    ranks.reserve(k_out);
    if (static_cast<uint64_t>(k_out) == N_al) {
        for (uint64_t i = 0; i < N_al; ++i) ranks.push_back(i);
    } else if (static_cast<uint64_t>(k_out) * 4ULL <= N_al) {
        std::uniform_int_distribution<uint64_t> dist(0ULL, N_al - 1ULL);
        while (static_cast<int>(ranks.size()) < k_out) {
            int need = k_out - static_cast<int>(ranks.size());
            for (int i = 0; i < need + 16; ++i) ranks.push_back(dist(rng));
            std::sort(ranks.begin(), ranks.end());
            ranks.erase(std::unique(ranks.begin(), ranks.end()), ranks.end());
        }
        if (static_cast<int>(ranks.size()) > k_out) {
            std::shuffle(ranks.begin(), ranks.end(), rng);
            ranks.resize(k_out);
            std::sort(ranks.begin(), ranks.end());
        }
    } else {
        // Floyd's exact O(k_out) subset algorithm:
        std::unordered_set<uint64_t> chosen;
        chosen.reserve(static_cast<size_t>(k_out) * 2U + 16U);
        for (uint64_t j = N_al - static_cast<uint64_t>(k_out); j < N_al; ++j) {
            std::uniform_int_distribution<uint64_t> dist(0ULL, j);
            uint64_t t = dist(rng);
            if (!chosen.insert(t).second) {
                chosen.insert(j);
            }
        }
        ranks.assign(chosen.begin(), chosen.end());
        std::sort(ranks.begin(), ranks.end());
    }

    // Single linear scan over `row_pop` (~360k entries = 0.2 ms) to decode all sorted ranks:
    uint64_t cum = 0;
    int ri = 0;
    for (const auto& ci : ctx->classes) {
        for (int a = 0; a < ci.nr && ri < k_out; ++a) {
            uint16_t rp = ctx->row_pop[ci.row_offset + a];
            if (rp == 0) continue;
            if (ranks[ri] < cum + rp) {
                const uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(a) * ci.words_per_row;
                while (ri < k_out && ranks[ri] < cum + rp) {
                    uint64_t target_in_row = ranks[ri] - cum;
                    uint64_t w_cum = 0;
                    int b_found = -1;
                    for (int wb = 0; wb < ci.words_per_row; ++wb) {
                        uint64_t w = rptr[wb];
                        if (!w) continue;
                        uint64_t wp = static_cast<uint64_t>(__builtin_popcountll(w));
                        if (target_in_row < w_cum + wp) {
                            uint64_t rem = target_in_row - w_cum;
                            for (uint64_t m = w; m != 0ULL; m &= (m - 1ULL)) {
                                if (rem == 0ULL) {
                                    b_found = wb * 64 + __builtin_ctzll(m);
                                    break;
                                }
                                --rem;
                            }
                            break;
                        }
                        w_cum += wp;
                    }
                    const Axis5& ur = ctx->u_can[ci.r_start + a];
                    const Axis5& uc = ctx->u_can[ci.c_start + b_found];
                    const auto& sr = ctx->s_can64[ci.r_start + a];
                    const auto& sc = ctx->s_can64[ci.c_start + b_found];
                    if (out_rc_ab) {
                        out_rc_ab[4 * ri + 0] = ci.r;
                        out_rc_ab[4 * ri + 1] = ci.c;
                        out_rc_ab[4 * ri + 2] = a;
                        out_rc_ab[4 * ri + 3] = b_found;
                    }
                    if (out_pop10) {
                        for (int k = 0; k < 5; ++k) {
                            out_pop10[10 * ri + k] = ur[k];
                            out_pop10[10 * ri + 5 + k] = uc[k];
                        }
                    }
                    if (out_spins10) {
                        for (int k = 0; k < 5; ++k) {
                            out_spins10[10 * ri + k] = sr[k];
                            out_spins10[10 * ri + 5 + k] = sc[k];
                        }
                    }
                    if (out_ext_d) {
                        out_ext_d[ri] = compute_ext_distance(ur, uc);
                    }
                    ++ri;
                }
            }
            cum += rp;
        }
        if (ri >= k_out) break;
    }
    return ri;
}

// Decode exact canonical (u_r[0..4], u_c[0..4]) from (r, c, a_local, b_local) for zero-trust auditing:
int wb_decode_rc_ab(const WBContext* ctx, int r, int c, int a, int b, uint8_t* out_pop10) {
    if (!ctx || !out_pop10) return -1;
    auto it = std::lower_bound(
        ctx->classes.begin(), ctx->classes.end(), std::make_pair(r, c),
        [](const ClassInfo& ci, const std::pair<int, int>& key) {
            return std::make_pair(ci.r, ci.c) < key;
        }
    );
    if (it == ctx->classes.end() || it->r != r || it->c != c) return -2;
    if (a < 0 || a >= it->nr || b < 0 || b >= it->nc) return -3;
    if (it->sym_mode == 1 && b < a) return -4;
    if (it->sym_mode == 2 && it->inv_phi[b] < a) return -5;
    const Axis5& ur = ctx->u_can[it->r_start + a];
    const Axis5& uc = ctx->u_can[it->c_start + b];
    for (int k = 0; k < 5; ++k) {
        out_pop10[k] = ur[k];
        out_pop10[5 + k] = uc[k];
    }
    return 0;
}

// Clear a specific canonical orbit (r, c, a_local, b_local) after Stage-B endgame closure:
int wb_mark_dead_batch(WBContext* ctx, int n_items, const int32_t* rc_ab) {
    if (!ctx || n_items <= 0) return 0;
    int cleared = 0;
    for (int i = 0; i < n_items; ++i) {
        int r = rc_ab[4 * i + 0];
        int c = rc_ab[4 * i + 1];
        int a = rc_ab[4 * i + 2];
        int b = rc_ab[4 * i + 3];
        // Binary search class (r, c):
        auto it = std::lower_bound(
            ctx->classes.begin(), ctx->classes.end(), std::make_pair(r, c),
            [](const ClassInfo& ci, const std::pair<int, int>& key) {
                return std::make_pair(ci.r, ci.c) < key;
            }
        );
        if (it == ctx->classes.end() || it->r != r || it->c != c) return -1;
        if (a < 0 || a >= it->nr || b < 0 || b >= it->nc) return -2;
        uint64_t* rptr = ctx->bits.data() + it->word_offset + static_cast<size_t>(a) * it->words_per_row;
        uint64_t mask = (1ULL << (b & 63));
        if (rptr[b >> 6] & mask) {
            rptr[b >> 6] &= ~mask;
            ctx->row_pop[it->row_offset + a] -= 1;
            ctx->total_alive -= 1;
            ++cleared;
        }
    }
    return cleared;
}

int wb_self_test() {
    WBContext* ctx = wb_create(0, nullptr, 0);
    if (!ctx) return -1;
    if (ctx->u_can.size() != 73810) { wb_destroy(ctx); return -2; }
    if (ctx->classes.size() != 132) { wb_destroy(ctx); return -3; }

    // 1. Exact G16 orbit-sum conservation across all 2,500 (r, c) pairs surviving area:
    uint64_t expected_full_pairs = 0;
    for (int r = 0; r <= N_SIDE; ++r) {
        for (int c = 0; c <= N_SIDE; ++c) {
            if (r * c >= TARGET_DEFAULT && (N_SIDE - r) * (N_SIDE - c) >= TARGET_DEFAULT) {
                expected_full_pairs += ctx->full_axis_count[r] * ctx->full_axis_count[c];
            }
        }
    }

    uint64_t reconstructed_full_pairs = 0;
    for (const auto& ci : ctx->classes) {
        uint64_t cls_mult_base = (ci.sym_mode == 0) ? 4ULL : 2ULL;
        for (int a = 0; a < ci.nr; ++a) {
            uint64_t mr = ctx->is_pal[ci.r_start + a] ? 1ULL : 2ULL;
            const uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(a) * ci.words_per_row;
            for (int wb = 0; wb < ci.words_per_row; ++wb) {
                for (uint64_t m = rptr[wb]; m != 0ULL; m &= (m - 1ULL)) {
                    int b = wb * 64 + __builtin_ctzll(m);
                    uint64_t mc = ctx->is_pal[ci.c_start + b] ? 1ULL : 2ULL;
                    uint64_t pair_mult = 1ULL;
                    if (ci.sym_mode == 1) {
                        pair_mult = (a == b) ? 1ULL : 2ULL;
                    } else if (ci.sym_mode == 2) {
                        pair_mult = (ci.inv_phi[b] == a) ? 1ULL : 2ULL;
                    }
                    reconstructed_full_pairs += cls_mult_base * pair_mult * mr * mc;
                }
            }
        }
    }
    if (reconstructed_full_pairs != expected_full_pairs) {
        wb_destroy(ctx);
        return -4;
    }

    // 2. Positive control: 349-queen board's H5 profile in (26, 25) -> canonical (23, 24) MUST be alive
    //    both before AND after RankCharge!
    //    349-board has 23 White rows (y < 23 -> 26 Black rows: u_r = (0, 0, 6, 10, 10))
    //    and 24 White cols (x < 12 or 25 <= x < 37 -> 25 Black cols: u_c = (0, 8, 5, 2, 10)).
    //    Color-swapped to canonical (23, 24): u_r' = (10, 10, 3, 0, 0) -> rev = (0, 0, 3, 10, 10);
    //    u_c' = (10, 2, 4, 8, 0) -> min(u_c', rev) = (0, 8, 4, 2, 10).
    wb_apply_rank_charge(ctx);
    Axis5 ur_349{0, 0, 3, 10, 10};
    Axis5 uc_349{0, 8, 4, 2, 10};
    bool found_349 = false;
    for (const auto& ci : ctx->classes) {
        if (ci.r == 23 && ci.c == 24) {
            const Axis5* rb = ctx->u_can.data() + ci.r_start;
            const Axis5* cb = ctx->u_can.data() + ci.c_start;
            int a = static_cast<int>(std::lower_bound(rb, rb + ci.nr, ur_349) - rb);
            int b = static_cast<int>(std::lower_bound(cb, cb + ci.nc, uc_349) - cb);
            if (a < ci.nr && rb[a] == ur_349 && b < ci.nc && cb[b] == uc_349) {
                const uint64_t* rptr = ctx->bits.data() + ci.word_offset + static_cast<size_t>(a) * ci.words_per_row;
                found_349 = ((rptr[b >> 6] >> (b & 63)) & 1ULL) != 0ULL;
            }
        }
    }
    wb_destroy(ctx);
    if (!found_349) return -5;

    // 3. Also check 119-class mode has exact 119 classes:
    WBContext* ctx119 = wb_create(1, nullptr, 0);
    if (!ctx119 || ctx119->classes.size() != 119) {
        wb_destroy(ctx119);
        return -6;
    }
    wb_destroy(ctx119);
    return 0;
}

}  // extern "C"
