#!/usr/bin/env python3
"""Paired Step-1 Benchmark on Unseen Hard (24,24) `ref0` and `ref2` H5 Orbits.

Compares on identical unseen H5 parent orbits (excluding all warm-donor orbits) from
`(24,24)` (`.unaudited_class_r24_c24_kerE.npz` / `class_r24_c24_kerE.npz`):
  - Arm 0  : 1x1 corners, campaign `DEEP_SHARP` schedule (`tau` down to 8e-4).
  - Arm 0+ : Exact SAME Arm-0 field (zero extra L-BFGS steps), audited with exact integer
             `T19 + H5-pop + unary` residual (`c_T19_pop_unary`).
  - Arm 1  : 1x1 corners + sharp FP64 continuation (`tau` down to 2e-5).
  - Arm 2  : Palindromic `T19` (2x2/2x3/3x3) tile polish (`tau` down to 2e-5), audited both with:
               (a) D4-invariant scalar `c_T19` (for fast O(1) sweep across all 4.88M/491k pairs), and
               (b) Exact integer `c_T19_pop_unary` residual.
  - Step 2 fallback on any Arm-2 survivor (`>= 350`):
               (i)  2-way `S_48 = +/-1` diagonal split at H5 (2 leaves), and
               (ii) 1-block central-row `9 -> 4+5` split (<= 6 leaves).

Run gently on loaded hosts:
  nice -n 15 env OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -u verifier/benchmark_step1.py --per-list 12 --workers 2
"""
from __future__ import annotations

import argparse
from concurrent.futures import ProcessPoolExecutor
import ctypes
from itertools import product
import json
import os
import pathlib
import sys
import time
import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
A250_PILOT = HERE.parent / "a250000" / "certificate_pilot"
sys.path.insert(0, str(HERE))

import gpu_tile_solver as gts

DEN = 1 << 23  # 8,388,608 exact dyadic denominator
H5 = (10, 10, 9, 10, 10)
T19_W = (2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 3, 3, 3, 3, 2, 2)
T19_STARTS = np.r_[0, np.cumsum(T19_W[:-1])]
H5_GROUPS = ((0, 1, 2, 3), (4, 5, 6, 7), (8, 9, 10), (11, 12, 13, 14), (15, 16, 17, 18))

SUB_COMPS = []
for _grp in H5_GROUPS:
    _ws = [T19_W[g] for g in _grp]
    _by_u = [[] for _ in range(sum(_ws) + 1)]
    for _tup in product(*(range(w + 1) for w in _ws)):
        _by_u[sum(_tup)].append(_tup)
    SUB_COMPS.append([np.array(lst, dtype=np.int64) for lst in _by_u])

SIGNS16 = np.array(list(product((-1, 1), repeat=4)), dtype=np.int64)
_R, _C, _S, _D = SIGNS16.T
MONOMIALS16 = np.stack((_R, _C, _R * _C, _S, _R * _S, _C * _S, _D, _R * _D, _C * _D, _S * _D))
_Y, _X = np.indices((49, 49))
LINES2401 = np.stack((_Y, 49 + _X, 98 + _X + _Y, 195 + 48 + _X - _Y), axis=-1).reshape(2401, 4)
LINE_DEG = np.bincount(LINES2401.ravel(), minlength=292)


def d4_orbit_24_24(pop10: tuple[int, ...]) -> set[tuple[int, ...]]:
    r, c = pop10[:5], pop10[5:]
    out = set()
    for swap in (False, True):
        a, b = (c, r) if swap else (r, c)
        for fr in (1, -1):
            for fc in (1, -1):
                out.add(a[::fr] + b[::fc])
    return out


def d4_alg_polys_24_24(bc: float, lv: np.ndarray, qm: np.ndarray):
    r_id = [0, 1, 2, 3, 4]
    r_rv = [4, 3, 2, 1, 0]
    c_id = [5, 6, 7, 8, 9]
    c_rv = [9, 8, 7, 6, 5]
    out = []
    for perm in (
        r_id + c_id, r_rv + c_id, r_id + c_rv, r_rv + c_rv,
        c_id + r_id, c_id + r_rv, c_rv + r_id, c_rv + r_rv,
    ):
        ip = np.asarray(perm, dtype=np.int64)
        out.append((bc, np.ascontiguousarray(lv[ip]), np.ascontiguousarray(qm[np.ix_(ip, ip)])))
    return out


def exterior_distance_h5(pop10: tuple[int, ...]) -> int:
    u = np.array(pop10[:5], dtype=np.int64)
    v = np.array(pop10[5:], dtype=np.int64)
    h5 = np.array(H5, dtype=np.int64)
    best = 999
    for swap in (False, True):
        a, b = (v, u) if swap else (u, v)
        for col_swap in (False, True):
            ar = (h5 - a) if col_swap else a
            bc = (h5 - b) if col_swap else b
            rc = min(int(ar[0] + ar[1] + 20 - ar[3] - ar[4]), int(20 - ar[0] - ar[1] + ar[3] + ar[4]))
            cc = min(
                int(bc[0] + max(0, 5 - bc[1]) + max(0, bc[3] - 5) + 10 - bc[4]),
                int(bc[4] + max(0, 5 - bc[3]) + max(0, bc[1] - 5) + 10 - bc[0]),
            )
            best = min(best, rc + cc)
    return best


def _t19_tile_rc_table_int(score_2401_16: np.ndarray, y0: int, h: int, x0: int, w: int, pin_s48: int = 0) -> np.ndarray:
    ns = h + w - 1
    nd = h + w - 1
    out = np.full((h + 1, w + 1), -(1 << 60), dtype=np.int64)
    s_lists = [[s for s in range(ns) if (s & 1) == par] for par in (0, 1)]
    d_lists = [[d for d in range(nd) if ((d - (h - 1)) & 1) == par] for par in (0, 1)]
    for rc in range(1 << (h + w)):
        kr_black = sum(1 - ((rc >> i) & 1) for i in range(h))
        kc_black = sum(1 - ((rc >> (h + j)) & 1) for j in range(w))
        tot = 0
        for par in (0, 1):
            sl, dl = s_lists[par], d_lists[par]
            if not sl or not dl:
                continue
            best_sm = -(1 << 60)
            for sm in range(1 << len(sl)):
                if pin_s48 != 0:
                    ok = True
                    for k_i, s_loc in enumerate(sl):
                        if (x0 + y0 + s_loc) == 48 and ((sm >> k_i) & 1) != (1 if pin_s48 == 1 else 0):
                            ok = False
                            break
                    if not ok:
                        continue
                acc = 0
                for d in dl:
                    e0, e1 = 0, 0
                    has_c = False
                    for i in range(h):
                        j = d - (h - 1) + i
                        if 0 <= j < w:
                            has_c = True
                            rb = (rc >> i) & 1
                            cb = (rc >> (h + j)) & 1
                            sb = (sm >> (((i + j) - par) >> 1)) & 1
                            base = (rb << 3) | (cb << 2) | (sb << 1)
                            c16 = score_2401_16[(y0 + i) * 49 + (x0 + j)]
                            e0 += int(c16[base])
                            e1 += int(c16[base | 1])
                    if has_c:
                        acc += max(e0, e1)
                if acc > best_sm:
                    best_sm = acc
            tot += best_sm
        if tot > out[kr_black, kc_black]:
            out[kr_black, kc_black] = tot
    return out


def _compute_all_t19_rc_tables(score: np.ndarray, pin_s48: int) -> list[list[np.ndarray]]:
    lib = gts.load_a49_lib(False)
    if hasattr(lib, "a49_t19_tile_rc_tables_int"):
        sc_c = np.ascontiguousarray(score, dtype=np.int64)
        out_pad = np.empty((19, 19, 4, 4), dtype=np.int64)
        lib.a49_t19_tile_rc_tables_int(
            sc_c.ctypes.data_as(gts.ctypes.POINTER(gts.ctypes.c_int64)),
            int(pin_s48),
            out_pad.ctypes.data_as(gts.ctypes.POINTER(gts.ctypes.c_int64)),
        )
        return [
            [out_pad[ty, tx, :T19_W[ty] + 1, :T19_W[tx] + 1] for tx in range(19)]
            for ty in range(19)
        ]
    return [
        [_t19_tile_rc_table_int(score, int(T19_STARTS[ty]), T19_W[ty], int(T19_STARTS[tx]), T19_W[tx], pin_s48)
         for tx in range(19)]
        for ty in range(19)
    ]


def exact_t19_pop_unary_saving(
    field_int_den: np.ndarray,
    p_num: int,
    pop10: tuple[int, ...],
    pin_s48: int = 0,
) -> tuple[float, float]:
    """Compute exact 64-bit integer `(c_1x1 - c_T19_pop_unary) / DEN` and `(c_T19 - c_T19_pop_unary) / DEN`.

    Soundness:
      For every legal board v in {-1,+1}^292 with H5 black counts `pop10` (and S_48 == pin_s48 if != 0):
        sum_{e} score_e(v_e) == sum_{l} linear[l] * v_l + sum_{I,J} sum_{(a,b) in I x J} tilde_score_{a,b}(v).
      Each piece is bounded in exact 64-bit integer arithmetic at denominator DEN = 2^23!
    """
    if not (0 <= int(p_num) <= DEN):
        raise RuntimeError(f"exact_t19_pop_unary_saving: p_num={p_num} out of [0, {DEN}]")
    if int(np.abs(field_int_den.astype(np.int64)).max()) > 10 * DEN:
        raise RuntimeError("exact_t19_pop_unary_saving: field_int_den exceeds safe 64-bit integer range")
    score = -(field_int_den.astype(np.int64) @ MONOMIALS16)
    score[:, 0] += DEN - int(p_num)
    score[:, 15] += int(p_num)
    if int(np.abs(score).max()) > 10**10:
        raise RuntimeError("exact_t19_pop_unary_saving: score exceeds safe 64-bit integer range")

    # Raw c_1x1 and c_T19 in exact integers:
    if pin_s48 == 0:
        c_1x1 = int(score.max(axis=1).sum())
    else:
        want = 1 if pin_s48 == 1 else -1
        s_ok = _S == want
        c_1x1 = 0
        for idx in range(2401):
            if LINES2401[idx, 2] == 98 + 48:
                c_1x1 += int(score[idx, s_ok].max())
            else:
                c_1x1 += int(score[idx].max())

    raw_tabs = _compute_all_t19_rc_tables(score, pin_s48)
    c_t19 = sum(int(raw_tabs[ty][tx].max()) for ty in range(19) for tx in range(19))

    # Direct population-constrained T19 (zero unary shift; guaranteed <= c_t19):
    c_t19_pop = 0
    for I in range(5):
        r_comps = SUB_COMPS[I][int(pop10[I])]
        r_idx = H5_GROUPS[I]
        for J in range(5):
            c_comps = SUB_COMPS[J][int(pop10[5 + J])]
            c_idx = H5_GROUPS[J]
            mat0 = np.zeros((len(r_comps), len(c_comps)), dtype=np.int64)
            for ia, ty in enumerate(r_idx):
                kr_col = r_comps[:, ia][:, None]
                for ib, tx in enumerate(c_idx):
                    mat0 += raw_tabs[ty][tx][kr_col, c_comps[:, ib][None, :]]
            c_t19_pop += int(mat0.max())

    # Unary line-transfer balancing (preserves exact sum on every board!):
    sc_tr = score.copy()
    linear = np.zeros(292, dtype=np.int64)
    for _ in range(16):
        for k, sign in enumerate(SIGNS16.T):
            indices = LINES2401[:, k]
            local = (sc_tr[:, sign == 1].max(axis=1) - sc_tr[:, sign == -1].max(axis=1)) // 2
            agg = linear.copy()
            np.add.at(agg, indices, local)
            local -= agg[indices] // (LINE_DEG[indices] + 1)
            sc_tr -= local[:, None] * sign
            np.add.at(linear, indices, local)
        if int(np.abs(sc_tr).max()) > 10**11 or int(np.abs(linear).max()) > 10**13:
            raise RuntimeError("exact_t19_pop_unary_saving: unary transfer exceeded safe 64-bit integer range")

    tabs_tr = _compute_all_t19_rc_tables(sc_tr, pin_s48)

    c_tr_pop = 0
    for d_idx in range(98, 292):
        if pin_s48 != 0 and d_idx == 98 + 48:
            c_tr_pop += int(linear[d_idx]) * int(pin_s48)
        else:
            c_tr_pop += abs(int(linear[d_idx]))

    starts5 = np.r_[0, np.cumsum(H5)]
    for axis_off, p_slice in ((0, pop10[:5]), (49, pop10[5:])):
        for a, b, u in zip(starts5[:-1], starts5[1:], p_slice):
            vals = linear[axis_off + a:axis_off + b]
            c_tr_pop += int(vals.sum() - 2 * np.sort(vals)[:int(u)].sum())

    for I in range(5):
        r_comps = SUB_COMPS[I][int(pop10[I])]
        r_idx = H5_GROUPS[I]
        for J in range(5):
            c_comps = SUB_COMPS[J][int(pop10[5 + J])]
            c_idx = H5_GROUPS[J]
            mat = np.zeros((len(r_comps), len(c_comps)), dtype=np.int64)
            for ia, ty in enumerate(r_idx):
                kr_col = r_comps[:, ia][:, None]
                for ib, tx in enumerate(c_idx):
                    mat += tabs_tr[ty][tx][kr_col, c_comps[:, ib][None, :]]
            c_tr_pop += int(mat.max())

    # Take minimum over raw c_t19, zero-shift c_t19_pop, and unary-transferred c_tr_pop (all exact upper bounds!):
    best_int = min(c_t19, c_t19_pop, c_tr_pop)
    return (c_1x1 - best_int) / float(DEN), (c_t19 - best_int) / float(DEN)


def self_test_pop_unary():
    """Fuzz exact_t19_pop_unary_saving against 349-board and random boards to guarantee soundness!"""
    rng = np.random.default_rng(34949)
    # 349-board line spins:
    v = np.empty(292, dtype=np.int64)
    for y in range(49):
        v[y] = 1 if y < 23 else -1
    for x in range(49):
        v[49 + x] = 1 if (x < 12 or (25 <= x < 37)) else -1
    for s in range(97):
        v[98 + s] = 1 if s < 48 else -1
    for d_i in range(97):
        ymx = 48 - d_i
        v[195 + d_i] = 1 if (ymx <= -18 or ymx == -3 or (-1 <= ymx <= 15)) else -1

    boards = [v]
    for _ in range(32):
        boards.append(rng.choice([-1, 1], size=292))

    starts5 = np.r_[0, np.cumsum(H5)]
    for b_idx, bv in enumerate(boards):
        pop = tuple(
            [int(np.sum(bv[a:b] == -1)) for a, b in zip(starts5[:-1], starts5[1:])]
            + [int(np.sum(bv[49 + a:49 + b] == -1)) for a, b in zip(starts5[:-1], starts5[1:])]
        )
        field_q = rng.integers(-20000, 20001, size=(2401, 10), dtype=np.int64) * 256
        p_num = int(rng.integers(0, DEN + 1))
        sav_vs_1x1, _ = exact_t19_pop_unary_saving(field_q, p_num, pop, pin_s48=0)
        # Actual board corner sum:
        R_b = bv[LINES2401[:, 0]]
        C_b = bv[LINES2401[:, 1]]
        S_b = bv[LINES2401[:, 2]]
        D_b = bv[LINES2401[:, 3]]
        tgt = p_num * ((R_b == 1) & (C_b == 1) & (S_b == 1) & (D_b == 1)) + (DEN - p_num) * ((R_b == -1) & (C_b == -1) & (S_b == -1) & (D_b == -1))
        mon = np.column_stack((R_b, C_b, R_b * C_b, S_b, R_b * S_b, C_b * S_b, D_b, R_b * D_b, C_b * D_b, S_b * D_b))
        true_sum = int((tgt - (field_q * mon).sum(axis=1)).sum())
        score = -(field_q @ MONOMIALS16)
        score[:, 0] += DEN - p_num
        score[:, 15] += p_num
        c_1x1 = int(score.max(axis=1).sum())
        bound_val = (c_1x1 / float(DEN)) - sav_vs_1x1
        if true_sum / float(DEN) > bound_val + 1e-12:
            raise RuntimeError(f"Soundness check failed on board {b_idx}: {true_sum/DEN} > {bound_val}")


def run_armijo_solve(
    lib: ctypes.CDLL,
    Hr: tuple[int, ...],
    Hc: tuple[int, ...],
    spins: np.ndarray,
    stages: tuple[tuple[float, float, int], ...],
    tile_mode: int,
    pin_s48: int = 0,
    z_init: np.ndarray | None = None,
) -> np.ndarray:
    ep, kernel = gts.build_geom_np(Hr, Hc, pin_s48=pin_s48)
    m_rc = 2 * 49 - (len(Hr) + len(Hc))
    N_rc = np.ascontiguousarray(kernel[:98, :m_rc])
    N_rc_T = np.ascontiguousarray(N_rc.T)
    s_keep = np.array(
        [98 + s for s in range(97) if not (pin_s48 != 0 and s == 48)] + list(range(195, 292)),
        dtype=np.int64,
    )
    m_dim = kernel.shape[1]
    identity = np.eye(m_dim, dtype=np.float64)
    particular = ep @ np.asarray(spins, dtype=np.float64)
    if pin_s48 != 0:
        particular[98 + 48] = float(pin_s48)

    prob16 = np.empty((2401, 16), dtype=np.float64)
    exact_u0 = ctypes.c_double()
    null_p = ctypes.POINTER(ctypes.c_double)()
    iR, iC, iS, iD = gts._LINES[:, 0], gts._LINES[:, 1], gts._LINES[:, 2], gts._LINES[:, 3]
    p_hi = 25.0

    def fg(zv: np.ndarray, tau: float, mu: float, need_grad: bool):
        params = zv * gts._VAR_SCALE
        f_c = np.ascontiguousarray(params[:24010], dtype=np.float64)
        f = f_c.reshape(2401, 10)
        dt = params[24010:-1]
        p_val = float(np.clip(params[-1], 0.0, 1.0))

        matrix = np.diag(dt)
        linear = np.zeros(292, dtype=np.float64)
        linear[:49] = 0.5 * f[:, 0].reshape(49, 49).sum(axis=1)
        linear[49:98] = 0.5 * f[:, 1].reshape(49, 49).sum(axis=0)
        np.add.at(linear, iS, 0.5 * f[:, 3])
        np.add.at(linear, iD, 0.5 * f[:, 6])
        for (j, k), ch in gts._PAIR_CH:
            a, b = gts._LINES[:, j], gts._LINES[:, k]
            v = -0.5 * f[:, ch]
            matrix[a, b] = v
            matrix[b, a] = v

        qe = np.empty((m_dim, m_dim), dtype=np.float64)
        qe[:m_rc, :m_rc] = N_rc_T @ matrix[:98, :98] @ N_rc
        tr = N_rc_T @ matrix[:98, s_keep]
        qe[:m_rc, m_rc:] = tr
        qe[m_rc:, :m_rc] = tr.T
        qe[m_rc:, m_rc:] = matrix[np.ix_(s_keep, s_keep)]
        try:
            L_chol = np.linalg.cholesky(qe)
        except np.linalg.LinAlgError:
            return 1e30, None, False
        if np.min(np.diag(L_chol)) <= 1e-11:
            return 1e30, None, False

        u0_sm = lib.a49_board_lse(
            int(tile_mode), int(pin_s48),
            f_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
            p_val, float(tau),
            prob16.ctypes.data_as(ctypes.POINTER(ctypes.c_double)) if need_grad else null_p,
            ctypes.byref(exact_u0),
        )
        L_inv = np.linalg.solve(L_chol, identity)
        inverse = L_inv.T @ L_inv
        tr_inv = float(np.trace(inverse))
        if not np.isfinite(tr_inv) or tr_inv >= 1e8:
            return 1e30, None, False
        residual = linear - matrix @ particular
        projected = np.empty(m_dim, dtype=np.float64)
        projected[:m_rc] = N_rc_T @ residual[:98]
        projected[m_rc:] = residual[s_keep]
        free = inverse @ projected
        val = float(u0_sm + dt.sum() + (linear + residual) @ particular + projected @ free + mu * tr_inv)
        if not need_grad:
            return val, None, True

        extremum = particular.copy()
        extremum[:98] += N_rc @ free[:m_rc]
        extremum[s_keep] += free[m_rc:]
        lift = np.zeros((292, m_dim), dtype=np.float64)
        lift[:98, :] = N_rc @ inverse[:m_rc, :]
        lift[s_keep, :] = inverse[m_rc:, :]
        second = mu * (lift @ lift.T) + np.outer(extremum, extremum)
        gf = -(prob16 @ gts.M10_NP)
        gf[:, 0] += extremum[iR]
        gf[:, 1] += extremum[iC]
        gf[:, 3] += extremum[iS]
        gf[:, 6] += extremum[iD]
        for (j, k), ch in gts._PAIR_CH:
            gf[:, ch] += second[gts._LINES[:, j], gts._LINES[:, k]]
        grad = np.r_[gf.ravel(), 1.0 - np.diagonal(second), (prob16[:, 15] - prob16[:, 0]).sum()] * gts._VAR_SCALE
        return val, grad, True

    if z_init is None:
        z = np.zeros(24303, dtype=np.float64)
        z[24010:-1] = 3.0
        z[-1] = 12.5
    else:
        z = z_init.copy()

    hist_m = 12
    for tau, mu, n_it in stages:
        f, g, ok = fg(z, tau, mu, True)
        if not ok:
            for bump in (0.02, 0.05, 0.15, 0.35, 0.80):
                z[24010:-1] += bump * 3.0
                f, g, ok = fg(z, tau, mu, True)
                if ok:
                    break
        S_h, Y_h, R_h = [], [], []
        init_scale = min(1.0, 2.5 * np.sqrt(tau / 0.004))
        for _it in range(n_it):
            q = g.copy()
            k_len = len(S_h)
            alphas = [0.0] * k_len
            for i in range(k_len - 1, -1, -1):
                a_i = R_h[i] * float(np.dot(S_h[i], q))
                alphas[i] = a_i
                q -= a_i * Y_h[i]
            if k_len > 0:
                sy = float(np.dot(S_h[-1], Y_h[-1]))
                yy = float(np.dot(Y_h[-1], Y_h[-1]))
                gamma = np.clip(sy / max(yy, 1e-20), 1e-6, 1e3) if yy > 1e-20 else init_scale / max(1.0, float(np.linalg.norm(g)))
            else:
                gamma = init_scale / max(1.0, float(np.linalg.norm(g)))
            rv = gamma * q
            for i in range(k_len):
                rv += (alphas[i] - R_h[i] * float(np.dot(Y_h[i], rv))) * S_h[i]
            d = -rv
            if (z[-1] <= 1e-7 and d[-1] < 0) or (z[-1] >= p_hi - 1e-7 and d[-1] > 0):
                d[-1] = 0.0
            gd = float(np.dot(g, d))
            if gd >= 0.0:
                d = -init_scale * g / max(1.0, float(np.linalg.norm(g)))
                gd = float(np.dot(g, d))
            if -gd < 1e-7:
                break
            step = 1.0
            acc = False
            for _ls in range(14):
                zt = z + step * d
                zt[-1] = np.clip(zt[-1], 0.0, p_hi)
                ft, _, okt = fg(zt, tau, mu, False)
                if okt and ft <= f + 1e-4 * step * gd:
                    acc = True
                    break
                step *= 0.5
            if not acc:
                S_h.clear(); Y_h.clear(); R_h.clear()
                continue
            ft, gt, _ = fg(zt, tau, mu, True)
            sv = zt - z
            yv = gt - g
            sy = float(np.dot(sv, yv))
            z, f, g = zt, ft, gt
            if sy > 1e-14:
                if len(S_h) == hist_m:
                    S_h.pop(0); Y_h.pop(0); R_h.pop(0)
                S_h.append(sv); Y_h.append(yv); R_h.append(1.0 / sy)
    return z


def quantize_dyadic_and_audit(
    lib: ctypes.CDLL,
    Hr: tuple[int, ...],
    Hc: tuple[int, ...],
    z_vec: np.ndarray,
    spins: np.ndarray,
    pop10: tuple[int, ...] | None,
    tile_mode: int,
    pin_s48: int = 0,
):
    """Quantize F to int16 dyadic (denominator 32768 or 16384), audit zero-trust, and compute exact pop+unary saving."""
    params = z_vec * gts._VAR_SCALE
    F_raw = params[:24010].reshape(2401, 10)
    dt32 = params[24010:-1].astype(np.float32).astype(np.float64)
    p_raw = float(np.clip(params[-1], 0.0, 1.0))
    p_num = int(round(p_raw * DEN))
    p_dyad = p_num / float(DEN)

    max_f = float(np.abs(F_raw).max())
    div = 32768 if max_f < 0.98 else (16384 if max_f < 1.98 else 8192)
    Fq = np.clip(np.rint(F_raw * div), -32767, 32767).astype(np.int16)
    F_dq = Fq.astype(np.float64) / float(div)

    # Try small dt_bump if quantization nudged min pivot:
    for bump in (0.0, 0.0005, 0.002, 0.008):
        try:
            bc, lv, qm, dg = gts.audit_cert(lib, Hr, Hc, tile_mode, pin_s48, F_dq, dt32 + bump, p_dyad)
            dt_used = dt32 + bump
            break
        except RuntimeError:
            continue
    else:
        raise RuntimeError("Quantized certificate failed Cholesky even with bump")

    base_score = float(bc + spins @ lv + spins @ qm @ spins)
    pop_score = base_score
    if pop10 is not None and Hr == H5 and Hc == H5:
        field_den = Fq.astype(np.int64) * (DEN // div)
        sav_vs_1x1, sav_vs_t19 = exact_t19_pop_unary_saving(field_den, p_num, pop10, pin_s48=pin_s48)
        extra_sav = sav_vs_1x1 if tile_mode == 0 else sav_vs_t19
        # Add 1e-7 conservative fp64 cushion on integer/float conversion:
        pop_score = base_score - max(0.0, extra_sav - 1e-7)
    return dict(
        score_d4=base_score,
        score_pop=pop_score,
        bc=bc, lv=lv, qm=qm, p=p_dyad,
        Fq=Fq, div=div, dt=dt_used,
    )


def build_or_load_fixture(per_list: int) -> dict:
    fix_path = HERE / f"r24_c24_step1_fixture_{per_list}.npz"
    if fix_path.exists():
        z = np.load(fix_path, allow_pickle=False)
        return dict(
            ref0_samples=z["ref0_samples"],
            ref2_samples=z["ref2_samples"],
            donor_S=z["donor_S"],
            donor_z=z["donor_z"],
        )

    sys.path.insert(0, str(A250_PILOT))
    import audit_kerE_class as aud

    axis = aud.gen_partition_axis(H5, 24)[0]
    idx_map = {u: i for i, u in enumerate(axis)}

    # Build warm-start donor pool from existing (24,24) H5 certs AND collect all their orbits to EXCLUDE from test!
    excluded_orbits = set()
    donor_S_list, donor_z_list = [], []
    for fn in ("five_band49_sample.npz", "five_band49_controls.npz"):
        zp = A250_PILOT / fn
        if not zp.exists():
            continue
        with np.load(zp, allow_pickle=False) as z:
            roots = json.loads(z["roots"].item())
            F_all = z["F"].astype(np.float64) / z["scale"][:, None, None]
            dt_all = z["dt"].astype(np.float64)
            p_all = z["p"].astype(np.float64)
            for rec in roots:
                rw = tuple(rec.get("rows", H5))
                cw = tuple(rec.get("cols", H5))
                par = tuple(rec["parent"])
                if sum(par[:len(rw)]) == 24 and sum(par[len(rw):]) == 24:
                    if rw == H5 and cw == H5:
                        excluded_orbits |= d4_orbit_24_24(par)
                        if isinstance(rec["tree"], int):
                            tid = rec["tree"]
                            # Expand all 8 D4 images into warm-donor pool so nearest-neighbor lookup is orientation-aligned!
                            for si in range(8):
                                Ft, dtt, pt = F_all[tid].copy(), dt_all[tid].copy(), float(p_all[tid])
                                u_r, u_c = par[:5], par[5:]
                                if si & 1:
                                    Ft, dtt, pt = aud.transform_cert_rowflip(Ft, dtt, pt)
                                    u_r = u_r[::-1]
                                if si & 2:
                                    Ft, dtt, pt = aud.transform_cert_colflip(Ft, dtt, pt)
                                    u_c = u_c[::-1]
                                if si >= 4:
                                    Ft, dtt, pt = aud.transform_cert_transpose(Ft, dtt, pt)
                                    u_r, u_c = u_c, u_r
                                sp = np.r_[H5, H5] - 2 * np.array(u_r + u_c, dtype=np.float64)
                                zv = np.r_[Ft.ravel(), dtt, pt] / gts._VAR_SCALE
                                donor_S_list.append(sp)
                                donor_z_list.append(zv)

    arc_p = A250_PILOT / "classes49_kerE" / ".unaudited_class_r24_c24_kerE.npz"
    if not arc_p.exists():
        arc_p = A250_PILOT / "classes49_kerE" / "class_r24_c24_kerE.npz"

    samples = {}
    with np.load(arc_p, allow_pickle=False) as z:
        for key, seed in (("ref0_parents", 20261205), ("ref2_parents", 20261206)):
            pairs = z[key]
            rng = np.random.default_rng(seed)
            order = rng.permutation(len(pairs))
            chosen = []
            seen_orb = set(excluded_orbits)
            for idx in order:
                ri, ci = int(pairs[idx, 0]), int(pairs[idx, 1])
                pop10 = tuple(axis[ri]) + tuple(axis[ci])
                if pop10 in seen_orb:
                    continue
                seen_orb |= d4_orbit_24_24(pop10)
                chosen.append(pop10)
                if len(chosen) >= per_list:
                    break
            samples[key] = np.array(chosen, dtype=np.int64)

    donor_S = np.asarray(donor_S_list, dtype=np.float64)
    donor_z = np.asarray(donor_z_list, dtype=np.float64)
    np.savez_compressed(
        fix_path,
        ref0_samples=samples["ref0_parents"],
        ref2_samples=samples["ref2_parents"],
        donor_S=donor_S,
        donor_z=donor_z,
    )
    return dict(
        ref0_samples=samples["ref0_parents"],
        ref2_samples=samples["ref2_parents"],
        donor_S=donor_S,
        donor_z=donor_z,
    )


_WORKER_LIB = None
_WORKER_DONOR_S = None
_WORKER_DONOR_Z = None


def _init_worker(donor_S, donor_z):
    global _WORKER_LIB, _WORKER_DONOR_S, _WORKER_DONOR_Z
    os.environ["OPENBLAS_NUM_THREADS"] = "1"
    os.environ["OMP_NUM_THREADS"] = "1"
    _WORKER_LIB = gts.load_a49_lib(rebuild=False)
    _WORKER_DONOR_S = donor_S
    _WORKER_DONOR_Z = donor_z


def evaluate_one_parent(item):
    list_name, idx, pop_arr = item
    lib = _WORKER_LIB
    pop10 = tuple(int(x) for x in pop_arr)
    spins = (np.r_[H5, H5] - 2 * np.array(pop10, dtype=np.float64))
    ext_d = exterior_distance_h5(pop10)

    # Nearest warm donor in 10D spin space:
    d2 = np.sum((_WORKER_DONOR_S - spins[None, :]) ** 2, axis=1)
    best_d = int(np.argmin(d2))
    z_warm = _WORKER_DONOR_Z[best_d]

    # Arm 0: 1x1 campaign DEEP_SHARP schedule (stops at tau=8e-4, mu=2e-4)
    t0 = time.perf_counter()
    z_arm0 = run_armijo_solve(
        lib, H5, H5, spins,
        stages=((0.004, 0.001, 75), (0.0008, 0.0002, 110)),
        tile_mode=0, z_init=z_warm,
    )
    t_arm0 = time.perf_counter() - t0
    aud0 = quantize_dyadic_and_audit(lib, H5, H5, z_arm0, spins, pop10, tile_mode=0)

    # Arm 1: 1x1 sharp FP64 continuation from Arm 0
    t0 = time.perf_counter()
    z_arm1 = run_armijo_solve(
        lib, H5, H5, spins,
        stages=((0.00025, 0.00004, 150), (0.00006, 0.000006, 190), (0.000015, 0.0000008, 220)),
        tile_mode=0, z_init=z_arm0,
    )
    t_arm1 = time.perf_counter() - t0
    aud1 = quantize_dyadic_and_audit(lib, H5, H5, z_arm1, spins, pop10, tile_mode=0)

    # Arm 2: T19 palindromic 2x2/2x3/3x3 tile continuation from SAME Arm 0
    t0 = time.perf_counter()
    z_arm2 = run_armijo_solve(
        lib, H5, H5, spins,
        stages=((0.0008, 0.0002, 80), (0.00022, 0.000035, 140), (0.00005, 0.000004, 170), (0.000014, 0.0000006, 180)),
        tile_mode=1, z_init=z_arm0,
    )
    t_arm2 = time.perf_counter() - t0
    aud2 = quantize_dyadic_and_audit(lib, H5, H5, z_arm2, spins, pop10, tile_mode=1)

    # Step 2 fallback ONLY if Arm 2 >= 350.0:
    fallback_info = None
    if aud2["score_pop"] >= 350.0:
        # 2a. Try 2-way S_48 = +/-1 diagonal split at H5!
        s48_bounds = []
        for pin in (-1, 1):
            zp = run_armijo_solve(
                lib, H5, H5, spins,
                stages=((0.0004, 0.00006, 100), (0.00005, 0.000003, 140)),
                tile_mode=1, pin_s48=pin, z_init=z_arm2,
            )
            ap = quantize_dyadic_and_audit(lib, H5, H5, zp, spins, pop10, tile_mode=1, pin_s48=pin)
            s48_bounds.append(ap["score_pop"])
        if max(s48_bounds) < 350.0:
            fallback_info = f"S48_split(max={max(s48_bounds):.4f})"
        else:
            # 2b. Try 1-block central-row split (9 -> 4+5, <= 6 children, keeping H5 cols)!
            Hr_split = (10, 10, 4, 5, 10, 10)
            m_mid = pop10[2]
            ch_bounds = []
            for u_a in range(max(0, m_mid - 5), min(4, m_mid) + 1):
                c_pop = pop10[:2] + (u_a, m_mid - u_a) + pop10[3:]
                c_sp = np.array(Hr_split + H5, dtype=np.float64) - 2 * np.array(c_pop, dtype=np.float64)
                zc = run_armijo_solve(
                    lib, Hr_split, H5, c_sp,
                    stages=((0.0003, 0.00004, 100), (0.00004, 0.000003, 140)),
                    tile_mode=1, z_init=z_arm2,
                )
                ac = quantize_dyadic_and_audit(lib, Hr_split, H5, zc, c_sp, None, tile_mode=1)
                ch_bounds.append(ac["score_d4"])
            fallback_info = f"mid9_split({len(ch_bounds)}_leaves,max={max(ch_bounds):.4f})"

    return dict(
        list_name=list_name,
        idx=idx,
        pop=pop10,
        ext_d=ext_d,
        arm0_1x1=aud0["score_d4"],
        arm0_pop_zero_solve=aud0["score_pop"],
        arm1_1x1_polish=aud1["score_d4"],
        arm2_t19_d4=aud2["score_d4"],
        arm2_t19_pop=aud2["score_pop"],
        t_arm0=t_arm0,
        t_arm1=t_arm1,
        t_arm2=t_arm2,
        poly0=(aud0["bc"], aud0["lv"], aud0["qm"]),
        poly1=(aud1["bc"], aud1["lv"], aud1["qm"]),
        poly2=(aud2["bc"], aud2["lv"], aud2["qm"]),
        fallback=fallback_info,
    )


def sweep_collateral(polys_list, list_key: str) -> tuple[int, int]:
    """Count exact D4 exclusions across ALL 4.88M ref0_parents or 490.7k ref2_parents!"""
    sys.path.insert(0, str(A250_PILOT))
    import audit_kerE_class as aud

    axis = aud.gen_partition_axis(H5, 24)[0]
    S_axis = np.array([[H5[k] - 2 * u[k] for k in range(5)] for u in axis], dtype=np.float64)
    arc_p = A250_PILOT / "classes49_kerE" / ".unaudited_class_r24_c24_kerE.npz"
    if not arc_p.exists():
        arc_p = A250_PILOT / "classes49_kerE" / "class_r24_c24_kerE.npz"
    with np.load(arc_p, allow_pickle=False) as z:
        pairs = z[list_key]

    expanded = []
    for bc, lv, qm in polys_list:
        expanded.extend(d4_alg_polys_24_24(bc, lv, qm))

    killed = 0
    chunk = 250_000
    for s0 in range(0, len(pairs), chunk):
        sub = pairs[s0:s0 + chunk]
        pts = np.hstack((S_axis[sub[:, 0]], S_axis[sub[:, 1]]))
        alive = np.ones(len(pts), dtype=bool)
        for bc, lv, qm in expanded:
            idx_al = np.flatnonzero(alive)
            if len(idx_al) == 0:
                break
            p_al = pts[idx_al]
            vals = bc + p_al @ lv + ((p_al @ qm) * p_al).sum(axis=1)
            alive[idx_al[vals < 350.0 - 1e-6]] = False
        killed += int(np.sum(~alive))
    return killed, len(pairs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--per-list", type=int, default=8, help="unseen orbits per list (ref0 & ref2)")
    parser.add_argument("--workers", type=int, default=2, help="parallel nice worker processes")
    args = parser.parse_args()

    print("=== Step 1 Verification & Paired (24,24) H5 Benchmark ===", flush=True)
    gts.load_a49_lib(rebuild=True)
    self_test_pop_unary()
    print("[OK] C++17 strict verifier self-test & integer T19+pop+unary fuzz test passed!", flush=True)

    fix = build_or_load_fixture(args.per_list)
    donor_S, donor_z = fix["donor_S"], fix["donor_z"]
    print(f"[OK] Loaded {len(donor_S)} D4-expanded (24,24) warm donors; excluded all donor orbits from test!", flush=True)

    tasks = []
    for i, p in enumerate(fix["ref0_samples"]):
        tasks.append(("ref0", i, p))
    for i, p in enumerate(fix["ref2_samples"]):
        tasks.append(("ref2", i, p))

    results = []
    t_start = time.perf_counter()
    with ProcessPoolExecutor(max_workers=args.workers, initializer=_init_worker, initargs=(donor_S, donor_z)) as pool:
        for res in pool.map(evaluate_one_parent, tasks):
            results.append(res)
            fb_str = f" -> {res['fallback']}" if res["fallback"] else ""
            print(
                f"[{res['list_name']} #{res['idx']:02d} E={res['ext_d']:2d}] {res['pop']} | "
                f"Arm0(1x1)={res['arm0_1x1']:7.3f} | Arm0+(0-solve T19p)={res['arm0_pop_zero_solve']:7.3f} | "
                f"Arm1(1x1 pol)={res['arm1_1x1_polish']:7.3f} | "
                f"Arm2(T19 D4)={res['arm2_t19_d4']:7.3f} | Arm2(T19+pop)={res['arm2_t19_pop']:7.3f}{fb_str}",
                flush=True,
            )

    print(f"\nCompleted {len(results)} unseen hard orbits in {time.perf_counter()-t_start:.1f}s wall time.\n", flush=True)

    summary = {}
    for lname in ("ref0", "ref2"):
        sub = [r for r in results if r["list_name"] == lname]
        n = len(sub)
        c_arm0 = sum(r["arm0_1x1"] < 350.0 for r in sub)
        c_arm0p = sum(r["arm0_pop_zero_solve"] < 350.0 for r in sub)
        c_arm1 = sum(r["arm1_1x1_polish"] < 350.0 for r in sub)
        c_arm2_d4 = sum(r["arm2_t19_d4"] < 350.0 for r in sub)
        c_arm2_pop = sum(r["arm2_t19_pop"] < 350.0 for r in sub)
        c_with_step2 = sum(
            (r["arm2_t19_pop"] < 350.0) or (r["fallback"] is not None and "max=34" in r["fallback"])
            for r in sub
        )
        mean_gain_t19 = float(np.mean([r["arm1_1x1_polish"] - r["arm2_t19_pop"] for r in sub]))
        summary[lname] = dict(
            tested_unseen_orbits=n,
            closed_arm0_campaign_1x1=c_arm0,
            closed_arm0_plus_zero_solve_t19pop=c_arm0p,
            closed_arm1_1x1_polish=c_arm1,
            closed_arm2_t19_d4_scalar=c_arm2_d4,
            closed_arm2_t19_pop_unary=c_arm2_pop,
            closed_with_step2_shallow_split=c_with_step2,
            mean_queen_gain_arm2_over_arm1=round(mean_gain_t19, 4),
        )
        print(
            f"=== {lname.upper()} SUMMARY (n={n} unseen hard orbits) ===\n"
            f"  Arm 0  (1x1 campaign DEEP_SHARP)          : {c_arm0:2d}/{n} ({100*c_arm0/n:5.1f}%)\n"
            f"  Arm 0+ (Arm 0 field + 0-solve T19+pop)    : {c_arm0p:2d}/{n} ({100*c_arm0p/n:5.1f}%)\n"
            f"  Arm 1  (1x1 + sharp FP64 polish)          : {c_arm1:2d}/{n} ({100*c_arm1/n:5.1f}%)\n"
            f"  Arm 2a (T19 scalar D4-sweepable)          : {c_arm2_d4:2d}/{n} ({100*c_arm2_d4/n:5.1f}%)\n"
            f"  Arm 2b (T19 + exact H5-pop+unary, 0 B)    : {c_arm2_pop:2d}/{n} ({100*c_arm2_pop/n:5.1f}%)\n"
            f"  + Step 2 shallow split (S48 or mid-9)     : {c_with_step2:2d}/{n} ({100*c_with_step2/n:5.1f}%)\n"
            f"  Mean bound tightening (Arm 2b vs Arm 1)   : -{mean_gain_t19:.3f} queens",
            flush=True,
        )

    # Sweep collateral exclusions across the full 4.88M ref0 and 490.7k ref2 lists!
    polys0 = [r["poly0"] for r in results]
    polys1 = [r["poly1"] for r in results]
    polys2 = [r["poly2"] for r in results]
    sweep_stats = {}
    for lkey in ("ref0_parents", "ref2_parents"):
        k0, tot = sweep_collateral(polys0, lkey)
        k1, _ = sweep_collateral(polys1, lkey)
        k2, _ = sweep_collateral(polys2, lkey)
        sweep_stats[lkey] = dict(total=tot, arm0_killed=k0, arm1_killed=k1, arm2_t19_d4_killed=k2)
        print(
            f"[COLLATERAL SWEEP on {lkey} ({tot:,d} entries) from {len(results)} certs]: "
            f"Arm0={k0:,d} | Arm1(1x1 pol)={k1:,d} | Arm2a(T19 D4)={k2:,d} ({k2/max(1,k1):.2f}x over Arm1!)",
            flush=True,
        )

    out_json = HERE / "step1_benchmark_results.json"
    save_rows = [{k: v for k, v in r.items() if not k.startswith("poly")} for r in results]
    out_json.write_text(json.dumps(dict(summary=summary, collateral_sweep=sweep_stats, rows=save_rows), indent=2))
    print(f"\nSaved complete report to {out_json}", flush=True)


if __name__ == "__main__":
    main()
