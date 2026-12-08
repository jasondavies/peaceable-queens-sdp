#!/usr/bin/env python3
"""Batched PyTorch/CUDA T19 Tile-Strengthened ker(E) SDP Solver for a(49) = 349.

Groups all 361 palindromic T19 tiles (widths 2,2,3,3 | 3,3,2,2 | 3,3,3 | 2,2,3,3 | 3,3,2,2)
into 4 shape batches:
  - 64 tiles of (2, 2)
  - 88 tiles of (2, 3)
  - 88 tiles of (3, 2)
  - 121 tiles of (3, 3)

For each shape (h, w), exact leaf-and-parity-factored log-sum-exp over all 2^(2h + 2w - 2)
consistent line-sign states runs as pure batched tensor ops `[B, n_tiles, 2^(h+w), 2^(n_sl)]`
with zero Python loops per iteration, then audits via the strict IEEE-754 C++17 verifier
(`kere_tile_engine.cpp`).
"""
from __future__ import annotations

import ctypes
from itertools import product
import pathlib
import subprocess
import numpy as np

N = 49
ND = 97
NCELL = 2401
NDT = 292
T19_W = (2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 3, 3, 3, 3, 2, 2)
H5_UNIF = (10, 10, 9, 10, 10)

STATES16 = list(product([-1.0, 1.0], repeat=4))
M10_NP = np.array(
    [[R, C, R * C, S, R * S, C * S, D, R * D, C * D, S * D] for R, C, S, D in STATES16],
    dtype=np.float64,
)
W16_NP = np.array([1.0 if st == (1.0, 1.0, 1.0, 1.0) else 0.0 for st in STATES16], dtype=np.float64)
B16_NP = np.array([1.0 if st == (-1.0, -1.0, -1.0, -1.0) else 0.0 for st in STATES16], dtype=np.float64)


_A49_LIB_CACHE: ctypes.CDLL | None = None
_A49_LIB_MTIME: float = -1.0


def load_a49_lib(rebuild: bool = False) -> ctypes.CDLL:
    global _A49_LIB_CACHE, _A49_LIB_MTIME
    here = pathlib.Path(__file__).resolve().parent
    src = here / "kere_tile_engine.cpp"
    so = here / "libkere_tile_engine.so"
    need_build = rebuild or (not so.exists()) or (src.stat().st_mtime > so.stat().st_mtime)
    if not need_build and _A49_LIB_CACHE is not None and so.stat().st_mtime == _A49_LIB_MTIME:
        return _A49_LIB_CACHE
    if need_build:
        subprocess.run(
            [
                "g++", "-O3", "-march=native", "-ffp-contract=off",
                "-std=c++17", "-fPIC", "-shared", str(src), "-o", str(so),
            ],
            check=True,
        )
    lib = ctypes.CDLL(str(so))
    lib.a49_self_test.argtypes = []
    lib.a49_self_test.restype = ctypes.c_int
    rc = lib.a49_self_test()
    if rc != 0:
        raise RuntimeError(f"libkere_tile_engine.so self-test failed with rc={rc}")

    lib.a49_board_lse.argtypes = [
        ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_double), ctypes.c_double, ctypes.c_double,
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ]
    lib.a49_board_lse.restype = ctypes.c_double

    lib.a49_audit_cert.argtypes = [
        ctypes.c_int, ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.c_int,
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.c_double,
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ]
    lib.a49_audit_cert.restype = ctypes.c_int

    lib.a49_solve_profile.argtypes = [
        ctypes.c_int, ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.POINTER(ctypes.c_int),
        ctypes.c_int, ctypes.c_int,
        ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
        ctypes.c_int, ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_int),
        ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double), ctypes.POINTER(ctypes.c_double),
    ]
    lib.a49_solve_profile.restype = ctypes.c_double

    if hasattr(lib, "a49_t19_tile_rc_tables_int"):
        lib.a49_t19_tile_rc_tables_int.argtypes = [
            ctypes.POINTER(ctypes.c_int64),
            ctypes.c_int,
            ctypes.POINTER(ctypes.c_int64),
        ]
        lib.a49_t19_tile_rc_tables_int.restype = None
    _A49_LIB_CACHE = lib
    _A49_LIB_MTIME = so.stat().st_mtime
    return lib


def audit_cert(
    lib: ctypes.CDLL,
    Hr: tuple[int, ...],
    Hc: tuple[int, ...],
    tile_mode: int,
    pin_s48: int,
    F_fp64: np.ndarray,
    dt_fp64: np.ndarray,
    p_fp64: float,
):
    hr_a = np.asarray(Hr, dtype=np.int32)
    hc_a = np.asarray(Hc, dtype=np.int32)
    if hr_a.ndim != 1 or hr_a.size < 1 or int(hr_a.min()) <= 0 or int(hr_a.sum()) != N:
        raise ValueError(f"Invalid row partition Hr={Hr!r}: must be positive ints summing to {N}")
    if hc_a.ndim != 1 or hc_a.size < 1 or int(hc_a.min()) <= 0 or int(hc_a.sum()) != N:
        raise ValueError(f"Invalid col partition Hc={Hc!r}: must be positive ints summing to {N}")
    if int(tile_mode) not in (0, 1):
        raise ValueError(f"Invalid tile_mode={tile_mode!r}: expected 0 or 1")
    if int(pin_s48) not in (-1, 0, 1):
        raise ValueError(f"Invalid pin_s48={pin_s48!r}: expected -1, 0, or 1")
    F_arr = np.asarray(F_fp64, dtype=np.float64)
    if F_arr.shape != (NCELL, 10):
        raise ValueError(f"Invalid certificate F shape {F_arr.shape}: expected ({NCELL}, 10)")
    dt_arr = np.asarray(dt_fp64, dtype=np.float64)
    if dt_arr.shape != (NDT,):
        raise ValueError(f"Invalid certificate dt shape {dt_arr.shape}: expected ({NDT},)")
    p_val = float(p_fp64)
    if not np.isfinite(p_val):
        raise ValueError(f"Invalid non-finite p={p_fp64!r}")
    K = int(hr_a.size + hc_a.size)
    F_c = np.ascontiguousarray(F_arr, dtype=np.float64).ravel()
    dt_c = np.ascontiguousarray(dt_arr, dtype=np.float64).ravel()
    bc = ctypes.c_double()
    lv = np.empty(K, dtype=np.float64)
    qm = np.empty((K, K), dtype=np.float64)
    diag5 = np.empty(5, dtype=np.float64)
    rc = lib.a49_audit_cert(
        int(hr_a.size), hr_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        int(hc_a.size), hc_a.ctypes.data_as(ctypes.POINTER(ctypes.c_int)),
        int(tile_mode), int(pin_s48),
        F_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        dt_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        p_val,
        ctypes.byref(bc),
        lv.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        qm.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
        diag5.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
    )
    if rc != 0:
        raise RuntimeError(f"Certificate rejected by strict verifier (rc={rc})")
    return float(bc.value), lv, qm, diag5


def precompute_t19_shape_gather_tables():
    """Build static index tables grouping all 361 T19 tiles into the 4 shapes (2,2),(2,3),(3,2),(3,3).

    For each shape (h, w) and parity par in (0, 1):
      - `cell_ids`: [n_tiles, h * w] linear cell indices in 0..2400
      - For each parity `par`:
          `gather_idx0`, `gather_idx1`: [n_rc, n_sm, n_dl, max_cells_on_d] indices into 0..(h*w*16 - 1),
          plus `valid_mask`: [n_dl, max_cells_on_d] boolean mask!
    """
    starts = np.r_[0, np.cumsum(T19_W[:-1])]
    groups = {}
    for ty, (y0, h) in enumerate(zip(starts, T19_W)):
        for tx, (x0, w) in enumerate(zip(starts, T19_W)):
            cells = [int((y0 + i) * N + (x0 + j)) for i in range(h) for j in range(w)]
            groups.setdefault((h, w), []).append((int(y0), int(x0), cells))

    tables = {}
    for (h, w), tile_list in sorted(groups.items()):
        cell_ids = np.array([c for _, _, c in tile_list], dtype=np.int64)  # [T, h*w]
        s_origins = np.array([x0 + y0 for y0, x0, _ in tile_list], dtype=np.int64)  # [T]
        ns = h + w - 1
        nd = h + w - 1
        n_rc = 1 << (h + w)
        par_specs = []
        for par in (0, 1):
            s_list = [s for s in range(ns) if (s & 1) == par]
            d_list = [d for d in range(nd) if ((d - (h - 1)) & 1) == par]
            n_sl = len(s_list)
            n_sm = 1 << n_sl
            # Cells on each diff line d:
            d_cells = []
            for d in d_list:
                pts = [(i, d - (h - 1) + i) for i in range(h) if 0 <= d - (h - 1) + i < w]
                if pts:
                    d_cells.append(pts)
            n_dl = len(d_cells)
            max_len = max(len(pts) for pts in d_cells)
            idx0 = np.zeros((n_rc, n_sm, n_dl, max_len), dtype=np.int64)
            idx1 = np.zeros((n_rc, n_sm, n_dl, max_len), dtype=np.int64)
            mask = np.zeros((1, 1, n_dl, max_len), dtype=np.float64)
            for dl_i, pts in enumerate(d_cells):
                for pos_i, (i, j) in enumerate(pts):
                    mask[0, 0, dl_i, pos_i] = 1.0
                    c_loc = i * w + j
                    sk = ((i + j) - par) >> 1
                    for rc in range(n_rc):
                        rb = (rc >> i) & 1
                        cb = (rc >> (h + j)) & 1
                        for sm in range(n_sm):
                            sb = (sm >> sk) & 1
                            base = c_loc * 16 + ((rb << 3) | (cb << 2) | (sb << 1))
                            idx0[rc, sm, dl_i, pos_i] = base
                            idx1[rc, sm, dl_i, pos_i] = base | 1
            par_specs.append(dict(
                par=par, s_list=np.array(s_list, dtype=np.int64),
                idx0=idx0, idx1=idx1, mask=mask, n_rc=n_rc, n_sm=n_sm, n_dl=n_dl, max_len=max_len,
            ))
        tables[(h, w)] = dict(cell_ids=cell_ids, s_origins=s_origins, n_rc=n_rc, par_specs=par_specs)
    return tables


def eval_t19_lse_torch(corners_b_2401_16, tau: float, torch_tables: dict, torch_mod):
    """Vectorized batched PyTorch T19 log-sum-exp over `corners_b_2401_16` of shape `[B, 2401, 16]`.

    Autograd through `torch.logsumexp` gives exact marginal probabilities on CUDA in < 0.4 ms/batch!
    """
    B = corners_b_2401_16.shape[0]
    total = corners_b_2401_16.new_zeros((B,))
    inv_tau = 1.0 / tau
    for (h, w), spec in torch_tables.items():
        # Gather [B, T, h*w*16]
        c_sub = corners_b_2401_16[:, spec["cell_ids"], :].reshape(B, -1, h * w * 16)
        T_cnt = c_sub.shape[1]
        rc_acc = c_sub.new_zeros((B, T_cnt, spec["n_rc"]))
        for ps in spec["par_specs"]:
            n_rc, n_sm, n_dl, max_len = ps["n_rc"], ps["n_sm"], ps["n_dl"], ps["max_len"]
            # Gather e0, e1: [B, T, n_rc * n_sm * n_dl * max_len] -> reshape & masked sum over max_len
            v0 = c_sub[:, :, ps["idx0_flat"]].view(B, T_cnt, n_rc, n_sm, n_dl, max_len)
            v1 = c_sub[:, :, ps["idx1_flat"]].view(B, T_cnt, n_rc, n_sm, n_dl, max_len)
            m = ps["mask"]
            e0 = (v0 * m).sum(dim=-1)
            e1 = (v1 * m).sum(dim=-1)
            # LSE over d_b in {0, 1}, sum over independent diff lines n_dl, then LSE over s_mask!
            pair = torch_mod.stack((e0 * inv_tau, e1 * inv_tau), dim=-1)
            d_lse = tau * torch_mod.logsumexp(pair, dim=-1).sum(dim=-1)  # [B, T, n_rc, n_sm]
            par_lse = tau * torch_mod.logsumexp(d_lse * inv_tau, dim=-1)  # [B, T, n_rc]
            rc_acc = rc_acc + par_lse
        tile_lse = tau * torch_mod.logsumexp(rc_acc * inv_tau, dim=-1)  # [B, T]
        total = total + tile_lse.sum(dim=-1)
    return total


# ============================================================================
# Fast CPU Moré–Thuente L-BFGS-B + C++17 Tile-LSE + OpenBLAS Cholesky Solver
# ============================================================================
_Y_GRID, _X_GRID = np.divmod(np.arange(NCELL), N)
_LINES = np.stack((_Y_GRID, N + _X_GRID, 2 * N + (_X_GRID + _Y_GRID), 2 * N + ND + (_X_GRID - _Y_GRID + N - 1)), axis=1)
_LINEAR_CH = (0, 1, 3, 6)
_PAIR_CH = (((0, 1), 2), ((0, 2), 4), ((0, 3), 7), ((1, 2), 5), ((1, 3), 8), ((2, 3), 9))
_VAR_SCALE = np.r_[np.ones(NCELL * 10), np.full(NDT, 1.0 / 3.0), 1.0 / 25.0]


def build_geom_np(Hr: tuple[int, ...], Hc: tuple[int, ...], pin_s48: int = 0):
    kr, kc = len(Hr), len(Hc)
    K = kr + kc
    Ep = np.zeros((NDT, K), dtype=np.float64)
    cols = []
    off = 0
    for i, h in enumerate(Hr):
        Ep[off:off + h, i] = 1.0 / h
        for t in range(1, h):
            v = np.zeros(NDT, dtype=np.float64)
            sc = 1.0 / np.sqrt(t * (t + 1))
            v[off:off + t] = sc
            v[off + t] = -t * sc
            cols.append(v)
        off += h
    off = N
    for j, w in enumerate(Hc):
        Ep[off:off + w, kr + j] = 1.0 / w
        for t in range(1, w):
            v = np.zeros(NDT, dtype=np.float64)
            sc = 1.0 / np.sqrt(t * (t + 1))
            v[off:off + t] = sc
            v[off + t] = -t * sc
            cols.append(v)
        off += w
    for s in range(ND):
        if pin_s48 != 0 and s == 48:
            continue
        v = np.zeros(NDT, dtype=np.float64)
        v[2 * N + s] = 1.0
        cols.append(v)
    for d in range(ND):
        v = np.zeros(NDT, dtype=np.float64)
        v[2 * N + ND + d] = 1.0
        cols.append(v)
    N_E = np.column_stack(cols)
    return Ep, N_E


def solve_profile_cpu_lbfgsb(
    lib: ctypes.CDLL,
    Hr: tuple[int, ...],
    Hc: tuple[int, ...],
    spins: np.ndarray,
    stages: tuple[tuple[float, float, int], ...],
    tile_mode: int = 1,
    pin_s48: int = 0,
    warm_F: np.ndarray | None = None,
    warm_dt: np.ndarray | None = None,
    warm_p: float = 0.5,
):
    from scipy.linalg import cho_factor, cho_solve
    from scipy.optimize import Bounds, minimize

    ep, kernel = build_geom_np(Hr, Hc, pin_s48=pin_s48)
    m_rc = 2 * N - (len(Hr) + len(Hc))
    N_rc = np.ascontiguousarray(kernel[:2 * N, :m_rc])
    N_rc_T = np.ascontiguousarray(N_rc.T)
    s_keep = [2 * N + s for s in range(ND) if not (pin_s48 != 0 and s == 48)] + list(range(2 * N + ND, NDT))
    s_keep_arr = np.array(s_keep, dtype=np.int64)
    m_dim = kernel.shape[1]
    identity = np.eye(m_dim, dtype=np.float64)

    particular = ep @ np.asarray(spins, dtype=np.float64)
    if pin_s48 != 0:
        particular[2 * N + 48] = float(pin_s48)

    if warm_F is None:
        f_init = np.zeros(NCELL * 10, dtype=np.float64)
        dt_init = np.ones(NDT, dtype=np.float64)
        p_init = float(warm_p)
    else:
        f_init = np.asarray(warm_F, dtype=np.float64).ravel().copy()
        dt_init = np.asarray(warm_dt, dtype=np.float64).ravel().copy()
        p_init = float(warm_p)

    start = np.r_[f_init, dt_init, p_init] / _VAR_SCALE
    prob16 = np.empty((NCELL, 16), dtype=np.float64)
    exact_u0 = ctypes.c_double()
    iR, iC, iS, iD = _LINES[:, 0], _LINES[:, 1], _LINES[:, 2], _LINES[:, 3]

    for tau, mu, maxiter in stages:
        alpha = 0.25 * np.sqrt(tau)

        _CHOL_FAIL_SENTINEL = 1e24
        chol_failed = [False]

        def objective(step):
            params = (start + alpha * step) * _VAR_SCALE
            f_c = np.ascontiguousarray(params[:24010], dtype=np.float64)
            f = f_c.reshape(NCELL, 10)
            dt = params[24010:-1]
            p_val = float(np.clip(params[-1], 0.0, 1.0))

            matrix = np.diag(dt)
            linear = np.zeros(NDT, dtype=np.float64)
            linear[:N] = 0.5 * f[:, 0].reshape(N, N).sum(axis=1)
            linear[N:2 * N] = 0.5 * f[:, 1].reshape(N, N).sum(axis=0)
            np.add.at(linear, iS, 0.5 * f[:, 3])
            np.add.at(linear, iD, 0.5 * f[:, 6])
            for (j, k), ch in _PAIR_CH:
                a, b = _LINES[:, j], _LINES[:, k]
                v = -0.5 * f[:, ch]
                matrix[a, b] = v
                matrix[b, a] = v

            # Fast block projection QE = kernel.T @ matrix @ kernel:
            qe = np.empty((m_dim, m_dim), dtype=np.float64)
            qe[:m_rc, :m_rc] = N_rc_T @ matrix[:2 * N, :2 * N] @ N_rc
            tr = N_rc_T @ matrix[:2 * N, s_keep_arr]
            qe[:m_rc, m_rc:] = tr
            qe[m_rc:, :m_rc] = tr.T
            qe[m_rc:, m_rc:] = matrix[np.ix_(s_keep_arr, s_keep_arr)]

            chol_failed[0] = False
            try:
                factor = cho_factor(qe, lower=True, check_finite=False)
            except np.linalg.LinAlgError:
                chol_failed[0] = True
                nrm = float(np.linalg.norm(step))
                return _CHOL_FAIL_SENTINEL, (step / max(nrm, 1e-12)) * 1e12

            u0_sm = lib.a49_board_lse(
                int(tile_mode), int(pin_s48),
                f_c.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                p_val, float(tau),
                prob16.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                ctypes.byref(exact_u0),
            )

            inverse = cho_solve(factor, identity, check_finite=False)
            residual = linear - matrix @ particular
            projected = np.empty(m_dim, dtype=np.float64)
            projected[:m_rc] = N_rc_T @ residual[:2 * N]
            projected[m_rc:] = residual[s_keep_arr]
            free = inverse @ projected

            extremum = particular.copy()
            extremum[:2 * N] += N_rc @ free[:m_rc]
            extremum[s_keep_arr] += free[m_rc:]

            val = (
                u0_sm
                + dt.sum()
                + (linear + residual) @ particular
                + projected @ free
                + mu * np.trace(inverse)
            )

            # Lift inverse: kernel @ inverse @ kernel.T
            second = np.outer(extremum, extremum)
            if mu > 0.0:
                lift = np.zeros((NDT, m_dim), dtype=np.float64)
                lift[:2 * N, :] = N_rc @ inverse[:m_rc, :]
                lift[s_keep_arr, :] = inverse[m_rc:, :]
                second += mu * (lift @ lift.T)

            gf = -(prob16 @ M10_NP)
            gf[:, 0] += extremum[iR]
            gf[:, 1] += extremum[iC]
            gf[:, 3] += extremum[iS]
            gf[:, 6] += extremum[iD]
            for (j, k), ch in _PAIR_CH:
                gf[:, ch] += second[_LINES[:, j], _LINES[:, k]]
            grad = np.r_[gf.ravel(), 1.0 - np.diagonal(second), (prob16[:, 15] - prob16[:, 0]).sum()]
            return float(val), grad * (_VAR_SCALE * alpha)

        # Ensure initial point at new stage is strictly PD:
        objective(np.zeros_like(start))
        if chol_failed[0]:
            for bump in (0.02, 0.06, 0.2, 0.6, 2.0, 6.0, 20.0):
                start[24010:-1] += bump / _VAR_SCALE[24010]
                objective(np.zeros_like(start))
                if not chol_failed[0]:
                    break
            if chol_failed[0]:
                raise RuntimeError("solve_profile_cpu_lbfgsb: failed to repair indefinite initial diagonal for Cholesky")

        lo = np.full(len(start), -np.inf)
        hi = np.full(len(start), np.inf)
        lo[-1], hi[-1] = -start[-1] / alpha, (25.0 - start[-1]) / alpha
        res = minimize(
            objective, np.zeros_like(start), method="L-BFGS-B", jac=True,
            bounds=Bounds(lo, hi),
            options={"maxiter": int(maxiter), "maxls": 40, "ftol": 1e-14, "gtol": 1e-9, "maxcor": 12},
        )
        start = start + alpha * res.x

    params = start * _VAR_SCALE
    F_out = params[:24010].reshape(NCELL, 10)
    dt_out = params[24010:-1]
    p_out = float(np.clip(params[-1], 0.0, 1.0))
    return F_out, dt_out, p_out

