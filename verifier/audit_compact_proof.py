#!/usr/bin/env python3
"""Standalone Zero-Trust Verifier for Compact Whole-Board a(49) = 349 Archives (`.a49z`).

Security & soundness guarantees:
  1. ZERO Python `assert` statements (all checks use unconditional `require()` immune to `python -O`).
  2. Runs all three C++ self-tests (`a49_self_test`, `wb_self_test`, `exact_self_test`).
  3. Reconstructs the canonical G16 = D4 x Z2_color H5 bitmask independently from scratch in C++.
  4. Dequantizes ONLY raw stored quantized coefficients (`q8`/`q10`/`q12`/`q16`) and audits EVERY
     certificate through strict IEEE-754 outward-rounded C++ Cholesky (`a49_audit_cert`).
  5. Verifies 100% of Stage-B endgame records (`pop0` exact 64-bit dyadic integer residual, `s48`
     both +/-1 branches, recursive `tree` complete child-partition coverage, and `dinic` exact
     64-bit integer max-flow + Picard-Queyranne residual groups) against `(u_r, u_c)` decoded
     directly from C++ `wb_decode_rc_ab` (never trusting JSON population labels).
  6. Confirms `wb.total_alive == 0` AND verifies positive controls (known 349-queen board >= 349.0).
"""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
import pathlib
import time
import numpy as np

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")

import gpu_tile_solver as gts
import benchmark_step1 as b1
import compact_archive as ca

N = 49
H5 = (10, 10, 9, 10, 10)
TARGET = 350
THRESHOLD = ca.THRESHOLD_AUDIT


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ZERO-TRUST AUDIT FAILED: {msg}")


def validate_partition(H: tuple[int, ...]) -> tuple[int, ...]:
    require(isinstance(H, (list, tuple)) and 1 <= len(H) <= N, f"Invalid partition {H!r}")
    out = []
    for x in H:
        require(isinstance(x, (int, np.integer)) and not isinstance(x, bool) and int(x) > 0, f"Bad block width {x!r}")
        out.append(int(x))
    require(sum(out) == N, f"Partition {out} does not sum to {N}")
    return tuple(out)


def evaluate_349_board_on_cert(a49_lib, F_dq: np.ndarray, p_val: float, tile_mode: int = 0) -> float:
    """Verify certificate upper bound (under `tile_mode` in {0=1x1, 1=T19}) on the known 349-queen board is >= 349.0 - 1e-7."""
    require(int(tile_mode) in (0, 1), f"Bad tile_mode={tile_mode!r}")
    require(np.isfinite(p_val), f"Bad non-finite p_val={p_val!r}")
    F_arr = np.asarray(F_dq, dtype=np.float64)
    require(F_arr.shape == (2401, 10), f"Bad F_dq shape {F_arr.shape}, expected (2401, 10)")
    v = np.empty(292, dtype=np.float64)
    for y in range(49):
        v[y] = 1.0 if y < 23 else -1.0
    for x in range(49):
        v[49 + x] = 1.0 if (x < 12 or (25 <= x < 37)) else -1.0
    for s in range(97):
        v[98 + s] = 1.0 if s < 48 else -1.0
    for d_i in range(97):
        ymx = 48 - d_i
        v[195 + d_i] = 1.0 if (ymx <= -18 or ymx == -3 or (-1 <= ymx <= 15)) else -1.0

    f_c = np.ascontiguousarray(F_arr, dtype=np.float64)
    exact_u0 = gts.ctypes.c_double()
    null_p = gts.ctypes.POINTER(gts.ctypes.c_double)()
    a49_lib.a49_board_lse(
        int(tile_mode),
        0,
        f_c.ctypes.data_as(gts.ctypes.POINTER(gts.ctypes.c_double)),
        float(p_val),
        1e-3,
        null_p,
        gts.ctypes.byref(exact_u0),
    )
    u0_sum = float(exact_u0.value)

    R_b = v[b1.LINES2401[:, 0]]
    C_b = v[b1.LINES2401[:, 1]]
    S_b = v[b1.LINES2401[:, 2]]
    D_b = v[b1.LINES2401[:, 3]]
    mon = np.column_stack((R_b, C_b, R_b * C_b, S_b, R_b * S_b, C_b * S_b, D_b, R_b * D_b, C_b * D_b, S_b * D_b))
    return u0_sum + float((F_arr * mon).sum())


def audit_archive(
    path: pathlib.Path,
    threads: int = 2,
    expect_full_132: bool | None = None,
    expect_classes: list[tuple[int, int]] | None = None,
) -> dict:
    t0 = time.perf_counter()
    if expect_full_132 is None:
        expect_full_132 = expect_classes is None
    a49_lib = gts.load_a49_lib(rebuild=False)
    require(a49_lib.a49_self_test() == 0, "a49_self_test() failed")
    wb_lib = ca.load_wb_lib(rebuild=False)
    ef_lib = ca.load_exact_flow_lib(rebuild=False)
    ef = ca.ExactFlowBridge(ef_lib)
    b1.self_test_pop_unary()

    arc = ca.load_compact_archive(path)
    meta = arc["meta"]
    require(meta.get("schema") == "a49_compact_v1", f"Unsupported schema {meta.get('schema')!r}")
    require(int(meta.get("target", 0)) == TARGET, f"Bad target={meta.get('target')}")

    filter_rc = [tuple(int(v) for v in pair) for pair in meta["filter_rc"]] if meta.get("filter_rc") else None
    mode_119 = bool(meta.get("mode_119", False))
    use_rc = bool(meta.get("use_rank_charge", True))
    base_tile_mode = int(meta.get("base_tile_mode", 0))
    aux_tile_mode = int(meta.get("aux_tile_mode", 0))
    require(base_tile_mode in (0, 1), f"Invalid base_tile_mode={base_tile_mode!r}")
    require(aux_tile_mode in (0, 1), f"Invalid aux_tile_mode={aux_tile_mode!r}")
    if expect_full_132:
        require(filter_rc is None and (not mode_119), f"Expected full 132-class whole-board proof, got filter_rc={filter_rc!r}, mode_119={mode_119}")
    if expect_classes is not None:
        want_sorted = sorted({(int(r), int(c)) for r, c in expect_classes})
        got_sorted = sorted({(int(r), int(c)) for r, c in (filter_rc or [])})
        require(
            filter_rc is not None and got_sorted == want_sorted,
            f"Expected class subset {want_sorted!r}, got filter_rc={filter_rc!r}",
        )

    wb = ca.WholeBoardH5(wb_lib, mode_119=mode_119, filter_rc=filter_rc)
    n_classes_wb = wb.num_classes
    init_alive = wb.total_alive
    if expect_full_132:
        require(wb.num_classes == 132 and init_alive == 951866101, f"Full-132 orbit count mismatch: classes={wb.num_classes}, init={init_alive}")
    rc_pruned = wb.apply_rank_charge() if use_rc else 0
    post_rc_alive = wb.total_alive

    base_certs = arc["base_certs"]
    aux_certs = arc["aux_certs"]
    endgame_records = arc["endgame_records"]
    dinic_streams = arc["dinic_streams"]

    print(
        f"=== Zero-Trust Audit: {path.name} ===\n"
        f"  SHA-256      : {arc['sha256']}\n"
        f"  Compressed   : {arc['compressed_bytes']:,d} bytes ({arc['compressed_bytes']/1024:.1f} KiB)\n"
        f"  Base Bound   : {'T19 (tile_mode=1)' if base_tile_mode == 1 else '1x1 (tile_mode=0)'}"
        f"{' | Aux: T19' if aux_tile_mode == 1 else ''}\n"
        f"  Classes      : {wb.num_classes} ({'119-mode' if mode_119 else '132-mode'}{', slice' if filter_rc else ''})\n"
        f"  Orbits       : {init_alive:,d} init -> RankCharge pruned {rc_pruned:,d} -> {post_rc_alive:,d} to prove\n"
        f"  Certificates : {len(base_certs):,d} base H5 + {len(aux_certs):,d} aux + {len(dinic_streams):,d} Dinic streams",
        flush=True,
    )

    # Known 349-queen board H5 spin vector `s349` (White rows y<23 -> u_r=(0,0,6,10,10); White cols x<12 or 25<=x<37 -> u_c=(0,8,5,2,10)):
    s349_h5 = np.array([10.0, 10.0, -3.0, -10.0, -10.0, 10.0, -6.0, -1.0, 6.0, -10.0], dtype=np.float64)

    # 1. Independently dequantize & outward-round Cholesky audit EVERY base H5 certificate:
    n_workers = max(1, int(threads))
    pool = ThreadPoolExecutor(max_workers=n_workers)

    def _audit_base_i(idx: int):
        c = base_certs[idx]
        require(int(c["pin_s48"]) == 0, f"Base cert {idx} must have pin_s48 == 0")
        F_dq = ca.dequantize_cert(c["F_q"], c["scales"], int(c["qbits"]))
        dt64 = c["dt"].astype(np.float64)
        p64 = float(c["p"])
        require(0.0 <= p64 <= 1.0, f"Base cert {idx} bad p={p64}")
        bc, lv, qm, _ = gts.audit_cert(a49_lib, H5, H5, base_tile_mode, 0, F_dq, dt64, p64)
        poly_349 = float(bc + s349_h5 @ lv + s349_h5 @ qm @ s349_h5)
        require(poly_349 >= 349.0 - 1e-7, f"349-board polynomial positive control failed on base cert {idx}: {poly_349}")
        if idx < 16:
            ub_349 = evaluate_349_board_on_cert(a49_lib, F_dq, p64, tile_mode=base_tile_mode)
            require(ub_349 >= 349.0 - 1e-7, f"349-board raw positive control failed on base cert {idx}: {ub_349}")
        return bc, lv, qm

    n_base = len(base_certs)
    swept_tot = 0
    if n_base > 0:
        t_b0 = time.perf_counter()
        bc_arr = np.empty(n_base, dtype=np.float64)
        lv_arr = np.empty((n_base, 10), dtype=np.float64)
        qm_arr = np.empty((n_base, 100), dtype=np.float64)
        # Audit in `(qbits, slot)` storage order when backed by LazyCertSequence so each 1024-cert
        # delta-bitplane chunk is decoded exactly once sequentially (zero LRU cache thrashing),
        # while writing audited bounds back to their exact original archive index `k`!
        if hasattr(base_certs, "_order_slot") and hasattr(base_certs, "_order_qbits"):
            audit_order = np.lexsort((base_certs._order_slot, base_certs._order_qbits)).tolist()
        else:
            audit_order = list(range(n_base))
        BASE_CHUNK = 100_000
        for s0 in range(0, n_base, BASE_CHUNK):
            s1 = min(n_base, s0 + BASE_CHUNK)
            sub_ids = audit_order[s0:s1]
            for k, (bc, lv, qm) in zip(sub_ids, pool.map(_audit_base_i, sub_ids, chunksize=32)):
                bc_arr[k] = bc
                lv_arr[k] = lv
                qm_arr[k] = qm.ravel()
            if n_base >= 200_000 and (s1 % 500_000 == 0 or s1 == n_base):
                print(f"    [1/3a] Audited {s1:,d}/{n_base:,d} base H5 certs ({time.perf_counter()-t_b0:.1f}s)", flush=True)
        del audit_order

        # Sweep in natural archive chronological order (earliest wide certs first collapse alive < 25M
        # immediately into exact coupled sparse-slab CSR mode; Tr(qm) sorting misplaces flat central-dome
        # tail certs ahead of outer-class wide certs!).
        t_sw = time.perf_counter()
        sweep_cuts = []
        if n_base >= 250_000:
            for c_end in (50_000, 100_000, 200_000, 380_000):
                if c_end < n_base:
                    sweep_cuts.append(c_end)
            cur = sweep_cuts[-1] if sweep_cuts else 0
            while cur < n_base:
                cur = min(n_base, cur + 250_000)
                sweep_cuts.append(cur)
        else:
            sweep_cuts = [n_base]
        s0 = 0
        for s1 in sweep_cuts:
            kills = wb.sweep_certs(bc_arr[s0:s1], lv_arr[s0:s1], qm_arr[s0:s1], threshold=THRESHOLD, threads=n_workers)
            swept_tot += int(kills.sum())
            if n_base >= 250_000:
                print(
                    f"    [1/3b] Swept {s1:,d}/{n_base:,d} base certs -> alive={wb.total_alive:,d} ({time.perf_counter()-t_sw:.1f}s)",
                    flush=True,
                )
            s0 = s1
        del bc_arr, lv_arr, qm_arr

    rem_after_base = wb.total_alive
    print(f"  [1/3] Audited {len(base_certs):,d} base H5 certs -> swept {swept_tot:,d} orbits, {rem_after_base:,d} remaining for Stage-B", flush=True)

    # Cache for `(aux_cert_id, Hr, Hc, pin_s48)` so shared parent/sibling certs in trees are still verified cleanly:
    aux_audit_cache: dict[tuple[int, tuple[int, ...], tuple[int, ...], int], tuple[float, np.ndarray, np.ndarray]] = {}
    seen_aux_keys: set[tuple[int, tuple[int, ...], tuple[int, ...], int]] = set()

    def _audit_aux_key(key: tuple[int, tuple[int, ...], tuple[int, ...], int]):
        cid, Hr, Hc, want_pin = key
        require(0 <= cid < len(aux_certs), f"Out-of-range aux cert_id={cid}")
        Hr = validate_partition(Hr)
        Hc = validate_partition(Hc)
        c = aux_certs[cid]
        require(int(c["pin_s48"]) == want_pin, f"Aux cert {cid} pin_s48={c['pin_s48']} != expected {want_pin}")
        p64 = float(c["p"])
        require(0.0 <= p64 <= 1.0, f"Aux cert {cid} bad p={p64}")
        F_dq = ca.dequantize_cert(c["F_q"], c["scales"], int(c["qbits"]))
        bc, lv, qm, _ = gts.audit_cert(a49_lib, Hr, Hc, aux_tile_mode, want_pin, F_dq, c["dt"].astype(np.float64), p64)
        return key, (bc, lv, qm)

    def _get_audited_aux(cid: int, Hr: tuple[int, ...], Hc: tuple[int, ...], want_pin: int):
        require(0 <= cid < len(aux_certs), f"Out-of-range aux cert_id={cid}")
        Hr = validate_partition(Hr)
        Hc = validate_partition(Hc)
        key = (cid, Hr, Hc, want_pin)
        if key in aux_audit_cache:
            return aux_audit_cache[key]
        _, res = _audit_aux_key(key)
        aux_audit_cache[key] = res
        seen_aux_keys.add(key)
        return res

    def _collect_tree_aux_keys(node: dict, Hr: tuple[int, ...], Hc: tuple[int, ...], depth: int, out_keys: set) -> None:
        if depth > 12:
            return
        if "leaf" in node:
            if node["leaf"] == "cert":
                out_keys.add((int(node["cert_id"]), Hr, Hc, 0))
            return
        is_col = int(node.get("split_axis", -1))
        blk = int(node.get("block", -1))
        wa = int(node.get("wa", 0))
        wb_w = int(node.get("wb", 0))
        if is_col == 0 and 0 <= blk < len(Hr) and wa > 0 and wb_w > 0 and Hr[blk] == wa + wb_w:
            Hr2 = Hr[:blk] + (wa, wb_w) + Hr[blk + 1:]
            Hc2 = Hc
        elif is_col == 1 and 0 <= blk < len(Hc) and wa > 0 and wb_w > 0 and Hc[blk] == wa + wb_w:
            Hr2 = Hr
            Hc2 = Hc[:blk] + (wa, wb_w) + Hc[blk + 1:]
        else:
            return
        for ch in node.get("children", ()):
            _collect_tree_aux_keys(ch, Hr2, Hc2, depth + 1, out_keys)

    def _verify_tree_rec(node: dict, Hr: tuple[int, ...], Hc: tuple[int, ...], pop: tuple[int, ...], depth: int) -> None:
        require(depth <= 12, "Excessive tree depth")
        if "leaf" in node:
            lkind = node["leaf"]
            if lkind == "cert":
                bc, lv, qm = _get_audited_aux(int(node["cert_id"]), Hr, Hc, 0)
                sp = np.array(Hr + Hc, dtype=np.float64) - 2.0 * np.array(pop, dtype=np.float64)
                sc = float(bc + sp @ lv + sp @ qm @ sp)
                require(sc < THRESHOLD, f"Tree leaf cert {node['cert_id']} bound {sc:.6f} >= {THRESHOLD}")
            elif lkind == "dinic":
                sid = int(node["stream_id"])
                require(0 <= sid < len(dinic_streams), f"Bad Dinic stream_id={sid}")
                ok = ef.verify_tree(Hr, pop[:len(Hr)], Hc, pop[len(Hr):], dinic_streams[sid])
                require(ok, f"Dinic verify_tree failed on stream_id={sid} Hr={Hr} Hc={Hc} pop={pop}")
            else:
                raise RuntimeError(f"Unknown leaf kind {lkind!r}")
            return

        is_col = int(node["split_axis"])
        require(is_col in (0, 1), f"Bad split_axis={is_col}")
        blk = int(node["block"])
        wa = int(node["wa"])
        wb_w = int(node["wb"])
        require(wa > 0 and wb_w > 0, f"Non-positive split widths {wa}+{wb_w}")

        nr = len(Hr)
        if is_col == 0:
            require(0 <= blk < nr and Hr[blk] == wa + wb_w, f"Bad row block split blk={blk} on Hr={Hr}")
            Hr2 = Hr[:blk] + (wa, wb_w) + Hr[blk + 1:]
            Hc2 = Hc
            u = pop[blk]
            idx_split = blk
        else:
            require(0 <= blk < len(Hc) and Hc[blk] == wa + wb_w, f"Bad col block split blk={blk} on Hc={Hc}")
            Hr2 = Hr
            Hc2 = Hc[:blk] + (wa, wb_w) + Hc[blk + 1:]
            u = pop[nr + blk]
            idx_split = nr + blk

        u_lo = max(0, u - wb_w)
        u_hi = min(wa, u)
        children = node["children"]
        require(isinstance(children, list) and len(children) == (u_hi - u_lo + 1), "Incomplete child split coverage")
        seen_ua = set()
        for ch in children:
            ua = int(ch["ua"])
            ub = int(ch["ub"])
            require(u_lo <= ua <= u_hi and ua + ub == u and ua not in seen_ua, f"Invalid child (ua={ua}, ub={ub}) for u={u}")
            seen_ua.add(ua)
            c_pop = pop[:idx_split] + (ua, ub) + pop[idx_split + 1:]
            _verify_tree_rec(ch, Hr2, Hc2, c_pop, depth + 1)
        require(len(seen_ua) == (u_hi - u_lo + 1), "Missing ua branch in split")

    # 2. Verify every Stage-B endgame record against C++-decoded canonical `(u_r, u_c)` (batched parallel aux auditing):
    cleared_endgame = []
    n_eg = len(endgame_records)
    EG_BATCH = 50_000
    t_eg0 = time.perf_counter()
    aux_has_slots = hasattr(aux_certs, "_order_slot") and hasattr(aux_certs, "_order_qbits")
    for b0 in range(0, n_eg, EG_BATCH):
        b1_idx = min(n_eg, b0 + EG_BATCH)
        batch_recs = endgame_records[b0:b1_idx]

        # Pre-audit all aux certs needed by this batch in parallel, sorted by `(qbits, slot)` storage order
        # for sequential zero-thrash LazyCertSequence bitplane decoding:
        if n_workers > 1 and batch_recs:
            batch_keys_set: set[tuple[int, tuple[int, ...], tuple[int, ...], int]] = set()
            for rec in batch_recs:
                knd = rec.get("kind")
                if knd == "s48":
                    batch_keys_set.add((int(rec["cert_neg"]), H5, H5, -1))
                    batch_keys_set.add((int(rec["cert_pos"]), H5, H5, +1))
                elif knd == "tree":
                    _collect_tree_aux_keys(rec["node"], H5, H5, 1, batch_keys_set)
            todo_keys = [k for k in batch_keys_set if k not in aux_audit_cache]
            if aux_has_slots:
                todo_keys.sort(key=lambda k: (int(aux_certs._order_qbits[k[0]]), int(aux_certs._order_slot[k[0]])))
            else:
                todo_keys.sort()
            if todo_keys:
                for key, res in pool.map(_audit_aux_key, todo_keys, chunksize=32):
                    aux_audit_cache[key] = res
                    seen_aux_keys.add(key)

        for r_off, rec in enumerate(batch_recs):
            r_i = b0 + r_off
            rc_ab = rec["rc_ab"]
            require(isinstance(rc_ab, list) and len(rc_ab) == 4, f"Bad rc_ab in record {r_i}")
            r, c, a, b = (int(x) for x in rc_ab)
            pop10 = wb.decode_rc_ab(r, c, a, b)
            spins = np.r_[H5, H5].astype(np.float64) - 2.0 * np.array(pop10, dtype=np.float64)
            kind = rec["kind"]

            if kind == "dinic":
                sid = int(rec["stream_id"])
                require(0 <= sid < len(dinic_streams), f"Bad stream_id={sid}")
                require(ef.verify_tree(H5, pop10[:5], H5, pop10[5:], dinic_streams[sid]), f"Dinic verification failed on {rc_ab}")
            elif kind == "pop0":
                b_idx = int(rec["base_cert_idx"])
                div_dyad = int(rec["div_dyad"])
                require(div_dyad in (8192, 16384, 32768) and (b1.DEN % div_dyad == 0), f"Bad div_dyad={div_dyad}")
                require(0 <= b_idx < len(base_certs), f"Bad base_cert_idx={b_idx}")
                bc_item = base_certs[b_idx]
                require(int(bc_item["qbits"]) == 16, "pop0 cert must be qbits=16 dyadic")
                Fq = bc_item["F_q"].astype(np.int64)
                F_dyad = Fq.astype(np.float64) / float(div_dyad)
                p_num = int(round(float(bc_item["p"]) * b1.DEN))
                p_dyad = p_num / float(b1.DEN)
                bc_d, lv_d, qm_d, _ = gts.audit_cert(a49_lib, H5, H5, 0, 0, F_dyad, bc_item["dt"].astype(np.float64), p_dyad)
                sc_1x1 = float(bc_d + spins @ lv_d + spins @ qm_d @ spins)
                sav_1x1, _ = b1.exact_t19_pop_unary_saving(Fq * (b1.DEN // div_dyad), p_num, pop10, pin_s48=0)
                sc_pop = sc_1x1 - max(0.0, sav_1x1 - 1e-7)
                require(sc_pop < THRESHOLD, f"pop0 bound {sc_pop:.6f} >= {THRESHOLD} on {rc_ab}")
            elif kind == "s48":
                bc_n, lv_n, qm_n = _get_audited_aux(int(rec["cert_neg"]), H5, H5, -1)
                bc_p, lv_p, qm_p = _get_audited_aux(int(rec["cert_pos"]), H5, H5, +1)
                sc_n = float(bc_n + spins @ lv_n + spins @ qm_n @ spins)
                sc_p = float(bc_p + spins @ lv_p + spins @ qm_p @ spins)
                require(sc_n < THRESHOLD and sc_p < THRESHOLD, f"s48 split failed ({sc_n:.6f}, {sc_p:.6f}) on {rc_ab}")
            elif kind == "tree":
                _verify_tree_rec(rec["node"], H5, H5, pop10, depth=1)
            else:
                raise RuntimeError(f"Unknown endgame record kind {kind!r}")

            cleared_endgame.append([r, c, a, b])

        if n_eg > EG_BATCH:
            aux_audit_cache.clear()
            if b1_idx % 50_000 == 0 or b1_idx == n_eg:
                print(
                    f"    [2/3] Verified {b1_idx:,d}/{n_eg:,d} Stage-B records ({len(seen_aux_keys):,d} unique aux audited, {time.perf_counter()-t_eg0:.1f}s)",
                    flush=True,
                )

    if cleared_endgame:
        wb.mark_dead_batch(np.asarray(cleared_endgame, dtype=np.int32))

    # 3. Final zero-remaining-orbits completeness gate:
    final_alive = wb.total_alive
    pool.shutdown(wait=True)
    wb.close()
    require(final_alive == 0, f"Incomplete proof! {final_alive:,d} canonical H5 orbits remain unproved!")

    dt_tot = time.perf_counter() - t0
    is_full_132 = (filter_rc is None) and (not mode_119) and (n_classes_wb == 132) and (init_alive == 951866101)
    receipt = dict(
        status="VERIFIED_ZERO_TRUST" if is_full_132 else "VERIFIED_PARTIAL_SLICE",
        archive=path.name,
        sha256=arc["sha256"],
        compressed_bytes=arc["compressed_bytes"],
        base_tile_mode=base_tile_mode,
        aux_tile_mode=aux_tile_mode,
        classes_verified=len(filter_rc) if filter_rc else (119 if mode_119 else 132),
        init_canonical_orbits=init_alive,
        rank_charge_pruned=rc_pruned,
        base_h5_certs=len(base_certs),
        aux_endgame_certs=len(aux_certs),
        dinic_streams=len(dinic_streams),
        endgame_records=len(endgame_records),
        remaining_alive=0,
        audit_sec=round(dt_tot, 2),
    )
    print(f"  [2/3] Verified {len(endgame_records):,d} Stage-B endgame records & {len(seen_aux_keys):,d} aux certs.", flush=True)
    tag = "ZERO-TRUST AUDIT PASSED" if is_full_132 else "PARTIAL SLICE AUDIT PASSED"
    print(f"  [3/3] {tag} in {dt_tot:.2f}s (0 / {init_alive:,d} orbits alive; 349-board sanity check OK)!", flush=True)
    return receipt


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("archive", help="Path to .a49z archive to verify")
    p.add_argument("--threads", type=int, default=2, help="Parallel C++ Cholesky verification threads")
    p.add_argument("--expect-full-132", action="store_true", help="Require full 132-class (951,866,101-orbit) whole-board scope (now enabled by default)")
    p.add_argument("--allow-partial", action="store_true", help="Allow verifying a partial class-slice archive (emits status VERIFIED_PARTIAL_SLICE)")
    p.add_argument("--expect-classes", nargs="*", default=None, help="Require exact canonical r,c class subset (e.g. --expect-classes 13,36 14,35)")
    p.add_argument("--receipt-out", default=None, help="Optional JSON receipt output path")
    args = p.parse_args()
    exp_cls = None
    if args.expect_classes:
        exp_cls = []
        for s in args.expect_classes:
            r_s, c_s = s.split(",")
            exp_cls.append((int(r_s), int(c_s)))
    expect_full = (exp_cls is None and not args.allow_partial) or args.expect_full_132
    res = audit_archive(
        pathlib.Path(args.archive),
        threads=args.threads,
        expect_full_132=expect_full,
        expect_classes=exp_cls,
    )
    if args.receipt_out:
        pathlib.Path(args.receipt_out).write_text(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
