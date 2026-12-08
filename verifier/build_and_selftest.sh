#!/usr/bin/env bash
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$HERE"

echo "=== Building strict IEEE-754 C++17 zero-trust verifier libraries ==="
g++ -O3 -march=native -ffp-contract=off -std=c++17 \
    -fPIC -shared kere_tile_engine.cpp -o libkere_tile_engine.so

g++ -O3 -march=native -ffp-contract=off -std=c++17 \
    -Wall -Wextra -Werror -pthread -fPIC -shared whole_board_h5.cpp -o libwhole_board_h5.so

g++ -O3 -march=native -std=c++17 \
    -Wall -Wextra -Werror -fPIC -shared a49_exact_flow.cpp -o liba49_exact_flow.so

echo "=== Running C++ and Python verifier self-tests ==="
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 - <<'EOF'
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(".").resolve()))
import gpu_tile_solver as gts
import benchmark_step1 as b1
import compact_archive as ca

def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"SELF-TEST FAILED: {msg}")

a49_lib = gts.load_a49_lib(rebuild=False)
require(a49_lib.a49_self_test() == 0, "a49_self_test failed")
wb_lib = ca.load_wb_lib(rebuild=False)
require(wb_lib.wb_self_test() == 0, "wb_self_test failed")
ef_lib = ca.load_exact_flow_lib(rebuild=False)
require(ef_lib.exact_self_test() == 0, "exact_self_test failed")
b1.self_test_pop_unary()

wb = ca.WholeBoardH5(wb_lib, mode_119=False)
n_cls = wb.num_classes
init_orbits = wb.total_alive
require(n_cls == 132, f"Expected 132 classes, got {n_cls}")
require(init_orbits == 951866101, f"Expected 951,866,101 orbits, got {init_orbits}")
rc_pruned = wb.apply_rank_charge()
require(rc_pruned == 5761324, f"Expected 5,761,324 RankCharge pruned, got {rc_pruned}")
post_rc = wb.total_alive
wb.close()

# Independent Python reference cross-check of the Lean RankCharge predicate on all 132 classes:
H5 = (10, 10, 9, 10, 10)
def lean_axis_charge_excludes(u, own, other, n=49, target=350):
    black = own * other
    white = (n - own) * (n - other)
    if black < target or white < target:
        return True
    if own + other > n:
        return False
    before, cost, cap = 0, 0, min(other, n - own - other)
    for h, ui in zip(H5, u):
        wu = h - ui
        after = n - own - before - wu
        cost += ui * min(before, after, cap)
        before += wu
    return (2 * white + black - cost) < 4 * target

# Count exact G16-canonical orbits pruned by Lean's predicate independently in Python:
by_sum = [[] for _ in range(50)]
for u0 in range(11):
    for u1 in range(11):
        for u2 in range(10):
            for u3 in range(11):
                for u4 in range(11):
                    u = (u0, u1, u2, u3, u4)
                    if u <= u[::-1]:
                        by_sum[sum(u)].append(u)
py_tot = 0
py_pruned = 0
for r in range(25):
    for c in range(r, 50 - r):
        if r * c < 350 or (49 - r) * (49 - c) < 350:
            continue
        ur_list = by_sum[r]
        uc_list = by_sum[c]
        r_dead = [lean_axis_charge_excludes(u, r, c) for u in ur_list]
        c_dead = [lean_axis_charge_excludes(v, c, r) for v in uc_list]
        if r == c:
            n_u = len(ur_list)
            py_tot += n_u * (n_u + 1) // 2
            n_ok = sum(not d for d in r_dead)
            py_pruned += n_u * (n_u + 1) // 2 - n_ok * (n_ok + 1) // 2
        elif r + c == 49:
            # Complement + transpose bijection: (u, v) ~ (comp(v), comp(u))
            idx_r = {u: i for i, u in enumerate(ur_list)}
            phi = [idx_r[min(tuple(h - x for h, x in zip(H5, v)), tuple(h - x for h, x in zip(H5, v))[::-1])] for v in uc_list]
            for a, da in enumerate(r_dead):
                for b, db in enumerate(c_dead):
                    if a <= phi[b]:
                        py_tot += 1
                        if da or db:
                            py_pruned += 1
        else:
            py_tot += len(ur_list) * len(uc_list)
            py_pruned += len(ur_list) * len(uc_list) - sum(not d for d in r_dead) * sum(not d for d in c_dead)
require(py_tot == init_orbits, f"Python canonical orbit count {py_tot} != C++ {init_orbits}")
require(py_pruned == rc_pruned, f"Python Lean-predicate RankCharge count {py_pruned} != C++ {rc_pruned}")

# Input-validation regression tests: path traversal, duplicate/unexpected entries, short buffers, and valid streaming round-trip.
import io, os, subprocess, tempfile, warnings, zipfile
import numpy as np
import audit_compact_proof as acp

def _write_raw_zstd_archive(dst: pathlib.Path, entries: list[tuple[str, np.ndarray]]) -> None:
    zbuf = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        with zipfile.ZipFile(zbuf, "w", compression=zipfile.ZIP_STORED) as zf:
            for ename, arr in entries:
                abuf = io.BytesIO()
                np.save(abuf, arr, allow_pickle=False)
                zf.writestr(ename, abuf.getvalue())
    comp = subprocess.run(["zstd", "-1", "-q", "-c"], input=zbuf.getvalue(), stdout=subprocess.PIPE, check=True).stdout
    dst.write_bytes(ca.ARCHIVE_MAGIC + b"zstd\x00\x00\x00\x00" + comp)

with tempfile.TemporaryDirectory() as td_s:
    td = pathlib.Path(td_s)
    canary = td / "canary.bin"
    canary.write_bytes(b"SAFE")
    sub = td / "sub"
    sub.mkdir()
    prev_env = {k: os.environ.get(k) for k in ("A49_FORCE_STREAM_LOAD", "A49_FORCE_STREAM_LOAD_MEMMAP_ALL")}
    os.environ["A49_FORCE_STREAM_LOAD"] = "1"
    os.environ["A49_FORCE_STREAM_LOAD_MEMMAP_ALL"] = "1"
    try:
        # 1. Path-traversal entry must be rejected before touching files outside scratch dir:
        bad_trav = sub / "trav.a49z"
        _write_raw_zstd_archive(bad_trav, [("../../canary_planes.npy", np.zeros((2, 16), dtype=np.uint8))])
        rejected = False
        try:
            ca.load_compact_archive(bad_trav)
        except RuntimeError:
            rejected = True
        require(rejected, "Path-traversal archive entry was not rejected")
        require(canary.read_bytes() == b"SAFE", "Canary file was modified by traversal test")

        # 2. Unexpected and duplicate entry names must be rejected:
        bad_extra = sub / "extra.a49z"
        _write_raw_zstd_archive(bad_extra, [("unexpected_key.npy", np.zeros(4, dtype=np.uint8))])
        rejected = False
        try:
            ca.load_compact_archive(bad_extra)
        except RuntimeError:
            rejected = True
        require(rejected, "Unexpected archive entry was not rejected")

        bad_dup = sub / "dup.a49z"
        _write_raw_zstd_archive(bad_dup, [("meta_utf8.npy", np.zeros(2, dtype=np.uint8)), ("meta_utf8.npy", np.zeros(2, dtype=np.uint8))])
        rejected = False
        try:
            ca.load_compact_archive(bad_dup)
        except RuntimeError:
            rejected = True
        require(rejected, "Duplicate archive entry was not rejected")

        # 3. Undersized q8 array and out-of-range slot must be rejected by decoder & native boundary:
        bad_short = {
            "base_order_qbits": np.array([8], dtype=np.uint8),
            "base_order_slot": np.array([0], dtype=np.int32),
            "base_pin_s48": np.array([0], dtype=np.int8),
            "base_q8_p": np.array([0.5], dtype=np.float32),
            "base_q8_scales_shuf": np.zeros(10 * 4, dtype=np.uint8),
            "base_q8_dt_shuf": np.zeros(292 * 4, dtype=np.uint8),
            "base_q8_hi8": np.zeros((1, 10, 1), dtype=np.uint8),
        }
        for label, fn in (
            ("LazyCertSequence short hi8", lambda: ca.LazyCertSequence(dict(bad_short), "base_", "zigzag_v1")),
            ("_unpack_cert_list_arrays short hi8", lambda: ca._unpack_cert_list_arrays(dict(bad_short), "base_")),
            ("dequantize_cert short F_q", lambda: ca.dequantize_cert(np.zeros((1, 10), dtype=np.int8), np.ones(10, dtype=np.float32), 8)),
        ):
            rejected = False
            try:
                fn()
            except RuntimeError:
                rejected = True
            require(rejected, f"{label} was not rejected")

        class _TrapLib:
            def a49_audit_cert(self, *args):
                raise RuntimeError("Native a49_audit_cert must not be reached on bad shape")
            def a49_board_lse(self, *args):
                raise RuntimeError("Native a49_board_lse must not be reached on bad shape")

        trap = _TrapLib()
        for label, fn in (
            ("audit_cert short F", lambda: gts.audit_cert(trap, H5, H5, 0, 0, np.zeros((1, 10)), np.ones(292), 0.5)),
            ("audit_cert short dt", lambda: gts.audit_cert(trap, H5, H5, 0, 0, np.zeros((2401, 10)), np.ones(10), 0.5)),
            ("evaluate_349_board_on_cert short F", lambda: acp.evaluate_349_board_on_cert(trap, np.zeros((1, 10)), 0.5, 0)),
        ):
            rejected = False
            try:
                fn()
            except (ValueError, RuntimeError) as exc:
                require("must not be reached" not in str(exc), str(exc))
                rejected = True
            require(rejected, f"{label} was not rejected before native call")

        # 4. Valid streaming + memmap round-trip for both zigzag_v1 and zigzag_v2:
        rng = np.random.default_rng(49001)
        test_cert = dict(
            F_q=rng.integers(-127, 128, size=(2401, 10), dtype=np.int8),
            scales=np.full(10, 0.25, dtype=np.float32),
            qbits=8,
            dt=np.full(292, 2.0, dtype=np.float32),
            p=np.float32(0.5),
            pin_s48=0,
        )
        for codec in ("zigzag_v1", "zigzag_v2"):
            ok_path = sub / f"ok_{codec}.a49z"
            ca.save_compact_archive(
                ok_path,
                base_certs=[test_cert],
                aux_certs=[],
                endgame_records=[],
                dinic_streams=[],
                meta=dict(schema="a49_compact_v1", target=350, coeff_codec=codec, filter_rc=[[13, 36]], mode_119=False),
                zstd_level=1,
                threads=2,
            )
            loaded = ca.load_compact_archive(ok_path)
            require(len(loaded["base_certs"]) == 1 and np.array_equal(loaded["base_certs"][0]["F_q"], test_cert["F_q"]), f"{codec} round-trip mismatch")
    finally:
        for k, v in prev_env.items():
            if v is None:
                os.environ.pop(k, None)
            else:
                os.environ[k] = v

print(f"[OK] All 4 self-tests + input-validation regressions passed (plus Python/Lean RankCharge cross-check: {py_pruned:,d} pruned).")
print(f"[OK] Canonical H5 enumeration: {n_cls} classes, {init_orbits:,d} orbits -> RankCharge pruned {rc_pruned:,d} -> {post_rc:,d} remaining.")
EOF

echo "=== Verifying explicit lower-bound placements for 1 <= n <= 49 ==="
python3 "$HERE/verify_lower_bounds.py"
echo "=== Verifier stack ready. To audit a49_compact_proof.a49z, run: ==="
echo "  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -u $HERE/audit_compact_proof.py /path/to/a49_compact_proof.a49z --expect-full-132 --threads 16 --receipt-out a49_compact_proof.receipt.json"
