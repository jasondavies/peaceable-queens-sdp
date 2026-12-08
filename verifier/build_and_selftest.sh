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
print(f"[OK] All 4 self-tests passed (plus Python/Lean RankCharge cross-check: {py_pruned:,d} pruned).")
print(f"[OK] Canonical H5 enumeration: {n_cls} classes, {init_orbits:,d} orbits -> RankCharge pruned {rc_pruned:,d} -> {post_rc:,d} remaining.")
EOF

echo "=== Verifying explicit lower-bound placements for 1 <= n <= 49 ==="
python3 "$HERE/verify_lower_bounds.py"
echo "=== Verifier stack ready. To audit a49_compact_proof.a49z, run: ==="
echo "  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -u $HERE/audit_compact_proof.py /path/to/a49_compact_proof.a49z --expect-full-132 --threads 16 --receipt-out a49_compact_proof.receipt.json"
