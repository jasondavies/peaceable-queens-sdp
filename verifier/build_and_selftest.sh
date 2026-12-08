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

a49_lib = gts.load_a49_lib(rebuild=False)
assert a49_lib.a49_self_test() == 0, "a49_self_test failed"
wb_lib = ca.load_wb_lib(rebuild=False)
assert wb_lib.wb_self_test() == 0, "wb_self_test failed"
ef_lib = ca.load_exact_flow_lib(rebuild=False)
assert ef_lib.exact_self_test() == 0, "exact_self_test failed"
b1.self_test_pop_unary()

wb = ca.WholeBoardH5(wb_lib, mode_119=False)
n_cls = wb.num_classes
init_orbits = wb.total_alive
assert n_cls == 132, f"Expected 132 classes, got {n_cls}"
assert init_orbits == 951866101, f"Expected 951,866,101 orbits, got {init_orbits}"
rc_pruned = wb.apply_rank_charge()
assert rc_pruned == 5761324, f"Expected 5,761,324 RankCharge pruned, got {rc_pruned}"
post_rc = wb.total_alive
wb.close()
print(f"[OK] All 4 self-tests passed.")
print(f"[OK] Canonical H5 enumeration: {n_cls} classes, {init_orbits:,d} orbits -> RankCharge pruned {rc_pruned:,d} -> {post_rc:,d} remaining.")
EOF

echo "=== Verifying explicit lower-bound placements for 1 <= n <= 49 ==="
python3 "$HERE/verify_lower_bounds.py"
echo "=== Verifier stack ready. To audit a49_compact_proof.a49z, run: ==="
echo "  OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -u $HERE/audit_compact_proof.py /path/to/a49_compact_proof.a49z --expect-full-132 --threads 16 --receipt-out a49_compact_proof.receipt.json"
