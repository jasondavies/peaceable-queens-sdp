# The first shortfall in the floor formula for peaceable queens

How many queens can two equally large armies place on an $n \times n$ chessboard if opposing queens may never attack? We prove unconditionally that **`a(49) = 349`**, one below the proposed finite formula $\lfloor 7 \cdot 49^2 / 48 \rfloor = 350$. Alongside explicit conflict-free placements showing $a(n) \ge \lfloor 7n^2/48 \rfloor$ for every $1 \le n \le 48$, this establishes that **$n = 49$ is the smallest board where $a(n)$ falls short of $\lfloor 7n^2/48 \rfloor$**.

[Read the paper (PDF)](paper/peaceable-queens-sdp.pdf) · [LaTeX source](paper/peaceable-queens-sdp.tex) · [Zero-trust audit receipt](validation/a49_compact_proof.receipt.json) · [Certificate archive (`v1`, Hugging Face)](https://huggingface.co/datasets/jasondavies/peaceable-queens-sdp/tree/v1)

## Zero-trust audit summary

The upper bound $a(49) \le 349$ (excluding $350$ across all $132$ canonical area-feasible row/column count classes) was independently verified on CPU (zero GPU, zero CUDA, zero PyTorch) on an AMD Ryzen 7 9700X (16 threads, `g++ 13.3.0`, strict IEEE-754 `-ffp-contract=off`):

| Quantity | Verified value |
| --- | ---: |
| Archive (`a49_compact_v1`, [Hugging Face `v1`](https://huggingface.co/datasets/jasondavies/peaceable-queens-sdp/tree/v1)) | `a49_compact_proof.a49z` |
| Compressed size | `193,031,677,779` bytes (`179.77 GiB`) |
| Archive SHA-256 | `ce6037f9a8ea9f9498f7daa169eedf176a2ac822fd6b81c5bce8d8ebccd9c39f` |
| Canonical $(r,c)$ classes | `132` (`4,132,252,262` raw $H_5$ pairs → `951,866,101` $G_{16}$ orbits) |
| Pruned by 1D rank-charge (Lean-4 verified) | `5,761,324` (`946,104,777` remaining) |
| Base $H_5$ $T_{19}$-tiled SDP certificates audited & swept | `4,086,655` (`4,086,648` base set-cover + `7` retained for `pop0`; all `4,086,655` swept, killing `945,730,268` orbits) |
| Stage-B endgame records verified | `374,509` (`7` `pop0`, `148,981` `s48`, `225,521` `tree` with `2,630,339` cert + `18` Dinic/PQ leaves) |
| Auxiliary $T_{19}$ certificates audited | `2,922,103` (`297,962` pinned $S_{48}=\pm 1$ + `2,624,141` unique unpinned tree leaves) |
| Final surviving canonical orbits | **`0`** |
| $349$-board regression sanity check | Passed on all `4,086,655` base certificates |
| Total pure-CPU replay time (16 threads) | **`31,007.12 s`** (`8 h 36 m 47 s`) |

## Repository layout

This repository contains everything needed to build the verifier, check the Lean 4 formalisation, verify all lower-bound placements for $1 \le n \le 49$, and replay the full whole-board audit (the `179.77 GiB` certificate archive itself is not tracked in git):

- `paper/` — LaTeX source (`peaceable-queens-sdp.tex`) and compiled PDF (`peaceable-queens-sdp.pdf`).
- `verifier/` — Exact pure-CPU zero-trust verifier stack (Python 3 + NumPy + strict IEEE-754 C++17):
  - `audit_compact_proof.py` — standalone zero-trust `.a49z` CLI auditor (full 132-class whole-board scope enforced by default; zero Python `assert`s).
  - `compact_archive.py`, `gpu_tile_solver.py`, `benchmark_step1.py` — streaming `zstd` archive reader, delta-bitplane dequantiser, ctypes bridges, and exact 64-bit integer `pop0` unary-transfer helpers (no PyTorch or CUDA dependencies).
  - `kere_tile_engine.cpp` — error-bounded binary64 $T_{19}$ tiled $\ker(E)$ Cholesky verifier (`a49_audit_cert`, `a49_self_test`).
  - `whole_board_h5.cpp` — deterministic $G_{16} = D_4 \times \mathbb{Z}_2$ canonical $H_5$ orbit engine, 1D rank-charge filter, and 16-way batch sweeper (`wb_self_test`).
  - `a49_exact_flow.cpp` — exact 64-bit integer Dinic maximum-flow and Picard–Queyranne residual-cut verifier (`exact_self_test`).
  - `build_and_selftest.sh` — compiles all three shared libraries with strict IEEE-754 flags and runs all built-in self-tests (including a Python cross-check of the Lean rank-charge predicate) + lower-bound checks.
  - `verify_lower_bounds.py` — independent square-by-square attack checker for all $48$ placements ($1 \le n \le 48$) and both $49 \times 49$ witnesses.
- `lean/` — Pure Lean 4 (`v4.34.0`, no Mathlib, zero external axioms) formalisation of canonical $(r,c)$ symmetry (`Symmetry.lean`), the 1D rank-charge inequality and block pruning rule on both row and column axes (`RankChargeCore.lean`, `RankChargeProof.lean`, `RankCharge.lean`), and the integer ($\mathbb{Z}$) algebraic core of the $T_{19}$ tile summation, Cholesky residual identity, and single-split subblock conservation (`KerESdp.lean`, `KerET19.lean`). Real-valued Helmert bases and binary64 rounding bounds are proved in Section 4 and Appendix B of the paper rather than in Lean.
- `validation/` — Authoritative full-board audit receipt (`a49_compact_proof.receipt.json`), full audit log (`a49_compact_proof.audit.log`), explicit lower-bound witness table (`lower_bounds_1_49.json`), and SHA-256 digests of all verifier and Lean source files (`verifier_sha256.txt`).

## Reproducing the verification

### 1. Build the CPU verifier and run self-tests + lower-bound checks

Requires Python 3 with NumPy, `g++` (C++17), and `zstd`:

```sh
./verifier/build_and_selftest.sh
```

### 2. Re-check the Lean 4 formalisation (optional, requires Lean 4 `v4.34.0`)

```sh
(cd lean && lake build)
```

### 3. Download the archive and replay the full 132-class zero-trust audit on CPU

Download `a49_compact_proof.a49z` (SHA-256 `ce6037f9a8ea9f9498f7daa169eedf176a2ac822fd6b81c5bce8d8ebccd9c39f`) from the versioned Hugging Face dataset ([`jasondavies/peaceable-queens-sdp`, tag `v1`](https://huggingface.co/datasets/jasondavies/peaceable-queens-sdp/tree/v1)):

```sh
hf download jasondavies/peaceable-queens-sdp a49_compact_proof.a49z \
    --revision v1 --local-dir .

OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -u \
    verifier/audit_compact_proof.py ./a49_compact_proof.a49z \
    --threads 16 --receipt-out a49_compact_proof.receipt.json
```

The archive's parent directory **must be writable**: the streaming loader creates temporary memmaps (`.a49_load_<pid>_*`) beside the archive as well as in `/dev/shm`. In the recorded replay of the `179.77 GiB` archive, the loader used `101.21 GiB` of disk scratch on the archive's filesystem (in addition to the archive itself), `120.61 GiB` in `/dev/shm`, and `8.12 GiB` of RAM, cleaning all temporary files automatically on exit. It enforces full 132-class whole-board scope by default and writes a `VERIFIED_ZERO_TRUST` JSON receipt only after confirming zero surviving orbits and all base sanity checks.

## Build the paper

From the repository root, using a TeX installation with `pdfLaTeX`, `latexmk`, `TikZ`, and Latin Modern:

```sh
mkdir -p build
latexmk -pdf -halt-on-error -outdir=build paper/peaceable-queens-sdp.tex
cp build/peaceable-queens-sdp.pdf paper/peaceable-queens-sdp.pdf
```
