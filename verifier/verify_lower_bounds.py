#!/usr/bin/env python3
"""Independent zero-dependency verifier for the explicit lower-bound witnesses
proving:
  1. a(n) >= floor(7 n^2 / 48) for every 1 <= n <= 48, and
  2. a(49) >= 349 (both the 349W/351B placement in Proposition 2 and the
     349W/349B positive-control placement checked by audit_compact_proof.py).

For every board, this script reconstructs the white and black queen squares
from the line-colouring intervals, verifies directly that NO white queen and
black queen share a row, column, sum diagonal, or difference diagonal, and
confirms min(|W|, |B|) >= target.
"""
from __future__ import annotations

import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_PATH = ROOT / "validation" / "lower_bounds_1_49.json"


def build_squares(spec: dict) -> tuple[list[tuple[int, int]], list[tuple[int, int]]]:
    n = int(spec["n"])
    r0 = int(spec["r0"])
    c1, c2, c3 = (int(v) for v in spec["c"])
    s0 = int(spec["s0"])
    d_int = [(int(a), int(b)) for a, b in spec["d_int"]]
    d_extra = {int(v) for v in spec.get("d_extra", [])}

    white: list[tuple[int, int]] = []
    black: list[tuple[int, int]] = []
    for y in range(n):
        wr = y < r0
        for x in range(n):
            wc = (x < c1) or (c2 <= x < c3)
            ws = (x + y) < s0
            d = x - y
            wd = (d in d_extra) or any(a <= d <= b for a, b in d_int)
            if wr and wc and ws and wd:
                white.append((x, y))
            elif (not wr) and (not wc) and (not ws) and (not wd):
                black.append((x, y))
    return white, black


def check_peaceable(n: int, white: list[tuple[int, int]], black: list[tuple[int, int]]) -> None:
    w_rows, w_cols, w_sums, w_diffs = set(), set(), set(), set()
    for x, y in white:
        if not (0 <= x < n and 0 <= y < n):
            raise RuntimeError(f"Out-of-bounds white queen ({x},{y}) for n={n}")
        w_rows.add(y)
        w_cols.add(x)
        w_sums.add(x + y)
        w_diffs.add(x - y)
    for x, y in black:
        if not (0 <= x < n and 0 <= y < n):
            raise RuntimeError(f"Out-of-bounds black queen ({x},{y}) for n={n}")
        if (y in w_rows) or (x in w_cols) or ((x + y) in w_sums) or ((x - y) in w_diffs):
            raise RuntimeError(f"Attack detected at black queen ({x},{y}) for n={n}")


def main() -> int:
    data = json.loads(DATA_PATH.read_text())
    entries = data["witnesses_1_48"]
    seen = set()
    for spec in entries:
        n = int(spec["n"])
        seen.add(n)
        floor_val = (7 * n * n) // 48
        if int(spec["floor"]) != floor_val:
            raise RuntimeError(f"Mismatched floor for n={n}")
        white, black = build_squares(spec)
        check_peaceable(n, white, black)
        if len(white) != int(spec["W"]) or len(black) != int(spec["B"]):
            raise RuntimeError(f"Count mismatch for n={n}: got ({len(white)},{len(black)})")
        if min(len(white), len(black)) < floor_val:
            raise RuntimeError(f"Lower bound failed for n={n}: min({len(white)},{len(black)}) < {floor_val}")
    if seen != set(range(1, 49)):
        raise RuntimeError(f"Missing board sizes in 1..48: {set(range(1, 49)) - seen}")
    print(f"[OK] Verified all 48 lower-bound placements (1 <= n <= 48): a(n) >= floor(7n^2/48), 0 conflicts.")

    expected_49 = {"proposition_2_349W_351B", "audit_positive_control_349W_349B"}
    w49 = data.get("witnesses_49", {})
    if not isinstance(w49, dict) or set(w49.keys()) != expected_49:
        raise RuntimeError(f"Expected n=49 witness keys {sorted(expected_49)}, got {sorted(w49.keys()) if isinstance(w49, dict) else type(w49)}")
    for label in sorted(expected_49):
        spec = w49[label]
        if int(spec.get("n", -1)) != 49:
            raise RuntimeError(f"n=49 ({label}) has bad n={spec.get('n')!r}")
        white, black = build_squares(spec)
        check_peaceable(49, white, black)
        if len(white) != int(spec["W"]) or len(black) != int(spec["B"]):
            raise RuntimeError(f"n=49 ({label}) count mismatch: got ({len(white)},{len(black)})")
        if min(len(white), len(black)) < 349:
            raise RuntimeError(f"n=49 ({label}) failed >= 349")
        print(f"[OK] Verified n=49 placement '{label}': W={len(white)}, B={len(black)}, 0 conflicts.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
