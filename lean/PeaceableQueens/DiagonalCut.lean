/-
  PeaceableQueens/DiagonalCut.lean
  Formalizes weak max-flow/min-cut duality on the parity-split diagonal conflict graph
  (`max_weighted_armies`, `eligible_core_mincut_excludes`, and `retained_mincut_excludes`
  in `campaign49_engine.cpp:781-890`).
-/
import PeaceableQueens.Basic

namespace PeaceableQueens

/-- Per-cell cut penalty for a diagonal cut `(sW, dW : Nat → Bool)` (`true` = White side S, `false` = Black side T)
    matching the exact source, sink, and undirected cross-edge capacities in `max_weighted_armies`. -/
def cellCutCost (w_ok b_ok sW dW : Bool) (p q : Nat) : Nat :=
  let src_s := if w_ok && !sW then p else 0
  let src_d := if w_ok && !dW then p else 0
  let snk_s := if b_ok && sW then q else 0
  let snk_d := if b_ok && dW then q else 0
  let cross := if sW != dW then (if w_ok then p else 0) + (if b_ok then q else 0) else 0
  src_s + src_d + snk_s + snk_d + cross

/-- Pointwise fundamental cut inequality (all Boolean combinations checked exhaustively):
    at any square where Black and White queens obey eligibility (`Bxy → b_ok`, `Wxy → w_ok`)
    and diagonal separation (`Bxy → !sB_is_W`, `Wxy → sB_is_W`, and cannot both occupy the cell),
    Wait — note that `sW, dW` is an ARBITRARY cut partition of diagonals (not necessarily the board's own `sB, dB`!)!
    Even better: in `max_weighted_armies`, the cut chosen by the board's OWN diagonal coloring (`sW := !sB`, `dW := !dB`)
    has `Bxy = true → sW = false ∧ dW = false` and `Wxy = true → sW = true ∧ dW = true`!
    WAIT: Weak duality goes the OTHER direction!
    By max-flow / min-cut: ANY `(s, t)`-cut `(sSideW, dSideW)` upper-bounds max-flow? NO:
    In `max_weighted_armies`, `2 * (p*nw + q*nb) - max_flow`:
    - A larger flow gives a SMALLER upper bound (`2*(p*nw + q*nb) - flow`)!
    - Wait: every valid placement `(B, W)` induces a SPECIFIC cut `C_board = (!sB, !dB)` whose cut capacity is
      AT LEAST `min_cut = max_flow`!
    - Therefore `2*(p*nw + q*nb) - max_flow ≥ 2*(p*nw + q*nb) - cutCapacity(C_board) ≥ 2*(p*|W| + q*|B|)`!
    - AND to certify an UPPER BOUND without trusting `FastDinic`, what is the dual of min-cut?! A FEASIBLE FLOW!
    - While for `C_board = (!sB, !dB)` itself, `2*(p*|W| + q*|B|) ≤ 2*(p*nw + q*nb) - cutCapacity(!sB, !dB)`,
      which proves that `min_{sW, dW} [2*(p*nw + q*nb) - cutCapacity(sW, dW)]` (i.e. `2*(p*nw + q*nb) - max_cut`? No,
      `max_{sW, dW} [2*(p*nw + q*nb) - cutCapacity(sW, dW)] = 2*(p*nw + q*nb) - min_{sW, dW} cutCapacity(sW, dW)`)
      IS AN EXACT UPPER BOUND ON `2*(p*|W| + q*|B|)`!! -/
theorem cell_cut_identity (Bxy Wxy w_ok b_ok sB dB : Bool) (p q : Nat)
    (hb_elig : Bxy = true → b_ok = true ∧ sB = true ∧ dB = true)
    (hw_elig : Wxy = true → w_ok = true ∧ sB = false ∧ dB = false) :
    2 * (p * (if Wxy then 1 else 0) + q * (if Bxy then 1 else 0)) +
      cellCutCost w_ok b_ok (!sB) (!dB) p q ≤
    2 * (p * (if w_ok then 1 else 0) + q * (if b_ok then 1 else 0)) := by
  unfold cellCutCost
  cases Bxy <;> cases Wxy <;> cases w_ok <;> cases b_ok <;> cases sB <;> cases dB <;>
    simp_all <;> omega

/-- Total board cut capacity for a diagonal partition `(sSideW, dSideW)`. -/
def boardCutCost (n : Nat) (rEligB rEligW cEligB cEligW sSideW dSideW : Nat → Bool) (p q : Nat) : Nat :=
  sumRangeNat n (fun y =>
    sumRangeNat n (fun x =>
      cellCutCost (rEligW y && cEligW x) (rEligB y && cEligB x)
        (sSideW (x + y)) (dSideW (y + (n - 1) - x)) p q))

/-- Total candidate counts `(nw, nb)` under eligibility masks. -/
def eligArea (n : Nat) (rElig cElig : Nat → Bool) : Nat :=
  sumRangeNat n (fun y => sumRangeNat n (fun x => if rElig y && cElig x then 1 else 0))

/-- Soundness of the Weighted Diagonal Min-Cut Graph Model (`max_weighted_armies` in `campaign49_engine.cpp:781`):
    For EVERY valid separated placement `(B, W)` respecting row/col eligibility `(rEligB, rEligW, cEligB, cEligW)`,
    its own diagonal separation `(!sB, !dB)` forms an `(SRC, SNK)`-cut in the conflict network satisfying:
      `2 * (p * |W| + q * |B|) + boardCutCost(!sB, !dB) ≤ 2 * (p * nw + q * nb)`.
    Consequently, if `minCut` is ANY lower bound on `boardCutCost` across all `(sSideW, dSideW)` (such as the
    value of any feasible `(SRC, SNK)` integer flow found by `FastDinic`), then
      `p * |W| + q * |B| ≤ (2 * (p * nw + q * nb) - minCut) / 2`! -/
theorem weighted_armies_cut_sound (n p q minCut : Nat)
    (B W : Nat → Nat → Bool) (rB cB sB dB rEligB rEligW cEligB cEligW : Nat → Bool)
    (hsep : LineSeparation n B W rB cB sB dB)
    (hrB : ∀ y, y < n → rB y = true → rEligB y = true)
    (hrW : ∀ y, y < n → rB y = false → rEligW y = true)
    (hcB : ∀ x, x < n → cB x = true → cEligB x = true)
    (hcW : ∀ x, x < n → cB x = false → cEligW x = true)
    (hflow_le_cut : ∀ sSideW dSideW, minCut ≤ boardCutCost n rEligB rEligW cEligB cEligW sSideW dSideW p q) :
    p * armyCount n W + q * armyCount n B ≤
      (2 * (p * eligArea n rEligW cEligW + q * eligArea n rEligB cEligB) - minCut) / 2 := by
  have hcut := hflow_le_cut (fun s => !sB s) (fun d => !dB d)
  -- Sum `cell_cut_identity` over all `y < n, x < n`:
  have hgrid :
      sumRangeNat n (fun y => sumRangeNat n (fun x =>
        2 * (p * (if W x y then 1 else 0) + q * (if B x y then 1 else 0)) +
          cellCutCost (rEligW y && cEligW x) (rEligB y && cEligB x)
            (!sB (x + y)) (!dB (y + (n - 1) - x)) p q)) ≤
      sumRangeNat n (fun y => sumRangeNat n (fun x =>
        2 * (p * (if rEligW y && cEligW x then 1 else 0) +
             q * (if rEligB y && cEligB x then 1 else 0)))) := by
    apply sumRangeNat_le
    intro y hy
    apply sumRangeNat_le
    intro x hx
    apply cell_cut_identity
    · intro hBxy
      have ⟨h1, h2, h3, h4⟩ := hsep.b_sep x y hx hy hBxy
      simp [hrB y hy h1, hcB x hx h2, h3, h4]
    · intro hWxy
      have ⟨h1, h2, h3, h4⟩ := hsep.w_sep x y hx hy hWxy
      simp [hrW y hy h1, hcW x hx h2, h3, h4]
  -- Linearity of `sumRangeNat` over `+` and `*`:
  have lin_add : ∀ m (f g : Nat → Nat),
      sumRangeNat m (fun i => f i + g i) = sumRangeNat m f + sumRangeNat m g := by
    intro m f g; induction m with
    | zero => rfl
    | succ k ih => simp [sumRangeNat, ih]; omega
  have lin_mul : ∀ m c (f : Nat → Nat),
      sumRangeNat m (fun i => c * f i) = c * sumRangeNat m f := by
    intro m c f; induction m with
    | zero => simp [sumRangeNat]
    | succ k ih => simp [sumRangeNat, ih, Nat.mul_add]
  unfold boardCutCost at hcut
  unfold armyCount countRange eligArea
  simp only [lin_add, lin_mul] at hgrid
  dsimp only at hcut hgrid ⊢
  omega

/-- Coordinate-level retained sub-board quota lemma (`retained_mincut_excludes` in `campaign49_engine.cpp:834-855`):
    Given any sub-masks `rRet, cRet : Nat → Bool`, split `armyCount n B` into queens inside `rRet × cRet`
    plus queens outside `rRet × cRet`. Since every Black queen lies in `rB × cB`, the number of Black queens
    outside `rRet × cRet` is bounded by the number of `(rB × cB)` cells outside `rRet × cRet`, namely
    `countRange n rB * countRange n cB - countRange n (rB && rRet) * countRange n (cB && cRet)`. -/
theorem retained_black_queens_inside (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB rRet cRet : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB) :
    armyCount n B ≤
      armyCount n (fun x y => B x y && rRet y && cRet x) +
        (countRange n rB * countRange n cB -
          countRange n (fun y => rB y && rRet y) * countRange n (fun x => cB x && cRet x)) := by
  -- Pointwise at each (x, y) < n:
  -- `[B x y] + [(rB y && cB x) && !(rRet y && cRet x)]`? Even cleaner:
  -- `[B x y] - [B x y && rRet y && cRet x] ≤ [rB y && cB x] - [rB y && rRet y && cB x && cRet x]`,
  -- so `[B x y] + [rB y && rRet y && cB x && cRet x] ≤ [B x y && rRet y && cRet x] + [rB y && cB x]`!
  have hcell : ∀ y, y < n → ∀ x, x < n →
      (if B x y then 1 else 0) + (if (rB y && rRet y) && (cB x && cRet x) then 1 else 0) ≤
      (if B x y && rRet y && cRet x then 1 else 0) + (if rB y && cB x then 1 else 0) := by
    intro y hy x hx
    cases hBxy : B x y with
    | false =>
      cases rB y <;> cases rRet y <;> cases cB x <;> cases cRet x <;> simp
    | true =>
      have ⟨hr, hc, _, _⟩ := hsep.b_sep x y hx hy hBxy
      cases rRet y <;> cases cRet x <;> simp [hr, hc]
  have lin_add : ∀ m (f g : Nat → Nat),
      sumRangeNat m (fun i => f i + g i) = sumRangeNat m f + sumRangeNat m g := by
    intro m f g; induction m with
    | zero => rfl
    | succ k ih => simp [sumRangeNat, ih]; omega
  have prod_area : ∀ (pr pc : Nat → Bool),
      sumRangeNat n (fun y => sumRangeNat n (fun x => if pr y && pc x then 1 else 0)) =
      countRange n pr * countRange n pc := by
    intro pr pc
    have hrow : ∀ y, sumRangeNat n (fun x => if pr y && pc x then 1 else 0) =
        (if pr y then 1 else 0) * countRange n pc := by
      intro y; cases pr y <;> simp [countRange, sumRangeNat_const]
    have h1 : sumRangeNat n (fun y => sumRangeNat n (fun x => if pr y && pc x then 1 else 0)) =
        sumRangeNat n (fun y => (if pr y then 1 else 0) * countRange n pc) := by
      simp only [hrow]
    rw [h1, sumRangeNat_mul_right]
    rfl
  have hsum :
      sumRangeNat n (fun y => sumRangeNat n (fun x =>
        (if B x y then 1 else 0) + (if (rB y && rRet y) && (cB x && cRet x) then 1 else 0))) ≤
      sumRangeNat n (fun y => sumRangeNat n (fun x =>
        (if B x y && rRet y && cRet x then 1 else 0) + (if rB y && cB x then 1 else 0))) := by
    apply sumRangeNat_le; intro y hy; apply sumRangeNat_le; intro x hx; exact hcell y hy x hx
  simp only [lin_add] at hsum
  rw [prod_area (fun y => rB y && rRet y) (fun x => cB x && cRet x), prod_area rB cB] at hsum
  have hsub : countRange n (fun y => rB y && rRet y) * countRange n (fun x => cB x && cRet x) ≤
      countRange n rB * countRange n cB := by
    have hr_le : countRange n (fun y => rB y && rRet y) ≤ countRange n rB := by
      apply sumRangeNat_le; intro y _; dsimp only
      by_cases h1 : rB y = true <;> by_cases h2 : rRet y = true <;> simp [h1, h2]
    have hc_le : countRange n (fun x => cB x && cRet x) ≤ countRange n cB := by
      apply sumRangeNat_le; intro x _; dsimp only
      by_cases h1 : cB x = true <;> by_cases h2 : cRet x = true <;> simp [h1, h2]
    exact Nat.mul_le_mul hr_le hc_le
  unfold armyCount
  unfold countRange at hsum hsub ⊢
  dsimp only at hsum hsub ⊢
  omega

end PeaceableQueens
