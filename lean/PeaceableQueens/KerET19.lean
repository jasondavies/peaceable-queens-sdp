/-
  PeaceableQueens/KerET19.lean
  Machine-checked Lean 4 soundness formalization for the Compact Whole-Board `a(49) = 349`
  (`T = 350`) certificate upgrades (`kere_tile_engine.cpp` & `audit_compact_proof.py`):

    1. General 1D & 2D Disjoint Rectangular Tile-Partition Summation (`sumRange_partition`,
       `sumRange2D_tile_partition`), plus machine-checked verification that the palindromic
       19-block partition `T19 = [2,2,3,3, 3,3,2,2, 3,3,3, 2,2,3,3, 3,3,2,2]` partitions `[0, 49)`
       into 19 positive blocks (`361` disjoint `{2,3}×{2,3}` tiles on `49 × 49`) with exact
       palindrome symmetry (`t19Widths (18 - t) = t19Widths t`, preserving `G16 = D4 × Z2_color`).
    2. Tiled Joint Line-State Dominance (`board_tiled_10monomial_sum_bound` and
       `board_t19_10monomial_sum_bound`): tightens 1×1 16-corner cell bounds by maximizing
       jointly over consistent line colorings `(rB, cB, sB, dB)` on each tile (`tile_mode = 1`),
       supporting optional `S_48 = ±1` main-antidiagonal pinning (`PinSpec`).
    3. Full Tiled `ker(E)` Cholesky Residual-Verified Upper Bound (`kerE_tiled_certificate_upper_bound`
       and `kerE_t19_certificate_upper_bound`).
    4. Stage-B Case-Split Combinators:
       - `s48_two_way_bound`: exhaustive `sB 48 = false` (`S_48 = -1`) ∨ `sB 48 = true` (`S_48 = +1`)
         elimination (`B3` records in `audit_compact_proof.py`).
       - `countRange_subblock_split` & `block_split_exhaustive_bound`: exact conservation and
         range bounds `ua + ub = u`, `ua ≤ wa`, `ub ≤ wb` for recursive block splits (`B4` tree records).

  Zero external axioms; pure Lean 4 core (no Mathlib).
-/
import PeaceableQueens.Basic
import PeaceableQueens.Certificate
import PeaceableQueens.KerESdp

namespace PeaceableQueens

/-! ### Section 1: 1D & 2D Contiguous Tile-Partition Summation Identities -/

theorem sumRange_append (a b : Nat) (f : Nat → Int) :
    sumRange (a + b) f = sumRange a f + sumRange b (fun i => f (a + i)) := by
  induction b with
  | zero =>
    simp [sumRange]
  | succ k ih =>
    have hstep : a + (k + 1) = (a + k) + 1 := by omega
    rw [hstep]
    simp only [sumRange, ih]
    omega

theorem sumRangeNat_append (a b : Nat) (f : Nat → Nat) :
    sumRangeNat (a + b) f = sumRangeNat a f + sumRangeNat b (fun i => f (a + i)) := by
  induction b with
  | zero =>
    simp [sumRangeNat]
  | succ k ih =>
    have hstep : a + (k + 1) = (a + k) + 1 := by omega
    rw [hstep]
    simp only [sumRangeNat, ih]
    omega

/-- Contiguous 1D partition predicate: `nt` blocks with starting offsets `starts` and widths `widths`
    partition `[0, n)`. -/
structure IsAxisPartition (n nt : Nat) (starts widths : Nat → Nat) : Prop where
  start_zero : starts 0 = 0
  step_eq : ∀ t, t < nt → starts (t + 1) = starts t + widths t
  end_eq : starts nt = n

theorem axisPartition_in_bounds {n nt : Nat} {starts widths : Nat → Nat}
    (hp : IsAxisPartition n nt starts widths) :
    ∀ t d, t < nt → d < widths t → starts t + d < n := by
  have hmono : ∀ k, k ≤ nt → starts k ≤ n := by
    intro k hk
    -- Downward induction on `nt - k`:
    suffices haux : ∀ rem k, k + rem = nt → starts k ≤ n by
      exact haux (nt - k) k (by omega)
    intro rem
    induction rem with
    | zero =>
      intro k hk0
      have hkeq : k = nt := by omega
      subst hkeq
      rw [hp.end_eq]
      exact Nat.le_refl n
    | succ r ihr =>
      intro k hkr
      have hlt : k < nt := by omega
      have hnext : starts (k + 1) ≤ n := ihr (k + 1) (by omega)
      have hst := hp.step_eq k hlt
      omega
  intro t d ht hd
  have h1 : starts (t + 1) ≤ n := hmono (t + 1) (by omega)
  have h2 := hp.step_eq t ht
  omega

/-- General 1D partition summation: summing over `[0, n)` equals summing over all `nt` blocks. -/
theorem sumRange_partition (n nt : Nat) (starts widths : Nat → Nat)
    (hp : IsAxisPartition n nt starts widths) (f : Nat → Int) :
    sumRange n f =
      sumRange nt (fun t => sumRange (widths t) (fun d => f (starts t + d))) := by
  have hprefix : ∀ k, k ≤ nt →
      sumRange (starts k) f =
        sumRange k (fun t => sumRange (widths t) (fun d => f (starts t + d))) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [hp.start_zero]
      rfl
    | succ m ihm =>
      intro hm
      have hlt : m < nt := by omega
      rw [hp.step_eq m hlt, sumRange_append, ihm (by omega)]
      rfl
  rw [← hp.end_eq]
  exact hprefix nt (Nat.le_refl nt)

/-- General 2D disjoint rectangular tile summation over `[0, ny) × [0, nx)`. -/
theorem sumRange2D_tile_partition
    (ny nty : Nat) (startsY widthsY : Nat → Nat) (hpY : IsAxisPartition ny nty startsY widthsY)
    (nx ntx : Nat) (startsX widthsX : Nat → Nat) (hpX : IsAxisPartition nx ntx startsX widthsX)
    (g : Nat → Nat → Int) :
    sumRange ny (fun y => sumRange nx (fun x => g y x)) =
      sumRange nty (fun ty =>
        sumRange ntx (fun tx =>
          sumRange (widthsY ty) (fun dy =>
            sumRange (widthsX tx) (fun dx => g (startsY ty + dy) (startsX tx + dx))))) := by
  rw [sumRange_partition ny nty startsY widthsY hpY]
  apply sumRange_congr
  intro ty _
  have hinner :
      sumRange (widthsY ty) (fun dy => sumRange nx (fun x => g (startsY ty + dy) x)) =
      sumRange (widthsY ty) (fun dy =>
        sumRange ntx (fun tx =>
          sumRange (widthsX tx) (fun dx => g (startsY ty + dy) (startsX tx + dx)))) := by
    apply sumRange_congr
    intro dy _
    exact sumRange_partition nx ntx startsX widthsX hpX (fun x => g (startsY ty + dy) x)
  rw [hinner, sumRange_comm]

/-! ### Section 2: Concrete Palindromic `T19` Partition of `49` (`kere_tile_engine.cpp:37`) -/

def t19WidthsList : List Nat :=
  [2, 2, 3, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2, 3, 3, 3, 3, 2, 2]

def t19Widths (t : Nat) : Nat :=
  t19WidthsList.getD t 0

def t19Starts : Nat → Nat
  | 0 => 0
  | t + 1 => t19Starts t + t19Widths t

theorem t19Starts_total : t19Starts 19 = 49 := by decide

theorem isAxisPartition_t19 : IsAxisPartition 49 19 t19Starts t19Widths where
  start_zero := rfl
  step_eq := fun _ _ => rfl
  end_eq := t19Starts_total

/-- `T19` is palindromic (`t19Widths (18 - t) = t19Widths t`), guaranteeing exact `D4` invariance
    of the `T19 × T19` tile bound across all 8 dihedral board symmetries! -/
theorem t19Widths_palindromic : ∀ t, t < 19 → t19Widths (18 - t) = t19Widths t := by
  decide

/-! ### Section 3: Optional `S_48` Pinning & Joint Tile Dominance (`tile_mode = 1`) -/

/-- Optional line-pinning constraint on sum-diagonal `s_idx` (for `pin_s48` in `{-1, 0, +1}` at `s_idx = 48`).
    Recall `Certificate.pm1` maps `false ↦ +1` (White) and `true ↦ -1` (Black):
    - `none`       (`pin_s48 = 0`)  : unconstrained
    - `some false` (`pin_s48 = +1`) : requires `sB s_idx = false` (`pm1 (sB s_idx) = +1`)
    - `some true`  (`pin_s48 = -1`) : requires `sB s_idx = true`  (`pm1 (sB s_idx) = -1`) -/
def PinSpec (pin : Option Bool) (s_idx : Nat) (sB : Nat → Bool) : Prop :=
  match pin with
  | none => True
  | some b => sB s_idx = b

/-- Pointwise occupancy ≤ `cellTarget` at a single valid square `(x, y)` under `LineSeparation`. -/
theorem cell_occupancy_le_target (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB)
    (p scale : Int) (hp0 : 0 ≤ p) (hp1 : p ≤ scale)
    (x y : Nat) (hx : x < n) (hy : y < n) :
    (if W x y then p else 0) + (if B x y then scale - p else 0) ≤
      cellTarget p scale (rB y) (cB x) (sB (x + y)) (dB (y + (n - 1) - x)) := by
  unfold cellTarget
  cases hW : W x y with
  | true =>
    have ⟨hrW, hcW, hsW, hdW⟩ := hsep.w_sep x y hx hy hW
    cases hB : B x y with
    | true =>
      have ⟨hrB, _, _, _⟩ := hsep.b_sep x y hx hy hB
      rw [hrW] at hrB; contradiction
    | false =>
      simp [hrW, hcW, hsW, hdW]
  | false =>
    cases hB : B x y with
    | true =>
      have ⟨hrB, hcB, hsB, hdB⟩ := hsep.b_sep x y hx hy hB
      simp [hrB, hcB, hsB, hdB]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero]
      have h1 : 0 ≤ (if (!rB y && !cB x && !sB (x + y) && !dB (y + (n - 1) - x)) = true then p else 0) := by
        split <;> omega
      have h2 : 0 ≤ (if (rB y && cB x && sB (x + y) && dB (y + (n - 1) - x)) = true then scale - p else 0) := by
        split <;> omega
      omega

/-- **General Disjoint-Tile 10-Monomial Board Bound**:
    If `startsY/widthsY` (`ntY` row bands) and `startsX/widthsX` (`ntX` col bands) partition `[0, n)`,
    and for every tile `(ty, tx)` and every global Boolean line coloring `(rL, cL, sL, dL)` satisfying
    `PinSpec pin s_pin_idx sL`, the tile sum of `cellTarget` is bounded by `uTile ty tx + tilePoly10`,
    then for ANY peaceable placement `(B, W)` with separating coloring `(rB, cB, sB, dB)` satisfying
    `PinSpec pin s_pin_idx sB`,
      `p * W + (scale - p) * B ≤ (∑_{ty, tx} uTile ty tx) + ∑_{y, x} poly10(y, x)`. -/
theorem board_tiled_10monomial_sum_bound
    (n ntY ntX : Nat)
    (startsY widthsY : Nat → Nat) (hpY : IsAxisPartition n ntY startsY widthsY)
    (startsX widthsX : Nat → Nat) (hpX : IsAxisPartition n ntX startsX widthsX)
    (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB)
    (pin : Option Bool) (s_pin_idx : Nat) (hpin : PinSpec pin s_pin_idx sB)
    (p scale : Int) (hp0 : 0 ≤ p) (hp1 : p ≤ scale)
    (uTile : Nat → Nat → Int)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Nat → Nat → Int)
    (htile : ∀ ty tx, ty < ntY → tx < ntX →
      ∀ (rL cL sL dL : Nat → Bool), PinSpec pin s_pin_idx sL →
        sumRange (widthsY ty) (fun dy =>
          sumRange (widthsX tx) (fun dx =>
            let y := startsY ty + dy
            let x := startsX tx + dx
            cellTarget p scale (rL y) (cL x) (sL (x + y)) (dL (y + (n - 1) - x)))) ≤
        uTile ty tx +
        sumRange (widthsY ty) (fun dy =>
          sumRange (widthsX tx) (fun dx =>
            let y := startsY ty + dy
            let x := startsX tx + dx
            poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
                   (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
                   (pm1 (rL y)) (pm1 (cL x)) (pm1 (sL (x + y))) (pm1 (dL (y + (n - 1) - x)))))) :
    p * (armyCount n W : Int) + (scale - p) * (armyCount n B : Int) ≤
      sumRange ntY (fun ty => sumRange ntX (fun tx => uTile ty tx)) +
      sumRange n (fun y => sumRange n (fun x =>
        poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
               (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
               (pm1 (rB y)) (pm1 (cB x)) (pm1 (sB (x + y))) (pm1 (dB (y + (n - 1) - x))))) := by
  have harmy : ∀ (P : Nat → Nat → Bool) (w : Int),
      w * (armyCount n P : Int) =
      sumRange n (fun y => sumRange n (fun x => if P x y then w else 0)) := by
    intro P w
    unfold armyCount countRange
    rw [sumRangeNat_toInt, ← sumRange_mul_left]
    apply sumRange_congr; intro y _
    rw [sumRangeNat_toInt, ← sumRange_mul_left]
    apply sumRange_congr; intro x _
    cases hP : P x y <;> simp [hP]
  -- Step 1: Pointwise bound occupancy ≤ cellTarget over all n × n cells:
  have hocc_le_tgt :
      p * (armyCount n W : Int) + (scale - p) * (armyCount n B : Int) ≤
      sumRange n (fun y => sumRange n (fun x =>
        cellTarget p scale (rB y) (cB x) (sB (x + y)) (dB (y + (n - 1) - x)))) := by
    rw [harmy W p, harmy B (scale - p), ← sumRange_add]
    apply sumRange_le; intro y hy
    rw [← sumRange_add]
    apply sumRange_le; intro x hx
    exact cell_occupancy_le_target n B W rB cB sB dB hsep p scale hp0 hp1 x y hx hy
  -- Step 2: Partition BOTH the `cellTarget` 2D sum and the `poly10` 2D sum into `ntY × ntX` tiles:
  have htgt_part := sumRange2D_tile_partition n ntY startsY widthsY hpY n ntX startsX widthsX hpX
    (fun y x => cellTarget p scale (rB y) (cB x) (sB (x + y)) (dB (y + (n - 1) - x)))
  have hpoly_part := sumRange2D_tile_partition n ntY startsY widthsY hpY n ntX startsX widthsX hpX
    (fun y x => poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
                       (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
                       (pm1 (rB y)) (pm1 (cB x)) (pm1 (sB (x + y))) (pm1 (dB (y + (n - 1) - x))))
  -- Step 3: Sum the per-tile dominance inequality `htile ty tx ... rB cB sB dB hpin` across all tiles:
  have htile_sum :
      sumRange ntY (fun ty => sumRange ntX (fun tx =>
        sumRange (widthsY ty) (fun dy => sumRange (widthsX tx) (fun dx =>
          let y := startsY ty + dy
          let x := startsX tx + dx
          cellTarget p scale (rB y) (cB x) (sB (x + y)) (dB (y + (n - 1) - x)))))) ≤
      sumRange ntY (fun ty => sumRange ntX (fun tx => uTile ty tx)) +
      sumRange ntY (fun ty => sumRange ntX (fun tx =>
        sumRange (widthsY ty) (fun dy => sumRange (widthsX tx) (fun dx =>
          let y := startsY ty + dy
          let x := startsX tx + dx
          poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
                 (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
                 (pm1 (rB y)) (pm1 (cB x)) (pm1 (sB (x + y))) (pm1 (dB (y + (n - 1) - x))))))) := by
    rw [← sumRange_add]
    apply sumRange_le; intro ty hty
    rw [← sumRange_add]
    apply sumRange_le; intro tx htx
    exact htile ty tx hty htx rB cB sB dB hpin
  rw [htgt_part] at hocc_le_tgt
  rw [hpoly_part]
  dsimp only at htile_sum
  omega

/-- Concrete `49 × 49` `T19` (`19 × 19 = 361` disjoint `{2,3}×{2,3}` tiles) specialization of
    `board_tiled_10monomial_sum_bound`, matching `eval_tile_max` in `kere_tile_engine.cpp:743`. -/
theorem board_t19_10monomial_sum_bound
    (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation 49 B W rB cB sB dB)
    (pin : Option Bool) (hpin : PinSpec pin 48 sB)
    (p scale : Int) (hp0 : 0 ≤ p) (hp1 : p ≤ scale)
    (uTile : Nat → Nat → Int)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Nat → Nat → Int)
    (htile : ∀ ty tx, ty < 19 → tx < 19 →
      ∀ (rL cL sL dL : Nat → Bool), PinSpec pin 48 sL →
        sumRange (t19Widths ty) (fun dy =>
          sumRange (t19Widths tx) (fun dx =>
            let y := t19Starts ty + dy
            let x := t19Starts tx + dx
            cellTarget p scale (rL y) (cL x) (sL (x + y)) (dL (y + 48 - x)))) ≤
        uTile ty tx +
        sumRange (t19Widths ty) (fun dy =>
          sumRange (t19Widths tx) (fun dx =>
            let y := t19Starts ty + dy
            let x := t19Starts tx + dx
            poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
                   (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
                   (pm1 (rL y)) (pm1 (cL x)) (pm1 (sL (x + y))) (pm1 (dL (y + 48 - x)))))) :
    p * (armyCount 49 W : Int) + (scale - p) * (armyCount 49 B : Int) ≤
      sumRange 19 (fun ty => sumRange 19 (fun tx => uTile ty tx)) +
      sumRange 49 (fun y => sumRange 49 (fun x =>
        poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
               (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
               (pm1 (rB y)) (pm1 (cB x)) (pm1 (sB (x + y))) (pm1 (dB (y + 48 - x))))) :=
  board_tiled_10monomial_sum_bound 49 19 19
    t19Starts t19Widths isAxisPartition_t19
    t19Starts t19Widths isAxisPartition_t19
    B W rB cB sB dB hsep pin 48 hpin p scale hp0 hp1
    uTile f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 htile

/-! ### Section 4: Full Tiled `ker(E)` Cholesky Certificate Upper Bound (`tile_mode = 1` + `pin_s48`) -/

/-- **Full Tiled `ker(E)` Cholesky Certificate Upper Bound Theorem**:
    Generalizes `kerE_certificate_upper_bound` (`KerESdp.lean:730`) from `1×1` cells to arbitrary
    disjoint rectangular tilings (specifically `T19` on `49 × 49`) AND optional `S_48 = ±1` pinning. -/
theorem kerE_tiled_certificate_upper_bound
    (n ntY ntX D m : Nat)
    (startsY widthsY : Nat → Nat) (hpY : IsAxisPartition n ntY startsY widthsY)
    (startsX widthsX : Nat → Nat) (hpX : IsAxisPartition n ntX startsX widthsX)
    (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool)
    (hsep : LineSeparation n B W rB cB sB dB)
    (pin : Option Bool) (s_pin_idx : Nat) (hpin : PinSpec pin s_pin_idx sB)
    (p scale : Int) (hp0 : 0 ≤ p) (hp1 : p ≤ scale)
    (uTile f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Nat → Nat → Int)
    (htile : ∀ ty tx, ty < ntY → tx < ntX →
      ∀ (rL cL sL dL : Nat → Bool), PinSpec pin s_pin_idx sL →
        sumRange (widthsY ty) (fun dy =>
          sumRange (widthsX tx) (fun dx =>
            let y := startsY ty + dy
            let x := startsX tx + dx
            cellTarget p scale (rL y) (cL x) (sL (x + y)) (dL (y + (n - 1) - x)))) ≤
        uTile ty tx +
        sumRange (widthsY ty) (fun dy =>
          sumRange (widthsX tx) (fun dx =>
            let y := startsY ty + dy
            let x := startsX tx + dx
            poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
                   (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
                   (pm1 (rL y)) (pm1 (cL x)) (pm1 (sL (x + y))) (pm1 (dL (y + (n - 1) - x))))))
    -- Board spin vector `v ∈ {-1, +1}^D` and assembled quadratic representation of `∑ poly10`:
    (v a0 dt : Nat → Int) (Att : Nat → Nat → Int)
    (hv_pm1 : ∀ k, k < D → v k * v k = 1)
    (hAtt_sym : ∀ i j, i < D → j < D → Att i j = Att j i)
    (hasm : sumRange n (fun y => sumRange n (fun x =>
        poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
               (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
               (pm1 (rB y)) (pm1 (cB x)) (pm1 (sB (x + y))) (pm1 (dB (y + (n - 1) - x))))) =
      2 * dot D a0 v + quadForm D Att v)
    -- Subspace decomposition `v = p_s + N_E y` (note: when `pin = some b`, `p_s` fixes the pinned
    -- `S_48` coordinate to `pm1 b` and `N_E` has row `98 + 48` equal to `0`, so `v = p_s + N_E y`
    -- holds with identical algebra!):
    (N_E : Nat → Nat → Int) (p_s y : Nat → Int) (Y2 : Int)
    (hdecomp : ∀ k, k < D → v k = p_s k + matVec m N_E y k)
    (hy_norm : sqNorm m y ≤ Y2)
    -- Approximate Cholesky factor `L`, forward solve `z`, and verified residual bounds `eps_Q`, `eps_B`:
    (L : Nat → Nat → Int) (z : Nat → Int) (eps_Q eps_B : Int)
    (hepsQ_nn : 0 ≤ eps_Q)
    (hepsB_nn : 0 ≤ eps_B)
    (hRQ_row : let Mtt := fun i j => (if i = j then dt i else 0) - Att i j
               let Q_E := projMat D N_E Mtt
               let R_Q := fun i j => matMulT m L i j - Q_E i j
               ∀ i, i < m → sumRange m (fun j => (Int.natAbs (R_Q i j) : Int)) ≤ eps_Q)
    (hRQ_col : let Mtt := fun i j => (if i = j then dt i else 0) - Att i j
               let Q_E := projMat D N_E Mtt
               let R_Q := fun i j => matMulT m L i j - Q_E i j
               ∀ j, j < m → sumRange m (fun i => (Int.natAbs (R_Q i j) : Int)) ≤ eps_Q)
    (hrB_sq : let Mtt := fun i j => (if i = j then dt i else 0) - Att i j
              let b := matTVec D N_E (fun i => a0 i - matVec D Mtt p_s i)
              let r_B := fun i => b i - matVec m L z i
              4 * sqNorm m r_B * sqNorm m y ≤ eps_B * eps_B) :
    let c0 := sumRange ntY (fun ty => sumRange ntX (fun tx => uTile ty tx))
    let Mtt := fun i j => (if i = j then dt i else 0) - Att i j
    p * (armyCount n W : Int) + (scale - p) * (armyCount n B : Int) ≤
      c0 + sumRange D dt + 2 * dot D a0 p_s - quadForm D Mtt p_s +
      sqNorm m z + eps_B + eps_Q * Y2 := by
  intro c0 Mtt
  have h1 := board_tiled_10monomial_sum_bound n ntY ntX startsY widthsY hpY startsX widthsX hpX
    B W rB cB sB dB hsep pin s_pin_idx hpin p scale hp0 hp1
    uTile f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 htile
  rw [hasm] at h1
  have h2 := diag_completion_pm1 D v dt a0 Att hv_pm1
  dsimp only at h2
  let v' := fun i => p_s i + matVec m N_E y i
  have hdot_eq : dot D a0 v = dot D a0 v' :=
    sumRange_congr D _ _ (fun k hk => by simp [v', hdecomp k hk])
  have hquad_eq : quadForm D Mtt v = quadForm D Mtt v' := by
    unfold quadForm
    apply sumRange_congr; intro i hi
    apply sumRange_congr; intro j hj
    simp [v', hdecomp i hi, hdecomp j hj]
  have hMtt_sym : ∀ i j, i < D → j < D → Mtt i j = Mtt j i := by
    intro i j hi hj
    simp only [Mtt]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := fun h => hij h.symm
      simp [hij, hji, hAtt_sym i j hi hj]
  have h3 := subspace_projection_identity D m Mtt N_E a0 p_s y hMtt_sym
  dsimp only at h3
  let Q_E := projMat D N_E Mtt
  let b := matTVec D N_E (fun i => a0 i - matVec D Mtt p_s i)
  let R_Q := fun i j => matMulT m L i j - Q_E i j
  let r_B := fun i => b i - matVec m L z i
  have h4 := cholesky_residual_schur_bound m Q_E L b y z
  dsimp only at h4
  have h5 := quadForm_le_l1_norm_mul_sqNorm m R_Q y eps_Q hRQ_row hRQ_col
  have h5' : eps_Q * sqNorm m y ≤ eps_Q * Y2 :=
    Int.mul_le_mul_of_nonneg_left hy_norm hepsQ_nn
  have h6 := two_dot_le_of_sq_bound m r_B y eps_B hepsB_nn hrB_sq
  dsimp only [c0, Mtt, v', Q_E, b, R_Q, r_B] at h1 h2 hdot_eq hquad_eq h3 h4 h5 h5' h6 ⊢
  omega

/-- Concrete `n = 49, D = 292, T19 × T19` specialization of `kerE_tiled_certificate_upper_bound`. -/
theorem kerE_t19_certificate_upper_bound
    (m : Nat)
    (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool)
    (hsep : LineSeparation 49 B W rB cB sB dB)
    (pin : Option Bool) (hpin : PinSpec pin 48 sB)
    (p scale : Int) (hp0 : 0 ≤ p) (hp1 : p ≤ scale)
    (uTile f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Nat → Nat → Int)
    (htile : ∀ ty tx, ty < 19 → tx < 19 →
      ∀ (rL cL sL dL : Nat → Bool), PinSpec pin 48 sL →
        sumRange (t19Widths ty) (fun dy =>
          sumRange (t19Widths tx) (fun dx =>
            let y := t19Starts ty + dy
            let x := t19Starts tx + dx
            cellTarget p scale (rL y) (cL x) (sL (x + y)) (dL (y + 48 - x)))) ≤
        uTile ty tx +
        sumRange (t19Widths ty) (fun dy =>
          sumRange (t19Widths tx) (fun dx =>
            let y := t19Starts ty + dy
            let x := t19Starts tx + dx
            poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
                   (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
                   (pm1 (rL y)) (pm1 (cL x)) (pm1 (sL (x + y))) (pm1 (dL (y + 48 - x))))))
    (v a0 dt : Nat → Int) (Att : Nat → Nat → Int)
    (hv_pm1 : ∀ k, k < 292 → v k * v k = 1)
    (hAtt_sym : ∀ i j, i < 292 → j < 292 → Att i j = Att j i)
    (hasm : sumRange 49 (fun y => sumRange 49 (fun x =>
        poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
               (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
               (pm1 (rB y)) (pm1 (cB x)) (pm1 (sB (x + y))) (pm1 (dB (y + 48 - x))))) =
      2 * dot 292 a0 v + quadForm 292 Att v)
    (N_E : Nat → Nat → Int) (p_s y : Nat → Int) (Y2 : Int)
    (hdecomp : ∀ k, k < 292 → v k = p_s k + matVec m N_E y k)
    (hy_norm : sqNorm m y ≤ Y2)
    (L : Nat → Nat → Int) (z : Nat → Int) (eps_Q eps_B : Int)
    (hepsQ_nn : 0 ≤ eps_Q)
    (hepsB_nn : 0 ≤ eps_B)
    (hRQ_row : let Mtt := fun i j => (if i = j then dt i else 0) - Att i j
               let Q_E := projMat 292 N_E Mtt
               let R_Q := fun i j => matMulT m L i j - Q_E i j
               ∀ i, i < m → sumRange m (fun j => (Int.natAbs (R_Q i j) : Int)) ≤ eps_Q)
    (hRQ_col : let Mtt := fun i j => (if i = j then dt i else 0) - Att i j
               let Q_E := projMat 292 N_E Mtt
               let R_Q := fun i j => matMulT m L i j - Q_E i j
               ∀ j, j < m → sumRange m (fun i => (Int.natAbs (R_Q i j) : Int)) ≤ eps_Q)
    (hrB_sq : let Mtt := fun i j => (if i = j then dt i else 0) - Att i j
              let b := matTVec 292 N_E (fun i => a0 i - matVec 292 Mtt p_s i)
              let r_B := fun i => b i - matVec m L z i
              4 * sqNorm m r_B * sqNorm m y ≤ eps_B * eps_B) :
    let c0 := sumRange 19 (fun ty => sumRange 19 (fun tx => uTile ty tx))
    let Mtt := fun i j => (if i = j then dt i else 0) - Att i j
    p * (armyCount 49 W : Int) + (scale - p) * (armyCount 49 B : Int) ≤
      c0 + sumRange 292 dt + 2 * dot 292 a0 p_s - quadForm 292 Mtt p_s +
      sqNorm m z + eps_B + eps_Q * Y2 :=
  kerE_tiled_certificate_upper_bound 49 19 19 292 m
    t19Starts t19Widths isAxisPartition_t19
    t19Starts t19Widths isAxisPartition_t19
    B W rB cB sB dB hsep pin 48 hpin p scale hp0 hp1
    uTile f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 htile
    v a0 dt Att hv_pm1 hAtt_sym hasm
    N_E p_s y Y2 hdecomp hy_norm
    L z eps_Q eps_B hepsQ_nn hepsB_nn hRQ_row hRQ_col hrB_sq

/-! ### Section 5: Stage-B Case-Split Combinators (`s48` 2-Way Split & Block-Split Trees) -/

/-- **Stage-B `s48` Two-Way Split Soundness (`audit_compact_proof.py:248`)**:
    Notice each branch may even use its OWN mixing weight `p_neg` vs `p_pos`!
    If `armyCount n B ≥ T` and `armyCount n W ≥ T` fails under `sB s_idx = false` (`pin_s48 = -1`)
    AND fails under `sB s_idx = true` (`pin_s48 = +1`), then it fails unconditionally for `(rB, cB, sB, dB)`. -/
theorem s48_two_way_exclusion
    (s_idx : Nat) (sB : Nat → Bool) (GoalProp : Prop)
    (h_neg : PinSpec (some false) s_idx sB → GoalProp)
    (h_pos : PinSpec (some true) s_idx sB → GoalProp) :
    GoalProp := by
  cases hs : sB s_idx with
  | false => exact h_neg hs
  | true => exact h_pos hs

/-- **Sub-block Population Conservation & Range (`audit_compact_proof.py:204-216`)**:
    Splitting a contiguous block `[s0, s0 + wa + wb)` of population `u` into sub-blocks of widths
    `wa` and `wb` yields sub-block populations `(ua, ub)` with `ua + ub = u`, `ua ≤ wa`, `ub ≤ wb`,
    so `max(0, u - wb) ≤ ua ≤ min(wa, u)`. -/
theorem countRange_subblock_split (s0 wa wb : Nat) (lineB : Nat → Bool) :
    let u := countRange (wa + wb) (fun k => lineB (s0 + k))
    let ua := countRange wa (fun k => lineB (s0 + k))
    let ub := countRange wb (fun k => lineB (s0 + wa + k))
    ua + ub = u ∧ ua ≤ wa ∧ ub ≤ wb ∧ u - wb ≤ ua ∧ ua ≤ u := by
  intro u ua ub
  have happ : u = ua + ub := by
    unfold u ua ub countRange
    have h1 := sumRangeNat_append wa wb (fun k => if lineB (s0 + k) then 1 else 0)
    have h2 : sumRangeNat wb (fun i => if lineB (s0 + (wa + i)) then 1 else 0) =
              sumRangeNat wb (fun i => if lineB (s0 + wa + i) then 1 else 0) := by
      -- Associativity `s0 + (wa + i) = s0 + wa + i`:
      have hcongr : ∀ n (f g : Nat → Nat), (∀ i, i < n → f i = g i) → sumRangeNat n f = sumRangeNat n g := by
        intro n
        induction n with
        | zero => intros; rfl
        | succ m ih =>
          intro f g hfg
          simp only [sumRangeNat]
          rw [ih f g (fun i hi => hfg i (Nat.lt_succ_of_lt hi)), hfg m (Nat.lt_succ_self m)]
      exact hcongr wb _ _ (fun i _ => by rw [Nat.add_assoc])
    dsimp only at h1 ⊢
    rw [h1, h2]
  have hua_w : ua ≤ wa := countRange_le wa _
  have hub_w : ub ≤ wb := countRange_le wb _
  refine ⟨by omega, hua_w, hub_w, by omega, by omega⟩

/-- **Stage-B Exhaustive Block-Split Elimination (`audit_compact_proof.py:_verify_tree_rec`)**:
    If `GoalProp` holds for every feasible `(ua, ub)` satisfying `u - wb ≤ ua`, `ua ≤ wa`, `ua ≤ u`,
    and `ua + ub = u`, then `GoalProp` holds for the parent block `[s0, s0 + wa + wb)` of count `u`! -/
theorem block_split_exhaustive_exclusion
    (s0 wa wb u : Nat) (lineB : Nat → Bool)
    (hu : countRange (wa + wb) (fun k => lineB (s0 + k)) = u)
    (GoalProp : Prop)
    (hchildren : ∀ ua ub,
      u - wb ≤ ua → ua ≤ wa → ua ≤ u → ua + ub = u →
      countRange wa (fun k => lineB (s0 + k)) = ua →
      countRange wb (fun k => lineB (s0 + wa + k)) = ub →
      GoalProp) :
    GoalProp := by
  have ⟨hsum, hua_wa, _, hlo, hua_u⟩ := countRange_subblock_split s0 wa wb lineB
  rw [hu] at hsum hlo hua_u
  exact hchildren _ _ hlo hua_wa hua_u hsum rfl rfl

/-- **Difference-Diagonal Index Involution Bridge (`kere_tile_engine.cpp` vs `Certificate.lean`)**:
    Lean indexes difference diagonals by `d_lean = y + (n - 1) - x`, whereas C++/Python index by
    `d_cpp = x + (n - 1) - y`. For all `x, y < n`, `d_cpp = 2 * (n - 1) - d_lean` (on `n = 49`:
    `d_cpp = 96 - d_lean`), an exact order-reversing involution on `[0, 2n - 2]`. -/
theorem diff_diag_index_involution (n x y : Nat) (hx : x < n) (hy : y < n) :
    let d_lean := y + (n - 1) - x
    let d_cpp  := x + (n - 1) - y
    d_lean ≤ 2 * (n - 1) ∧ d_cpp ≤ 2 * (n - 1) ∧
    d_cpp = 2 * (n - 1) - d_lean ∧ d_lean = 2 * (n - 1) - d_cpp := by
  omega

end PeaceableQueens
