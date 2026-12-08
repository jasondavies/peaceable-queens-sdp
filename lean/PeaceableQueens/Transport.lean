/-
  PeaceableQueens/Transport.lean
  Scope 2 Formalization: Optimal-Transport Column-Shift Bound (`transport_excludes`
  in `campaign49_engine.cpp:323-364`).
  Proves unconditionally (with zero orientation assumptions on `rows + cols` vs `n`) that:
    1. For every Black column `x₁` (`cB x₁ = true`) and White column `x₂` (`cB x₂ = false`)
       at horizontal distance `d = |x₁ - x₂| ≥ 1`, the sum of missing Black queens in `x₁`
       plus missing White queens in `x₂` is at least BOTH shifted row-transition counts:
         `holesB(x₁) + holesW(x₂) ≥ #{y < n - d | rB y ∧ !rB (y + d)}`
       and
         `holesB(x₁) + holesW(x₂) ≥ #{y < n - d | rB (y + d) ∧ !rB y}`.
    2. Any nonnegative transport plan pushing `sent` units between column blocks `(i, j)`
       within supplies `p * u_i` and demands `q * w_j` validly upper-bounds `p * |B| + q * |W|`.
-/
import PeaceableQueens.RankChargeCore

namespace PeaceableQueens

/-- Queen count in a single column `x` on `{0..n-1}`. -/
def colCount (n : Nat) (P : Nat → Nat → Bool) (x : Nat) : Nat :=
  countRange n (fun y => P x y)

theorem sum_colCount_eq_armyCount (n : Nat) (P : Nat → Nat → Bool) :
    sumRangeNat n (colCount n P) = armyCount n P := by
  unfold colCount armyCount countRange
  exact (sumRangeNat_comm n n (fun x y => if P x y = true then 1 else 0)).symm

/-- Missing Black queens in column `x` (`0` if `cB x = false`, `countRange n rB - colCount n B x` if `cB x = true`). -/
def colHolesB (n : Nat) (B : Nat → Nat → Bool) (rB cB : Nat → Bool) (x : Nat) : Nat :=
  if cB x then countRange n rB - colCount n B x else 0

/-- Missing White queens in column `x` (`0` if `cB x = true`, `countRange n (!rB) - colCount n W x` if `cB x = false`). -/
def colHolesW (n : Nat) (W : Nat → Nat → Bool) (rB cB : Nat → Bool) (x : Nat) : Nat :=
  if !cB x then countRange n (fun y => !rB y) - colCount n W x else 0

/-- Shifted row-transition count `#{y < n - d | rB y = true ∧ rB (y + d) = false}`. -/
def shiftTransitionsFwd (n d : Nat) (rB : Nat → Bool) : Nat :=
  countRange (n - d) (fun y => rB y && !rB (y + d))

/-- Shifted row-transition count `#{y < n - d | rB (y + d) = true ∧ rB y = false}`. -/
def shiftTransitionsRev (n d : Nat) (rB : Nat → Bool) : Nat :=
  countRange (n - d) (fun y => rB (y + d) && !rB y)

/-- Helper: if `∀ y < n, Q y = true → R y = true`, then `countRange n R - countRange n Q = countRange n (fun y => R y && !Q y)`. -/
theorem countRange_sub_of_imp (n : Nat) (Q R : Nat → Bool)
    (himp : ∀ y, y < n → Q y = true → R y = true) :
    countRange n R - countRange n Q = countRange n (fun y => R y && !Q y) := by
  have hadd : countRange n Q + countRange n (fun y => R y && !Q y) = countRange n R := by
    unfold countRange
    suffices ∀ m, m ≤ n →
        sumRangeNat m (fun i => if Q i = true then 1 else 0) +
        sumRangeNat m (fun i => if (R i && !Q i) = true then 1 else 0) =
        sumRangeNat m (fun i => if R i = true then 1 else 0) from this n (Nat.le_refl n)
    intro m hm; induction m with
    | zero => rfl
    | succ y ih =>
      simp only [sumRangeNat]
      have ihy := ih (Nat.le_of_lt hm)
      by_cases hQ : Q y = true
      · have hR : R y = true := himp y hm hQ
        simp only [hQ, hR, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hQf : Q y = false := Bool.eq_false_iff.mpr hQ
        by_cases hR : R y = true
        · simp only [hQf, hR, Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          omega
        · have hRf : R y = false := Bool.eq_false_iff.mpr hR
          simp only [hQf, hRf, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          omega
  omega

/-- Shifted count bound: `countRange (n - d) (fun y => f (y + d)) ≤ countRange n f`. -/
theorem countRange_shift_le (n d : Nat) (f : Nat → Bool) :
    countRange (n - d) (fun y => f (y + d)) ≤ countRange n f := by
  suffices ∀ k, d + k ≤ n → countRange k (fun y => f (y + d)) ≤ countRange (d + k) f by
    by_cases hdn : d ≤ n
    · have h := this (n - d) (by omega)
      have heq : d + (n - d) = n := by omega
      rw [heq] at h; exact h
    · have h0 : n - d = 0 := by omega
      rw [h0]; simp [countRange, sumRangeNat]
  intro k hk; induction k with
  | zero => simp [countRange, sumRangeNat]
  | succ r ihr =>
    have hadd : d + (r + 1) = (d + r) + 1 := by omega
    rw [hadd]
    have ih_r := ihr (by omega)
    unfold countRange at ih_r ⊢
    dsimp only at ih_r ⊢
    have hcomm : r + d = d + r := by omega
    simp only [sumRangeNat, hcomm]
    by_cases hf : f (d + r) = true <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Core Diagonal-Shift Column Hole Lemma (`transport_excludes` lines 327-328):
    For any `IsPeaceable n B W` with `LineSeparation n B W rB cB sB dB`,
    any Black column `x₁ < n` (`cB x₁ = true`), and any White column `x₂ < n` (`cB x₂ = false`)
    with `x₁ ≠ x₂` and `d = if x₁ ≤ x₂ then x₂ - x₁ else x₁ - x₂`:
      `max (shiftTransitionsFwd n d rB) (shiftTransitionsRev n d rB) ≤ colHolesB n B rB cB x₁ + colHolesW n W rB cB x₂`! -/
theorem col_holes_ge_shift_matching (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool)
    (hp : IsPeaceable n B W) (hsep : LineSeparation n B W rB cB sB dB)
    (x₁ x₂ : Nat) (hx₁ : x₁ < n) (hx₂ : x₂ < n)
    (hc₁ : cB x₁ = true) (hc₂ : cB x₂ = false) (_hne : x₁ ≠ x₂) :
    let d := if x₁ ≤ x₂ then x₂ - x₁ else x₁ - x₂
    max (shiftTransitionsFwd n d rB) (shiftTransitionsRev n d rB) ≤
      colHolesB n B rB cB x₁ + colHolesW n W rB cB x₂ := by
  intro d
  unfold colHolesB colHolesW colCount
  have hnc₂ : (!cB x₂) = true := by simp [hc₂]
  simp only [hc₁, hnc₂, ↓reduceIte]
  have hb_imp : ∀ y, y < n → B x₁ y = true → rB y = true :=
    fun y hy hB => (hsep.b_sep x₁ y hx₁ hy hB).1
  have hw_imp : ∀ y, y < n → W x₂ y = true → (!rB y) = true := by
    intro y hy hW; have hr := (hsep.w_sep x₂ y hx₂ hy hW).1; simp [hr]
  rw [countRange_sub_of_imp n _ _ hb_imp, countRange_sub_of_imp n _ _ hw_imp]
  let missB := fun y => rB y && !B x₁ y
  let missW := fun y => (!rB y) && !W x₂ y
  change max (shiftTransitionsFwd n d rB) (shiftTransitionsRev n d rB) ≤
    countRange n missB + countRange n missW
  -- Prove both `shiftTransitionsFwd ≤ ...` and `shiftTransitionsRev ≤ ...`!
  have hfwd : shiftTransitionsFwd n d rB ≤ countRange n missB + countRange n missW := by
    -- For every `y < n - d` with `rB y = true ∧ !rB (y + d) = true`:
    -- `(x₁, y)` and `(x₂, y + d)` attack each other!
    -- Wait: check `x₁ < x₂` (`x₂ = x₁ + d`): `(x₁, y)` and `(x₂, y + d)` have `x₁ - y = x₂ - (y + d)` (DIFF attack)!
    -- Check `x₂ < x₁` (`x₁ = x₂ + d`): `(x₁, y)` and `(x₂, y + d)` have `x₁ + y = x₂ + (y + d)` (SUM attack)!
    -- IN BOTH CASES, `B x₁ y` and `W x₂ (y + d)` CANNOT BOTH BE TRUE!!
    have hpt : ∀ y, y < n - d →
        (if (rB y && !rB (y + d)) = true then 1 else 0) ≤
        (if missB y = true then 1 else 0) + (if missW (y + d) = true then 1 else 0) := by
      intro y hy
      by_cases htr : (rB y && !rB (y + d)) = true
      · simp only [htr, ↓reduceIte]
        rw [Bool.and_eq_true] at htr
        rcases htr with ⟨hr1, hr2⟩
        by_cases hBy : B x₁ y = true
        · -- Then `W x₂ (y + d)` MUST be `false`!
          have hWy : W x₂ (y + d) = false := by
            cases hW : W x₂ (y + d) with
            | false => rfl
            | true =>
              by_cases hle : x₁ ≤ x₂
              · have hd_eq : d = x₂ - x₁ := by dsimp [d]; simp [hle]
                exact False.elim (hp.no_diff_attack x₁ y x₂ (y + d) hBy hW (by omega))
              · have hd_eq : d = x₁ - x₂ := by dsimp [d]; simp [hle]
                exact False.elim (hp.no_sum_attack x₁ y x₂ (y + d) hBy hW (by omega))
          have hmW : missW (y + d) = true := by dsimp [missW]; simp [hr2, hWy]
          rw [hmW]; simp only [↓reduceIte]; omega
        · have hBf : B x₁ y = false := Bool.eq_false_iff.mpr hBy
          have hmB : missB y = true := by dsimp [missB]; simp [hr1, hBf]
          rw [hmB]; simp only [↓reduceIte]; omega
      · have htr_f : (rB y && !rB (y + d)) = false := Bool.eq_false_iff.mpr htr
        rw [htr_f]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have lin_add : ∀ m (f g : Nat → Nat),
        sumRangeNat m (fun i => f i + g i) = sumRangeNat m f + sumRangeNat m g := by
      intro m f g; induction m with
      | zero => rfl
      | succ k ih => simp [sumRangeNat, ih]; omega
    have hsum := sumRangeNat_le (n - d) _ _ hpt
    rw [lin_add] at hsum
    change shiftTransitionsFwd n d rB ≤ countRange (n - d) missB + countRange (n - d) (fun y => missW (y + d)) at hsum
    have h1 : countRange (n - d) missB ≤ countRange n missB := countRange_mono (by omega) missB
    have h2 : countRange (n - d) (fun y => missW (y + d)) ≤ countRange n missW := countRange_shift_le n d missW
    omega
  have hrev : shiftTransitionsRev n d rB ≤ countRange n missB + countRange n missW := by
    -- Symmetrically, for `y < n - d` with `rB (y + d) = true ∧ !rB y = true`:
    -- `(x₁, y + d)` and `(x₂, y)` attack each other (`x₁ ≤ x₂ → x₁ + (y + d) = x₂ + y` sum attack;
    -- `x₂ < x₁ → x₁ - (y + d) = x₂ - y` diff attack)!
    have hpt : ∀ y, y < n - d →
        (if (rB (y + d) && !rB y) = true then 1 else 0) ≤
        (if missB (y + d) = true then 1 else 0) + (if missW y = true then 1 else 0) := by
      intro y hy
      by_cases htr : (rB (y + d) && !rB y) = true
      · simp only [htr, ↓reduceIte]
        rw [Bool.and_eq_true] at htr
        rcases htr with ⟨hr1, hr2⟩
        by_cases hBy : B x₁ (y + d) = true
        · have hWy : W x₂ y = false := by
            cases hW : W x₂ y with
            | false => rfl
            | true =>
              by_cases hle : x₁ ≤ x₂
              · have hd_eq : d = x₂ - x₁ := by dsimp [d]; simp [hle]
                exact False.elim (hp.no_sum_attack x₁ (y + d) x₂ y hBy hW (by omega))
              · have hd_eq : d = x₁ - x₂ := by dsimp [d]; simp [hle]
                exact False.elim (hp.no_diff_attack x₁ (y + d) x₂ y hBy hW (by omega))
          have hmW : missW y = true := by dsimp [missW]; simp [hr2, hWy]
          rw [hmW]; simp only [↓reduceIte]; omega
        · have hBf : B x₁ (y + d) = false := Bool.eq_false_iff.mpr hBy
          have hmB : missB (y + d) = true := by dsimp [missB]; simp [hr1, hBf]
          rw [hmB]; simp only [↓reduceIte]; omega
      · have htr_f : (rB (y + d) && !rB y) = false := Bool.eq_false_iff.mpr htr
        rw [htr_f]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    have lin_add : ∀ m (f g : Nat → Nat),
        sumRangeNat m (fun i => f i + g i) = sumRangeNat m f + sumRangeNat m g := by
      intro m f g; induction m with
      | zero => rfl
      | succ k ih => simp [sumRangeNat, ih]; omega
    have hsum := sumRangeNat_le (n - d) _ _ hpt
    rw [lin_add] at hsum
    change shiftTransitionsRev n d rB ≤ countRange (n - d) (fun y => missB (y + d)) + countRange (n - d) missW at hsum
    have h1 : countRange (n - d) (fun y => missB (y + d)) ≤ countRange n missB := countRange_shift_le n d missB
    have h2 : countRange (n - d) missW ≤ countRange n missW := countRange_mono (by omega) missW
    omega
  omega

/-- Sum of `colHolesB` over `x < n` equals `rows * cols - armyCount n B`. -/
theorem sum_colHolesB_eq (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB) :
    sumRangeNat n (colHolesB n B rB cB) + armyCount n B = countRange n rB * countRange n cB := by
  rw [← sum_colCount_eq_armyCount n B]
  have lin_add : ∀ m (f g : Nat → Nat),
      sumRangeNat m f + sumRangeNat m g = sumRangeNat m (fun i => f i + g i) := by
    intro m f g; induction m with
    | zero => rfl
    | succ k ih => simp [sumRangeNat, ← ih]; omega
  rw [lin_add]
  have hcol : ∀ x, x < n →
      colHolesB n B rB cB x + colCount n B x =
      (if cB x = true then 1 else 0) * countRange n rB := by
    intro x hx
    unfold colHolesB colCount
    by_cases hc : cB x = true
    · simp only [hc, ↓reduceIte, Nat.one_mul]
      have hle : countRange n (fun y => B x y) ≤ countRange n rB := by
        apply sumRangeNat_le; intro y hy
        by_cases hBy : B x y = true
        · have hr := (hsep.b_sep x y hx hy hBy).1; simp [hBy, hr]
        · simp [hBy]
      omega
    · have hcf : cB x = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
      unfold countRange
      suffices ∀ m, m ≤ n → sumRangeNat m (fun y => if B x y = true then 1 else 0) = 0 from this n (Nat.le_refl n)
      intro m hm; induction m with
      | zero => rfl
      | succ y ih =>
        simp only [sumRangeNat, ih (Nat.le_of_lt hm), Nat.zero_add]
        cases hBy : B x y with
        | false => rfl
        | true => have hc' := (hsep.b_sep x y hx hm hBy).2.1; rw [hcf] at hc'; contradiction
  have hsum_eq : sumRangeNat n (fun x => colHolesB n B rB cB x + colCount n B x) =
      sumRangeNat n (fun x => (if cB x = true then 1 else 0) * countRange n rB) := by
    suffices ∀ m, m ≤ n →
        sumRangeNat m (fun x => colHolesB n B rB cB x + colCount n B x) =
        sumRangeNat m (fun x => (if cB x = true then 1 else 0) * countRange n rB) from this n (Nat.le_refl n)
    intro m hm; induction m with
    | zero => rfl
    | succ x ih => simp only [sumRangeNat, ih (Nat.le_of_lt hm), hcol x hm]
  rw [hsum_eq, sumRangeNat_mul_right, Nat.mul_comm]
  rfl

/-- Sum of `colHolesW` over `x < n` equals `(n - rows) * (n - cols) - armyCount n W`. -/
theorem sum_colHolesW_eq (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB) :
    sumRangeNat n (colHolesW n W rB cB) + armyCount n W = (n - countRange n rB) * (n - countRange n cB) := by
  have hswap : LineSeparation n W B (fun y => !rB y) (fun x => !cB x)
      (fun s => !sB s) (fun d => !dB d) := by
    refine ⟨?_, ?_⟩
    · intro x y hx hy hW; have ⟨h1, h2, h3, h4⟩ := hsep.w_sep x y hx hy hW; simp [h1, h2, h3, h4]
    · intro x y hx hy hB; have ⟨h1, h2, h3, h4⟩ := hsep.b_sep x y hx hy hB; simp [h1, h2, h3, h4]
  have h := sum_colHolesB_eq n W B (fun y => !rB y) (fun x => !cB x) _ _ hswap
  rw [countRange_compl, countRange_compl] at h
  exact h

/-- Pointwise Transport Duality Theorem (`transport_excludes` lines 347-362):
    Given any nonnegative pairwise flow `F : Nat → Nat → Nat` on `{0..n-1}^2` such that:
      - `F x₁ x₂ > 0 → cB x₁ = true ∧ cB x₂ = false ∧ x₁ ≠ x₂`,
      - `∀ x₁ < n, sumRangeNat n (fun x₂ => F x₁ x₂) ≤ p` (supply bound per Black column),
      - `∀ x₂ < n, sumRangeNat n (fun x₁ => F x₁ x₂) ≤ q` (demand bound per White column),
    the weighted army sum satisfies:
      `p * |B| + q * |W| + ∑_{x₁, x₂ < n} F x₁ x₂ * matching(|x₁ - x₂|) ≤ p * rows * cols + q * (n - rows) * (n - cols)`! -/
theorem transport_flow_sound (n p q : Nat)
    (B W : Nat → Nat → Bool) (rB cB sB dB : Nat → Bool)
    (F : Nat → Nat → Nat)
    (hp : IsPeaceable n B W) (hsep : LineSeparation n B W rB cB sB dB)
    (hsupp : ∀ x₁ x₂, x₁ < n → x₂ < n → 0 < F x₁ x₂ → cB x₁ = true ∧ cB x₂ = false ∧ x₁ ≠ x₂)
    (hcapB : ∀ x₁, x₁ < n → sumRangeNat n (fun x₂ => F x₁ x₂) ≤ p)
    (hcapW : ∀ x₂, x₂ < n → sumRangeNat n (fun x₁ => F x₁ x₂) ≤ q) :
    let rows := countRange n rB
    let cols := countRange n cB
    let matchCost := fun x₁ x₂ =>
      let d := if x₁ ≤ x₂ then x₂ - x₁ else x₁ - x₂
      max (shiftTransitionsFwd n d rB) (shiftTransitionsRev n d rB)
    p * armyCount n B + q * armyCount n W +
      sumRangeNat n (fun x₁ => sumRangeNat n (fun x₂ => F x₁ x₂ * matchCost x₁ x₂)) ≤
    p * (rows * cols) + q * ((n - rows) * (n - cols)) := by
  intro rows cols matchCost
  have lin_add : ∀ m (f g : Nat → Nat),
      sumRangeNat m (fun i => f i + g i) = sumRangeNat m f + sumRangeNat m g := by
    intro m f g; induction m with
    | zero => rfl
    | succ k ih => simp [sumRangeNat, ih]; omega
  have lin_mul_left : ∀ m c (f : Nat → Nat),
      sumRangeNat m (fun i => c * f i) = c * sumRangeNat m f := by
    intro m c f; induction m with
    | zero => simp [sumRangeNat]
    | succ k ih => simp [sumRangeNat, ih, Nat.mul_add]
  -- Pointwise at each `(x₁, x₂)`: `F x₁ x₂ * matchCost x₁ x₂ ≤ F x₁ x₂ * colHolesB x₁ + F x₁ x₂ * colHolesW x₂`!
  have hcell : ∀ x₁, x₁ < n → ∀ x₂, x₂ < n →
      F x₁ x₂ * matchCost x₁ x₂ ≤
      F x₁ x₂ * colHolesB n B rB cB x₁ + F x₁ x₂ * colHolesW n W rB cB x₂ := by
    intro x₁ hx₁ x₂ hx₂
    by_cases hpos : 0 < F x₁ x₂
    · have ⟨hc₁, hc₂, hne⟩ := hsupp x₁ x₂ hx₁ hx₂ hpos
      have hm := col_holes_ge_shift_matching n B W rB cB sB dB hp hsep x₁ x₂ hx₁ hx₂ hc₁ hc₂ hne
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (F x₁ x₂) hm
    · have hf0 : F x₁ x₂ = 0 := by omega
      simp [hf0]
  have hsum1 : sumRangeNat n (fun x₁ => sumRangeNat n (fun x₂ => F x₁ x₂ * matchCost x₁ x₂)) ≤
      sumRangeNat n (fun x₁ => sumRangeNat n (fun x₂ => F x₁ x₂ * colHolesB n B rB cB x₁ + F x₁ x₂ * colHolesW n W rB cB x₂)) := by
    apply sumRangeNat_le; intro x₁ hx₁; apply sumRangeNat_le; intro x₂ hx₂; exact hcell x₁ hx₁ x₂ hx₂
  simp only [lin_add] at hsum1
  -- Bound first double sum by `p * sum colHolesB`:
  have hsumB : sumRangeNat n (fun x₁ => sumRangeNat n (fun x₂ => F x₁ x₂ * colHolesB n B rB cB x₁)) ≤
      p * sumRangeNat n (colHolesB n B rB cB) := by
    rw [← lin_mul_left]
    apply sumRangeNat_le; intro x₁ hx₁
    rw [sumRangeNat_mul_right]
    exact Nat.mul_le_mul_right _ (hcapB x₁ hx₁)
  -- Bound second double sum by `q * sum colHolesW`:
  have hsumW : sumRangeNat n (fun x₁ => sumRangeNat n (fun x₂ => F x₁ x₂ * colHolesW n W rB cB x₂)) ≤
      q * sumRangeNat n (colHolesW n W rB cB) := by
    rw [sumRangeNat_comm n n, ← lin_mul_left]
    apply sumRangeNat_le; intro x₂ hx₂
    rw [sumRangeNat_mul_right]
    exact Nat.mul_le_mul_right _ (hcapW x₂ hx₂)
  have heqB := sum_colHolesB_eq n B W rB cB sB dB hsep
  have heqW := sum_colHolesW_eq n B W rB cB sB dB hsep
  have hmulB : p * sumRangeNat n (colHolesB n B rB cB) + p * armyCount n B = p * (rows * cols) := by
    dsimp [rows, cols]; rw [← Nat.mul_add, heqB]
  have hmulW : q * sumRangeNat n (colHolesW n W rB cB) + q * armyCount n W = q * ((n - rows) * (n - cols)) := by
    dsimp [rows, cols]; rw [← Nat.mul_add, heqW]
  omega

end PeaceableQueens
