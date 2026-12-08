/-
  PeaceableQueens/RankCharge.lean
  Completes the coordinate-level Rank-Charge Soundness Theorem (`axisChargeExcludes_sound`
  and `fastCharge8Excludes_sound`), proves exact equivalence between `fastCharge8Excludes`
  and `axisChargeExcludes`, and proves inside Lean 4 that the 49×49 156-queen placement
  is peaceable (`156` Black, `156` White) and NOT excluded by the corrected rule.
-/
import PeaceableQueens.RankChargeProof

namespace PeaceableQueens

structure Block where
  length : Nat
  black : Nat
  deriving Repr, DecidableEq

abbrev Axis := List Block

/-- Auxiliary loop for `charge` (matching `axis_charge_excludes_h5` in `verifier/whole_board_h5.cpp`). -/
def chargeAux : Axis → Int → Int → Int → Int → Int → Int
  | [], _, cost, _, _, _ => cost
  | b :: rest, before, cost, own, other, n =>
    let h : Int := b.length
    let u : Int := b.black
    let wu : Int := h - u
    let after : Int := n - own - before - wu
    let step : Int := u * min4 before after other (n - own - other)
    chargeAux rest (before + wu) (cost + step) own other n

/-- Interval rank-charge `charge(axis, own, other, n)` (`verifier/whole_board_h5.cpp`),
    explicitly gated on `own + other ≤ n` (`δ = n - own - other ≥ 0`). -/
def charge (axis : Axis) (own other n : Nat) : Int :=
  if own + other > n then 0
  else chargeAux axis 0 0 own other n

/-- Block-level rank-charge exclusion predicate (`axis_charge_excludes_h5` in `verifier/whole_board_h5.cpp`):
    NO color-swapped `opposite_axis` branch! -/
def axisChargeExcludes (axis : Axis) (own other n target : Nat) : Bool :=
  let black := own * other
  let white := (n - own) * (n - other)
  decide (black < target ∨ white < target ∨
    (own + other ≤ n ∧ 2 * (white : Int) + (black : Int) - charge axis own other n < 4 * (target : Int)))

/-- Auxiliary list loop for `fastCharge8Excludes`. -/
def fastChargeListAux : List Nat → List Nat → Int → Int → Int → Int → Int → Int
  | h :: hs, u :: us, before, cost, own, other, n =>
    let wu : Int := (h : Int) - (u : Int)
    let after : Int := n - own - before - wu
    let step : Int := (u : Int) * min4 before after other (n - own - other)
    fastChargeListAux hs us (before + wu) (cost + step) own other n
  | _, _, _, cost, _, _, _ => cost

/-- List-based block-level rank-charge exclusion predicate (equivalent to `axisChargeExcludes`). -/
def fastCharge8Excludes (h8 u8 : List Nat) (own other n target : Nat) : Bool :=
  let black := own * other
  let white := (n - own) * (n - other)
  if black < target || white < target then true
  else if own + other > n then false
  else decide (2 * (white : Int) + (black : Int) -
    fastChargeListAux h8 u8 0 0 own other n < 4 * (target : Int))

theorem fastChargeListAux_eq_chargeAux :
    ∀ (hs us : List Nat) (before cost own other n : Int),
    hs.length = us.length →
    fastChargeListAux hs us before cost own other n =
      chargeAux (List.zipWith Block.mk hs us) before cost own other n
  | [], [], _, cost, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _, hlen => by simp at hlen
  | [], _ :: _, _, _, _, _, _, hlen => by simp at hlen
  | h :: hs, u :: us, before, cost, own, other, n, hlen => by
    simp only [fastChargeListAux, List.zipWith_cons_cons, chargeAux]
    exact fastChargeListAux_eq_chargeAux hs us _ _ _ _ _ (by simp at hlen; exact hlen)

/-- Exact Equivalence Theorem: `fastCharge8Excludes` agrees identically with `axisChargeExcludes`
    on ALL inputs `(h8, u8, own, other, n, target)` whenever `h8.length = u8.length`! -/
theorem fastCharge8Excludes_eq_axisChargeExcludes
    (h8 u8 : List Nat) (own other n target : Nat) (hlen : h8.length = u8.length) :
    fastCharge8Excludes h8 u8 own other n target =
      axisChargeExcludes (List.zipWith Block.mk h8 u8) own other n target := by
  unfold fastCharge8Excludes axisChargeExcludes charge
  rw [fastChargeListAux_eq_chargeAux h8 u8 0 0 own other n hlen]
  by_cases ha : own * other < target ∨ (n - own) * (n - other) < target
  · rcases ha with h1 | h2
    · have hc : (decide (own * other < target) || decide ((n - own) * (n - other) < target)) = true := by
        simp [h1]
      simp only [hc, ↓reduceIte]
      symm; apply decide_eq_true; exact Or.inl h1
    · have hc : (decide (own * other < target) || decide ((n - own) * (n - other) < target)) = true := by
        simp [h2]
      simp only [hc, ↓reduceIte]
      symm; apply decide_eq_true; exact Or.inr (Or.inl h2)
  · have hc : (decide (own * other < target) || decide ((n - own) * (n - other) < target)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      omega
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases ho : own + other > n
    · simp only [ho, ↓reduceIte]
      symm; apply decide_eq_false; omega
    · simp only [ho, ↓reduceIte]
      have hle : own + other ≤ n := by omega
      by_cases hch : 2 * ↑((n - own) * (n - other)) + ↑(own * other) -
          chargeAux (List.zipWith Block.mk h8 u8) 0 0 ↑own ↑other ↑n < 4 * ↑target
      · rw [decide_eq_true hch]
        symm; apply decide_eq_true; exact Or.inr (Or.inr ⟨hle, hch⟩)
      · rw [decide_eq_false hch]
        symm; apply decide_eq_false
        intro hbad
        rcases hbad with h1 | h2 | ⟨_, h3⟩
        · exact ha (Or.inl h1)
        · exact ha (Or.inr h2)
        · exact hch h3

/-- Sum-diagonal occupancy count at `x + y = s` on `{0..n-1}^2`. -/
def diagCount (n : Nat) (P : Nat → Nat → Bool) (s : Nat) : Nat :=
  sumRangeNat n (fun y => sumRangeNat n (fun x => if decide (x + y = s) && P x y then 1 else 0))

theorem sum_diagCount_eq_armyCount (n : Nat) (P : Nat → Nat → Bool) :
    sumRangeNat (2 * n) (diagCount n P) = armyCount n P := by
  unfold diagCount armyCount countRange
  rw [sumRangeNat_comm (2 * n) n]
  suffices ∀ m, m ≤ n →
      sumRangeNat m (fun y => sumRangeNat (2 * n) (fun s => sumRangeNat n (fun x => if (decide (x + y = s) && P x y) = true then 1 else 0))) =
      sumRangeNat m (fun y => sumRangeNat n (fun x => if P x y = true then 1 else 0)) by
    exact this n (Nat.le_refl n)
  intro m hm; induction m with
  | zero => rfl
  | succ y ihy =>
    simp only [sumRangeNat, ihy (Nat.le_of_lt hm)]
    rw [sumRangeNat_comm (2 * n) n]
    suffices ∀ r, r ≤ n →
        sumRangeNat r (fun x => sumRangeNat (2 * n) (fun s => if (decide (x + y = s) && P x y) = true then 1 else 0)) =
        sumRangeNat r (fun x => if P x y = true then 1 else 0) by
      rw [this n (Nat.le_refl n)]
    intro r hr; induction r with
    | zero => rfl
    | succ x ihx =>
      simp only [sumRangeNat, ihx (Nat.le_of_lt hr)]
      -- Only `s = x + y < 2 * n` can match!
      have hxy : x + y < 2 * n := by omega
      have hone : ∀ M, x + y < M →
          sumRangeNat M (fun s => if (decide (x + y = s) && P x y) = true then 1 else 0) =
          if P x y = true then 1 else 0 := by
        intro M hlt; induction hlt with
        | refl =>
          simp only [sumRangeNat, decide_true, Bool.true_and]
          have h0 : ∀ q, q ≤ x + y →
              sumRangeNat q (fun s => if (decide (x + y = s) && P x y) = true then 1 else 0) = 0 := by
            intro q hq; induction q with
            | zero => rfl
            | succ z ihz =>
              have hne : decide (x + y = z) = false := decide_eq_false (by omega)
              simp only [sumRangeNat, ihz (Nat.le_of_lt hq), hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [h0 (x + y) (Nat.le_refl _), Nat.zero_add]
        | @step M hlt ihM =>
          have hlt' : x + y + 1 ≤ M := hlt
          have hne : decide (x + y = M) = false := decide_eq_false (by omega)
          simp only [sumRangeNat, ihM, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [hone (2 * n) hxy]

/-- Prefix diagonal net excess (`s = j < n`):
    `diagCount Wcell j - diagCount Bcell j = countRange (j + 1) (!rB) - countRange (j + 1) cB`. -/
theorem diag_diff_prefix (n j : Nat) (hj : j < n) (rB cB : Nat → Bool) :
    let Wcell := fun x y => !rB y && !cB x
    let Bcell := fun x y => rB y && cB x
    (diagCount n Wcell j : Int) - (diagCount n Bcell j : Int) =
      (countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int) := by
  intro Wcell Bcell
  unfold diagCount
  rw [sumRangeNat_toInt, sumRangeNat_toInt, ← sumRange_sub]
  -- For `y > j` (`j + 1 ≤ y < n`), `x + y = j` has no solution, so sum over `y < n` truncates to `y < j + 1`!
  have htrunc : ∀ m, j + 1 ≤ m → m ≤ n →
      sumRange m (fun y =>
        (sumRangeNat n (fun x => if (decide (x + y = j) && Wcell x y) = true then 1 else 0) : Int) -
        (sumRangeNat n (fun x => if (decide (x + y = j) && Bcell x y) = true then 1 else 0) : Int)) =
      sumRange (j + 1) (fun y =>
        (sumRangeNat n (fun x => if (decide (x + y = j) && Wcell x y) = true then 1 else 0) : Int) -
        (sumRangeNat n (fun x => if (decide (x + y = j) && Bcell x y) = true then 1 else 0) : Int)) := by
    intro m hjm hmn; induction hjm with
    | refl => rfl
    | @step y hy ihy =>
      have hy_le : j + 1 ≤ y := hy
      have hz : ∀ (P : Nat → Nat → Bool),
          sumRangeNat n (fun x => if (decide (x + y = j) && P x y) = true then 1 else 0) = 0 := by
        intro P
        suffices ∀ r, sumRangeNat r (fun x => if (decide (x + y = j) && P x y) = true then 1 else 0) = 0 from this n
        intro r; induction r with
        | zero => rfl
        | succ x ihx =>
          have hne : decide (x + y = j) = false := decide_eq_false (by omega)
          simp only [sumRangeNat, ihx, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      simp only [sumRange, ihy (Nat.le_of_lt hmn), hz Wcell, hz Bcell]
      omega
  rw [htrunc n (by omega) (Nat.le_refl n)]
  -- For each `y < j + 1`, unique `x = j - y < n` satisfies `x + y = j`, giving `[!rB y] - [cB (j - y)]`!
  have hrow : ∀ y, y < j + 1 →
      (sumRangeNat n (fun x => if (decide (x + y = j) && Wcell x y) = true then 1 else 0) : Int) -
      (sumRangeNat n (fun x => if (decide (x + y = j) && Bcell x y) = true then 1 else 0) : Int) =
      (if !rB y then 1 else 0 : Int) - (if cB (j - y) then 1 else 0 : Int) := by
    intro y hy
    have hjy : j - y < n := by omega
    have hone : ∀ (P : Nat → Nat → Bool),
        sumRangeNat n (fun x => if (decide (x + y = j) && P x y) = true then 1 else 0) =
        if P (j - y) y = true then 1 else 0 := by
      intro P
      have hM : ∀ M, j - y < M →
          sumRangeNat M (fun x => if (decide (x + y = j) && P x y) = true then 1 else 0) =
          if P (j - y) y = true then 1 else 0 := by
        intro M hlt; induction hlt with
        | refl =>
          have hd : decide (j - y + y = j) = true := decide_eq_true (by omega)
          simp only [sumRangeNat, hd, Bool.true_and]
          have h0 : ∀ q, q ≤ j - y →
              sumRangeNat q (fun x => if (decide (x + y = j) && P x y) = true then 1 else 0) = 0 := by
            intro q hq; induction q with
            | zero => rfl
            | succ z ihz =>
              have hne : decide (z + y = j) = false := decide_eq_false (by omega)
              simp only [sumRangeNat, ihz (Nat.le_of_lt hq), hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [h0 (j - y) (Nat.le_refl _), Nat.zero_add]
        | @step M hlt ihM =>
          have hlt' : j - y + 1 ≤ M := hlt
          have hne : decide (M + y = j) = false := decide_eq_false (by omega)
          simp only [sumRangeNat, ihM, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact hM n hjy
    rw [hone Wcell, hone Bcell]
    dsimp [Wcell, Bcell]
    by_cases h1 : rB y = true <;> by_cases h2 : cB (j - y) = true <;> simp [h1, h2]
  have hsum_eq : sumRange (j + 1) (fun y =>
        (sumRangeNat n (fun x => if (decide (x + y = j) && Wcell x y) = true then 1 else 0) : Int) -
        (sumRangeNat n (fun x => if (decide (x + y = j) && Bcell x y) = true then 1 else 0) : Int)) =
      sumRange (j + 1) (fun y => (if !rB y then 1 else 0 : Int) - (if cB (j - y) then 1 else 0 : Int)) := by
    suffices ∀ m, m ≤ j + 1 →
        sumRange m (fun y =>
          (sumRangeNat n (fun x => if (decide (x + y = j) && Wcell x y) = true then 1 else 0) : Int) -
          (sumRangeNat n (fun x => if (decide (x + y = j) && Bcell x y) = true then 1 else 0) : Int)) =
        sumRange m (fun y => (if !rB y then 1 else 0 : Int) - (if cB (j - y) then 1 else 0 : Int)) by
      exact this (j + 1) (Nat.le_refl _)
    intro m hm; induction m with
    | zero => rfl
    | succ y ihy => simp only [sumRange, ihy (Nat.le_of_lt hm), hrow y hm]
  rw [hsum_eq, sumRange_sub]
  -- `sumRange (j + 1) (fun y => [cB (j - y)]) = countRange (j + 1) cB` by `countRange_rev_full (j + 1) cB`!
  have hrev_c := countRange_rev_full (j + 1) cB
  have hsub_j : ∀ y, j + 1 - 1 - y = j - y := fun y => by omega
  unfold countRange at hrev_c ⊢
  rw [sumRangeNat_toInt, sumRangeNat_toInt]
  have hc_eq : sumRange (j + 1) (fun y => (if cB (j - y) = true then 1 else 0 : Int)) =
      (sumRangeNat (j + 1) (fun x => if cB (j + 1 - 1 - x) = true then 1 else 0) : Int) := by
    rw [sumRangeNat_toInt]
    suffices ∀ m, sumRange m (fun y => (if cB (j - y) = true then 1 else 0 : Int)) =
        sumRange m (fun x => ((if cB (j + 1 - 1 - x) = true then 1 else 0 : Nat) : Int)) from this (j + 1)
    intro m; induction m with
    | zero => rfl
    | succ y ihy => simp only [sumRange, ihy, hsub_j]; by_cases hc : cB (j - y) = true <;> simp [hc]
  have hr_eq : sumRange (j + 1) (fun y => (if (!rB y) = true then 1 else 0 : Int)) =
      sumRange (j + 1) (fun i => ((if (!rB i) = true then 1 else 0 : Nat) : Int)) := by
    suffices ∀ m, sumRange m (fun y => (if (!rB y) = true then 1 else 0 : Int)) =
        sumRange m (fun i => ((if (!rB i) = true then 1 else 0 : Nat) : Int)) from this (j + 1)
    intro m; induction m with
    | zero => rfl
    | succ y ihy => simp only [sumRange, ihy]; by_cases hr : rB y = true <;> simp [hr]
  rw [hr_eq, hc_eq, hrev_c, sumRangeNat_toInt]

/-- Suffix diagonal net excess (`s = n + j`, `j < n`):
    `diagCount Wcell (n + j) - diagCount Bcell (n + j) = (rw - countRange (j + 1) (!rB)) - (k - countRange (j + 1) cB)`. -/
theorem diag_diff_suffix (n j : Nat) (hj : j < n) (rB cB : Nat → Bool) :
    let Wcell := fun x y => !rB y && !cB x
    let Bcell := fun x y => rB y && cB x
    (diagCount n Wcell (n + j) : Int) - (diagCount n Bcell (n + j) : Int) =
      ((countRange n (fun y => !rB y) : Int) - (countRange (j + 1) (fun y => !rB y) : Int)) -
      ((countRange n cB : Int) - (countRange (j + 1) cB : Int)) := by
  intro Wcell Bcell
  unfold diagCount
  rw [sumRangeNat_toInt, sumRangeNat_toInt, ← sumRange_sub]
  have hrow : ∀ y, y < n →
      (sumRangeNat n (fun x => if (decide (x + y = n + j) && Wcell x y) = true then 1 else 0) : Int) -
      (sumRangeNat n (fun x => if (decide (x + y = n + j) && Bcell x y) = true then 1 else 0) : Int) =
      if y < j + 1 then 0
      else (if !rB y then 1 else 0 : Int) - (if cB (n + j - y) then 1 else 0 : Int) := by
    intro y hy
    by_cases hy_lo : y < j + 1
    · simp only [hy_lo, ↓reduceIte]
      have hz : ∀ (P : Nat → Nat → Bool),
          sumRangeNat n (fun x => if (decide (x + y = n + j) && P x y) = true then 1 else 0) = 0 := by
        intro P; suffices ∀ r, r ≤ n → sumRangeNat r (fun x => if (decide (x + y = n + j) && P x y) = true then 1 else 0) = 0 from this n (Nat.le_refl n)
        intro r hr; induction r with
        | zero => rfl
        | succ x ihx =>
          have hne : decide (x + y = n + j) = false := decide_eq_false (by omega)
          simp only [sumRangeNat, ihx (Nat.le_of_lt hr), hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [hz Wcell, hz Bcell]; rfl
    · simp only [hy_lo, ↓reduceIte]
      have hnjy : n + j - y < n := by omega
      have hone : ∀ (P : Nat → Nat → Bool),
          sumRangeNat n (fun x => if (decide (x + y = n + j) && P x y) = true then 1 else 0) =
          if P (n + j - y) y = true then 1 else 0 := by
        intro P
        have hM : ∀ M, n + j - y < M →
            sumRangeNat M (fun x => if (decide (x + y = n + j) && P x y) = true then 1 else 0) =
            if P (n + j - y) y = true then 1 else 0 := by
          intro M hlt; induction hlt with
          | refl =>
            have hd : decide (n + j - y + y = n + j) = true := decide_eq_true (by omega)
            simp only [sumRangeNat, hd, Bool.true_and]
            have h0 : ∀ q, q ≤ n + j - y →
                sumRangeNat q (fun x => if (decide (x + y = n + j) && P x y) = true then 1 else 0) = 0 := by
              intro q hq; induction q with
              | zero => rfl
              | succ z ihz =>
                have hne : decide (z + y = n + j) = false := decide_eq_false (by omega)
                simp only [sumRangeNat, ihz (Nat.le_of_lt hq), hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [h0 (n + j - y) (Nat.le_refl _), Nat.zero_add]
          | @step M hlt ihM =>
            have hlt' : n + j - y + 1 ≤ M := hlt
            have hne : decide (M + y = n + j) = false := decide_eq_false (by omega)
            simp only [sumRangeNat, ihM, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hM n hnjy
      rw [hone Wcell, hone Bcell]
      dsimp [Wcell, Bcell]
      by_cases h1 : rB y = true <;> by_cases h2 : cB (n + j - y) = true <;> simp [h1, h2]
  have hsum_eq : sumRange n (fun y =>
        (sumRangeNat n (fun x => if (decide (x + y = n + j) && Wcell x y) = true then 1 else 0) : Int) -
        (sumRangeNat n (fun x => if (decide (x + y = n + j) && Bcell x y) = true then 1 else 0) : Int)) =
      sumRange n (fun y => if y < j + 1 then 0 else (if !rB y then 1 else 0 : Int) - (if cB (n + j - y) then 1 else 0 : Int)) := by
    suffices ∀ m, m ≤ n →
        sumRange m (fun y =>
          (sumRangeNat n (fun x => if (decide (x + y = n + j) && Wcell x y) = true then 1 else 0) : Int) -
          (sumRangeNat n (fun x => if (decide (x + y = n + j) && Bcell x y) = true then 1 else 0) : Int)) =
        sumRange m (fun y => if y < j + 1 then 0 else (if !rB y then 1 else 0 : Int) - (if cB (n + j - y) then 1 else 0 : Int)) by
      exact this n (Nat.le_refl n)
    intro m hm; induction m with
    | zero => rfl
    | succ y ihy => simp only [sumRange, ihy (Nat.le_of_lt hm), hrow y hm]
  rw [hsum_eq]
  -- Evaluate suffix sum `j + 1 ≤ y < n` for `!rB y` and `cB (n + j - y)`:
  have hsuf_r : ∀ m, j + 1 ≤ m →
      sumRange m (fun y => if y < j + 1 then (0 : Int) else if !rB y then 1 else 0) =
      (countRange m (fun y => !rB y) : Int) - (countRange (j + 1) (fun y => !rB y) : Int) := by
    intro m hm; induction hm with
    | refl =>
      have h0 : ∀ q, q ≤ j + 1 → sumRange q (fun y => if y < j + 1 then (0 : Int) else if !rB y then 1 else 0) = 0 := by
        intro q hq; induction q with
        | zero => rfl
        | succ z ihz =>
          have hz : z < j + 1 := by omega
          simp only [sumRange, ihz (Nat.le_of_lt hq), hz, ↓reduceIte, Int.add_zero]
      rw [h0 (j + 1) (Nat.le_refl _)]; omega
    | @step y hy ihy =>
      have hy_le : j + 1 ≤ y := hy
      have hny : ¬ (y < j + 1) := by omega
      unfold countRange at ihy ⊢
      simp only [sumRange, sumRangeNat, ihy, hny, ↓reduceIte, Int.natCast_add]
      by_cases hr : rB y = true <;> simp [hr] <;> omega
  have hsuf_c : sumRange n (fun y => if y < j + 1 then (0 : Int) else if cB (n + j - y) then 1 else 0) =
      (countRange n cB : Int) - (countRange (j + 1) cB : Int) := by
    have hstep : ∀ d, j + 1 + d ≤ n →
        sumRange (j + 1 + d) (fun y => if y < j + 1 then (0 : Int) else if cB (n + j - y) then 1 else 0) =
        (countRange d (fun z => cB (n - 1 - z)) : Int) := by
      intro d hd; induction d with
      | zero =>
        simp only [Nat.add_zero, countRange, sumRangeNat]
        suffices ∀ q, q ≤ j + 1 → sumRange q (fun y => if y < j + 1 then (0 : Int) else if cB (n + j - y) then 1 else 0) = 0 by
          exact this (j + 1) (Nat.le_refl _)
        intro q hq; induction q with
        | zero => rfl
        | succ z ihz =>
          have hz : z < j + 1 := by omega
          simp only [sumRange, ihz (Nat.le_of_lt hq), hz, ↓reduceIte, Int.add_zero]
      | succ r ihr =>
        have hadd : j + 1 + (r + 1) = (j + 1 + r) + 1 := by omega
        rw [hadd]
        have hny : ¬ (j + 1 + r < j + 1) := by omega
        have hidx : n + j - (j + 1 + r) = n - 1 - r := by omega
        unfold countRange at ihr ⊢
        simp only [sumRange, sumRangeNat, ihr (by omega), hny, ↓reduceIte, hidx, Int.natCast_add]
        by_cases hc : cB (n - 1 - r) = true <;> simp [hc]
    have hdn : j + 1 + (n - (j + 1)) = n := by omega
    have hh := hstep (n - (j + 1)) (by omega)
    rw [hdn] at hh
    rw [hh]
    have hrev := countRange_rev_prefix n (n - (j + 1)) (by omega) cB
    have hsub : n - (n - (j + 1)) = j + 1 := by omega
    rw [hsub] at hrev
    omega
  have hsplit_if : ∀ m,
      sumRange m (fun y => if y < j + 1 then (0 : Int) else (if !rB y then 1 else 0 : Int) - (if cB (n + j - y) then 1 else 0 : Int)) =
      sumRange m (fun y => if y < j + 1 then (0 : Int) else if !rB y then 1 else 0) -
      sumRange m (fun y => if y < j + 1 then (0 : Int) else if cB (n + j - y) then 1 else 0) := by
    intro m; induction m with
    | zero => simp [sumRange]
    | succ y ihy =>
      simp only [sumRange, ihy]
      by_cases hy : y < j + 1 <;> simp [hy] <;> omega
  rw [hsplit_if n, hsuf_r n (by omega), hsuf_c]

/-- Paired-diagonal one-slope bound from `LineSeparation`:
    `(armyCount n B + armyCount n W : Int) ≤ rw * cw + pencilExcess n T rB cB`. -/
theorem lineSeparation_pencil_bound (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB)
    (_huk : countRange n rB + countRange n cB ≤ n) :
    let u := countRange n rB
    let k := countRange n cB
    let rw := n - u
    let cw := n - k
    let T : Int := (n : Int) - (u : Int) - (k : Int)
    ((armyCount n B : Int) + (armyCount n W : Int)) ≤
      (rw : Int) * (cw : Int) + pencilExcess n T rB cB := by
  intro u k rw cw T
  let Wcell := fun x y => !rB y && !cB x
  let Bcell := fun x y => rB y && cB x
  -- At every `s < 2 * n`, `diagCount n B s + diagCount n W s ≤ diagCount n Wcell s + max 0 (diagCount n Bcell s - diagCount n Wcell s)`:
  have hdiag : ∀ s,
      ((diagCount n B s : Int) + (diagCount n W s : Int)) ≤
      (diagCount n Wcell s : Int) + max 0 ((diagCount n Bcell s : Int) - (diagCount n Wcell s : Int)) := by
    intro s
    cases hs : sB s with
    | true =>
      -- No White queens on diagonal `s`, and Black queens ≤ `Bcell`!
      have hw0 : diagCount n W s = 0 := by
        unfold diagCount
        suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (x + y = s) && W x y) = true then 1 else 0)) = 0 by
          exact this n (Nat.le_refl n)
        intro m hm; induction m with
        | zero => rfl
        | succ y ihy =>
          simp only [sumRangeNat, ihy (Nat.le_of_lt hm), Nat.zero_add]
          suffices ∀ r, r ≤ n → sumRangeNat r (fun x => if (decide (x + y = s) && W x y) = true then 1 else 0) = 0 from this n (Nat.le_refl n)
          intro r hr; induction r with
          | zero => rfl
          | succ x ihx =>
            simp only [sumRangeNat, ihx (Nat.le_of_lt hr), Nat.zero_add]
            by_cases hxy : x + y = s
            · cases hW : W x y with
              | false => simp
              | true =>
                have ⟨_, _, hsw, _⟩ := hsep.w_sep x y hr hm hW
                rw [hxy, hs] at hsw; contradiction
            · simp [hxy]
      have hble : diagCount n B s ≤ diagCount n Bcell s := by
        unfold diagCount
        apply sumRangeNat_le; intro y hy; apply sumRangeNat_le; intro x hx
        cases hB : B x y with
        | false => simp
        | true =>
          have ⟨hr, hc, _, _⟩ := hsep.b_sep x y hx hy hB
          dsimp [Bcell]; simp [hr, hc]
      rw [hw0]; omega
    | false =>
      have hb0 : diagCount n B s = 0 := by
        unfold diagCount
        suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (x + y = s) && B x y) = true then 1 else 0)) = 0 by
          exact this n (Nat.le_refl n)
        intro m hm; induction m with
        | zero => rfl
        | succ y ihy =>
          simp only [sumRangeNat, ihy (Nat.le_of_lt hm), Nat.zero_add]
          suffices ∀ r, r ≤ n → sumRangeNat r (fun x => if (decide (x + y = s) && B x y) = true then 1 else 0) = 0 from this n (Nat.le_refl n)
          intro r hr; induction r with
          | zero => rfl
          | succ x ihx =>
            simp only [sumRangeNat, ihx (Nat.le_of_lt hr), Nat.zero_add]
            by_cases hxy : x + y = s
            · cases hB : B x y with
              | false => simp
              | true =>
                have ⟨_, _, hsb, _⟩ := hsep.b_sep x y hr hm hB
                rw [hxy, hs] at hsb; contradiction
            · simp [hxy]
      have hwle : diagCount n W s ≤ diagCount n Wcell s := by
        unfold diagCount
        apply sumRangeNat_le; intro y hy; apply sumRangeNat_le; intro x hx
        cases hW : W x y with
        | false => simp
        | true =>
          have ⟨hr, hc, _, _⟩ := hsep.w_sep x y hx hy hW
          dsimp [Wcell]; simp [hr, hc]
      rw [hb0]; omega
  -- Split `s ∈ [0, 2 * n)` into `j ∈ [0, n)` and `n + j` (`j ∈ [0, n)`):
  have hsplit_2n : ∀ (f : Nat → Int),
      sumRange (2 * n) f = sumRange n (fun j => f j + f (n + j)) := by
    intro f
    have htail : ∀ m, sumRange (n + m) f = sumRange n f + sumRange m (fun j => f (n + j)) := by
      intro m; induction m with
      | zero => simp [sumRange]
      | succ r ihr =>
        have hadd : n + (r + 1) = (n + r) + 1 := by omega
        rw [hadd]; simp only [sumRange, ihr]; omega
    have h2n : 2 * n = n + n := by omega
    rw [h2n, htail n, ← sumRange_add]
  have htot_B := sum_diagCount_eq_armyCount n B
  have htot_W := sum_diagCount_eq_armyCount n W
  have htot_Wc : armyCount n Wcell = rw * cw := by
    unfold armyCount countRange
    have hrow : ∀ y, sumRangeNat n (fun x => if Wcell x y = true then 1 else 0) =
        (if !rB y then 1 else 0) * countRange n (fun x => !cB x) := by
      intro y; dsimp [Wcell]
      by_cases hr : rB y = true <;> simp [hr, countRange, sumRangeNat_const]
    have h1 : sumRangeNat n (fun y => sumRangeNat n (fun x => if Wcell x y = true then 1 else 0)) =
        sumRangeNat n (fun y => (if !rB y then 1 else 0) * countRange n (fun x => !cB x)) := by
      simp only [hrow]
    rw [h1, sumRangeNat_mul_right]
    change countRange n (fun y => !rB y) * countRange n (fun x => !cB x) = rw * cw
    rw [countRange_compl, countRange_compl]
  have htot_Wdiag := sum_diagCount_eq_armyCount n Wcell
  rw [htot_Wc] at htot_Wdiag
  rw [← htot_B, ← htot_W, sumRangeNat_toInt, sumRangeNat_toInt, ← sumRange_add]
  have hsum_le : sumRange (2 * n) (fun s => (diagCount n B s : Int) + (diagCount n W s : Int)) ≤
      sumRange (2 * n) (fun s => (diagCount n Wcell s : Int) + max 0 ((diagCount n Bcell s : Int) - (diagCount n Wcell s : Int))) :=
    sumRange_le (2 * n) _ _ (fun s _ => hdiag s)
  rw [sumRange_add (2 * n) (fun s => (diagCount n Wcell s : Int))] at hsum_le
  rw [← sumRangeNat_toInt (2 * n) (diagCount n Wcell), htot_Wdiag] at hsum_le
  -- Show the `max 0` sum over `2 * n` equals `pencilExcess n T rB cB`:
  have hex_eq : sumRange (2 * n) (fun s => max 0 ((diagCount n Bcell s : Int) - (diagCount n Wcell s : Int))) =
      pencilExcess n T rB cB := by
    rw [hsplit_2n]
    unfold pencilExcess
    suffices ∀ m, m ≤ n →
        sumRange m (fun j =>
          max 0 ((diagCount n Bcell j : Int) - (diagCount n Wcell j : Int)) +
          max 0 ((diagCount n Bcell (n + j) : Int) - (diagCount n Wcell (n + j) : Int))) =
        sumRange m (fun j => dist0T T ((countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int))) by
      exact this n (Nat.le_refl n)
    intro m hm; induction m with
    | zero => rfl
    | succ j ihj =>
      simp only [sumRange, ihj (Nat.le_of_lt hm)]
      have hp := diag_diff_prefix n j hm rB cB
      have hs := diag_diff_suffix n j hm rB cB
      dsimp only at hp hs
      have hrw_c : (countRange n (fun y => !rB y) : Int) = (n : Int) - (u : Int) := by
        rw [countRange_compl]; have := countRange_le n rB; dsimp [u]; omega
      rw [hrw_c] at hs
      unfold dist0T
      dsimp [Wcell, Bcell, u, k, T] at hp hs ⊢
      omega
  rw [hex_eq] at hsum_le
  have hmul_cast : ((rw * cw : Nat) : Int) = (rw : Int) * (cw : Int) := Int.natCast_mul rw cw
  omega

/-- Column reflection preserves `armyCount` and `LineSeparation` (swapping sum and diff pencils). -/
theorem lineSeparation_reflect_cols (n : Nat) (_hn : 0 < n) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB) :
    LineSeparation n (fun x y => B (n - 1 - x) y) (fun x y => W (n - 1 - x) y)
      rB (fun x => cB (n - 1 - x)) dB sB := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy hB
    have ⟨hr, hc, hs, hd⟩ := hsep.b_sep (n - 1 - x) y (by omega) hy hB
    have heq1 : y + (n - 1) - (n - 1 - x) = x + y := by omega
    have heq2 : y + (n - 1) - x = (n - 1 - x) + y := by omega
    rw [heq1] at hd
    refine ⟨hr, hc, hd, ?_⟩
    rw [heq2]; exact hs
  · intro x y hx hy hW
    have ⟨hr, hc, hs, hd⟩ := hsep.w_sep (n - 1 - x) y (by omega) hy hW
    have heq1 : y + (n - 1) - (n - 1 - x) = x + y := by omega
    have heq2 : y + (n - 1) - x = (n - 1 - x) + y := by omega
    rw [heq1] at hd
    refine ⟨hr, hc, hd, ?_⟩
    rw [heq2]; exact hs

theorem armyCount_reflect_cols (n : Nat) (P : Nat → Nat → Bool) :
    armyCount n (fun x y => P (n - 1 - x) y) = armyCount n P := by
  unfold armyCount
  suffices ∀ m, m ≤ n →
      sumRangeNat m (fun y => countRange n (fun x => P (n - 1 - x) y)) =
      sumRangeNat m (fun y => countRange n (fun x => P x y)) by
    exact this n (Nat.le_refl n)
  intro m hm; induction m with
  | zero => rfl
  | succ y ihy =>
    simp only [sumRangeNat, ihy (Nat.le_of_lt hm)]
    rw [countRange_rev_full n (fun x => P x y)]

/-- Coordinate-level Rank-Charge Theorem (`rank_bounds.tex` Theorem 1, eq:rank-charge):
    Whenever `0 < n` and `countRange n rB + countRange n cB ≤ n` (`T ≥ 0`),
    every separated placement `(B, W)` with `armyCount n B ≥ target ∧ armyCount n W ≥ target` satisfies:
      `4 * target ≤ 2 * white + black - rowRankCharge n u k rB`! -/
theorem rowRankCharge_sound (n target : Nat) (hn : 0 < n)
    (B W : Nat → Nat → Bool) (rB cB sB dB : Nat → Bool)
    (hsep : LineSeparation n B W rB cB sB dB)
    (huk : countRange n rB + countRange n cB ≤ n)
    (hB : armyCount n B ≥ target) (hW : armyCount n W ≥ target) :
    let u := countRange n rB
    let k := countRange n cB
    let black := u * k
    let white := (n - u) * (n - k)
    4 * (target : Int) ≤ 2 * (white : Int) + (black : Int) - rowRankCharge n u k rB := by
  intro u k black white
  have h1 := lineSeparation_pencil_bound n B W rB cB sB dB hsep huk
  have hk_rev : countRange n (fun x => cB (n - 1 - x)) = k := countRange_rev_full n cB
  have huk_rev : countRange n rB + countRange n (fun x => cB (n - 1 - x)) ≤ n := by rw [hk_rev]; exact huk
  have hsep_rev := lineSeparation_reflect_cols n hn B W rB cB sB dB hsep
  have h2 := lineSeparation_pencil_bound n _ _ rB (fun x => cB (n - 1 - x)) dB _ hsep_rev huk_rev
  dsimp only at h1 h2
  rw [armyCount_reflect_cols, armyCount_reflect_cols, hk_rev] at h2
  have h3 := pencilExcess_sum_rev_bound n rB cB huk
  dsimp only at h3
  have hT_eq : ((n - u - k : Nat) : Int) = (n : Int) - (u : Int) - (k : Int) := by dsimp [u, k]; omega
  rw [hT_eq] at h3
  have hblack : (black : Int) = (u : Int) * (k : Int) := Int.natCast_mul u k
  have hwhite : (white : Int) = ((n - u : Nat) : Int) * ((n - k : Nat) : Int) := Int.natCast_mul (n - u) (n - k)
  dsimp [u, k] at h1 h2 h3 hblack hwhite ⊢
  omega

/-- Specification that `axis : Axis` accurately describes consecutive interval lengths and black populations
    of `rB` starting at index `pos` and ending at `n`. -/
inductive AxisMatches (rB : Nat → Bool) (n : Nat) : Nat → Axis → Prop
  | nil : AxisMatches rB n n []
  | cons (pos h u : Nat) (rest : Axis) :
      pos + h ≤ n →
      u ≤ h →
      countRange (pos + h) rB - countRange pos rB = u →
      AxisMatches rB n (pos + h) rest →
      AxisMatches rB n pos (⟨h, u⟩ :: rest)

private def rowRankTerm (n own other : Nat) (rB : Nat → Bool) (y : Nat) : Int :=
  if rB y = true then
    min4 (countRange y (fun z => !rB z) : Int)
      (((n : Int) - (own : Int)) - (countRange y (fun z => !rB z) : Int))
      (other : Int)
      ((n : Int) - (own : Int) - (other : Int))
  else 0

private theorem chargeAux_le_sumRange_rowRankTerm
    (n own other : Nat) (rB : Nat → Bool)
    (hown : own = countRange n rB) (_hle : own + other ≤ n)
    (pos : Nat) (ax : Axis) (hax : AxisMatches rB n pos ax) :
    ∀ (cost : Int), cost ≤ sumRange pos (rowRankTerm n own other rB) →
      chargeAux ax (countRange pos (fun z => !rB z) : Int) cost own other n ≤
        sumRange n (rowRankTerm n own other rB) := by
  induction hax with
  | nil =>
    intro cost hcost; simp [chargeAux]; exact hcost
  | cons pos h u rest hph huh hblk _ ih =>
    intro cost hcost
    simp only [chargeAux]
    have hpart1 := countRange_add_compl pos rB
    have hpart2 := countRange_add_compl (pos + h) rB
    have hmono_b : countRange pos rB ≤ countRange (pos + h) rB := countRange_mono (by omega) rB
    have hbef_next : (countRange pos (fun z => !rB z) : Int) + ((h : Int) - (u : Int)) =
        (countRange (pos + h) (fun z => !rB z) : Int) := by omega
    have hrw_tot : countRange n (fun z => !rB z) = n - own := by
      rw [countRange_compl, hown]
    have hle_n : countRange (pos + h) (fun z => !rB z) ≤ n - own := by
      rw [← hrw_tot]; exact countRange_mono hph _
    have hseg : (u : Int) * min4 (countRange pos (fun z => !rB z) : Int)
          ((n : Int) - (own : Int) - (countRange pos (fun z => !rB z) : Int) - ((h : Int) - (u : Int)))
          (other : Int) ((n : Int) - (own : Int) - (other : Int)) ≤
        sumRange (pos + h) (rowRankTerm n own other rB) - sumRange pos (rowRankTerm n own other rB) := by
      have hstep : ∀ (C : Int) d, pos + d ≤ pos + h →
          (∀ z, pos ≤ z → z < pos + h → rB z = true → C ≤ rowRankTerm n own other rB z) →
          ((countRange (pos + d) rB - countRange pos rB : Nat) : Int) * C ≤
          sumRange (pos + d) (rowRankTerm n own other rB) - sumRange pos (rowRankTerm n own other rB) := by
        intro C d hd hC; induction d with
        | zero => simp
        | succ r ihr =>
          have hadd : pos + (r + 1) = (pos + r) + 1 := by omega
          rw [hadd]
          have hpr_le : countRange pos rB ≤ countRange (pos + r) rB := countRange_mono (by omega) rB
          have ih_d := ihr (by omega)
          dsimp only [sumRange]
          unfold countRange at hpr_le ih_d ⊢
          dsimp only [sumRangeNat]
          cases hry : rB (pos + r) with
          | false =>
            have hr0 : rowRankTerm n own other rB (pos + r) = 0 := by
              unfold rowRankTerm; simp [hry]
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hr0]
            omega
          | true =>
            have hinc : ((sumRangeNat (pos + r) (fun i => if rB i = true then 1 else 0) + 1 -
                sumRangeNat pos (fun i => if rB i = true then 1 else 0) : Nat) : Int) =
              ((sumRangeNat (pos + r) (fun i => if rB i = true then 1 else 0) -
                sumRangeNat pos (fun i => if rB i = true then 1 else 0) : Nat) : Int) + 1 := by omega
            simp only [↓reduceIte]
            rw [hinc, Int.add_mul, Int.one_mul]
            have hterm_ge : C ≤ rowRankTerm n own other rB (pos + r) :=
              hC (pos + r) (by omega) (by omega) hry
            omega
      have hh := hstep (min4 (countRange pos (fun z => !rB z) : Int)
            ((n : Int) - (own : Int) - (countRange pos (fun z => !rB z) : Int) - ((h : Int) - (u : Int)))
            (other : Int) ((n : Int) - (own : Int) - (other : Int)))
          h (Nat.le_refl _) (fun z hz_lo hz_hi hrz => by
        have hw_lo : countRange pos (fun w => !rB w) ≤ countRange z (fun w => !rB w) :=
          countRange_mono hz_lo _
        have hw_hi : countRange z (fun w => !rB w) ≤ countRange (pos + h) (fun w => !rB w) :=
          countRange_mono (Nat.le_of_lt hz_hi) _
        unfold rowRankTerm
        simp only [hrz, ↓reduceIte, min4]
        omega)
      rw [hblk] at hh
      exact hh
    rw [hbef_next]
    apply ih
    omega

/-- Interval lower bound: `charge axis own other n ≤ rowRankCharge n own other rB`
    whenever `AxisMatches rB n 0 axis` and `own = countRange n rB`! -/
theorem charge_le_rowRankCharge (n own other : Nat) (rB : Nat → Bool) (axis : Axis)
    (hown : own = countRange n rB)
    (hmatch : AxisMatches rB n 0 axis) :
    charge axis own other n ≤ rowRankCharge n own other rB := by
  unfold charge rowRankCharge
  by_cases hgt : own + other > n
  · simp [hgt]
  · simp only [hgt, ↓reduceIte]
    have hle : own + other ≤ n := by omega
    have h0 : countRange 0 (fun z => !rB z) = 0 := rfl
    have hs0 : sumRange 0 (rowRankTerm n own other rB) = 0 := rfl
    have hm := chargeAux_le_sumRange_rowRankTerm n own other rB hown hle 0 axis hmatch 0
      (by rw [hs0]; exact Int.le_refl 0)
    rw [h0] at hm
    exact hm

/-- MAIN SOUNDNESS THEOREM FOR `axisChargeExcludes` (`axis_charge_excludes_h5` in `verifier/whole_board_h5.cpp`):
    For ANY `n > 0`, ANY `LineSeparation n B W rB cB sB dB`, and ANY interval partition `axis`
    matching `rB` (`own = countRange n rB`, `other = countRange n cB`),
    if `axisChargeExcludes axis own other n target = true`, then NO equal-army placement
    of size `≥ target` exists (`¬ (armyCount n B ≥ target ∧ armyCount n W ≥ target)`)! -/
theorem axisChargeExcludes_sound (n target : Nat) (hn : 0 < n)
    (B W : Nat → Nat → Bool) (rB cB sB dB : Nat → Bool)
    (axis : Axis)
    (hsep : LineSeparation n B W rB cB sB dB)
    (hmatch : AxisMatches rB n 0 axis)
    (hex : axisChargeExcludes axis (countRange n rB) (countRange n cB) n target = true) :
    ¬ (armyCount n B ≥ target ∧ armyCount n W ≥ target) := by
  rintro ⟨hB, hW⟩
  unfold axisChargeExcludes at hex
  rw [decide_eq_true_eq] at hex
  rcases hex with h_b | h_w | ⟨huk, h_chg⟩
  · have hb_area := armyCount_black_le_area n B W rB cB sB dB hsep
    omega
  · have hw_area := armyCount_white_le_area n B W rB cB sB dB hsep
    omega
  · have hrc := rowRankCharge_sound n target hn B W rB cB sB dB hsep huk hB hW
    have hle := charge_le_rowRankCharge n (countRange n rB) (countRange n cB) rB axis rfl hmatch
    dsimp only at hrc
    omega

/-- Column-axis Rank-Charge Soundness Corollary (`whole_board_h5.cpp:428`):
    Direct transpose corollary of `axisChargeExcludes_sound` via `lineSeparation_transpose`
    and `armyCount_transpose`. -/
theorem colAxisChargeExcludes_sound (n target : Nat) (hn : 0 < n)
    (B W : Nat → Nat → Bool) (rB cB sB dB : Nat → Bool)
    (axis : Axis)
    (hsep : LineSeparation n B W rB cB sB dB)
    (hmatch : AxisMatches cB n 0 axis)
    (hex : axisChargeExcludes axis (countRange n cB) (countRange n rB) n target = true) :
    ¬ (armyCount n B ≥ target ∧ armyCount n W ≥ target) := by
  intro ⟨hB, hW⟩
  have hsepT := lineSeparation_transpose n hn B W rB cB sB dB hsep
  have hBT : armyCount n (fun x y => B y x) ≥ target := by rw [armyCount_transpose]; exact hB
  have hWT : armyCount n (fun x y => W y x) ≥ target := by rw [armyCount_transpose]; exact hW
  exact axisChargeExcludes_sound n target hn _ _ cB rB sB _ axis hsepT hmatch hex ⟨hBT, hWT⟩

/-- MAIN SOUNDNESS THEOREM FOR `fastCharge8Excludes`:
    Direct corollary of `fastCharge8Excludes_eq_axisChargeExcludes` + `axisChargeExcludes_sound`! -/
theorem fastCharge8Excludes_sound (n target : Nat) (hn : 0 < n)
    (B W : Nat → Nat → Bool) (rB cB sB dB : Nat → Bool)
    (h8 u8 : List Nat) (hlen : h8.length = u8.length)
    (hsep : LineSeparation n B W rB cB sB dB)
    (hmatch : AxisMatches rB n 0 (List.zipWith Block.mk h8 u8))
    (hex : fastCharge8Excludes h8 u8 (countRange n rB) (countRange n cB) n target = true) :
    ¬ (armyCount n B ≥ target ∧ armyCount n W ≥ target) := by
  rw [fastCharge8Excludes_eq_axisChargeExcludes h8 u8 _ _ n target hlen] at hex
  exact axisChargeExcludes_sound n target hn B W rB cB sB dB _ hsep hmatch hex

/-! ### Formal 49×49 156-Queen Counterexample Witness -/

/-- Canonical reflected 156-queen Black placement on `49 × 49`:
    `yo = 48 - y < 4`, `x ∉ [21, 27]`, `x + yo < 49`, `yo < x + 1`. -/
def B156 (x y : Nat) : Bool :=
  decide (x < 49 ∧ y < 49 ∧ (48 - y) < 4 ∧ ¬ (21 ≤ x ∧ x ≤ 27) ∧ x + (48 - y) < 49 ∧ (48 - y) < x + 1)

/-- Canonical reflected 156-queen White placement on `49 × 49`:
    `yo = 48 - y ≥ 4`, `21 ≤ x ≤ 27`, `x + yo ≥ 49`, `yo ≥ x + 1`. -/
def W156 (x y : Nat) : Bool :=
  decide (x < 49 ∧ y < 49 ∧ 4 ≤ (48 - y) ∧ 21 ≤ x ∧ x ≤ 27 ∧ 49 ≤ x + (48 - y) ∧ x + 1 ≤ (48 - y))

/-- Machine-checked verification that `(B156, W156)` has `156` Black and `156` White peaceable queens,
    that the corrected `fastCharge8Excludes` returns `false` on `(4, 42)` at `target = 156`,
    and that the buggy color-swapped formula (`2 * 168 + 315 - 28 < 4 * 156`) returned `true`! -/
theorem counterexample_156_verified :
    armyCount 49 B156 = 156 ∧
    armyCount 49 W156 = 156 ∧
    IsPeaceable 49 B156 W156 ∧
    fastCharge8Excludes [6,6,6,6,6,6,6,7] [0,0,0,0,0,0,0,4] 4 42 49 156 = false ∧
    fastCharge8Excludes [6,6,6,6,6,6,6,7] [6,6,6,3,2,6,6,7] 42 4 49 156 = false ∧
    (2 * 168 + 315 - 28 < 4 * 156) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hB; unfold B156 at hB; rw [decide_eq_true_eq] at hB; omega
  · intro x y hW; unfold W156 at hW; rw [decide_eq_true_eq] at hW; omega
  · intro x₁ y₁ x₂ y₂ hB hW; unfold B156 at hB; unfold W156 at hW
    rw [decide_eq_true_eq] at hB hW; omega
  · intro x₁ y₁ x₂ y₂ hB hW; unfold B156 at hB; unfold W156 at hW
    rw [decide_eq_true_eq] at hB hW; omega
  · intro x₁ y₁ x₂ y₂ hB hW; unfold B156 at hB; unfold W156 at hW
    rw [decide_eq_true_eq] at hB hW
    -- Wait: check `x + y` under row reflection `yo = 48 - y`:
    -- Original `x₁ + yo₁ < 49` and `yo₁ - x₁ < 1` maps `y = 48 - yo` to:
    -- `y₁ - x₁ = 48 - (x₁ + yo₁) ≥ 0` (`x₁ - y₁ ≤ 0`) and `x₁ + y₁ = 48 + x₁ - yo₁ ≥ 48` (`x₁ + y₁ > 47`),
    -- while White has `x₂ + yo₂ ≥ 49 → y₂ - x₂ = 48 - (x₂ + yo₂) ≤ -1` (`x₂ - y₂ ≥ 1`) and `yo₂ - x₂ ≥ 1 → x₂ + y₂ = 48 + x₂ - yo₂ ≤ 47`!
    -- So `x₁ + y₁ ≥ 48 > 47 ≥ x₂ + y₂` AND `x₁ - y₁ ≤ 0 < 1 ≤ x₂ - y₂`!! `omega` proves BOTH directly!!
    omega
  · intro x₁ y₁ x₂ y₂ hB hW; unfold B156 at hB; unfold W156 at hW
    rw [decide_eq_true_eq] at hB hW; omega

end PeaceableQueens
