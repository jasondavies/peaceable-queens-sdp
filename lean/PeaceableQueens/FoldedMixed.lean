/-
  PeaceableQueens/FoldedMixed.lean
  Scope 2 Formalization: Unified Cell-Slope Decomposition Theorem proving BOTH:
    1. `folded_excludes` (`campaign49_engine.cpp:286-321`: 4-quadrant checkerboard slope folding)
    2. `mixed_excludes` (`campaign49_engine.cpp:388-436`: tile-level sum-vs-diff local search)
  unconditionally for all `(rows, cols)` on `n × n` and all `0 < q ≤ price ≤ p`.
-/
import PeaceableQueens.Score

namespace PeaceableQueens

/-- Restricted sum-diagonal count on cells `(x, y)` where `useDiff x y = false`. -/
def maskedSumCount (n : Nat) (useDiff P : Nat → Nat → Bool) (s : Nat) : Nat :=
  sumRangeNat n (fun y => sumRangeNat n (fun x =>
    if decide (x + y = s) && !useDiff x y && P x y then 1 else 0))

/-- Restricted diff-diagonal count on cells `(x, y)` where `useDiff x y = true`. -/
def maskedDiffCount (n : Nat) (useDiff P : Nat → Nat → Bool) (d : Nat) : Nat :=
  sumRangeNat n (fun y => sumRangeNat n (fun x =>
    if decide (y + (n - 1) - x = d) && useDiff x y && P x y then 1 else 0))

/-- Every cell `(x, y) ∈ {0..n-1}^2` has `useDiff x y = false` (sum diagonal `x + y < 2*n`)
    XOR `useDiff x y = true` (diff diagonal `y + (n - 1) - x < 2*n`), so summing over both pencils
    recovers `armyCount n P` identically! -/
theorem masked_sum_plus_diff_eq_armyCount (n : Nat) (hn : 0 < n) (useDiff P : Nat → Nat → Bool) :
    sumRangeNat (2 * n) (maskedSumCount n useDiff P) +
    sumRangeNat (2 * n) (maskedDiffCount n useDiff P) =
    armyCount n P := by
  have lin_add : ∀ m (f g : Nat → Nat),
      sumRangeNat m f + sumRangeNat m g = sumRangeNat m (fun i => f i + g i) := by
    intro m f g; induction m with
    | zero => rfl
    | succ k ih => simp [sumRangeNat, ← ih]; omega
  unfold maskedSumCount maskedDiffCount armyCount countRange
  rw [sumRangeNat_comm (2 * n) n, sumRangeNat_comm (2 * n) n, lin_add]
  suffices ∀ m, m ≤ n →
      sumRangeNat m (fun y =>
        sumRangeNat (2 * n) (fun s => sumRangeNat n (fun x => if (decide (x + y = s) && !useDiff x y && P x y) = true then 1 else 0)) +
        sumRangeNat (2 * n) (fun d => sumRangeNat n (fun x => if (decide (y + (n - 1) - x = d) && useDiff x y && P x y) = true then 1 else 0))) =
      sumRangeNat m (fun y => sumRangeNat n (fun x => if P x y = true then 1 else 0)) from
    this n (Nat.le_refl n)
  intro m hm; induction m with
  | zero => rfl
  | succ y ihy =>
    simp only [sumRangeNat, ihy (Nat.le_of_lt hm)]
    rw [sumRangeNat_comm (2 * n) n, sumRangeNat_comm (2 * n) n, lin_add]
    suffices ∀ r, r ≤ n →
        sumRangeNat r (fun x =>
          sumRangeNat (2 * n) (fun s => if (decide (x + y = s) && !useDiff x y && P x y) = true then 1 else 0) +
          sumRangeNat (2 * n) (fun d => if (decide (y + (n - 1) - x = d) && useDiff x y && P x y) = true then 1 else 0)) =
        sumRangeNat r (fun x => if P x y = true then 1 else 0) from by rw [this n (Nat.le_refl n)]
    intro r hr; induction r with
    | zero => rfl
    | succ x ihx =>
      simp only [sumRangeNat, ihx (Nat.le_of_lt hr)]
      -- Helper: unique index hit `< 2 * n`:
      have hit_one : ∀ idx (C : Bool), idx < 2 * n →
          sumRangeNat (2 * n) (fun t => if (decide (idx = t) && C) = true then 1 else 0) =
          if C = true then 1 else 0 := by
        intro idx C hlt
        suffices ∀ M, idx < M →
            sumRangeNat M (fun t => if (decide (idx = t) && C) = true then 1 else 0) =
            if C = true then 1 else 0 from this (2 * n) hlt
        intro M hM; induction hM with
        | refl =>
          simp only [sumRangeNat, decide_true, Bool.true_and]
          have h0 : ∀ q, q ≤ idx → sumRangeNat q (fun t => if (decide (idx = t) && C) = true then 1 else 0) = 0 := by
            intro q hq; induction q with
            | zero => rfl
            | succ z ihz =>
              have hne : decide (idx = z) = false := decide_eq_false (by omega)
              simp only [sumRangeNat, ihz (Nat.le_of_lt hq), hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [h0 idx (Nat.le_refl _), Nat.zero_add]
        | @step M hM ihM =>
          have hM_le : idx + 1 ≤ M := hM
          have hne : decide (idx = M) = false := decide_eq_false (by omega)
          simp only [sumRangeNat, ihM, hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have hs_eq : (fun s => if (decide (x + y = s) && !useDiff x y && P x y) = true then 1 else 0) =
          (fun s => if (decide (x + y = s) && (!useDiff x y && P x y)) = true then 1 else 0) := by
        funext s; rw [Bool.and_assoc]
      have hd_eq : (fun d => if (decide (y + (n - 1) - x = d) && useDiff x y && P x y) = true then 1 else 0) =
          (fun d => if (decide (y + (n - 1) - x = d) && (useDiff x y && P x y)) = true then 1 else 0) := by
        funext d; rw [Bool.and_assoc]
      rw [hs_eq, hd_eq, hit_one (x + y) (!useDiff x y && P x y) (by omega),
          hit_one (y + (n - 1) - x) (useDiff x y && P x y) (by omega)]
      by_cases hu : useDiff x y = true <;> by_cases hP : P x y = true <;> simp [hu, hP]

/-- Valid summary bounds for a masked `(sumLines, diffLines)` slope partition `useDiff`. -/
def ValidFoldedBounds (n : Nat) (useDiff B _W : Nat → Nat → Bool) (rB cB : Nat → Bool)
    (sumLines diffLines : Nat → LineBound) : Prop :=
  let Wcell := fun x y => !rB y && !cB x
  let Bcell := fun x y => rB y && cB x
  (∀ s, s < 2 * n - 1 →
    (maskedSumCount n useDiff B s : Int) ≤ (sumLines s).max_black ∧
    (sumLines s).min_black ≤ (maskedSumCount n useDiff Bcell s : Int) ∧
    (maskedSumCount n useDiff Wcell s : Int) - (maskedSumCount n useDiff Bcell s : Int) ≤ (sumLines s).max_excess) ∧
  (∀ d, d < 2 * n - 1 →
    (maskedDiffCount n useDiff B d : Int) ≤ (diffLines d).max_black ∧
    (diffLines d).min_black ≤ (maskedDiffCount n useDiff Bcell d : Int) ∧
    (maskedDiffCount n useDiff Wcell d : Int) - (maskedDiffCount n useDiff Bcell d : Int) ≤ (diffLines d).max_excess)

/-- Unified Cell-Slope Decomposition Upper Bound (`folded_excludes` lines 310-316 & `mixed_excludes` lines 411-433). -/
def slopePartitionUpper (n rows cols : Nat) (sumLines diffLines : Nat → LineBound) (p q price : Int) : Int :=
  let lineTerm (l : LineBound) : Int :=
    max ((p - price) * l.max_black) (q * l.max_excess - (price - q) * l.min_black)
  price * (rows : Int) * (cols : Int) +
    sumRange (2 * n - 1) (fun s => lineTerm (sumLines s)) +
    sumRange (2 * n - 1) (fun d => lineTerm (diffLines d))

/-- MASTER CELL-SLOPE PARTITION SOUNDNESS THEOREM (`folded_excludes` & `mixed_excludes`):
    For ANY `n > 0`, ANY cell slope assignment `useDiff : Nat → Nat → Bool` (including the 4-quadrant
    checkerboard folding `useDiff x y = ((y ≥ n/2) != (x ≥ n/2)) != assignment` in `folded_excludes`
    AND any local-search tile assignment in `mixed_excludes`), and ANY `0 < q ≤ price ≤ p`:
    if `slopePartitionUpper n rows cols sumLines diffLines p q price < (p + q) * target`,
    then NO peaceable placement of size `≥ target` exists! -/
theorem slope_partition_sound (n target : Nat) (hn : 0 < n)
    (p q price : Int) (hq : 0 < q) (hq_pr : q ≤ price) (hpr_p : price ≤ p)
    (useDiff B W : Nat → Nat → Bool) (rB cB sB dB : Nat → Bool)
    (sumLines diffLines : Nat → LineBound)
    (hsep : LineSeparation n B W rB cB sB dB)
    (hvalid : ValidFoldedBounds n useDiff B W rB cB sumLines diffLines)
    (hex : slopePartitionUpper n (countRange n rB) (countRange n cB) sumLines diffLines p q price <
      (p + q) * (target : Int)) :
    ¬ (armyCount n B ≥ target ∧ armyCount n W ≥ target) := by
  rintro ⟨hB, hW⟩
  let rows := countRange n rB
  let cols := countRange n cB
  let Wcell := fun x y => !rB y && !cB x
  let Bcell := fun x y => rB y && cB x
  have htot_Bc : armyCount n Bcell = rows * cols := by
    unfold armyCount countRange
    have hrow : ∀ y, sumRangeNat n (fun x => if Bcell x y = true then 1 else 0) =
        (if rB y then 1 else 0) * countRange n cB := by
      intro y; dsimp [Bcell]; by_cases hr : rB y = true <;> simp [hr, countRange, sumRangeNat_const]
    have h1 : sumRangeNat n (fun y => sumRangeNat n (fun x => if Bcell x y = true then 1 else 0)) =
        sumRangeNat n (fun y => (if rB y then 1 else 0) * countRange n cB) := by simp only [hrow]
    rw [h1, sumRangeNat_mul_right]; rfl
  -- Index `2 * n - 1` has `0` cells for both sum and diff diagonals!
  have hsum_2n1 : ∀ (P : Nat → Nat → Bool), maskedSumCount n useDiff P (2 * n - 1) = 0 := by
    intro P; unfold maskedSumCount
    suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (x + y = 2 * n - 1) && !useDiff x y && P x y) = true then 1 else 0)) = 0 from
      this n (Nat.le_refl n)
    intro m hm; induction m with
    | zero => rfl
    | succ y ihy =>
      simp only [sumRangeNat, ihy (Nat.le_of_lt hm), Nat.zero_add]
      suffices ∀ r, r ≤ n → sumRangeNat r (fun x => if (decide (x + y = 2 * n - 1) && !useDiff x y && P x y) = true then 1 else 0) = 0 from this n (Nat.le_refl n)
      intro r hr; induction r with
      | zero => rfl
      | succ x ihx =>
        have hne : decide (x + y = 2 * n - 1) = false := decide_eq_false (by omega)
        simp only [sumRangeNat, ihx (Nat.le_of_lt hr), hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hdiff_2n1 : ∀ (P : Nat → Nat → Bool), maskedDiffCount n useDiff P (2 * n - 1) = 0 := by
    intro P; unfold maskedDiffCount
    suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (y + (n - 1) - x = 2 * n - 1) && useDiff x y && P x y) = true then 1 else 0)) = 0 from
      this n (Nat.le_refl n)
    intro m hm; induction m with
    | zero => rfl
    | succ y ihy =>
      simp only [sumRangeNat, ihy (Nat.le_of_lt hm), Nat.zero_add]
      suffices ∀ r, r ≤ n → sumRangeNat r (fun x => if (decide (y + (n - 1) - x = 2 * n - 1) && useDiff x y && P x y) = true then 1 else 0) = 0 from this n (Nat.le_refl n)
      intro r hr; induction r with
      | zero => rfl
      | succ x ihx =>
        have hne : decide (y + (n - 1) - x = 2 * n - 1) = false := decide_eq_false (by omega)
        simp only [sumRangeNat, ihx (Nat.le_of_lt hr), hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  -- Bound each sum diagonal `s < 2 * n - 1`:
  let termS := fun s =>
    p * (maskedSumCount n useDiff B s : Int) + q * (maskedSumCount n useDiff W s : Int) -
    price * (maskedSumCount n useDiff Bcell s : Int)
  let termD := fun d =>
    p * (maskedDiffCount n useDiff B d : Int) + q * (maskedDiffCount n useDiff W d : Int) -
    price * (maskedDiffCount n useDiff Bcell d : Int)
  have hbndS : ∀ s, s < 2 * n - 1 →
      termS s ≤ max ((p - price) * (sumLines s).max_black)
                    (q * (sumLines s).max_excess - (price - q) * (sumLines s).min_black) := by
    intro s hs_lt
    have ⟨hmaxB, hminB, hmaxEx⟩ := hvalid.1 s hs_lt
    change (sumLines s).min_black ≤ (maskedSumCount n useDiff Bcell s : Int) at hminB
    change (maskedSumCount n useDiff Wcell s : Int) - (maskedSumCount n useDiff Bcell s : Int) ≤ (sumLines s).max_excess at hmaxEx
    cases hs : sB s with
    | true =>
      have hw0 : maskedSumCount n useDiff W s = 0 := by
        unfold maskedSumCount
        suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (x + y = s) && !useDiff x y && W x y) = true then 1 else 0)) = 0 from this n (Nat.le_refl n)
        intro m hm; induction m with
        | zero => rfl
        | succ y ihy =>
          simp only [sumRangeNat, ihy (Nat.le_of_lt hm), Nat.zero_add]
          suffices ∀ r, r ≤ n → sumRangeNat r (fun x => if (decide (x + y = s) && !useDiff x y && W x y) = true then 1 else 0) = 0 from this n (Nat.le_refl n)
          intro r hr; induction r with
          | zero => rfl
          | succ x ihx =>
            simp only [sumRangeNat, ihx (Nat.le_of_lt hr), Nat.zero_add]
            by_cases hxy : x + y = s
            · cases hWxy : W x y with
              | false => simp
              | true => have ⟨_, _, hsw, _⟩ := hsep.w_sep x y hr hm hWxy; rw [hxy, hs] at hsw; contradiction
            · simp [hxy]
      have hble : maskedSumCount n useDiff B s ≤ maskedSumCount n useDiff Bcell s := by
        unfold maskedSumCount; apply sumRangeNat_le; intro y hy; apply sumRangeNat_le; intro x hx
        cases hBxy : B x y with
        | false => simp
        | true => have ⟨hr, hc, _, _⟩ := hsep.b_sep x y hx hy hBxy; dsimp [Bcell]; simp [hr, hc]
      have h1 : price * (maskedSumCount n useDiff B s : Int) ≤ price * (maskedSumCount n useDiff Bcell s : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : (p - price) * (maskedSumCount n useDiff B s : Int) ≤ (p - price) * (sumLines s).max_black :=
        Int.mul_le_mul_of_nonneg_left hmaxB (by omega)
      have h3 : p * (maskedSumCount n useDiff B s : Int) - price * (maskedSumCount n useDiff B s : Int) =
          (p - price) * (maskedSumCount n useDiff B s : Int) := by rw [Int.sub_mul]
      have hbnd : termS s ≤ (p - price) * (sumLines s).max_black := by dsimp [termS]; rw [hw0]; omega
      exact Int.le_trans hbnd (Int.le_max_left _ _)
    | false =>
      have hb0 : maskedSumCount n useDiff B s = 0 := by
        unfold maskedSumCount
        suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (x + y = s) && !useDiff x y && B x y) = true then 1 else 0)) = 0 from this n (Nat.le_refl n)
        intro m hm; induction m with
        | zero => rfl
        | succ y ihy =>
          simp only [sumRangeNat, ihy (Nat.le_of_lt hm), Nat.zero_add]
          suffices ∀ r, r ≤ n → sumRangeNat r (fun x => if (decide (x + y = s) && !useDiff x y && B x y) = true then 1 else 0) = 0 from this n (Nat.le_refl n)
          intro r hr; induction r with
          | zero => rfl
          | succ x ihx =>
            simp only [sumRangeNat, ihx (Nat.le_of_lt hr), Nat.zero_add]
            by_cases hxy : x + y = s
            · cases hBxy : B x y with
              | false => simp
              | true => have ⟨_, _, hsb, _⟩ := hsep.b_sep x y hr hm hBxy; rw [hxy, hs] at hsb; contradiction
            · simp [hxy]
      have hwle : maskedSumCount n useDiff W s ≤ maskedSumCount n useDiff Wcell s := by
        unfold maskedSumCount; apply sumRangeNat_le; intro y hy; apply sumRangeNat_le; intro x hx
        cases hWxy : W x y with
        | false => simp
        | true => have ⟨hr, hc, _, _⟩ := hsep.w_sep x y hx hy hWxy; dsimp [Wcell]; simp [hr, hc]
      have h1 : q * (maskedSumCount n useDiff W s : Int) ≤ q * (maskedSumCount n useDiff Wcell s : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : q * ((maskedSumCount n useDiff Wcell s : Int) - (maskedSumCount n useDiff Bcell s : Int)) ≤
          q * (sumLines s).max_excess := Int.mul_le_mul_of_nonneg_left hmaxEx (by omega)
      have h3 : (price - q) * (sumLines s).min_black ≤ (price - q) * (maskedSumCount n useDiff Bcell s : Int) :=
        Int.mul_le_mul_of_nonneg_left hminB (by omega)
      have h4 : q * (maskedSumCount n useDiff Wcell s : Int) - price * (maskedSumCount n useDiff Bcell s : Int) =
          q * ((maskedSumCount n useDiff Wcell s : Int) - (maskedSumCount n useDiff Bcell s : Int)) -
          (price - q) * (maskedSumCount n useDiff Bcell s : Int) := by rw [Int.mul_sub, Int.sub_mul]; omega
      have hbnd : termS s ≤ q * (sumLines s).max_excess - (price - q) * (sumLines s).min_black := by
        dsimp [termS]; rw [hb0]; omega
      exact Int.le_trans hbnd (Int.le_max_right _ _)
  -- Bound each diff diagonal `d < 2 * n - 1`:
  have hbndD : ∀ d, d < 2 * n - 1 →
      termD d ≤ max ((p - price) * (diffLines d).max_black)
                    (q * (diffLines d).max_excess - (price - q) * (diffLines d).min_black) := by
    intro d hd_lt
    have ⟨hmaxB, hminB, hmaxEx⟩ := hvalid.2 d hd_lt
    change (diffLines d).min_black ≤ (maskedDiffCount n useDiff Bcell d : Int) at hminB
    change (maskedDiffCount n useDiff Wcell d : Int) - (maskedDiffCount n useDiff Bcell d : Int) ≤ (diffLines d).max_excess at hmaxEx
    cases hd : dB d with
    | true =>
      have hw0 : maskedDiffCount n useDiff W d = 0 := by
        unfold maskedDiffCount
        suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (y + (n - 1) - x = d) && useDiff x y && W x y) = true then 1 else 0)) = 0 from this n (Nat.le_refl n)
        intro m hm; induction m with
        | zero => rfl
        | succ y ihy =>
          simp only [sumRangeNat, ihy (Nat.le_of_lt hm), Nat.zero_add]
          suffices ∀ r, r ≤ n → sumRangeNat r (fun x => if (decide (y + (n - 1) - x = d) && useDiff x y && W x y) = true then 1 else 0) = 0 from this n (Nat.le_refl n)
          intro r hr; induction r with
          | zero => rfl
          | succ x ihx =>
            simp only [sumRangeNat, ihx (Nat.le_of_lt hr), Nat.zero_add]
            by_cases hxy : y + (n - 1) - x = d
            · cases hWxy : W x y with
              | false => simp
              | true => have ⟨_, _, _, hdw⟩ := hsep.w_sep x y hr hm hWxy; rw [hxy, hd] at hdw; contradiction
            · simp [hxy]
      have hble : maskedDiffCount n useDiff B d ≤ maskedDiffCount n useDiff Bcell d := by
        unfold maskedDiffCount; apply sumRangeNat_le; intro y hy; apply sumRangeNat_le; intro x hx
        cases hBxy : B x y with
        | false => simp
        | true => have ⟨hr, hc, _, _⟩ := hsep.b_sep x y hx hy hBxy; dsimp [Bcell]; simp [hr, hc]
      have h1 : price * (maskedDiffCount n useDiff B d : Int) ≤ price * (maskedDiffCount n useDiff Bcell d : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : (p - price) * (maskedDiffCount n useDiff B d : Int) ≤ (p - price) * (diffLines d).max_black :=
        Int.mul_le_mul_of_nonneg_left hmaxB (by omega)
      have h3 : p * (maskedDiffCount n useDiff B d : Int) - price * (maskedDiffCount n useDiff B d : Int) =
          (p - price) * (maskedDiffCount n useDiff B d : Int) := by rw [Int.sub_mul]
      have hbnd : termD d ≤ (p - price) * (diffLines d).max_black := by dsimp [termD]; rw [hw0]; omega
      exact Int.le_trans hbnd (Int.le_max_left _ _)
    | false =>
      have hb0 : maskedDiffCount n useDiff B d = 0 := by
        unfold maskedDiffCount
        suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (y + (n - 1) - x = d) && useDiff x y && B x y) = true then 1 else 0)) = 0 from this n (Nat.le_refl n)
        intro m hm; induction m with
        | zero => rfl
        | succ y ihy =>
          simp only [sumRangeNat, ihy (Nat.le_of_lt hm), Nat.zero_add]
          suffices ∀ r, r ≤ n → sumRangeNat r (fun x => if (decide (y + (n - 1) - x = d) && useDiff x y && B x y) = true then 1 else 0) = 0 from this n (Nat.le_refl n)
          intro r hr; induction r with
          | zero => rfl
          | succ x ihx =>
            simp only [sumRangeNat, ihx (Nat.le_of_lt hr), Nat.zero_add]
            by_cases hxy : y + (n - 1) - x = d
            · cases hBxy : B x y with
              | false => simp
              | true => have ⟨_, _, _, hdb⟩ := hsep.b_sep x y hr hm hBxy; rw [hxy, hd] at hdb; contradiction
            · simp [hxy]
      have hwle : maskedDiffCount n useDiff W d ≤ maskedDiffCount n useDiff Wcell d := by
        unfold maskedDiffCount; apply sumRangeNat_le; intro y hy; apply sumRangeNat_le; intro x hx
        cases hWxy : W x y with
        | false => simp
        | true => have ⟨hr, hc, _, _⟩ := hsep.w_sep x y hx hy hWxy; dsimp [Wcell]; simp [hr, hc]
      have h1 : q * (maskedDiffCount n useDiff W d : Int) ≤ q * (maskedDiffCount n useDiff Wcell d : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : q * ((maskedDiffCount n useDiff Wcell d : Int) - (maskedDiffCount n useDiff Bcell d : Int)) ≤
          q * (diffLines d).max_excess := Int.mul_le_mul_of_nonneg_left hmaxEx (by omega)
      have h3 : (price - q) * (diffLines d).min_black ≤ (price - q) * (maskedDiffCount n useDiff Bcell d : Int) :=
        Int.mul_le_mul_of_nonneg_left hminB (by omega)
      have h4 : q * (maskedDiffCount n useDiff Wcell d : Int) - price * (maskedDiffCount n useDiff Bcell d : Int) =
          q * ((maskedDiffCount n useDiff Wcell d : Int) - (maskedDiffCount n useDiff Bcell d : Int)) -
          (price - q) * (maskedDiffCount n useDiff Bcell d : Int) := by rw [Int.mul_sub, Int.sub_mul]; omega
      have hbnd : termD d ≤ q * (diffLines d).max_excess - (price - q) * (diffLines d).min_black := by
        dsimp [termD]; rw [hb0]; omega
      exact Int.le_trans hbnd (Int.le_max_right _ _)
  have hsumS := sumRange_le (2 * n - 1) _ _ hbndS
  have hsumD := sumRange_le (2 * n - 1) _ _ hbndD
  have hlin : ∀ (fB fW fBc : Nat → Nat) m,
      sumRange m (fun i => p * (fB i : Int) + q * (fW i : Int) - price * (fBc i : Int)) =
      p * (sumRangeNat m fB : Int) + q * (sumRangeNat m fW : Int) - price * (sumRangeNat m fBc : Int) := by
    intro fB fW fBc m; induction m with
    | zero => simp [sumRange, sumRangeNat]
    | succ k ih =>
      simp only [sumRange, sumRangeNat, ih, Int.natCast_add]
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      omega
  have h2n_eq : 2 * n = (2 * n - 1) + 1 := by omega
  have hB_part := masked_sum_plus_diff_eq_armyCount n hn useDiff B
  have hW_part := masked_sum_plus_diff_eq_armyCount n hn useDiff W
  have hBc_part := masked_sum_plus_diff_eq_armyCount n hn useDiff Bcell
  rw [htot_Bc] at hBc_part
  rw [h2n_eq] at hB_part hW_part hBc_part
  simp only [sumRangeNat, hsum_2n1, hdiff_2n1, Nat.add_zero] at hB_part hW_part hBc_part
  have htotS := hlin (maskedSumCount n useDiff B) (maskedSumCount n useDiff W) (maskedSumCount n useDiff Bcell) (2 * n - 1)
  have htotD := hlin (maskedDiffCount n useDiff B) (maskedDiffCount n useDiff W) (maskedDiffCount n useDiff Bcell) (2 * n - 1)
  change sumRange (2 * n - 1) termS = _ at htotS
  change sumRange (2 * n - 1) termD = _ at htotD
  have htot_all : sumRange (2 * n - 1) termS + sumRange (2 * n - 1) termD =
      p * (armyCount n B : Int) + q * (armyCount n W : Int) - price * ((rows * cols : Nat) : Int) := by
    rw [htotS, htotD]
    have hB_i : ((sumRangeNat (2 * n - 1) (maskedSumCount n useDiff B) : Int) +
        (sumRangeNat (2 * n - 1) (maskedDiffCount n useDiff B) : Int)) = (armyCount n B : Int) := by omega
    have hW_i : ((sumRangeNat (2 * n - 1) (maskedSumCount n useDiff W) : Int) +
        (sumRangeNat (2 * n - 1) (maskedDiffCount n useDiff W) : Int)) = (armyCount n W : Int) := by omega
    have hBc_i : ((sumRangeNat (2 * n - 1) (maskedSumCount n useDiff Bcell) : Int) +
        (sumRangeNat (2 * n - 1) (maskedDiffCount n useDiff Bcell) : Int)) = ((rows * cols : Nat) : Int) := by omega
    have hp_add : p * (sumRangeNat (2 * n - 1) (maskedSumCount n useDiff B) : Int) +
        p * (sumRangeNat (2 * n - 1) (maskedDiffCount n useDiff B) : Int) = p * (armyCount n B : Int) := by
      rw [← Int.mul_add, hB_i]
    have hq_add : q * (sumRangeNat (2 * n - 1) (maskedSumCount n useDiff W) : Int) +
        q * (sumRangeNat (2 * n - 1) (maskedDiffCount n useDiff W) : Int) = q * (armyCount n W : Int) := by
      rw [← Int.mul_add, hW_i]
    have hpr_add : price * (sumRangeNat (2 * n - 1) (maskedSumCount n useDiff Bcell) : Int) +
        price * (sumRangeNat (2 * n - 1) (maskedDiffCount n useDiff Bcell) : Int) = price * ((rows * cols : Nat) : Int) := by
      rw [← Int.mul_add, hBc_i]
    omega
  rw [Int.natCast_mul, ← Int.mul_assoc] at htot_all
  have hlow_B : p * (target : Int) ≤ p * (armyCount n B : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hlow_W : q * (target : Int) ≤ q * (armyCount n W : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hpq_add : p * (target : Int) + q * (target : Int) = (p + q) * (target : Int) :=
    (Int.add_mul _ _ _).symm
  unfold slopePartitionUpper at hex
  dsimp only at hex
  dsimp [rows, cols] at htot_all
  omega

end PeaceableQueens
