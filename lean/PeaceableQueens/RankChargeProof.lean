/-
  PeaceableQueens/RankChargeProof.lean
  Proves the core Rank-Charge Inequality (`rank_bounds.tex` Theorem 1, eq:rank-charge)
  connecting `LineSeparation`, `pencilExcess`, `gapBefore`, `secant_hinge_bound`,
  step-vector monotonicity `D_t + D_{k-t} ≤ D_0 + D_k`, and `rowRankCharge`.
-/
import PeaceableQueens.RankChargeCore

namespace PeaceableQueens

/-- Sum of `f i` for `a ≤ i < b` (`0` if `b ≤ a`). -/
theorem count_interval_eq_max (k a b : Nat) (hb : b ≤ k) :
    (sumRangeNat k (fun i => if decide (a ≤ i ∧ i < b) then 1 else 0) : Int) =
      max 0 ((b : Int) - (a : Int)) := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0; simp [sumRangeNat]; omega
  | succ m ihm =>
    by_cases hbm : b ≤ m
    · have ih := ihm b hbm
      have hlast : decide (a ≤ m ∧ m < b) = false := by simp; omega
      simp only [sumRangeNat, hlast, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih
    · have hbeq : b = m + 1 := by omega
      subst hbeq
      by_cases ham : a ≤ m
      · have ih := ihm m (Nat.le_refl m)
        have htrim : sumRangeNat m (fun i => if decide (a ≤ i ∧ i < m + 1) then 1 else 0) =
            sumRangeNat m (fun i => if decide (a ≤ i ∧ i < m) then 1 else 0) := by
          suffices ∀ r, r ≤ m →
              sumRangeNat r (fun i => if decide (a ≤ i ∧ i < m + 1) then 1 else 0) =
              sumRangeNat r (fun i => if decide (a ≤ i ∧ i < m) then 1 else 0) from this m (Nat.le_refl m)
          intro r hr; induction r with
          | zero => rfl
          | succ s ihs =>
            have heq : decide (a ≤ s ∧ s < m + 1) = decide (a ≤ s ∧ s < m) := by
              by_cases ha_s : a ≤ s <;> simp [ha_s]; omega
            simp only [sumRangeNat, ihs (Nat.le_of_lt hr), heq]
        have hlast : decide (a ≤ m ∧ m < m + 1) = true := by simp [ham]
        dsimp only [sumRangeNat]
        rw [htrim, hlast, Int.natCast_add, ih]
        simp only [↓reduceIte]
        omega
      · have hzero : sumRangeNat (m + 1) (fun i => if decide (a ≤ i ∧ i < m + 1) then 1 else 0) = 0 := by
          suffices ∀ r, r ≤ m + 1 → sumRangeNat r (fun i => if decide (a ≤ i ∧ i < m + 1) then 1 else 0) = 0 by
            exact this (m + 1) (Nat.le_refl _)
          intro r hr; induction r with
          | zero => rfl
          | succ s ihs =>
            have hf : decide (a ≤ s ∧ s < m + 1) = false := by simp; omega
            simp only [sumRangeNat, ihs (Nat.le_of_lt hr), hf, Bool.false_eq_true, ↓reduceIte]
        rw [hzero]
        omega

/-- Sum over `j < n` of `[lo ≤ j < hi]` when `hi ≤ n` equals `max 0 (hi - lo)`. -/
theorem sum_j_interval (n lo hi : Nat) (hhi : hi ≤ n) :
    (sumRangeNat n (fun j => if decide (lo ≤ j ∧ j < hi) then 1 else 0) : Int) =
      max 0 ((hi : Int) - (lo : Int)) :=
  count_interval_eq_max n lo hi hhi

/-- Double-counting bijection (`rank_bounds.tex` lines 24-33):
    When `u + k ≤ n` (`T = n - u - k`), `pencilExcess n T rB cB` equals the rank-hinge sum over `i < k`:
      `∑_{i < k} [ max 0 (xGap i - yGap i) + max 0 (yGap i - xGap (i + T) - T) ]`. -/
theorem pencilExcess_eq_hinge_sum (n : Nat) (rB cB : Nat → Bool)
    (huk : countRange n rB + countRange n cB ≤ n) :
    let u := countRange n rB
    let k := countRange n cB
    let T := n - u - k
    let xG := fun s => gapBefore n (fun y => !rB y) s
    let yG := fun i => gapBefore n cB i
    pencilExcess n (T : Int) rB cB =
      sumRange k (fun i =>
        max 0 ((xG i : Int) - (yG i : Int)) +
        max 0 ((yG i : Int) - (xG (i + T) : Int) - (T : Int))) := by
  intro u k T xG yG
  have hrw : countRange n (fun y => !rB y) = k + T := by
    rw [countRange_compl]; dsimp [u, k, T]; omega
  -- Note `!!rB y = rB y`, so `xG s ≤ n - countRange n (!rB) = u`!
  have hxG_le : ∀ s, xG s ≤ u := by
    intro s
    have h := gapBefore_le n (fun y => !rB y) s
    rw [hrw] at h; dsimp [xG, u, k, T] at h ⊢; omega
  have hyG_le : ∀ i, yG i ≤ n - k := fun i => gapBefore_le n cB i
  -- Express each `j < n` summand of `pencilExcess` as a sum over `i < k`:
  have hj_eq : ∀ j, j < n →
      dist0T (T : Int) ((countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int)) =
      (sumRangeNat k (fun i =>
        (if decide (i + yG i ≤ j ∧ j < i + xG i) then 1 else 0) +
        (if decide (i + T + xG (i + T) ≤ j ∧ j < i + yG i) then 1 else 0)) : Int) := by
    intro j hj
    let w := countRange (j + 1) (fun y => !rB y)
    let v := countRange (j + 1) cB
    have hv_le : v ≤ k := countRange_mono (by omega) cB
    have hw_le : w ≤ k + T := by rw [← hrw]; exact countRange_mono (by omega) _
    have hiff_b : ∀ i, i + yG i ≤ j ↔ i < v := by
      intro i
      have h := rank_pos_lt_iff n (j + 1) i (by omega) cB
      dsimp [yG, v] at h ⊢; omega
    have hiff_a : ∀ s, s + xG s ≤ j ↔ s < w := by
      intro s
      have h := rank_pos_lt_iff n (j + 1) s (by omega) (fun y => !rB y)
      dsimp [xG, w] at h ⊢; omega
    have h1 : sumRangeNat k (fun i => if decide (i + yG i ≤ j ∧ j < i + xG i) then 1 else 0) =
        sumRangeNat k (fun i => if decide (w ≤ i ∧ i < v) then 1 else 0) := by
      suffices ∀ m, sumRangeNat m (fun i => if decide (i + yG i ≤ j ∧ j < i + xG i) then 1 else 0) =
          sumRangeNat m (fun i => if decide (w ≤ i ∧ i < v) then 1 else 0) from this k
      intro m; induction m with
      | zero => rfl
      | succ i ihi =>
        simp only [sumRangeNat, ihi]
        have hb := hiff_b i; have ha := hiff_a i
        have heq_dec : decide (i + yG i ≤ j ∧ j < i + xG i) = decide (w ≤ i ∧ i < v) := by
          by_cases hcond : w ≤ i ∧ i < v
          · have hc2 : i + yG i ≤ j ∧ j < i + xG i := by omega
            simp [hcond, hc2]
          · have hc2 : ¬ (i + yG i ≤ j ∧ j < i + xG i) := by omega
            simp [hcond, hc2]
        rw [heq_dec]
    have h2 : sumRangeNat k (fun i => if decide (i + T + xG (i + T) ≤ j ∧ j < i + yG i) then 1 else 0) =
        sumRangeNat k (fun i => if decide (v ≤ i ∧ i < w - T) then 1 else 0) := by
      suffices ∀ m, sumRangeNat m (fun i => if decide (i + T + xG (i + T) ≤ j ∧ j < i + yG i) then 1 else 0) =
          sumRangeNat m (fun i => if decide (v ≤ i ∧ i < w - T) then 1 else 0) from this k
      intro m; induction m with
      | zero => rfl
      | succ i ihi =>
        simp only [sumRangeNat, ihi]
        have hb := hiff_b i; have ha := hiff_a (i + T)
        have heq_dec : decide (i + T + xG (i + T) ≤ j ∧ j < i + yG i) = decide (v ≤ i ∧ i < w - T) := by
          by_cases hcond : v ≤ i ∧ i < w - T
          · have hc2 : i + T + xG (i + T) ≤ j ∧ j < i + yG i := by omega
            simp [hcond, hc2]
          · have hc2 : ¬ (i + T + xG (i + T) ≤ j ∧ j < i + yG i) := by omega
            simp [hcond, hc2]
        rw [heq_dec]
    have lin_add : ∀ m (f g : Nat → Nat),
        sumRangeNat m (fun i => f i + g i) = sumRangeNat m f + sumRangeNat m g := by
      intro m f g; induction m with
      | zero => rfl
      | succ r ihr => simp [sumRangeNat, ihr]; omega
    rw [lin_add, Int.natCast_add, h1, h2]
    rw [count_interval_eq_max k w v hv_le, count_interval_eq_max k v (w - T) (by omega)]
    unfold dist0T
    dsimp [w, v]
    omega
  -- Sum `hj_eq` over `j < n` and swap `sumRangeNat n` with `sumRangeNat k`:
  have hsum_j : pencilExcess n (T : Int) rB cB =
      (sumRangeNat n (fun j => sumRangeNat k (fun i =>
        (if decide (i + yG i ≤ j ∧ j < i + xG i) then 1 else 0) +
        (if decide (i + T + xG (i + T) ≤ j ∧ j < i + yG i) then 1 else 0))) : Int) := by
    unfold pencilExcess
    rw [sumRangeNat_toInt]
    suffices ∀ m, m ≤ n →
        sumRange m (fun j => dist0T (T : Int) ((countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int))) =
        sumRange m (fun j => (sumRangeNat k (fun i =>
          (if decide (i + yG i ≤ j ∧ j < i + xG i) then 1 else 0) +
          (if decide (i + T + xG (i + T) ≤ j ∧ j < i + yG i) then 1 else 0)) : Int)) by
      exact this n (Nat.le_refl n)
    intro m hm; induction m with
    | zero => rfl
    | succ j ihj =>
      simp only [sumRange, ihj (Nat.le_of_lt hm)]
      rw [hj_eq j hm]
  rw [hsum_j, sumRangeNat_comm n k, sumRangeNat_toInt]
  -- Now evaluate each inner `j < n` sum for fixed `i < k`:
  suffices ∀ m, m ≤ k →
      sumRange m (fun i => (sumRangeNat n (fun j =>
        (if decide (i + yG i ≤ j ∧ j < i + xG i) then 1 else 0) +
        (if decide (i + T + xG (i + T) ≤ j ∧ j < i + yG i) then 1 else 0)) : Int)) =
      sumRange m (fun i =>
        max 0 ((xG i : Int) - (yG i : Int)) +
        max 0 ((yG i : Int) - (xG (i + T) : Int) - (T : Int))) by
    exact this k (Nat.le_refl k)
  intro m hm; induction m with
  | zero => rfl
  | succ i ihi =>
    simp only [sumRange, ihi (Nat.le_of_lt hm)]
    have lin_add : ∀ r (f g : Nat → Nat),
        sumRangeNat r (fun j => f j + g j) = sumRangeNat r f + sumRangeNat r g := by
      intro r f g; induction r with
      | zero => rfl
      | succ s ihs => simp [sumRangeNat, ihs]; omega
    rw [lin_add, Int.natCast_add]
    have hAi : i + xG i ≤ n := by have := hxG_le i; omega
    have hBi : i + yG i ≤ n := by have := hyG_le i; omega
    rw [sum_j_interval n (i + yG i) (i + xG i) hAi,
        sum_j_interval n (i + T + xG (i + T)) (i + yG i) hBi]
    omega

/-- Double-counting identity for `G_R`:
    `∑_{i < k} (xGap (i + T) - xGap i) = rowRankCharge n u k rB` when `u + k ≤ n`. -/
theorem gap_diff_sum_eq_rowRankCharge (n : Nat) (rB cB : Nat → Bool)
    (huk : countRange n rB + countRange n cB ≤ n) :
    let u := countRange n rB
    let k := countRange n cB
    let T := n - u - k
    let xG := fun s => gapBefore n (fun y => !rB y) s
    sumRange k (fun i => (xG (i + T) : Int) - (xG i : Int)) = rowRankCharge n u k rB := by
  intro u k T xG
  -- Note `!!rB y = rB y`, so `xG s = countRange n (fun y => rB y && decide (wBefore y ≤ s))`!
  let wBef := fun y => countRange y (fun z => !rB z)
  have hxG_eq : ∀ s, (xG s : Int) =
      (sumRangeNat n (fun y => if rB y && decide (wBef y ≤ s) then 1 else 0) : Int) := by
    intro s; unfold xG gapBefore countRange
    congr 1
    suffices ∀ m, sumRangeNat m (fun x => if (!!rB x && decide (countRange x (fun y => !rB y) ≤ s)) = true then 1 else 0) =
        sumRangeNat m (fun y => if (rB y && decide (wBef y ≤ s)) = true then 1 else 0) from this n
    intro m; induction m with
    | zero => rfl
    | succ y ihy => simp [sumRangeNat, ihy, wBef]
  -- Pointwise for `y < n` with `rB y = true`: `wBef y ≤ n - u = k + T`, and
  -- `|{i < k : wBef y ≤ i + T ∧ ¬(wBef y ≤ i)}| = min4 (wBef y) ((n - u) - wBef y) k T`!
  have hrow_cnt : ∀ y, y < n → rB y = true →
      (sumRangeNat k (fun i =>
        if decide ((wBef y - T) ≤ i ∧ i < min k (wBef y)) then 1 else 0) : Int) =
      min4 (wBef y : Int) ((n : Int) - (u : Int) - (wBef y : Int)) (k : Int) (T : Int) := by
    intro y hy hry
    have hw_le : wBef y ≤ n - u := by
      have h1 : wBef y ≤ countRange n (fun z => !rB z) := countRange_mono (Nat.le_of_lt hy) _
      rw [countRange_compl] at h1; exact h1
    rw [count_interval_eq_max k (wBef y - T) (min k (wBef y)) (Nat.min_le_left _ _)]
    unfold min4
    have hT_eq : n - u = k + T := by omega
    omega
  -- Express each `i` term `(xG (i+T) - xG i)` as sum over `y < n`:
  have hi_eq : ∀ i, i < k →
      (xG (i + T) : Int) - (xG i : Int) =
      (sumRangeNat n (fun y =>
        if rB y && decide ((wBef y - T) ≤ i ∧ i < min k (wBef y)) then 1 else 0) : Int) := by
    intro i hi
    rw [hxG_eq (i + T), hxG_eq i, sumRangeNat_toInt, sumRangeNat_toInt, sumRangeNat_toInt, ← sumRange_sub]
    suffices ∀ m, m ≤ n →
        sumRange m (fun y =>
          ((if (rB y && decide (wBef y ≤ i + T)) = true then 1 else 0 : Nat) : Int) -
          ((if (rB y && decide (wBef y ≤ i)) = true then 1 else 0 : Nat) : Int)) =
        sumRange m (fun y =>
          ((if (rB y && decide (wBef y - T ≤ i ∧ i < min k (wBef y))) = true then 1 else 0 : Nat) : Int)) by
      exact this n (Nat.le_refl n)
    intro m hm; induction m with
    | zero => rfl
    | succ y ihy =>
      simp only [sumRange, ihy (Nat.le_of_lt hm)]
      cases hry : rB y with
      | false => simp
      | true =>
        by_cases h1 : wBef y ≤ i
        · have hd1 : decide (wBef y ≤ i) = true := decide_eq_true h1
          have hd2 : decide (wBef y ≤ i + T) = true := decide_eq_true (by omega)
          have hd3 : decide (wBef y - T ≤ i ∧ i < min k (wBef y)) = false := decide_eq_false (by omega)
          simp only [Bool.true_and, hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte]; omega
        · by_cases h2 : wBef y ≤ i + T
          · have hd1 : decide (wBef y ≤ i) = false := decide_eq_false h1
            have hd2 : decide (wBef y ≤ i + T) = true := decide_eq_true h2
            have hd3 : decide (wBef y - T ≤ i ∧ i < min k (wBef y)) = true := decide_eq_true (by omega)
            simp only [Bool.true_and, hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte]; omega
          · have hd1 : decide (wBef y ≤ i) = false := decide_eq_false h1
            have hd2 : decide (wBef y ≤ i + T) = false := decide_eq_false h2
            have hd3 : decide (wBef y - T ≤ i ∧ i < min k (wBef y)) = false := decide_eq_false (by omega)
            simp only [Bool.true_and, hd1, hd2, hd3, Bool.false_eq_true, ↓reduceIte]; omega
  have hswap : sumRange k (fun i => (xG (i + T) : Int) - (xG i : Int)) =
      (sumRangeNat k (fun i => sumRangeNat n (fun y =>
        if rB y && decide ((wBef y - T) ≤ i ∧ i < min k (wBef y)) then 1 else 0)) : Int) := by
    rw [sumRangeNat_toInt]
    suffices ∀ m, m ≤ k →
        sumRange m (fun i => (xG (i + T) : Int) - (xG i : Int)) =
        sumRange m (fun i => (sumRangeNat n (fun y =>
          if rB y && decide ((wBef y - T) ≤ i ∧ i < min k (wBef y)) then 1 else 0) : Int)) by
      exact this k (Nat.le_refl k)
    intro m hm; induction m with
    | zero => rfl
    | succ i ihi => simp [sumRange, ihi (Nat.le_of_lt hm), hi_eq i hm]
  rw [hswap, sumRangeNat_comm k n, sumRangeNat_toInt]
  unfold rowRankCharge
  have hnot_gt : ¬ (u + k > n) := by omega
  rw [if_neg hnot_gt]
  dsimp only
  suffices ∀ m, m ≤ n →
      sumRange m (fun y => (sumRangeNat k (fun i =>
        if (rB y && decide (wBef y - T ≤ i ∧ i < min k (wBef y))) = true then 1 else 0) : Int)) =
      sumRange m (fun y =>
        if rB y = true then
          min4 (wBef y : Int) ((n : Int) - (u : Int) - (wBef y : Int)) (k : Int) ((n : Int) - (u : Int) - (k : Int))
        else 0) by
    exact this n (Nat.le_refl n)
  intro m hm; induction m with
  | zero => rfl
  | succ y ihy =>
    simp only [sumRange, ihy (Nat.le_of_lt hm)]
    cases hry : rB y with
    | false =>
      have h0 : sumRangeNat k (fun _ => 0) = 0 := by have := sumRangeNat_const k 0; omega
      simp [h0]
    | true =>
      simp only [Bool.true_and, ↓reduceIte]
      have hT_int : (T : Int) = (n : Int) - (u : Int) - (k : Int) := by dsimp [T, u, k]; omega
      rw [hrow_cnt y hm hry, hT_int]

/-- Step-vector convexity & reflection bound (`rank_bounds.tex` lines 45-56):
    `D(cB) + D(cB_rev) + rowRankCharge n u k rB ≤ u * k` whenever `u + k ≤ n`. -/
theorem pencilExcess_sum_rev_bound (n : Nat) (rB cB : Nat → Bool)
    (huk : countRange n rB + countRange n cB ≤ n) :
    let u := countRange n rB
    let k := countRange n cB
    let T := n - u - k
    pencilExcess n (T : Int) rB cB +
      pencilExcess n (T : Int) rB (fun x => cB (n - 1 - x)) +
      rowRankCharge n u k rB ≤ (u : Int) * (k : Int) := by
  intro u k T
  have hk_rev : countRange n (fun x => cB (n - 1 - x)) = k := countRange_rev_full n cB
  have huk_rev : countRange n rB + countRange n (fun x => cB (n - 1 - x)) ≤ n := by rw [hk_rev]; exact huk
  let xG := fun s => gapBefore n (fun y => !rB y) s
  let yG := fun i => gapBefore n cB i
  let yG_rev := fun i => gapBefore n (fun x => cB (n - 1 - x)) i
  let cw : Nat := n - k
  have hcw_eq : cw = u + T := by dsimp [cw, u, T]; omega
  have hrw : countRange n (fun y => !rB y) = k + T := by rw [countRange_compl]; dsimp [u, k, T]; omega
  have hxG_le : ∀ s, xG s ≤ u := by
    intro s; have h := gapBefore_le n (fun y => !rB y) s; rw [hrw] at h; dsimp [xG, u, k, T] at h ⊢; omega
  have hxG_mono : ∀ {s1 s2}, s1 ≤ s2 → xG s1 ≤ xG s2 := fun h => gapBefore_mono n _ h
  have hp1 := pencilExcess_eq_hinge_sum n rB cB huk
  have hp2 := pencilExcess_eq_hinge_sum n rB (fun x => cB (n - 1 - x)) huk_rev
  dsimp only at hp1 hp2
  rw [hk_rev] at hp2
  rw [hp1, hp2, ← gap_diff_sum_eq_rowRankCharge n rB cB huk]
  change (sumRange k (fun i => max 0 ((xG i : Int) - (yG i : Int)) + max 0 ((yG i : Int) - (xG (i + T) : Int) - (T : Int))) +
      sumRange k (fun i => max 0 ((xG i : Int) - (yG_rev i : Int)) + max 0 ((yG_rev i : Int) - (xG (i + T) : Int) - (T : Int))) +
      sumRange k (fun i => (xG (i + T) : Int) - (xG i : Int))) ≤ (u : Int) * (k : Int)
  -- Handle `cw = 0` (`n = k`, hence `u = 0` and `T = 0`):
  by_cases hcw0 : cw = 0
  · have hu0 : u = 0 := by omega
    have hT0 : T = 0 := by omega
    -- Then `xG s = 0`, `yG i = 0`, `yG_rev i = 0` for all `i, s`!
    have hall0 : ∀ m,
        sumRange m (fun i => max 0 ((xG i : Int) - (yG i : Int)) + max 0 ((yG i : Int) - (xG (i + T) : Int) - (T : Int))) = 0 ∧
        sumRange m (fun i => max 0 ((xG i : Int) - (yG_rev i : Int)) + max 0 ((yG_rev i : Int) - (xG (i + T) : Int) - (T : Int))) = 0 ∧
        sumRange m (fun i => (xG (i + T) : Int) - (xG i : Int)) = 0 := by
      intro m; induction m with
      | zero => simp [sumRange]
      | succ i ihi =>
        have hx1 : xG i = 0 := by have := hxG_le i; omega
        have hx2 : xG (i + T) = 0 := by have := hxG_le (i + T); omega
        have hy1 : yG i = 0 := by have := gapBefore_le n cB i; dsimp [yG] at *; omega
        have hy2 : yG_rev i = 0 := by
          have := gapBefore_le n (fun x => cB (n - 1 - x)) i; rw [hk_rev] at this; dsimp [yG_rev] at *; omega
        dsimp only [sumRange]
        rw [ihi.1, ihi.2.1, ihi.2.2, hx1, hx2, hy1, hy2, hT0]
        omega
    rcases hall0 k with ⟨z1, z2, z3⟩
    dsimp [xG, yG, yG_rev] at z1 z2 z3
    rw [z1, z2, z3]
    simp [hu0]
  · -- Main case `cw > 0`: multiply by `(cw : Int) > 0` and apply `secant_hinge_bound` + step-vector bound!
    have hcw_pos : (0 : Int) < (cw : Int) := by omega
    -- Step 1: Multiply sumRange by `(cw : Int)` and apply `secant_hinge_bound` at each `i < k`:
    have mul_sumRange : ∀ m (c : Int) (f : Nat → Int),
        c * sumRange m f = sumRange m (fun i => c * f i) := by
      intro m c f; induction m with
      | zero => simp [sumRange]
      | succ r ihr => simp [sumRange, Int.mul_add, ihr]
    have hsec1 : (cw : Int) * sumRange k (fun i =>
          max 0 ((xG i : Int) - (yG i : Int)) +
          max 0 ((yG i : Int) - (xG (i + T) : Int) - (T : Int))) ≤
        sumRange k (fun i =>
          ((cw : Int) - (yG i : Int)) * (xG i : Int) +
          (yG i : Int) * ((u : Int) - (xG (i + T) : Int))) := by
      rw [mul_sumRange]
      apply sumRange_le; intro i _
      have hx_le_xT : xG i ≤ xG (i + T) := hxG_mono (by omega)
      have hxT_u : xG (i + T) ≤ u := hxG_le (i + T)
      have hy_cw : yG i ≤ cw := gapBefore_le n cB i
      have hsub_eq : (yG i : Int) - (xG (i + T) : Int) - (T : Int) =
          (yG i : Int) - ((xG (i + T) : Int) + (T : Int)) := by omega
      have hcw_sub : (cw : Int) - ((xG (i + T) : Int) + (T : Int)) = (u : Int) - (xG (i + T) : Int) := by omega
      rw [hsub_eq, ← hcw_sub]
      exact secant_hinge_bound (xG i) ((xG (i + T) : Int) + T) cw (yG i)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have hsec2 : (cw : Int) * sumRange k (fun i =>
          max 0 ((xG i : Int) - (yG_rev i : Int)) +
          max 0 ((yG_rev i : Int) - (xG (i + T) : Int) - (T : Int))) ≤
        sumRange k (fun i =>
          ((yG (k - 1 - i) : Int)) * (xG i : Int) +
          ((cw : Int) - (yG (k - 1 - i) : Int)) * ((u : Int) - (xG (i + T) : Int))) := by
      rw [mul_sumRange]
      apply sumRange_le; intro i hi
      have hx_le_xT : xG i ≤ xG (i + T) := hxG_mono (by omega)
      have hxT_u : xG (i + T) ≤ u := hxG_le (i + T)
      have hrev_id := gapBefore_rev_compl n (k - 1 - i) cB (by dsimp [k]; omega)
      have hk_idx : countRange n cB - 1 - (k - 1 - i) = i := by dsimp [k]; omega
      rw [hk_idx] at hrev_id
      -- `yG_rev i + yG (k - 1 - i) = cw`!
      have hy_rev_eq : (yG_rev i : Int) = (cw : Int) - (yG (k - 1 - i) : Int) := by
        dsimp [yG_rev, yG, cw, k] at hrev_id ⊢; omega
      have hy_cw : yG (k - 1 - i) ≤ cw := gapBefore_le n cB (k - 1 - i)
      have hsub_eq : (yG_rev i : Int) - (xG (i + T) : Int) - (T : Int) =
          (yG_rev i : Int) - ((xG (i + T) : Int) + (T : Int)) := by omega
      have hcw_sub : (cw : Int) - ((xG (i + T) : Int) + (T : Int)) = (u : Int) - (xG (i + T) : Int) := by omega
      have h1 := secant_hinge_bound (xG i) ((xG (i + T) : Int) + T) cw (yG_rev i)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [hsub_eq]
      rw [hcw_sub] at h1
      have hcc : (cw : Int) - (yG_rev i : Int) = (yG (k - 1 - i) : Int) := by omega
      rw [hcc] at h1
      have hrhs : (yG (k - 1 - i) : Int) * (xG i : Int) + (yG_rev i : Int) * ((u : Int) - (xG (i + T) : Int)) =
          (yG (k - 1 - i) : Int) * (xG i : Int) + ((cw : Int) - (yG (k - 1 - i) : Int)) * ((u : Int) - (xG (i + T) : Int)) := by
        rw [hy_rev_eq]
      rw [hrhs] at h1
      exact h1
    -- Re-index `hsec2` via `i' = k - 1 - i`? No — keep `t`-step decomposition!
    -- Define step values `Dstep t := ∑_{i < t} xG i + ∑_{t ≤ i < k} (u - xG (i + T))` (`0 ≤ t ≤ k`)!
    let Dstep : Nat → Int := fun t =>
      sumRange k (fun i => if i < t then (xG i : Int) else (u : Int) - (xG (i + T) : Int))
    -- Note `Dstep (t + 1) - Dstep t = xG t + xG (t + T) - u`!
    have hD_diff : ∀ t, t < k →
        Dstep (t + 1) - Dstep t = (xG t : Int) + (xG (t + T) : Int) - (u : Int) := by
      intro t ht
      dsimp only [Dstep]
      rw [← sumRange_sub]
      suffices ∀ m, t < m →
          sumRange m (fun i =>
            (if i < t + 1 then (xG i : Int) else (u : Int) - (xG (i + T) : Int)) -
            (if i < t then (xG i : Int) else (u : Int) - (xG (i + T) : Int))) =
          (xG t : Int) + (xG (t + T) : Int) - (u : Int) from this k ht
      intro m htm; induction htm with
      | refl =>
        simp only [sumRange]
        have hzero : sumRange t (fun i =>
            (if i < t + 1 then (xG i : Int) else (u : Int) - (xG (i + T) : Int)) -
            (if i < t then (xG i : Int) else (u : Int) - (xG (i + T) : Int))) = 0 := by
          suffices ∀ r, r ≤ t → sumRange r (fun i =>
              (if i < t + 1 then (xG i : Int) else (u : Int) - (xG (i + T) : Int)) -
              (if i < t then (xG i : Int) else (u : Int) - (xG (i + T) : Int))) = 0 from this t (Nat.le_refl t)
          intro r hr; induction r with
          | zero => rfl
          | succ s ihs =>
            have hs1 : s < t + 1 := by omega
            have hs2 : s < t := by omega
            simp [sumRange, ihs (Nat.le_of_lt hr), hs1, hs2]
        rw [hzero]
        simp
        omega
      | @step r htr ihr =>
        have htr_le : t + 1 ≤ r := htr
        have hr1 : ¬ (r < t + 1) := by omega
        have hr2 : ¬ (r < t) := by omega
        simp [sumRange, ihr, hr1, hr2]
    have hD_ends : ∀ t, t ≤ k → Dstep t + Dstep (k - t) ≤ Dstep 0 + Dstep k := by
      suffices ∀ d t, t ≤ k → min t (k - t) = d → Dstep t + Dstep (k - t) ≤ Dstep 0 + Dstep k by
        intro t ht; exact this (min t (k - t)) t ht rfl
      intro d; induction d with
      | zero =>
        intro t ht hmin
        by_cases ht0 : t = 0
        · subst ht0; simp only [Nat.sub_zero]; omega
        · have htk : t = k := by omega
          subst htk; simp only [Nat.sub_self]; omega
      | succ m ihm =>
        intro t ht hmin
        by_cases hhalf : t ≤ k - t
        · have ht_eq : t = m + 1 := by omega
          have hm_lt : m < k := by omega
          have hkm_lt : k - (m + 1) < k := by omega
          have hd1 := hD_diff m hm_lt
          have hd2 := hD_diff (k - (m + 1)) hkm_lt
          have hsub_k : k - (m + 1) + 1 = k - m := by omega
          rw [hsub_k] at hd2
          have hx1 : xG m ≤ xG (k - (m + 1)) := hxG_mono (by omega)
          have hx2 : xG (m + T) ≤ xG (k - (m + 1) + T) := hxG_mono (by omega)
          have ih := ihm m (by omega) (by omega)
          rw [ht_eq]
          omega
        · have hm_lt : m < k := by omega
          have hd_a := hD_diff m hm_lt
          have hd_b := hD_diff (k - (m + 1)) (by omega)
          have hsub_k : k - (m + 1) + 1 = k - m := by omega
          rw [hsub_k] at hd_b
          have hx1 : xG m ≤ xG (k - (m + 1)) := hxG_mono (by omega)
          have hx2 : xG (m + T) ≤ xG (k - (m + 1) + T) := hxG_mono (by omega)
          have ih := ihm m (by omega) (by omega)
          have hteq : t = k - (m + 1) := by omega
          have hkk : k - (k - (m + 1)) = m + 1 := by omega
          rw [hteq, hkk]
          omega
    -- Step 2: Telescope `yG` into `k + 1` nonnegative weights `Δ : Nat → Int` (`0 ≤ t ≤ k`) summing to `cw`:
    let Δ : Nat → Int := fun t =>
      if k = 0 then (cw : Int)
      else if t = 0 then (yG 0 : Int)
      else if t < k then (yG t : Int) - (yG (t - 1) : Int)
      else (cw : Int) - (yG (k - 1) : Int)
    have hΔ_nonneg : ∀ t, t ≤ k → 0 ≤ Δ t := by
      intro t ht; dsimp [Δ]
      by_cases hk0 : k = 0
      · simp [hk0]
      · rw [if_neg hk0]
        by_cases ht0 : t = 0
        · simp [ht0]
        · rw [if_neg ht0]
          by_cases htk : t < k
          · rw [if_pos htk]
            have hm := gapBefore_mono n cB (show t - 1 ≤ t by omega)
            dsimp [yG]; omega
          · rw [if_neg htk]
            have hle := gapBefore_le n cB (k - 1)
            dsimp [yG, cw]; omega
    have hΔ_pref : ∀ i, i < k → sumRange (i + 1) Δ = (yG i : Int) := by
      intro i hi
      have hk_ne : k ≠ 0 := by omega
      induction i with
      | zero => simp [sumRange, Δ, hk_ne]
      | succ m ihm =>
        have hm_lt : m < k := by omega
        change sumRange (m + 1) Δ + Δ (m + 1) = (yG (m + 1) : Int)
        rw [ihm hm_lt]
        have h1 : m + 1 ≠ 0 := by omega
        dsimp only [Δ]
        rw [if_neg hk_ne, if_neg h1, if_pos hi]
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub]; omega
    have hΔ_tot : sumRange (k + 1) Δ = (cw : Int) := by
      by_cases hk0 : k = 0
      · rw [hk0]
        change sumRange 0 Δ + Δ 0 = (cw : Int)
        dsimp only [sumRange, Δ]
        rw [if_pos hk0]
        omega
      · change sumRange k Δ + Δ k = (cw : Int)
        have hkm : (k - 1) + 1 = k := by omega
        have hp_last := hΔ_pref (k - 1) (by omega)
        rw [hkm] at hp_last
        rw [hp_last]
        have h2 : ¬ (k < k) := by omega
        dsimp only [Δ]
        rw [if_neg hk0, if_neg hk0, if_neg h2]
        omega
    -- Express the linear form in `yG i` as `∑_{t < k + 1} Δ t * Dstep (k - t)`:
    -- Wait: for each `i < k`:
    --   `yG i = ∑_{t ≤ i} Δ t` and `cw - yG i = ∑_{i < t ≤ k} Δ t`!
    --   So `(cw - yG i) * xG i + yG i * (u - xG (i + T)) = ∑_{t < k + 1} Δ t * (if i < t then xG i else u - xG (i + T))`!!
    --   CHECK THAT!!
    --   - When `t ≤ i` (`¬ (i < t)`): `Δ t` multiplies `u - xG (i + T)`, and `∑_{t ≤ i} Δ t = yG i`!
    --   - When `i < t`: `Δ t` multiplies `xG i`, and `∑_{i < t ≤ k} Δ t = cw - yG i`!
    --   WHAT A MIRACULOUSLY SIMPLE IDENTITY — `t` IS NOT EVEN REVERSED (`Dstep t` DIRECTLY!)!!
    have hlin1 : sumRange k (fun i =>
          ((cw : Int) - (yG i : Int)) * (xG i : Int) +
          (yG i : Int) * ((u : Int) - (xG (i + T) : Int))) =
        sumRange (k + 1) (fun t => Δ t * Dstep t) := by
      have hterm : ∀ i, i < k →
          ((cw : Int) - (yG i : Int)) * (xG i : Int) +
          (yG i : Int) * ((u : Int) - (xG (i + T) : Int)) =
          sumRange (k + 1) (fun t => Δ t * (if i < t then (xG i : Int) else (u : Int) - (xG (i + T) : Int))) := by
        intro i hi
        -- Split `sumRange (k + 1)` at `i + 1`:
        have hsplit : ∀ m, i + 1 ≤ m →
            sumRange m (fun t => Δ t * (if i < t then (xG i : Int) else (u : Int) - (xG (i + T) : Int))) =
            (sumRange m Δ - sumRange (i + 1) Δ) * (xG i : Int) +
            sumRange (i + 1) Δ * ((u : Int) - (xG (i + T) : Int)) := by
          intro m him; induction him with
          | refl =>
            have hlow : ∀ r, r ≤ i + 1 →
                sumRange r (fun t => Δ t * (if i < t then (xG i : Int) else (u : Int) - (xG (i + T) : Int))) =
                sumRange r Δ * ((u : Int) - (xG (i + T) : Int)) := by
              intro r hr; induction r with
              | zero => simp [sumRange]
              | succ s ihs =>
                have hni : ¬ (i < s) := by omega
                simp [sumRange, ihs (Nat.le_of_lt hr), hni, Int.add_mul]
            rw [hlow (i + 1) (Nat.le_refl _)]
            simp
          | @step r hir ihr =>
            have hir_le : i + 1 ≤ r := hir
            have hilt : i < r := by omega
            simp only [sumRange, ihr, hilt, ↓reduceIte]
            have hsub : sumRange r Δ + Δ r - (sumRange i Δ + Δ i) = (sumRange r Δ - (sumRange i Δ + Δ i)) + Δ r := by omega
            rw [hsub, Int.add_mul (sumRange r Δ - (sumRange i Δ + Δ i)) (Δ r) (xG i : Int)]
            omega
        rw [hsplit (k + 1) (by omega), hΔ_tot, hΔ_pref i hi]
      -- Swap `sumRange k` and `sumRange (k + 1)`:
      have sumRange_comm_int : ∀ a b (f : Nat → Nat → Int),
          sumRange a (fun i => sumRange b (fun t => f i t)) =
          sumRange b (fun t => sumRange a (fun i => f i t)) := by
        intro a b f; induction a with
        | zero =>
          suffices sumRange b (fun _ => 0) = 0 by simpa [sumRange] using this.symm
          have h := sumRange_const b 0; omega
        | succ r ihr =>
          simp only [sumRange, ihr, ← sumRange_add]
      have h1 : sumRange k (fun i =>
            ((cw : Int) - (yG i : Int)) * (xG i : Int) +
            (yG i : Int) * ((u : Int) - (xG (i + T) : Int))) =
          sumRange k (fun i => sumRange (k + 1) (fun t =>
            Δ t * (if i < t then (xG i : Int) else (u : Int) - (xG (i + T) : Int)))) := by
        suffices ∀ m, m ≤ k →
            sumRange m (fun i => ((cw : Int) - (yG i : Int)) * (xG i : Int) + (yG i : Int) * ((u : Int) - (xG (i + T) : Int))) =
            sumRange m (fun i => sumRange (k + 1) (fun t => Δ t * (if i < t then (xG i : Int) else (u : Int) - (xG (i + T) : Int)))) by
          exact this k (Nat.le_refl k)
        intro m hm; induction m with
        | zero => rfl
        | succ i ihi => simp [sumRange, ihi (Nat.le_of_lt hm), hterm i hm]
      rw [h1, sumRange_comm_int]
      suffices ∀ m, sumRange m (fun t => sumRange k (fun i => Δ t * (if i < t then (xG i : Int) else (u : Int) - (xG (i + T) : Int)))) =
          sumRange m (fun t => Δ t * Dstep t) from this (k + 1)
      intro m; induction m with
      | zero => rfl
      | succ t iht => simp only [sumRange, iht, ← mul_sumRange]; rfl
    -- And for the reflected linear form (`yG (k - 1 - i)` in place of `cw - yG i`):
    -- When `i < k`: `k - 1 - i < t ↔ k - t ≤ i ↔ ¬ (i < k - t)`!
    -- Wait: check `yG (k - 1 - i) = ∑_{t ≤ k - 1 - i} Δ t = ∑_{t < k - i} Δ t` (`i < k - t`)!
    -- YES!! `t ≤ k - 1 - i ↔ i < k - t`!!
    -- SO `yG (k - 1 - i) * xG i + (cw - yG (k - 1 - i)) * (u - xG (i + T)) = ∑_{t < k + 1} Δ t * (if i < k - t then xG i else u - xG (i + T))` = `∑_{t < k + 1} Δ t * Dstep (k - t)`!!
    have hlin2 : sumRange k (fun i =>
          (yG (k - 1 - i) : Int) * (xG i : Int) +
          ((cw : Int) - (yG (k - 1 - i) : Int)) * ((u : Int) - (xG (i + T) : Int))) =
        sumRange (k + 1) (fun t => Δ t * Dstep (k - t)) := by
      have hterm2 : ∀ i, i < k →
          (yG (k - 1 - i) : Int) * (xG i : Int) +
          ((cw : Int) - (yG (k - 1 - i) : Int)) * ((u : Int) - (xG (i + T) : Int)) =
          sumRange (k + 1) (fun t => Δ t * (if i < k - t then (xG i : Int) else (u : Int) - (xG (i + T) : Int))) := by
        intro i hi
        let r0 := k - i
        have hr0_pos : 1 ≤ r0 := by dsimp [r0]; omega
        have hsplit : ∀ m, r0 ≤ m →
            sumRange m (fun t => Δ t * (if i < k - t then (xG i : Int) else (u : Int) - (xG (i + T) : Int))) =
            sumRange r0 Δ * (xG i : Int) +
            (sumRange m Δ - sumRange r0 Δ) * ((u : Int) - (xG (i + T) : Int)) := by
          intro m hm; induction hm with
          | refl =>
            have hlow : ∀ r, r ≤ r0 →
                sumRange r (fun t => Δ t * (if i < k - t then (xG i : Int) else (u : Int) - (xG (i + T) : Int))) =
                sumRange r Δ * (xG i : Int) := by
              intro r hr; induction r with
              | zero => simp [sumRange]
              | succ s ihs =>
                have hilt : i < k - s := by dsimp [r0] at hr; omega
                simp [sumRange, ihs (Nat.le_of_lt hr), hilt, Int.add_mul]
            rw [hlow r0 (Nat.le_refl _)]
            simp
          | @step r hr ihr =>
            have hr_le : r0 ≤ r := hr
            have hni : ¬ (i < k - r) := by dsimp [r0] at hr_le; omega
            simp only [sumRange, ihr, hni, ↓reduceIte]
            have hsub : sumRange r Δ + Δ r - sumRange r0 Δ = (sumRange r Δ - sumRange r0 Δ) + Δ r := by omega
            rw [hsub, Int.add_mul]
            omega
        have hr0_eq : r0 = (k - 1 - i) + 1 := by dsimp [r0]; omega
        rw [hsplit (k + 1) (by dsimp [r0]; omega), hΔ_tot, hr0_eq, hΔ_pref (k - 1 - i) (by omega)]
      have sumRange_comm_int : ∀ a b (f : Nat → Nat → Int),
          sumRange a (fun i => sumRange b (fun t => f i t)) =
          sumRange b (fun t => sumRange a (fun i => f i t)) := by
        intro a b f; induction a with
        | zero =>
          suffices sumRange b (fun _ => 0) = 0 by simpa [sumRange] using this.symm
          have h := sumRange_const b 0; omega
        | succ r ihr =>
          simp only [sumRange, ihr, ← sumRange_add]
      have h1 : sumRange k (fun i =>
            (yG (k - 1 - i) : Int) * (xG i : Int) +
            ((cw : Int) - (yG (k - 1 - i) : Int)) * ((u : Int) - (xG (i + T) : Int))) =
          sumRange k (fun i => sumRange (k + 1) (fun t =>
            Δ t * (if i < k - t then (xG i : Int) else (u : Int) - (xG (i + T) : Int)))) := by
        suffices ∀ m, m ≤ k →
            sumRange m (fun i => (yG (k - 1 - i) : Int) * (xG i : Int) + ((cw : Int) - (yG (k - 1 - i) : Int)) * ((u : Int) - (xG (i + T) : Int))) =
            sumRange m (fun i => sumRange (k + 1) (fun t => Δ t * (if i < k - t then (xG i : Int) else (u : Int) - (xG (i + T) : Int)))) by
          exact this k (Nat.le_refl k)
        intro m hm; induction m with
        | zero => rfl
        | succ i ihi => simp [sumRange, ihi (Nat.le_of_lt hm), hterm2 i hm]
      rw [h1, sumRange_comm_int]
      suffices ∀ m, sumRange m (fun t => sumRange k (fun i => Δ t * (if i < k - t then (xG i : Int) else (u : Int) - (xG (i + T) : Int)))) =
          sumRange m (fun t => Δ t * Dstep (k - t)) from this (k + 1)
      intro m; induction m with
      | zero => rfl
      | succ t iht => simp only [sumRange, iht, ← mul_sumRange]; rfl
    -- Combine `hsec1 + hsec2` with `hD_ends`:
    have hcomb : sumRange (k + 1) (fun t => Δ t * Dstep t) + sumRange (k + 1) (fun t => Δ t * Dstep (k - t)) ≤
        (cw : Int) * (Dstep 0 + Dstep k) := by
      rw [← sumRange_add, ← hΔ_tot]
      have hmul_r : sumRange (k + 1) Δ * (Dstep 0 + Dstep k) =
          sumRange (k + 1) (fun t => Δ t * (Dstep 0 + Dstep k)) := by
        induction (k + 1) with
        | zero => simp [sumRange]
        | succ r ihr => simp [sumRange, Int.add_mul, ihr]
      rw [hmul_r]
      apply sumRange_le; intro t ht
      rw [← Int.mul_add]
      exact Int.mul_le_mul_of_nonneg_left (hD_ends t (by omega)) (hΔ_nonneg t (by omega))
    -- Evaluate `Dstep 0 + Dstep k = u * k - ∑_{i < k} (xG (i + T) - xG i)`!
    have hD0k : Dstep 0 + Dstep k = (u : Int) * (k : Int) - sumRange k (fun i => (xG (i + T) : Int) - (xG i : Int)) := by
      dsimp only [Dstep]
      rw [← sumRange_add]
      have heq_f : ∀ m, m ≤ k →
          sumRange m (fun i =>
            (if i < 0 then (xG i : Int) else (u : Int) - (xG (i + T) : Int)) +
            (if i < k then (xG i : Int) else (u : Int) - (xG (i + T) : Int))) =
          sumRange m (fun _ => (u : Int)) - sumRange m (fun i => (xG (i + T) : Int) - (xG i : Int)) := by
        intro m hm; induction m with
        | zero => simp [sumRange]
        | succ i ihi =>
          dsimp only [sumRange]
          rw [ihi (Nat.le_of_lt hm)]
          have h0 : ¬ (i < 0) := Nat.not_lt_zero i
          have hik : i < k := by omega
          rw [if_neg h0, if_pos hik]
          omega
      rw [heq_f k (Nat.le_refl k), sumRange_const, Int.mul_comm (k : Int) (u : Int)]
    rw [hlin1] at hsec1
    rw [hlin2] at hsec2
    have htot_cw : (cw : Int) * (
          sumRange k (fun i => max 0 ((xG i : Int) - (yG i : Int)) + max 0 ((yG i : Int) - (xG (i + T) : Int) - (T : Int))) +
          sumRange k (fun i => max 0 ((xG i : Int) - (yG_rev i : Int)) + max 0 ((yG_rev i : Int) - (xG (i + T) : Int) - (T : Int))) +
          sumRange k (fun i => (xG (i + T) : Int) - (xG i : Int))) ≤
        (cw : Int) * ((u : Int) * (k : Int)) := by
      rw [Int.mul_add, Int.mul_add]
      rw [hD0k, Int.mul_sub] at hcomb
      omega
    exact Classical.byContradiction fun hgt => by
      have hlt : (u : Int) * (k : Int) <
          (sumRange k (fun i => max 0 ((xG i : Int) - (yG i : Int)) + max 0 ((yG i : Int) - (xG (i + T) : Int) - (T : Int))) +
          sumRange k (fun i => max 0 ((xG i : Int) - (yG_rev i : Int)) + max 0 ((yG_rev i : Int) - (xG (i + T) : Int) - (T : Int))) +
          sumRange k (fun i => (xG (i + T) : Int) - (xG i : Int))) := by omega
      have hm := Int.mul_lt_mul_of_pos_left hlt hcw_pos
      omega

end PeaceableQueens
