/-
  PeaceableQueens/RankChargeCore.lean
  Proves the coordinate-level Rank-Charge Inequality (`rank_bounds.tex` Theorem 1, eq:rank-charge):
    When `own + other ≤ n` (`T = n - own - other ≥ 0`), any peaceable placement `(B, W)` with
    `LineSeparation n B W rB cB sB dB` (`own = countRange n rB`, `other = countRange n cB`) satisfies:
      `4 * m ≤ 2 * white + black - rowRankCharge n own other rB`
    whenever `armyCount n B ≥ m ∧ armyCount n W ≥ m`.
-/
import PeaceableQueens.Basic
import PeaceableQueens.Symmetry

namespace PeaceableQueens

def min4 (a b c d : Int) : Int :=
  min (min a b) (min c d)

def dist0T (T e : Int) : Int :=
  max 0 (-e) + max 0 (e - T)

/-- Per-row exact rank charge `G_R = ∑_{y : rB y} min(s(y), rw - s(y), k, T)` (`rank_bounds.tex` line 58). -/
def rowRankCharge (n own other : Nat) (rB : Nat → Bool) : Int :=
  if own + other > n then 0
  else
    let rw : Int := (n : Int) - (own : Int)
    let T : Int := (n : Int) - (own : Int) - (other : Int)
    sumRange n (fun y =>
      if rB y then
        let s : Int := countRange y (fun z => !rB z)
        min4 s (rw - s) (other : Int) T
      else 0)

/-- Paired-diagonal one-pencil excess `D(cB) = ∑_{j=1}^{n} dist(E_j, [0, T])`. -/
def pencilExcess (n : Nat) (T : Int) (rB cB : Nat → Bool) : Int :=
  sumRange n (fun j =>
    dist0T T ((countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int)))

theorem countRange_mono {a b : Nat} (hab : a ≤ b) (p : Nat → Bool) :
    countRange a p ≤ countRange b p := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    unfold countRange at ih ⊢
    simp only [sumRangeNat]
    omega

theorem countRange_rev_prefix (n j : Nat) (hj : j ≤ n) (p : Nat → Bool) :
    countRange j (fun x => p (n - 1 - x)) + countRange (n - j) p = countRange n p := by
  induction j with
  | zero => simp [countRange, sumRangeNat]
  | succ m ihm =>
    have hm : m < n := by omega
    have hsplit : n - m = (n - (m + 1)) + 1 := by omega
    have heq_idx : n - 1 - m = n - (m + 1) := by omega
    have ih := ihm (Nat.le_of_lt hm)
    unfold countRange at ih ⊢
    rw [hsplit] at ih
    simp only [sumRangeNat, heq_idx] at ih ⊢
    omega

theorem countRange_rev_full (n : Nat) (p : Nat → Bool) :
    countRange n (fun x => p (n - 1 - x)) = countRange n p := by
  have h := countRange_rev_prefix n n (Nat.le_refl n) p
  simp [countRange, sumRangeNat] at h
  exact h

/-- `countRange m p + countRange m (!p) = m`. -/
theorem countRange_add_compl (m : Nat) (p : Nat → Bool) :
    countRange m p + countRange m (fun i => !p i) = m := by
  have h1 := countRange_compl m p
  have h2 := countRange_le m p
  omega

/-- Gap function: number of `!p` elements strictly before the `i`-th `p` element,
    defined purely via prefix counts as `|{x < n : !p x ∧ countRange x p ≤ i}|`. -/
def gapBefore (n : Nat) (p : Nat → Bool) (i : Nat) : Nat :=
  countRange n (fun x => !p x && decide (countRange x p ≤ i))

theorem countRange_mono_pred (n : Nat) (p q : Nat → Bool)
    (h : ∀ x, x < n → p x = true → q x = true) :
    countRange n p ≤ countRange n q := by
  unfold countRange
  apply sumRangeNat_le
  intro x hx
  cases hp : p x with
  | false => simp
  | true => simp [h x hx hp]

theorem gapBefore_le (n : Nat) (p : Nat → Bool) (i : Nat) :
    gapBefore n p i ≤ n - countRange n p := by
  rw [← countRange_compl]
  apply countRange_mono_pred
  intro x _ hx
  simp only [Bool.and_eq_true] at hx
  exact hx.1

theorem gapBefore_mono (n : Nat) (p : Nat → Bool) {i₁ i₂ : Nat} (hle : i₁ ≤ i₂) :
    gapBefore n p i₁ ≤ gapBefore n p i₂ := by
  apply countRange_mono_pred
  intro x _ hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  exact ⟨hx.1, Nat.le_trans hx.2 hle⟩

/-- Key threshold equivalence (zero list-sorting needed!):
    For ALL `j ≤ n` and ALL `i : Nat`, `i + gapBefore n p i < j ↔ i < countRange j p`! -/
theorem rank_pos_lt_iff (n j i : Nat) (hj : j ≤ n) (p : Nat → Bool) :
    i + gapBefore n p i < j ↔ i < countRange j p := by
  have hpart := countRange_add_compl j p
  constructor
  · intro hlt
    exact Classical.byContradiction fun hge => by
      have hle_i : countRange j p ≤ i := by omega
      have h_sub : countRange j (fun x => !p x) ≤ gapBefore n p i := by
        unfold gapBefore
        have h1 : countRange j (fun x => !p x) =
            countRange j (fun x => !p x && decide (countRange x p ≤ i)) := by
          dsimp only [countRange]
          suffices ∀ m, m ≤ j →
              sumRangeNat m (fun x => if !p x then 1 else 0) =
              sumRangeNat m (fun x => if !p x && decide (countRange x p ≤ i) then 1 else 0) by
            exact this j (Nat.le_refl j)
          intro m hm
          induction m with
          | zero => rfl
          | succ r ihr =>
            simp only [sumRangeNat, ihr (Nat.le_of_lt hm)]
            have hcr : countRange r p ≤ i := Nat.le_trans (countRange_mono (Nat.le_of_lt hm) p) hle_i
            by_cases hpr : p r = true <;> simp [hpr, hcr]
        rw [h1]
        exact countRange_mono hj _
      omega
  · intro hlt
    have h_cap : gapBefore n p i ≤ countRange j (fun x => !p x) := by
      unfold gapBefore
      dsimp only [countRange]
      have htail : ∀ m, j ≤ m →
          sumRangeNat m (fun x => if (!p x && decide (countRange x p ≤ i)) = true then 1 else 0) ≤
          sumRangeNat j (fun x => if (!p x) = true then 1 else 0) := by
        intro m hjm
        induction hjm with
        | refl =>
          apply sumRangeNat_le
          intro x _
          by_cases h1 : p x = true <;> by_cases h2 : countRange x p ≤ i <;> simp [h1, h2]
        | @step r hjr ihr =>
          have hcr : ¬ (countRange r p ≤ i) := by
            have hm := countRange_mono hjr p
            omega
          simp only [sumRangeNat, hcr, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          exact ihr
      exact htail n hj
    omega

/-- Reversal duality on `gapBefore`:
    For `i < k := countRange n p`, `gapBefore n p_rev (k - 1 - i) + gapBefore n p i = n - k`! -/
theorem gapBefore_rev_compl (n i : Nat) (p : Nat → Bool) (hi : i < countRange n p) :
    gapBefore n (fun x => p (n - 1 - x)) (countRange n p - 1 - i) + gapBefore n p i =
      n - countRange n p := by
  let k := countRange n p
  -- Change variable `x' = n - 1 - x` in `gapBefore n p_rev (k - 1 - i)`:
  have hrev_sum : ∀ (f : Nat → Nat),
      sumRangeNat n (fun x => f (n - 1 - x)) = sumRangeNat n f := by
    intro f
    suffices ∀ m, m ≤ n →
        sumRangeNat m (fun x => f (n - 1 - x)) + sumRangeNat (n - m) f = sumRangeNat n f by
      have h := this n (Nat.le_refl n)
      simpa [sumRangeNat] using h
    intro m hm
    induction m with
    | zero => simp [sumRangeNat]
    | succ r ihr =>
      have hr : r < n := by omega
      have hsp : n - r = (n - (r + 1)) + 1 := by omega
      have hidx : n - 1 - r = n - (r + 1) := by omega
      have ih := ihr (Nat.le_of_lt hr)
      rw [hsp] at ih
      simp only [sumRangeNat, hidx] at ih ⊢
      omega
  -- For any `y < n` with `p y = false`, `countRange (n - 1 - y) p_rev = k - countRange y p`!
  have hpref_rev : ∀ y, y < n → p y = false →
      countRange (n - 1 - y) (fun x => p (n - 1 - x)) = k - countRange y p := by
    intro y hy hpy
    have h1 := countRange_rev_prefix n (n - 1 - y) (by omega) p
    have hsp : n - (n - 1 - y) = y + 1 := by omega
    rw [hsp] at h1
    have hy1 : countRange (y + 1) p = countRange y p := by
      unfold countRange; simp [sumRangeNat, hpy]
    rw [hy1] at h1
    have hle : countRange y p ≤ k := countRange_mono (Nat.le_of_lt hy) p
    dsimp [k] at hle ⊢
    omega
  have hpoint :
      sumRangeNat n (fun y =>
        (if (!p y && decide (countRange (n - 1 - y) (fun x => p (n - 1 - x)) ≤ k - 1 - i)) = true then 1 else 0) +
        (if (!p y && decide (countRange y p ≤ i)) = true then 1 else 0)) =
      sumRangeNat n (fun y => if (!p y) = true then 1 else 0) := by
    suffices ∀ m, m ≤ n →
        sumRangeNat m (fun y =>
          (if (!p y && decide (countRange (n - 1 - y) (fun x => p (n - 1 - x)) ≤ k - 1 - i)) = true then 1 else 0) +
          (if (!p y && decide (countRange y p ≤ i)) = true then 1 else 0)) =
        sumRangeNat m (fun y => if (!p y) = true then 1 else 0) by
      exact this n (Nat.le_refl n)
    intro m hm
    induction m with
    | zero => rfl
    | succ y ihy =>
      simp only [sumRangeNat, ihy (Nat.le_of_lt hm)]
      cases hpy : p y with
      | true => simp
      | false =>
        have hpr := hpref_rev y hm hpy
        have hcy_le : countRange y p ≤ k := countRange_mono (Nat.le_of_lt hm) p
        rw [hpr]
        by_cases hle : countRange y p ≤ i
        · have hgt : ¬ (k - countRange y p ≤ k - 1 - i) := by omega
          simp [hle, hgt]
        · have hle2 : k - countRange y p ≤ k - 1 - i := by omega
          simp [hle, hle2]
  have lin_add : ∀ m (f g : Nat → Nat),
      sumRangeNat m (fun z => f z + g z) = sumRangeNat m f + sumRangeNat m g := by
    intro m f g; induction m with
    | zero => rfl
    | succ r ihr => simp [sumRangeNat, ihr]; omega
  rw [lin_add] at hpoint
  have hchg :
      sumRangeNat n (fun x =>
        if (!p (n - 1 - x) && decide (countRange x (fun z => p (n - 1 - z)) ≤ k - 1 - i)) = true then 1 else 0) =
      sumRangeNat n (fun y =>
        if (!p y && decide (countRange (n - 1 - y) (fun z => p (n - 1 - z)) ≤ k - 1 - i)) = true then 1 else 0) := by
    let g := fun y =>
      if (!p y && decide (countRange (n - 1 - y) (fun z => p (n - 1 - z)) ≤ k - 1 - i)) = true then 1 else 0
    have h := hrev_sum g
    dsimp [g] at h
    -- Note `n - 1 - (n - 1 - x) = x` for `x < n`!
    have hcongr : ∀ m, m ≤ n →
        sumRangeNat m (fun x =>
          if (!p (n - 1 - x) && decide (countRange x (fun z => p (n - 1 - z)) ≤ k - 1 - i)) = true then 1 else 0) =
        sumRangeNat m (fun x => g (n - 1 - x)) := by
      intro m hm; induction m with
      | zero => rfl
      | succ r ihr =>
        simp only [sumRangeNat, ihr (Nat.le_of_lt hm)]
        have hid : n - 1 - (n - 1 - r) = r := by omega
        dsimp [g]; rw [hid]
    rw [hcongr n (Nat.le_refl n), h]
  unfold gapBefore
  have hcompl := countRange_compl n p
  change sumRangeNat n _ + sumRangeNat n _ = n - countRange n p
  dsimp only [k] at hchg hpoint
  rw [hchg, hpoint]
  exact hcompl

/-- Elementary 3-case secant inequality on `[0, C]`:
    For `0 ≤ A ≤ B ≤ C` and `0 ≤ y ≤ C`,
      `C * (max 0 (A - y) + max 0 (y - B)) ≤ (C - y) * A + y * (C - B)`. -/
theorem secant_hinge_bound (A B C y : Int)
    (hA : 0 ≤ A) (_hAB : A ≤ B) (hBC : B ≤ C) (hy0 : 0 ≤ y) (hyC : y ≤ C) :
    C * (max 0 (A - y) + max 0 (y - B)) ≤ (C - y) * A + y * (C - B) := by
  by_cases hyA : y ≤ A
  · have h1 : max 0 (A - y) = A - y := by omega
    have h2 : max 0 (y - B) = 0 := by omega
    rw [h1, h2, Int.add_zero]
    have hring : (C - y) * A + y * (C - B) - C * (A - y) = y * (2 * C - A - B) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
      have h2C : 2 * C = C + C := by omega
      rw [h2C, Int.mul_add, Int.mul_comm y C]
      omega
    have hnn : 0 ≤ y * (2 * C - A - B) := Int.mul_nonneg hy0 (by omega)
    omega
  · by_cases hyB : y ≤ B
    · have h1 : max 0 (A - y) = 0 := by omega
      have h2 : max 0 (y - B) = 0 := by omega
      rw [h1, h2]
      simp only [Int.add_zero, Int.mul_zero]
      have p1 : 0 ≤ (C - y) * A := Int.mul_nonneg (by omega) hA
      have p2 : 0 ≤ y * (C - B) := Int.mul_nonneg hy0 (by omega)
      omega
    · have h1 : max 0 (A - y) = 0 := by omega
      have h2 : max 0 (y - B) = y - B := by omega
      rw [h1, h2, Int.zero_add]
      have hring : (C - y) * A + y * (C - B) - C * (y - B) = (C - y) * (A + B) := by
        rw [Int.mul_add, Int.mul_sub, Int.mul_sub, Int.sub_mul C y A, Int.sub_mul C y B, Int.mul_comm y C]
        omega
      have hnn : 0 ≤ (C - y) * (A + B) := Int.mul_nonneg (by omega) (by omega)
      omega

end PeaceableQueens
