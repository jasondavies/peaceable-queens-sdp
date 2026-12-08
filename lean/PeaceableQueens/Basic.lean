/-
  PeaceableQueens/Basic.lean
  Coordinate-level definition of equal-army peaceable queens on {0..n-1}^2,
  finite summation helpers, line-separation witness extraction, and area bounds.
  Zero external axioms; pure Lean 4.34.0 core.
-/

namespace PeaceableQueens

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `Nat`. -/
def sumRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumRangeNat n f + f n

/-- Count of `i ∈ [0, n)` with `p i = true`. -/
def countRange (n : Nat) (p : Nat → Bool) : Nat :=
  sumRangeNat n (fun i => if p i then 1 else 0)

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` in `Int`. -/
def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRangeNat_le (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i ≤ g i) :
    sumRangeNat n f ≤ sumRangeNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumRangeNat]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRangeNat_const (n c : Nat) :
    sumRangeNat n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ k ih =>
    simp [sumRangeNat, ih, Nat.add_mul]

theorem sumRangeNat_mul_right (n c : Nat) (f : Nat → Nat) :
    sumRangeNat n (fun i => f i * c) = sumRangeNat n f * c := by
  induction n with
  | zero => simp [sumRangeNat]
  | succ k ih => simp [sumRangeNat, ih, Nat.add_mul]

theorem countRange_le (n : Nat) (p : Nat → Bool) :
    countRange n p ≤ n := by
  unfold countRange
  have h : sumRangeNat n (fun i => if p i then 1 else 0) ≤ sumRangeNat n (fun _ => 1) := by
    apply sumRangeNat_le
    intro i _
    cases p i <;> simp
  rw [sumRangeNat_const] at h
  omega

theorem countRange_compl (n : Nat) (p : Nat → Bool) :
    countRange n (fun i => !p i) = n - countRange n p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hle := countRange_le k p
    unfold countRange at hle ih ⊢
    dsimp only [sumRangeNat]
    rw [ih]
    by_cases hk : p k = true <;> simp [hk] <;> omega

theorem sumRange_le (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i ≤ g i) :
    sumRange n f ≤ sumRange n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumRange]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp [sumRange, ih]; omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i - g i) = sumRange n f - sumRange n g := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => simp [sumRange, ih]; omega

theorem sumRange_const (n : Nat) (c : Int) :
    sumRange n (fun _ => c) = (n : Int) * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp [sumRange, ih, Int.add_mul]

theorem sumRangeNat_toInt (n : Nat) (f : Nat → Nat) :
    (sumRangeNat n f : Int) = sumRange n (fun i => (f i : Int)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [sumRangeNat, sumRange, ih]

/-- Total queens of army `P` on `{0..n-1} × {0..n-1}`. -/
def armyCount (n : Nat) (P : Nat → Nat → Bool) : Nat :=
  sumRangeNat n (fun y => countRange n (fun x => P x y))

/-- Coordinate-level peaceable queens predicate on `{0..n-1} × {0..n-1}`:
    no Black queen and White queen share a row, column, sum diagonal, or difference diagonal. -/
structure IsPeaceable (n : Nat) (B W : Nat → Nat → Bool) : Prop where
  b_in_bounds : ∀ x y, B x y = true → x < n ∧ y < n
  w_in_bounds : ∀ x y, W x y = true → x < n ∧ y < n
  no_row_attack : ∀ x₁ y₁ x₂ y₂, B x₁ y₁ = true → W x₂ y₂ = true → y₁ ≠ y₂
  no_col_attack : ∀ x₁ y₁ x₂ y₂, B x₁ y₁ = true → W x₂ y₂ = true → x₁ ≠ x₂
  no_sum_attack : ∀ x₁ y₁ x₂ y₂, B x₁ y₁ = true → W x₂ y₂ = true → x₁ + y₁ ≠ x₂ + y₂
  no_diff_attack : ∀ x₁ y₁ x₂ y₂, B x₁ y₁ = true → W x₂ y₂ = true →
    (x₁ : Int) - (y₁ : Int) ≠ (x₂ : Int) - (y₂ : Int)

/-- Binary line-coloring witness separating `B` (all `true` lines) from `W` (all `false` lines). -/
structure LineSeparation (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) : Prop where
  b_sep : ∀ x y, x < n → y < n → B x y = true →
    rB y = true ∧ cB x = true ∧ sB (x + y) = true ∧ dB (y + (n - 1) - x) = true
  w_sep : ∀ x y, x < n → y < n → W x y = true →
    rB y = false ∧ cB x = false ∧ sB (x + y) = false ∧ dB (y + (n - 1) - x) = false

/-- Boolean existential scan over `[0, n)`. -/
def anyRange : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, p => anyRange n p || p n

theorem anyRange_eq_true_iff (n : Nat) (p : Nat → Bool) :
    anyRange n p = true ↔ ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero =>
    simp [anyRange]
  | succ k ih =>
    simp only [anyRange, Bool.or_eq_true, ih]
    constructor
    · intro h
      cases h with
      | inl hk =>
        rcases hk with ⟨i, hi, hp⟩
        exact ⟨i, Nat.lt_succ_of_lt hi, hp⟩
      | inr hlast =>
        exact ⟨k, Nat.lt_succ_self k, hlast⟩
    · rintro ⟨i, hi, hp⟩
      by_cases hik : i < k
      · exact Or.inl ⟨i, hik, hp⟩
      · have heq : i = k := by omega
        subst heq
        exact Or.inr hp

theorem anyRange_eq_false_iff (n : Nat) (p : Nat → Bool) :
    anyRange n p = false ↔ ∀ i, i < n → p i = false := by
  induction n with
  | zero => simp [anyRange]
  | succ k ih =>
    simp only [anyRange, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i < k
      · exact h1 i hik
      · have heq : i = k := by omega
        subst heq
        exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

/-- Every valid peaceable placement induces binary row, column, sum, and difference line labelings. -/
theorem peaceable_implies_line_separation (n : Nat) (hn : 0 < n) (B W : Nat → Nat → Bool)
    (hp : IsPeaceable n B W) :
    ∃ rB cB sB dB, LineSeparation n B W rB cB sB dB := by
  let rB := fun y => anyRange n (fun x => B x y)
  let cB := fun x => anyRange n (fun y => B x y)
  let sB := fun s => anyRange n (fun y => anyRange n (fun x => B x y && decide (x + y = s)))
  let dB := fun d => anyRange n (fun y => anyRange n (fun x => B x y && decide (y + (n - 1) - x = d)))
  refine ⟨rB, cB, sB, dB, ?_, ?_⟩
  · intro x y hx hy hB
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (anyRange_eq_true_iff n _).2 ⟨x, hx, hB⟩
    · exact (anyRange_eq_true_iff n _).2 ⟨y, hy, hB⟩
    · apply (anyRange_eq_true_iff n _).2
      refine ⟨y, hy, (anyRange_eq_true_iff n _).2 ⟨x, hx, ?_⟩⟩
      simp [hB]
    · apply (anyRange_eq_true_iff n _).2
      refine ⟨y, hy, (anyRange_eq_true_iff n _).2 ⟨x, hx, ?_⟩⟩
      simp [hB]
  · intro x y hx hy hW
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply (anyRange_eq_false_iff n _).2
      intro x₁ hx₁
      cases hBx : B x₁ y with
      | false => rfl
      | true => exact False.elim (hp.no_row_attack x₁ y x y hBx hW rfl)
    · apply (anyRange_eq_false_iff n _).2
      intro y₁ hy₁
      cases hBy : B x y₁ with
      | false => rfl
      | true => exact False.elim (hp.no_col_attack x y₁ x y hBy hW rfl)
    · apply (anyRange_eq_false_iff n _).2
      intro y₁ hy₁
      apply (anyRange_eq_false_iff n _).2
      intro x₁ hx₁
      cases hBxy : B x₁ y₁ with
      | false => simp
      | true =>
        simp only [Bool.true_and, decide_eq_false_iff_not]
        exact hp.no_sum_attack x₁ y₁ x y hBxy hW
    · apply (anyRange_eq_false_iff n _).2
      intro y₁ hy₁
      apply (anyRange_eq_false_iff n _).2
      intro x₁ hx₁
      cases hBxy : B x₁ y₁ with
      | false => simp
      | true =>
        simp only [Bool.true_and, decide_eq_false_iff_not]
        intro hd
        apply hp.no_diff_attack x₁ y₁ x y hBxy hW
        omega

/-- Fundamental area bound on Black queens from separated row/column colorings. -/
theorem armyCount_black_le_area (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB) :
    armyCount n B ≤ countRange n rB * countRange n cB := by
  unfold armyCount
  have hrow : ∀ y, y < n →
      countRange n (fun x => B x y) ≤ (if rB y then 1 else 0) * countRange n cB := by
    intro y hy
    cases hr : rB y with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
      apply Nat.le_of_eq
      unfold countRange
      suffices ∀ m, m ≤ n → sumRangeNat m (fun x => if B x y then 1 else 0) = 0 by
        exact this n (Nat.le_refl n)
      intro m hm
      induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRangeNat, ih (Nat.le_of_lt hm)]
        cases hBk : B k y with
        | false => rfl
        | true =>
          have ⟨hb, _, _, _⟩ := hsep.b_sep k y hm hy hBk
          rw [hr] at hb; contradiction
    | true =>
      simp only [↓reduceIte, Nat.one_mul]
      apply sumRangeNat_le
      intro x hx
      cases hBx : B x y with
      | false => simp [hBx]
      | true =>
        have ⟨_, hc, _, _⟩ := hsep.b_sep x y hx hy hBx
        simp [hBx, hc]
  have hsum := sumRangeNat_le n _ _ hrow
  have hmul := sumRangeNat_mul_right n (countRange n cB) (fun y => if rB y then 1 else 0)
  exact Nat.le_trans hsum (Nat.le_of_eq hmul)

/-- Fundamental area bound on White queens from separated row/column colorings. -/
theorem armyCount_white_le_area (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB) :
    armyCount n W ≤ (n - countRange n rB) * (n - countRange n cB) := by
  have hswap : LineSeparation n W B (fun y => !rB y) (fun x => !cB x)
      (fun s => !sB s) (fun d => !dB d) := by
    refine ⟨?_, ?_⟩
    · intro x y hx hy hW
      have ⟨h1, h2, h3, h4⟩ := hsep.w_sep x y hx hy hW
      simp [h1, h2, h3, h4]
    · intro x y hx hy hB
      have ⟨h1, h2, h3, h4⟩ := hsep.b_sep x y hx hy hB
      simp [h1, h2, h3, h4]
  have h := armyCount_black_le_area n W B _ _ _ _ hswap
  rw [countRange_compl, countRange_compl] at h
  exact h

/-- Executable area exclusion check matching `black < target || white < target`. -/
def areaExcludes (n r c target : Nat) : Bool :=
  decide (r * c < target ∨ (n - r) * (n - c) < target)

theorem areaExcludes_sound (n target : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB)
    (h_ex : areaExcludes n (countRange n rB) (countRange n cB) target = true) :
    ¬ (armyCount n B ≥ target ∧ armyCount n W ≥ target) := by
  unfold areaExcludes at h_ex
  rw [decide_eq_true_eq] at h_ex
  have hb := armyCount_black_le_area n B W rB cB sB dB hsep
  have hw := armyCount_white_le_area n B W rB cB sB dB hsep
  omega

end PeaceableQueens
