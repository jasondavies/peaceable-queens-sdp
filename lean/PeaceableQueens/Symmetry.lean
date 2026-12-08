/-
  PeaceableQueens/Symmetry.lean
  Formalizes D_4 × Z_2 canonical (r, c) reduction (0 ≤ r ≤ c ∧ r + c ≤ n, plus r1 ≤ c1 on r = c)
  and disjoint partition / bitmask split soundness.
-/
import PeaceableQueens.Basic

namespace PeaceableQueens

/-- Helper: summing over transposed coordinates swaps summation order. -/
theorem sumRangeNat_comm (n m : Nat) (f : Nat → Nat → Nat) :
    sumRangeNat n (fun y => sumRangeNat m (fun x => f x y)) =
    sumRangeNat m (fun x => sumRangeNat n (fun y => f x y)) := by
  induction n with
  | zero =>
    suffices sumRangeNat m (fun _ => 0) = 0 by simpa [sumRangeNat] using this.symm
    have h := sumRangeNat_const m 0
    omega
  | succ k ih =>
    simp only [sumRangeNat, ih]
    clear ih
    induction m with
    | zero => simp [sumRangeNat]
    | succ j ihj =>
      simp only [sumRangeNat] at ihj ⊢
      omega

theorem armyCount_transpose (n : Nat) (P : Nat → Nat → Bool) :
    armyCount n (fun x y => P y x) = armyCount n P := by
  unfold armyCount countRange
  exact sumRangeNat_comm n n (fun x y => if P y x then 1 else 0)

theorem lineSeparation_transpose (n : Nat) (hn : 0 < n) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB) :
    LineSeparation n (fun x y => B y x) (fun x y => W y x)
      cB rB sB (fun d => dB (2 * (n - 1) - d)) := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy hB
    have ⟨hr, hc, hs, hd⟩ := hsep.b_sep y x hy hx hB
    have hsum : y + x = x + y := by omega
    have hdif : 2 * (n - 1) - (y + (n - 1) - x) = x + (n - 1) - y := by omega
    rw [hsum] at hs
    refine ⟨hc, hr, hs, ?_⟩
    rw [hdif]; exact hd
  · intro x y hx hy hW
    have ⟨hr, hc, hs, hd⟩ := hsep.w_sep y x hy hx hW
    have hsum : y + x = x + y := by omega
    have hdif : 2 * (n - 1) - (y + (n - 1) - x) = x + (n - 1) - y := by omega
    rw [hsum] at hs
    refine ⟨hc, hr, hs, ?_⟩
    rw [hdif]; exact hd

theorem lineSeparation_swapColors (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB) :
    LineSeparation n W B (fun y => !rB y) (fun x => !cB x)
      (fun s => !sB s) (fun d => !dB d) := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy hW
    have ⟨h1, h2, h3, h4⟩ := hsep.w_sep x y hx hy hW
    simp [h1, h2, h3, h4]
  · intro x y hx hy hB
    have ⟨h1, h2, h3, h4⟩ := hsep.b_sep x y hx hy hB
    simp [h1, h2, h3, h4]

/-- Canonical `(r, c)` predicate: `r ≤ c ∧ r + c ≤ n`. -/
def IsCanonicalSupport (n r c : Nat) : Prop :=
  r ≤ c ∧ r + c ≤ n

/-- Master Symmetry Reduction Theorem:
    Every peaceable placement of size `≥ target` on `{0..n-1}^2` maps (via color-exchange and/or
    board transpose) to a line-separated placement of size `≥ target` whose `(r, c)` support counts
    lie in the canonical triangle `0 ≤ r ≤ c ∧ r + c ≤ n`, and furthermore when `r = c` satisfies
    `countRange h rB ≤ countRange h cB` for any prefix split `h` (e.g. `h = 24`, i.e., `r1 ≤ c1`). -/
theorem exists_canonical_line_separation (n h target : Nat) (hn : 0 < n)
    (B W : Nat → Nat → Bool) (hp : IsPeaceable n B W)
    (hB : armyCount n B ≥ target) (hW : armyCount n W ≥ target) :
    ∃ B' W' rB cB sB dB,
      LineSeparation n B' W' rB cB sB dB ∧
      armyCount n B' ≥ target ∧
      armyCount n W' ≥ target ∧
      IsCanonicalSupport n (countRange n rB) (countRange n cB) ∧
      (countRange n rB = countRange n cB → countRange h rB ≤ countRange h cB) := by
  rcases peaceable_implies_line_separation n hn B W hp with ⟨rB₀, cB₀, sB₀, dB₀, hsep₀⟩
  -- Step 1: Enforce `r + c ≤ n` via color exchange if `r + c > n`
  have step1 : ∃ B₁ W₁ rB₁ cB₁ sB₁ dB₁,
      LineSeparation n B₁ W₁ rB₁ cB₁ sB₁ dB₁ ∧
      armyCount n B₁ ≥ target ∧ armyCount n W₁ ≥ target ∧
      countRange n rB₁ + countRange n cB₁ ≤ n := by
    by_cases hsum : countRange n rB₀ + countRange n cB₀ ≤ n
    · exact ⟨B, W, rB₀, cB₀, sB₀, dB₀, hsep₀, hB, hW, hsum⟩
    · refine ⟨W, B, (fun y => !rB₀ y), (fun x => !cB₀ x), (fun s => !sB₀ s), (fun d => !dB₀ d),
        lineSeparation_swapColors n B W rB₀ cB₀ sB₀ dB₀ hsep₀, hW, hB, ?_⟩
      have hr := countRange_le n rB₀
      have hc := countRange_le n cB₀
      rw [countRange_compl, countRange_compl]
      omega
  rcases step1 with ⟨B₁, W₁, rB₁, cB₁, sB₁, dB₁, hsep₁, hB₁, hW₁, hsum₁⟩
  -- Step 2: Enforce `r ≤ c` (and `r1 ≤ c1` on tie `r = c`) via transpose if needed
  by_cases hord : countRange n rB₁ < countRange n cB₁ ∨
      (countRange n rB₁ = countRange n cB₁ ∧ countRange h rB₁ ≤ countRange h cB₁)
  · refine ⟨B₁, W₁, rB₁, cB₁, sB₁, dB₁, hsep₁, hB₁, hW₁, ⟨by omega, hsum₁⟩, by omega⟩
  · refine ⟨(fun x y => B₁ y x), (fun x y => W₁ y x), cB₁, rB₁, sB₁, (fun d => dB₁ (2 * (n - 1) - d)),
      lineSeparation_transpose n hn B₁ W₁ rB₁ cB₁ sB₁ dB₁ hsep₁,
      by rw [armyCount_transpose]; exact hB₁,
      by rw [armyCount_transpose]; exact hW₁,
      ⟨by omega, by omega⟩,
      by omega⟩

/-- Sub-shard modulo partition soundness: for any `n_sub > 0` and linear index `idx4`,
    there exists a unique `sub_id < n_sub` (`idx4 % n_sub`) owning `idx4`. -/
theorem subshard_covers_all (idx4 n_sub : Nat) (hpos : 0 < n_sub) :
    ∃ sub_id, sub_id < n_sub ∧ idx4 % n_sub = sub_id :=
  ⟨idx4 % n_sub, Nat.mod_lt idx4 hpos, rfl⟩

/-- Bitmask dichotomy soundness (`Path 2` / `exclude_mask8` exact bitmask split):
    if `mask = m1 ||| m2` and `single` is a bit selected from `mask` (`(single &&& mask) != 0`),
    then `single` survives in `m1` or in `m2` — zero words are lost! -/
theorem bitmask_split_covers (mask m1 m2 single : UInt64)
    (hpart : mask = m1 ||| m2) (hsel : (single &&& mask) != 0) :
    (single &&& m1) != 0 ∨ (single &&& m2) != 0 := by
  subst hpart
  by_cases h1 : (single &&& m1) != 0
  · exact Or.inl h1
  · apply Or.inr
    simp only [bne_iff_ne, ne_eq, Classical.not_not] at h1 hsel ⊢
    intro h2
    apply hsel
    apply UInt64.eq_of_toBitVec_eq
    have hb1 := congrArg UInt64.toBitVec h1
    have hb2 := congrArg UInt64.toBitVec h2
    simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, UInt64.toBitVec_ofNat] at hb1 hb2 ⊢
    rw [BitVec.and_or_distrib_left, hb1, hb2]
    rfl

end PeaceableQueens
