/-
  PeaceableQueens/Certificate.lean
  Formalizes the 16-state primal LP certificate (`audit_and_contract_batch_rect` +
  `Cert::eval_capped` in `campaign49_engine.cpp:923-975`), including:
    1. 16-state pointwise dominance + `|f| ≤ aSD` flow cancellation on `{-1, +1}^4`,
    2. Discrete Abel summation-by-parts (`F(w)` prefix-TV bound),
    3. `O(k)` sorted greedy knapsack soundness (`cap_r`, `cap_c` in Path-2 `MaskState`).
-/
import PeaceableQueens.Basic

namespace PeaceableQueens

/-- Map `Bool` line color (`true` = Black `-1`, `false` = White `+1`) to `{-1, +1} ⊂ Int`,
    matching `W16 = (+1,+1,+1,+1)` and `B16 = (-1,-1,-1,-1)` in `campaign49_driver.py:61-64`. -/
def pm1 (isBlack : Bool) : Int :=
  if isBlack then -1 else 1

/-- The 11-term polynomial `M16_11 · u` at `(R, C, S, D) ∈ {-1, +1}^4`. -/
def poly11 (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 aSD R C S D : Int) : Int :=
  u0 + u1 * R + u2 * C + u3 * R * C +
  u4 * S + u5 * R * S + u6 * C * S +
  u7 * D + u8 * R * D + u9 * C * D +
  aSD * S * D

/-- Target occupancy score `p * W + (scale - p) * B` at `(rB, cB, sB, dB)`. -/
def cellTarget (p scale : Int) (rB cB sB dB : Bool) : Int :=
  (if !rB && !cB && !sB && !dB then p else 0) +
  (if rB && cB && sB && dB then scale - p else 0)

/-- Core 4-case flow-cancellation lemma on `(S, D) ∈ {-1, +1}^2`:
    Whenever `0 ≤ aSD` and `-aSD ≤ f ≤ aSD` (`|f| ≤ aSD`),
      `aSD * S * D ≤ aSD - f * S + f * D`
    so replacing `aSD * S * D` by `aSD` in `c0` and subtracting/adding `f` on sum/diff diagonals
    is unconditionally an upper bound at every cell! -/
theorem flow_cancel_pm1 (aSD f : Int) (sB dB : Bool)
    (_ha : 0 ≤ aSD) (hf_lo : -aSD ≤ f) (hf_hi : f ≤ aSD) :
    aSD * pm1 sB * pm1 dB ≤ aSD - f * pm1 sB + f * pm1 dB := by
  cases sB <;> cases dB <;> simp [pm1] <;> omega

/-- Signed diagonal upper bound: `S * L_S ≤ |L_S|` for `S ∈ {-1, +1}`. -/
theorem pm1_mul_le_abs (b : Bool) (L : Int) :
    pm1 b * L ≤ Int.natAbs L := by
  cases b <;> simp [pm1] <;> omega

/-- 16-State Pointwise Certificate Dominance Theorem:
    If `slack_def` dominates `cellTarget - poly11` on all 16 Boolean states `(rB, cB, sB, dB)`
    and `0 ≤ aSD`, `-aSD ≤ f ≤ aSD`, then for EVERY state `(rB, cB, sB, dB)`:
      `cellTarget ≤ (u0 + aSD + slack_def) + u1*R + u2*C + u3*R*C`
      `             + S * (u4 - f + u5*R + u6*C) + D * (u7 + f + u8*R + u9*C)`. -/
theorem pointwise_16state_sound
    (p scale u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 aSD f slack_def : Int)
    (ha : 0 ≤ aSD) (hf_lo : -aSD ≤ f) (hf_hi : f ≤ aSD)
    (hdom : ∀ rB cB sB dB : Bool,
      cellTarget p scale rB cB sB dB -
        poly11 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 aSD (pm1 rB) (pm1 cB) (pm1 sB) (pm1 dB) ≤ slack_def) :
    ∀ rB cB sB dB : Bool,
      let R := pm1 rB; let C := pm1 cB; let S := pm1 sB; let D := pm1 dB
      cellTarget p scale rB cB sB dB ≤
        (u0 + aSD + slack_def) + u1 * R + u2 * C + u3 * R * C +
        S * (u4 - f + u5 * R + u6 * C) +
        D * (u7 + f + u8 * R + u9 * C) := by
  intro rB cB sB dB
  have hd := hdom rB cB sB dB
  have hfc := flow_cancel_pm1 aSD f sB dB ha hf_lo hf_hi
  unfold poly11 at hd
  dsimp only
  have hring :
      pm1 sB * (u4 - f + u5 * pm1 rB + u6 * pm1 cB) +
      pm1 dB * (u7 + f + u8 * pm1 rB + u9 * pm1 cB) =
      u4 * pm1 sB + u5 * pm1 rB * pm1 sB + u6 * pm1 cB * pm1 sB +
      u7 * pm1 dB + u8 * pm1 rB * pm1 dB + u9 * pm1 cB * pm1 dB -
      f * pm1 sB + f * pm1 dB := by
    cases rB <;> cases cB <;> cases sB <;> cases dB <;> simp [pm1] <;> omega
  omega

/-- Prefix sum `δ 0 + ... + δ (t - 1)`. -/
def prefSum (t : Nat) (δ : Nat → Int) : Int :=
  sumRange t δ

/-- Discrete Summation-by-Parts (Abel Identity):
    For any `h ≥ 1`, `δ : Nat → Int`, and `g : Nat → Int`:
      `∑_{a < h} δ_a * g_a = ∑_{t < h - 1} prefSum (t + 1) δ * (g t - g (t + 1)) + prefSum h δ * g (h - 1)`.
    In particular, when `δ` has zero mean (`prefSum h δ = 0`, as holds for `δ_a = r_a - r̄` on every block),
    the boundary term `prefSum h δ * g (h - 1)` vanishes identically! -/
theorem abel_summation_by_parts : ∀ (m : Nat) (δ g : Nat → Int),
    sumRange (m + 1) (fun a => δ a * g a) =
      sumRange m (fun t => prefSum (t + 1) δ * (g t - g (t + 1))) + prefSum (m + 1) δ * g m
  | 0, δ, g => by
    simp [sumRange, prefSum]
  | k + 1, δ, g => by
    have ih := abel_summation_by_parts k δ g
    simp only [sumRange, prefSum] at ih ⊢
    have hdist :
        (sumRange k δ + δ k) * g k + δ (k + 1) * g (k + 1) =
        (sumRange k δ + δ k) * (g k - g (k + 1)) + (sumRange k δ + δ k + δ (k + 1)) * g (k + 1) := by
      rw [Int.mul_sub, Int.add_mul (sumRange k δ + δ k) (δ (k + 1)) (g (k + 1))]
      omega
    omega

/-- Zero-mean block TV inequality (`F(w)` bound):
    If `prefSum (m + 1) δ = 0` and every step jump satisfies `|g t - g (t + 1)| ≤ V` (`-V ≤ g t - g (t+1) ≤ V`),
    then `∑_{a < m + 1} δ_a * g_a ≤ V * ∑_{t < m} |prefSum (t + 1) δ|`. -/
theorem zero_mean_block_tv_bound (m : Nat) (δ g : Nat → Int) (V : Int)
    (hzero : prefSum (m + 1) δ = 0)
    (_hV : 0 ≤ V)
    (hjump : ∀ t, t < m → (Int.natAbs (g t - g (t + 1)) : Int) ≤ V) :
    sumRange (m + 1) (fun a => δ a * g a) ≤
      sumRange m (fun t => (Int.natAbs (prefSum (t + 1) δ) : Int) * V) := by
  rw [abel_summation_by_parts m δ g, hzero, Int.zero_mul, Int.add_zero]
  apply sumRange_le
  intro t ht
  have hj := hjump t ht
  have habs : prefSum (t + 1) δ * (g t - g (t + 1)) ≤
      (Int.natAbs (prefSum (t + 1) δ) : Int) * (Int.natAbs (g t - g (t + 1)) : Int) := by
    have hle : prefSum (t + 1) δ * (g t - g (t + 1)) ≤
        (Int.natAbs (prefSum (t + 1) δ * (g t - g (t + 1))) : Int) := by
      have hq := Int.natAbs_eq (prefSum (t + 1) δ * (g t - g (t + 1)))
      omega
    rw [Int.natAbs_mul, Int.natCast_mul] at hle
    exact hle
  have hmono : (Int.natAbs (prefSum (t + 1) δ) : Int) * (Int.natAbs (g t - g (t + 1)) : Int) ≤
      (Int.natAbs (prefSum (t + 1) δ) : Int) * V :=
    Int.mul_le_mul_of_nonneg_left hj (Int.natCast_nonneg _)
  omega

/-- Executable greedy capped knapsack over nonincreasing weights `V` (`Cert::eval_capped` lines 953-973):
    For sorted `V_0 ≥ V_1 ≥ ...`, takes `min(fl_k, rem)` while `V_k > 0` and `rem > 0`. -/
def greedyKnapsack : List (Int × Int) → Int → Int
  | [], _ => 0
  | (v, fl) :: rest, rem =>
    if rem ≤ 0 || v ≤ 0 then 0
    else v * min fl rem + greedyKnapsack rest (rem - min fl rem)

theorem greedyKnapsack_mono_rem : ∀ (items : List (Int × Int)) (r1 r2 : Int),
    (∀ p ∈ items, 0 ≤ p.2) →
    r1 ≤ r2 →
    greedyKnapsack items r1 ≤ greedyKnapsack items r2
  | [], _, _, _, _ => Int.le_refl 0
  | (v, fl) :: rest, r1, r2, hfl, hr => by
    have hfl0 : 0 ≤ fl := hfl (v, fl) (List.Mem.head _)
    have hfl_rest : ∀ p ∈ rest, 0 ≤ p.2 := fun p hp => hfl p (List.Mem.tail _ hp)
    unfold greedyKnapsack
    by_cases hv : v ≤ 0
    · have hc1 : (r1 ≤ 0 || v ≤ 0) = true := by simp [hv]
      have hc2 : (r2 ≤ 0 || v ≤ 0) = true := by simp [hv]
      simp [hc1, hc2]
    · by_cases h1 : r1 ≤ 0
      · have hc1 : (r1 ≤ 0 || v ≤ 0) = true := by simp [h1]
        rw [if_pos hc1]
        by_cases h2 : r2 ≤ 0
        · have hc2 : (r2 ≤ 0 || v ≤ 0) = true := by simp [h2]
          simp [hc2]
        · have hc2 : (r2 ≤ 0 || v ≤ 0) = false := by simp [h2, hv]
          rw [if_neg (by simp [hc2])]
          have htk : 0 ≤ min fl r2 := by omega
          have hmul : 0 ≤ v * min fl r2 := Int.mul_nonneg (by omega) htk
          have hrec := greedyKnapsack_mono_rem rest 0 (r2 - min fl r2) hfl_rest (by omega)
          have h0 : greedyKnapsack rest 0 = 0 := by cases rest <;> simp [greedyKnapsack]
          omega
      · have h2 : ¬ r2 ≤ 0 := by omega
        have hc1 : (r1 ≤ 0 || v ≤ 0) = false := by simp [h1, hv]
        have hc2 : (r2 ≤ 0 || v ≤ 0) = false := by simp [h2, hv]
        rw [if_neg (by simp [hc1]), if_neg (by simp [hc2])]
        -- Key step: let `d = min fl r2 - min fl r1 ≥ 0`, and note `r2 - min fl r2 ≥ r1 - min fl r1`!
        -- Wait: also check that increasing `rem` by `δ ≥ 0` increases `greedyKnapsack rest` by at most `v_head * δ`?
        -- No, even simpler: `min fl r1 ≤ min fl r2` AND `r1 - min fl r1 ≤ r2 - min fl r2` BOTH HOLD!!
        -- Check: `x ↦ min fl x` AND `x ↦ x - min fl x = max 0 (x - fl)` are BOTH nondecreasing in `x`!!
        have h_take : min fl r1 ≤ min fl r2 := by omega
        have h_rem : r1 - min fl r1 ≤ r2 - min fl r2 := by omega
        have h_v : v * min fl r1 ≤ v * min fl r2 := Int.mul_le_mul_of_nonneg_left h_take (by omega)
        have h_ih := greedyKnapsack_mono_rem rest (r1 - min fl r1) (r2 - min fl r2) hfl_rest h_rem
        omega

/-- Lipschitz bound on `greedyKnapsack`: increasing `rem` by `d ≥ 0` when all weights in `items` are `≤ v_top`
    (`v_top ≥ 0`) increases `greedyKnapsack items` by at least `0`, and conversely decreasing `rem` by `d ≥ 0`
    loses at most `v_top * d`! This gives the 1-step exchange proof of greedy optimality! -/
theorem greedyKnapsack_lip : ∀ (items : List (Int × Int)) (v_top r d : Int),
    0 ≤ v_top →
    0 ≤ d →
    (∀ p ∈ items, p.1 ≤ v_top ∧ 0 ≤ p.2) →
    greedyKnapsack items (r + d) ≤ greedyKnapsack items r + v_top * d
  | [], v_top, r, d, hv, hd, _ => by
    simp [greedyKnapsack]
    exact Int.mul_nonneg hv hd
  | (v, fl) :: rest, v_top, r, d, hv, hd, hall => by
    have ⟨hv_le, hfl0⟩ := hall (v, fl) (List.Mem.head _)
    have hrest : ∀ p ∈ rest, p.1 ≤ v_top ∧ 0 ≤ p.2 := fun p hp => hall p (List.Mem.tail _ hp)
    unfold greedyKnapsack
    by_cases hv0 : v ≤ 0
    · have hc1 : (r + d ≤ 0 || v ≤ 0) = true := by simp [hv0]
      have hc2 : (r ≤ 0 || v ≤ 0) = true := by simp [hv0]
      simp [hc1, hc2]
      exact Int.mul_nonneg hv hd
    · by_cases hr0 : r + d ≤ 0
      · have hr_le : r ≤ 0 := by omega
        have hc1 : (r + d ≤ 0 || v ≤ 0) = true := by simp [hr0]
        have hc2 : (r ≤ 0 || v ≤ 0) = true := by simp [hr_le]
        simp [hc1, hc2]
        exact Int.mul_nonneg hv hd
      · have hc1 : (r + d ≤ 0 || v ≤ 0) = false := by simp [hr0, hv0]
        rw [if_neg (by simp [hc1])]
        by_cases hr_neg : r ≤ 0
        · have hc2 : (r ≤ 0 || v ≤ 0) = true := by simp [hr_neg]
          rw [if_pos hc2]
          -- Here `0 < r + d ≤ d`. Let `t1 = min fl (r + d) ≥ 0`, `rem1 = (r + d) - t1 ≥ 0`, `t1 + rem1 = r + d ≤ d`.
          have ht1 : 0 ≤ min fl (r + d) := by omega
          have hrem1 : 0 ≤ (r + d) - min fl (r + d) := by omega
          have ih := greedyKnapsack_lip rest v_top 0 ((r + d) - min fl (r + d)) hv hrem1 hrest
          rw [Int.zero_add] at ih
          have h0 : greedyKnapsack rest 0 = 0 := by cases rest <;> simp [greedyKnapsack]
          have hvt : v * min fl (r + d) ≤ v_top * min fl (r + d) :=
            Int.mul_le_mul_of_nonneg_right hv_le ht1
          have hlin : v_top * min fl (r + d) + v_top * ((r + d) - min fl (r + d)) = v_top * (r + d) := by
            rw [← Int.mul_add]; congr 1; omega
          have hrd_le : v_top * (r + d) ≤ v_top * d :=
            Int.mul_le_mul_of_nonneg_left (by omega) hv
          omega
        · have hc2 : (r ≤ 0 || v ≤ 0) = false := by simp [hr_neg, hv0]
          rw [if_neg (by simp [hc2])]
          -- Split `d = d_take + d_rem` where `d_take = min fl (r+d) - min fl r ≥ 0` and `d_rem = d - d_take ≥ 0`!
          let d_take := min fl (r + d) - min fl r
          let d_rem := ((r + d) - min fl (r + d)) - (r - min fl r)
          have hdt : 0 ≤ d_take := by omega
          have hdr : 0 ≤ d_rem := by omega
          have hsum_d : d_take + d_rem = d := by omega
          have hreq : (r + d) - min fl (r + d) = (r - min fl r) + d_rem := by omega
          rw [hreq]
          have ih := greedyKnapsack_lip rest v_top (r - min fl r) d_rem hv hdr hrest
          have hvt : v * min fl (r + d) - v * min fl r ≤ v_top * d_take := by
            have heq : v * min fl (r + d) - v * min fl r = v * d_take := by
              dsimp [d_take]; rw [Int.mul_sub]
            rw [heq]
            exact Int.mul_le_mul_of_nonneg_right hv_le hdt
          have hmul_sum : v_top * d_take + v_top * d_rem = v_top * d := by
            rw [← Int.mul_add, hsum_d]
          omega

/-- Sorted predicate for nonincreasing certificate TV weights `V_0 ≥ V_1 ≥ ...`. -/
inductive SortedDesc : List (Int × Int) → Prop
  | nil : SortedDesc []
  | cons (v fl : Int) (rest : List (Int × Int)) :
      (∀ p ∈ rest, p.1 ≤ v) → SortedDesc rest → SortedDesc ((v, fl) :: rest)

theorem list_sum_nonneg : ∀ (l : List Int),
    (∀ i (hi : i < l.length), 0 ≤ l[i]'hi) → 0 ≤ l.sum
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    have hx := h 0 (by simp)
    simp only [List.getElem_cons_zero] at hx
    have hxs : 0 ≤ xs.sum := list_sum_nonneg xs (fun i hi => by
      have hi1 := h (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at hi1
      exact hi1)
    simp only [List.sum_cons]
    omega

/-- Main Greedy Capped Knapsack Soundness Theorem (`Cert::eval_capped` lines 953-973):
    For any list of `(v_i, fl_i)` sorted in descending order of `v_i`, and any actual block prefix-TVs `f_i`
    satisfying `0 ≤ f_i ≤ fl_i` and `∑ f_i ≤ cap` (`0 ≤ cap`),
      `∑ v_i * f_i ≤ greedyKnapsack items cap`! -/
theorem greedyKnapsack_sound : ∀ (items : List (Int × Int)) (fs : List Int) (cap : Int),
    SortedDesc items →
    ∀ (hlen : items.length = fs.length),
    0 ≤ cap →
    (∀ i (hi : i < items.length), 0 ≤ fs[i]'(by omega) ∧ fs[i]'(by omega) ≤ (items[i]'hi).2) →
    fs.sum ≤ cap →
    (List.zipWith (fun p f => p.1 * f) items fs).sum ≤ greedyKnapsack items cap
  | [], [], cap, _, _, _, _, _ => by
    simp [greedyKnapsack]
  | (v, fl) :: rest, f :: f_rest, cap, hsort, hlen, hcap, hbounds, hsum => by
    cases hsort with
    | cons _ _ _ hv_top hsort_rest =>
      have hb0 := hbounds 0 (by simp)
      simp only [List.getElem_cons_zero] at hb0
      rcases hb0 with ⟨hf0, hffl⟩
      have hlen_rest : rest.length = f_rest.length := by simp at hlen; exact hlen
      have hbounds_rest : ∀ i (hi : i < rest.length),
          0 ≤ f_rest[i]'(by omega) ∧ f_rest[i]'(by omega) ≤ (rest[i]'hi).2 := by
        intro i hi
        have hbi := hbounds (i + 1) (by simp; omega)
        simpa using hbi
      have hall_fl : ∀ p ∈ rest, 0 ≤ p.2 := by
        intro p hp
        rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
        have ⟨h1, h2⟩ := hbounds_rest i hi
        omega
      have hf_rest_nonneg : 0 ≤ f_rest.sum :=
        list_sum_nonneg f_rest (fun i hi => (hbounds_rest i (by omega)).1)
      simp only [List.sum_cons] at hsum
      simp only [List.zipWith_cons_cons, List.sum_cons]
      unfold greedyKnapsack
      by_cases hv0 : v ≤ 0
      · have hc : (cap ≤ 0 || v ≤ 0) = true := by simp [hv0]
        simp only [hc, ↓reduceIte]
        have hvf : v * f ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hv0 hf0
        have hrest_le0 : (List.zipWith (fun p x => p.1 * x) rest f_rest).sum ≤ 0 := by
          have ih := greedyKnapsack_sound rest f_rest (cap - f) hsort_rest hlen_rest
            (by omega) hbounds_rest (by omega)
          have hg0 : greedyKnapsack rest (cap - f) = 0 := by
            cases rest with
            | nil => simp [greedyKnapsack]
            | cons p2 r2 =>
              have hp2 := hv_top p2 (List.Mem.head _)
              have hc2 : (cap - f ≤ 0 || p2.1 ≤ 0) = true := by
                have : p2.1 ≤ 0 := by omega
                simp [this]
              unfold greedyKnapsack; simp [hc2]
          omega
        omega
      · by_cases hcap0 : cap ≤ 0
        · have hc : (cap ≤ 0 || v ≤ 0) = true := by simp [hcap0]
          simp only [hc, ↓reduceIte]
          have hf_eq0 : f = 0 := by omega
          have hsum_rest0 : f_rest.sum ≤ 0 := by omega
          have ih := greedyKnapsack_sound rest f_rest 0 hsort_rest hlen_rest
            (Int.le_refl 0) hbounds_rest hsum_rest0
          have hg0 : greedyKnapsack rest 0 = 0 := by cases rest <;> simp [greedyKnapsack]
          subst hf_eq0
          omega
        · have hc : (cap ≤ 0 || v ≤ 0) = false := by simp [hcap0, hv0]
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          have hd : 0 ≤ min fl cap - f := by omega
          have hcap_f : 0 ≤ cap - f := by omega
          have ih := greedyKnapsack_sound rest f_rest (cap - f) hsort_rest hlen_rest
            hcap_f hbounds_rest (by omega)
          have heq_rem : cap - f = (cap - min fl cap) + (min fl cap - f) := by omega
          rw [heq_rem] at ih
          have hall_top : ∀ p ∈ rest, p.1 ≤ v ∧ 0 ≤ p.2 := fun p hp => ⟨hv_top p hp, hall_fl p hp⟩
          have hlip := greedyKnapsack_lip rest v (cap - min fl cap) (min fl cap - f) (by omega) hd hall_top
          have hv_add : v * f + v * (min fl cap - f) = v * min fl cap := by
            rw [← Int.mul_add]; congr 1; omega
          omega

/-! ### Executable Fixed-Point Precontracted Certificate Evaluator (`Cert::eval_capped`) -/

/-- Insertion sort in descending order of the first component (`V_i`), proved to satisfy `SortedDesc`
    and preserve multiset/elements for `greedyKnapsack`. -/
def insertDesc (x : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [x]
  | y :: ys => if x.1 ≥ y.1 then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List (Int × Int) → List (Int × Int)
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

theorem mem_insertDesc (x p : Int × Int) : ∀ (l : List (Int × Int)),
    p ∈ insertDesc x l ↔ p = x ∨ p ∈ l
  | [] => by simp [insertDesc]
  | y :: ys => by
    unfold insertDesc
    by_cases h : x.1 ≥ y.1
    · simp [h]
    · simp only [h, ↓reduceIte, List.mem_cons, mem_insertDesc x p ys]
      constructor
      · rintro (rfl | rfl | hp)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hp)
      · rintro (rfl | rfl | hp)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hp)

theorem sortedDesc_insertDesc (x : Int × Int) : ∀ (l : List (Int × Int)),
    SortedDesc l → SortedDesc (insertDesc x l)
  | [], _ => SortedDesc.cons x.1 x.2 [] (by intro p hp; nomatch hp) SortedDesc.nil
  | y :: ys, SortedDesc.cons _ _ _ hy hys => by
    unfold insertDesc
    by_cases h : x.1 ≥ y.1
    · simp only [h, ↓reduceIte]
      refine SortedDesc.cons x.1 x.2 (y :: ys) ?_ (SortedDesc.cons y.1 y.2 ys hy hys)
      intro p hp
      cases hp with
      | head => omega
      | tail _ htail => have := hy p htail; omega
    · simp only [h, ↓reduceIte]
      refine SortedDesc.cons y.1 y.2 (insertDesc x ys) ?_ (sortedDesc_insertDesc x ys hys)
      intro p hp
      rw [mem_insertDesc] at hp
      rcases hp with rfl | htail
      · omega
      · exact hy p htail

theorem sortedDesc_sortDesc : ∀ (l : List (Int × Int)), SortedDesc (sortDesc l)
  | [] => SortedDesc.nil
  | x :: xs => sortedDesc_insertDesc x (sortDesc xs) (sortedDesc_sortDesc xs)

/-- Exact integer / fixed-point evaluation of a precontracted `kr × kc` LP certificate
    (`Cert::eval_capped` in `campaign49_engine.cpp:924-975`).
    When inputs `(rm, cm, flr, flc, cap_r, cap_c)` are scaled by `S_in` and certificate coefficients
    are scaled by `S_cert` (with `c0`, `s0`, `d0` scaled by `S_cert * S_in`, `cR, cC, sR, sC, dR, dC, Vr, Vc`
    scaled by `S_cert`, and `cRC` unscaled or pre-divided — or all integer with `S_cert = S_in = 1`),
    this computes the exact integer upper bound with zero floating-point rounding! -/
def dotInt : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dotInt xs ys
  | _, _ => 0

def evalBilinear (kc : Nat) : List Int → List Int → List Int → Int
  | [], _, _ => 0
  | r :: rs, cm, cRC =>
    r * dotInt (cRC.take kc) cm + evalBilinear kc rs cm (cRC.drop kc)

def evalDiagAbs (kr kc : Nat) : List Int → List Int → List Int → List Int → List Int → Int
  | [], _, _, _, _ => 0
  | v0 :: v0s, vR, vC, rm, cm =>
    let lin := v0 + dotInt (vR.take kr) rm + dotInt (vC.take kc) cm
    (Int.natAbs lin : Int) + evalDiagAbs kr kc v0s (vR.drop kr) (vC.drop kc) rm cm

def evalCappedInt (kr kc _nd : Nat)
    (c0 : Int) (cR cC cRC s0 sR sC d0 dR dC Vr Vc : List Int)
    (rm cm flr flc : List Int) (cap_r cap_c : Int) : Int :=
  let base := c0 + dotInt cR rm + dotInt cC cm + evalBilinear kc rm cm cRC
  let diagS := evalDiagAbs kr kc s0 sR sC rm cm
  let diagD := evalDiagAbs kr kc d0 dR dC rm cm
  let itemsR := sortDesc (List.zip (Vr.map (max 0)) flr)
  let itemsC := sortDesc (List.zip (Vc.map (max 0)) flc)
  base + diagS + diagD + greedyKnapsack itemsR cap_r + greedyKnapsack itemsC cap_c

end PeaceableQueens
