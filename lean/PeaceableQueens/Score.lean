/-
  PeaceableQueens/Score.lean
  Scope 2 Formalization: Paired-Diagonal Lagrangian `score` Bound (`campaign49_engine.cpp:262-275`).
  Proves `score_sound` unconditionally for ALL `(s.rows, s.cols)` on `n × n` (with NO sign assumption
  on `imbalance = n - s.rows - s.cols`) and all weights `0 < q ≤ price ≤ p`.
-/
import PeaceableQueens.RankCharge

namespace PeaceableQueens

/-- Summary bounds for a single diagonal line (`campaign49_engine.cpp:41-45`). -/
structure LineBound where
  max_black : Int
  min_black : Int
  max_excess : Int
  deriving Repr, DecidableEq

/-- Exact paired-diagonal Lagrangian `score` numerator (`upper` in `campaign49_engine.cpp:262-275`). -/
def scoreUpper (n rows cols : Nat) (lines : Nat → LineBound) (p q price : Int) : Int :=
  let imbalance : Int := (n : Int) - (rows : Int) - (cols : Int)
  let blackTerm (a : LineBound) : Int := (p - price) * a.max_black
  let whiteTerm (a : LineBound) : Int := q * a.max_excess - (price - q) * a.min_black
  let mid := max (blackTerm (lines (n - 1))) (whiteTerm (lines (n - 1)))
  let paired := sumRange (n - 1) (fun j =>
    let k := j + 1
    let a := lines (k - 1)
    let b := lines (n - 1 + k)
    let min3 := min (a.max_black + b.max_black) (min (rows : Int) (cols : Int))
    let both_black := (p - price) * min3
    let both_white := q * imbalance - (price - q) * (a.min_black + b.min_black)
    max (max both_black both_white) (max (blackTerm a + whiteTerm b) (whiteTerm a + blackTerm b)))
  price * (rows : Int) * (cols : Int) + mid + paired

/-- Exact C++ `score(...)` (`upper / (p + q)` using C++ truncating integer division `Int.tdiv`). -/
def scoreCpp (n rows cols : Nat) (lines : Nat → LineBound) (p q price : Int) : Int :=
  Int.tdiv (scoreUpper n rows cols lines p q price) (p + q)

/-- Specification that `lines : Nat → LineBound` validly bounds sum-diagonal occupancies of `(B, W)`
    relative to `rB, cB`. -/
def ValidPencilBounds (n : Nat) (B _W : Nat → Nat → Bool) (rB cB : Nat → Bool)
    (lines : Nat → LineBound) : Prop :=
  let Wcell := fun x y => !rB y && !cB x
  let Bcell := fun x y => rB y && cB x
  ∀ s, s < 2 * n - 1 →
    (diagCount n B s : Int) ≤ (lines s).max_black ∧
    (lines s).min_black ≤ (diagCount n Bcell s : Int) ∧
    (diagCount n Wcell s : Int) - (diagCount n Bcell s : Int) ≤ (lines s).max_excess

/-- At most one index `x < m` can satisfy `x + y = t`! -/
private theorem sumRangeNat_diag_hit_le_one (y t : Nat) (Q : Nat → Bool) :
    ∀ m, sumRangeNat m (fun x => if (decide (x + y = t) && Q x) = true then 1 else 0) ≤
      if y ≤ t ∧ t - y < m then 1 else 0
  | 0 => by simp [sumRangeNat]
  | x + 1 => by
    have ih := sumRangeNat_diag_hit_le_one y t Q x
    simp only [sumRangeNat]
    by_cases hxy : x + y = t
    · have hy_le : y ≤ t := by omega
      have hxeq : x = t - y := by omega
      subst hxeq
      have hnlt : ¬ (y ≤ t ∧ t - y < t - y) := by omega
      have hlt : y ≤ t ∧ t - y < t - y + 1 := by omega
      simp only [hnlt, ↓reduceIte] at ih
      simp only [hlt, and_self, ↓reduceIte]
      by_cases hb : (decide (t - y + y = t) && Q (t - y)) = true
      · rw [hb]; simp only [↓reduceIte]; omega
      · have hbf : (decide (t - y + y = t) && Q (t - y)) = false := Bool.eq_false_iff.mpr hb
        rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · have hne : decide (x + y = t) = false := decide_eq_false hxy
      simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases h1 : y ≤ t ∧ t - y < x
      · have h2 : y ≤ t ∧ t - y < x + 1 := ⟨h1.1, by omega⟩
        simp only [h1, and_self, ↓reduceIte] at ih
        simp only [h2, and_self, ↓reduceIte]
        exact ih
      · have h2 : ¬ (y ≤ t ∧ t - y < x + 1) := by omega
        simp only [h1, ↓reduceIte] at ih
        simp only [h2, ↓reduceIte]
        exact ih

private theorem paired_diag_row_sum_le (n j : Nat) (_hj : j + 1 < n) (pA pB : Nat → Bool) :
    diagCount n (fun x y => pA y && pB x) j + diagCount n (fun x y => pA y && pB x) (n + j) ≤
      countRange n pA := by
  have lin_add : ∀ m (f g : Nat → Nat),
      sumRangeNat m (fun i => f i + g i) = sumRangeNat m f + sumRangeNat m g := by
    intro m f g; induction m with
    | zero => rfl
    | succ k ih => simp [sumRangeNat, ih]; omega
  unfold diagCount countRange
  rw [← lin_add]
  apply sumRangeNat_le
  intro y _hy
  dsimp only
  by_cases hpy : pA y = true
  · simp only [hpy, ↓reduceIte]
    have h1 := sumRangeNat_diag_hit_le_one y j (fun x => true && pB x) n
    have h2 := sumRangeNat_diag_hit_le_one y (n + j) (fun x => true && pB x) n
    by_cases hyj : y ≤ j
    · have hc2 : ¬ (y ≤ n + j ∧ n + j - y < n) := by omega
      simp only [hc2, ↓reduceIte] at h2
      by_cases hc1 : y ≤ j ∧ j - y < n <;> simp only [hc1, and_self, ↓reduceIte] at h1 <;> omega
    · have hc1 : ¬ (y ≤ j ∧ j - y < n) := by omega
      simp only [hc1, ↓reduceIte] at h1
      by_cases hc2 : y ≤ n + j ∧ n + j - y < n <;> simp only [hc2, and_self, ↓reduceIte] at h2 <;> omega
  · have hpf : pA y = false := Bool.eq_false_iff.mpr hpy
    simp only [hpf, Bool.false_eq_true, ↓reduceIte]
    have hz : ∀ t, sumRangeNat n (fun x => if (decide (x + y = t) && (false && pB x)) = true then 1 else 0) = 0 := by
      intro t; suffices ∀ m, sumRangeNat m (fun x => if (decide (x + y = t) && (false && pB x)) = true then 1 else 0) = 0 from this n
      intro m; induction m with
      | zero => rfl
      | succ x ih => dsimp only [sumRangeNat]; rw [ih]; simp
    rw [hz j, hz (n + j)]; omega

/-- On paired diagonals `j < n - 1` (`x + y = j` and `x + y = n + j`), every row `y < n` and column `x < n`
    meets AT MOST ONE of the two diagonals, so `diagCount n Bcell j + diagCount n Bcell (n + j) ≤ min(rows, cols)`. -/
theorem paired_diag_Bcell_le_rows_cols (n j : Nat) (hj : j + 1 < n) (rB cB : Nat → Bool) :
    let Bcell := fun x y => rB y && cB x
    diagCount n Bcell j + diagCount n Bcell (n + j) ≤ countRange n rB ∧
    diagCount n Bcell j + diagCount n Bcell (n + j) ≤ countRange n cB := by
  intro Bcell
  have hswap_diag : ∀ s, diagCount n Bcell s = diagCount n (fun x y => cB y && rB x) s := by
    intro s; unfold diagCount
    rw [sumRangeNat_comm n n]
    suffices ∀ m, sumRangeNat m (fun x => sumRangeNat n (fun y => if (decide (x + y = s) && Bcell x y) = true then 1 else 0)) =
        sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (x + y = s) && (cB y && rB x)) = true then 1 else 0)) from this n
    intro m; induction m with
    | zero => rfl
    | succ a iha =>
      simp only [sumRangeNat, iha]
      suffices ∀ r, sumRangeNat r (fun y => if (decide (a + y = s) && Bcell a y) = true then 1 else 0) =
          sumRangeNat r (fun x => if (decide (x + a = s) && (cB a && rB x)) = true then 1 else 0) from by rw [this n]
      intro r; induction r with
      | zero => rfl
      | succ b ihb =>
        simp only [sumRangeNat, ihb]
        have hcomm : decide (a + b = s) = decide (b + a = s) := by
          by_cases h : a + b = s
          · rw [decide_eq_true h, decide_eq_true (by omega)]
          · rw [decide_eq_false h, decide_eq_false (by omega)]
        have heq_b : (decide (a + b = s) && Bcell a b) = (decide (b + a = s) && (cB a && rB b)) := by
          dsimp [Bcell]; rw [hcomm, Bool.and_comm (rB b) (cB a)]
        rw [heq_b]
  refine ⟨paired_diag_row_sum_le n j hj rB cB, ?_⟩
  rw [hswap_diag j, hswap_diag (n + j)]
  exact paired_diag_row_sum_le n j hj cB rB

/-- Fundamental property of C++ truncating division `Int.tdiv`:
    When `b > 0` and `t ≥ 0` and `b * t ≤ a`, we have `t ≤ Int.tdiv a b` (`¬ Int.tdiv a b < t`). -/
private theorem tdiv_ge_of_mul_le (a b t : Int) (hb : 0 < b) (ht : 0 ≤ t) (hmul : b * t ≤ a) :
    t ≤ Int.tdiv a b := by
  have ha_nn : 0 ≤ a := Int.le_trans (Int.mul_nonneg (by omega) ht) hmul
  match a, b, t with
  | Int.ofNat an, Int.ofNat bn, Int.ofNat tn =>
    change 0 < (bn : Int) at hb
    change (bn : Int) * (tn : Int) ≤ (an : Int) at hmul
    rw [← Int.natCast_mul] at hmul
    have hbn : 0 < bn := by omega
    have hmul_nat : bn * tn ≤ an := by omega
    change (tn : Int) ≤ ((an / bn : Nat) : Int)
    have hdiv : tn ≤ an / bn := (Nat.le_div_iff_mul_le hbn).2 (by rw [Nat.mul_comm]; exact hmul_nat)
    omega
  | Int.negSucc _, _, _ => omega
  | _, Int.negSucc _, _ => omega
  | _, _, Int.negSucc _ => omega

/-- MAIN SOUNDNESS THEOREM FOR `score` (`campaign49_engine.cpp:262-275`):
    For ANY `n > 0`, ANY `0 < q ≤ price ≤ p`, ANY `LineSeparation n B W rB cB sB dB`,
    and ANY valid diagonal pencil bounds `lines`, if `scoreCpp ... < target`,
    then NO placement with `|B| ≥ target ∧ |W| ≥ target` can exist! -/
theorem score_sound (n target : Nat) (hn : 0 < n)
    (p q price : Int) (hq : 0 < q) (hq_pr : q ≤ price) (hpr_p : price ≤ p)
    (B W : Nat → Nat → Bool) (rB cB sB dB : Nat → Bool)
    (lines : Nat → LineBound)
    (hsep : LineSeparation n B W rB cB sB dB)
    (hvalid : ValidPencilBounds n B W rB cB lines)
    (hex : scoreCpp n (countRange n rB) (countRange n cB) lines p q price < (target : Int)) :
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
  have hdiag_2n1 : ∀ (P : Nat → Nat → Bool), diagCount n P (2 * n - 1) = 0 := by
    intro P; unfold diagCount
    suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (x + y = 2 * n - 1) && P x y) = true then 1 else 0)) = 0 from
      this n (Nat.le_refl n)
    intro m hm; induction m with
    | zero => rfl
    | succ y ihy =>
      simp only [sumRangeNat, ihy (Nat.le_of_lt hm), Nat.zero_add]
      suffices ∀ r, r ≤ n → sumRangeNat r (fun x => if (decide (x + y = 2 * n - 1) && P x y) = true then 1 else 0) = 0 from this n (Nat.le_refl n)
      intro r hr; induction r with
      | zero => rfl
      | succ x ihx =>
        have hne : decide (x + y = 2 * n - 1) = false := decide_eq_false (by omega)
        simp only [sumRangeNat, ihx (Nat.le_of_lt hr), hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  have hsingle : ∀ s, s < 2 * n - 1 →
      (sB s = true →
        diagCount n W s = 0 ∧ diagCount n B s ≤ diagCount n Bcell s ∧
        p * (diagCount n B s : Int) + q * (diagCount n W s : Int) - price * (diagCount n Bcell s : Int) ≤
          (p - price) * (lines s).max_black) ∧
      (sB s = false →
        diagCount n B s = 0 ∧ diagCount n W s ≤ diagCount n Wcell s ∧
        p * (diagCount n B s : Int) + q * (diagCount n W s : Int) - price * (diagCount n Bcell s : Int) ≤
          q * (lines s).max_excess - (price - q) * (lines s).min_black) := by
    intro s hs_lt
    have ⟨hmaxB, hminB, hmaxEx⟩ := hvalid s hs_lt
    constructor
    · intro hsT
      have hw0 : diagCount n W s = 0 := by
        unfold diagCount
        suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (x + y = s) && W x y) = true then 1 else 0)) = 0 from this n (Nat.le_refl n)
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
            · cases hWxy : W x y with
              | false => simp
              | true => have ⟨_, _, hsw, _⟩ := hsep.w_sep x y hr hm hWxy; rw [hxy, hsT] at hsw; contradiction
            · simp [hxy]
      have hble : diagCount n B s ≤ diagCount n Bcell s := by
        unfold diagCount; apply sumRangeNat_le; intro y hy; apply sumRangeNat_le; intro x hx
        cases hBxy : B x y with
        | false => simp
        | true => have ⟨hr, hc, _, _⟩ := hsep.b_sep x y hx hy hBxy; dsimp [Bcell]; simp [hr, hc]
      refine ⟨hw0, hble, ?_⟩
      rw [hw0]
      have h1 : price * (diagCount n B s : Int) ≤ price * (diagCount n Bcell s : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : (p - price) * (diagCount n B s : Int) ≤ (p - price) * (lines s).max_black :=
        Int.mul_le_mul_of_nonneg_left hmaxB (by omega)
      have h3 : p * (diagCount n B s : Int) - price * (diagCount n B s : Int) = (p - price) * (diagCount n B s : Int) := by
        rw [Int.sub_mul]
      omega
    · intro hsF
      have hb0 : diagCount n B s = 0 := by
        unfold diagCount
        suffices ∀ m, m ≤ n → sumRangeNat m (fun y => sumRangeNat n (fun x => if (decide (x + y = s) && B x y) = true then 1 else 0)) = 0 from this n (Nat.le_refl n)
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
            · cases hBxy : B x y with
              | false => simp
              | true => have ⟨_, _, hsb, _⟩ := hsep.b_sep x y hr hm hBxy; rw [hxy, hsF] at hsb; contradiction
            · simp [hxy]
      have hwle : diagCount n W s ≤ diagCount n Wcell s := by
        unfold diagCount; apply sumRangeNat_le; intro y hy; apply sumRangeNat_le; intro x hx
        cases hWxy : W x y with
        | false => simp
        | true => have ⟨hr, hc, _, _⟩ := hsep.w_sep x y hx hy hWxy; dsimp [Wcell]; simp [hr, hc]
      refine ⟨hb0, hwle, ?_⟩
      rw [hb0]
      have h1 : q * (diagCount n W s : Int) ≤ q * (diagCount n Wcell s : Int) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : q * ((diagCount n Wcell s : Int) - (diagCount n Bcell s : Int)) ≤ q * (lines s).max_excess :=
        Int.mul_le_mul_of_nonneg_left hmaxEx (by omega)
      have h3 : (price - q) * (lines s).min_black ≤ (price - q) * (diagCount n Bcell s : Int) :=
        Int.mul_le_mul_of_nonneg_left hminB (by omega)
      have h4 : q * (diagCount n Wcell s : Int) - price * (diagCount n Bcell s : Int) =
          q * ((diagCount n Wcell s : Int) - (diagCount n Bcell s : Int)) - (price - q) * (diagCount n Bcell s : Int) := by
        rw [Int.mul_sub, Int.sub_mul]; omega
      omega
  let term := fun s =>
    p * (diagCount n B s : Int) + q * (diagCount n W s : Int) - price * (diagCount n Bcell s : Int)
  have hterm_2n1 : term (2 * n - 1) = 0 := by
    dsimp [term]; rw [hdiag_2n1 B, hdiag_2n1 W, hdiag_2n1 Bcell]; simp
  have hsplit_2n : sumRange (2 * n) term =
      term (n - 1) + sumRange (n - 1) (fun j => term j + term (n + j)) := by
    have htail : ∀ m, sumRange (n + m) term = sumRange n term + sumRange m (fun j => term (n + j)) := by
      intro m; induction m with
      | zero => simp [sumRange]
      | succ r ihr =>
        have hadd : n + (r + 1) = (n + r) + 1 := by omega
        conv => lhs; rw [hadd]
        simp only [sumRange, ihr]
        omega
    have h2n : 2 * n = n + n := by omega
    rw [h2n, htail n]
    have hn_pred : n = (n - 1) + 1 := by omega
    have hsum1 : sumRange n term = sumRange (n - 1) term + term (n - 1) := by
      conv => lhs; arg 1; rw [hn_pred]
      rfl
    have hnn1 : n + (n - 1) = 2 * n - 1 := by omega
    have hsum2 : sumRange n (fun j => term (n + j)) =
        sumRange (n - 1) (fun j => term (n + j)) + term (2 * n - 1) := by
      conv => lhs; arg 1; rw [hn_pred]
      simp only [sumRange, hnn1]
    rw [hsum1, hsum2, hterm_2n1, Int.add_zero, sumRange_add]
    omega
  have hmid_le : term (n - 1) ≤
      max ((p - price) * (lines (n - 1)).max_black)
          (q * (lines (n - 1)).max_excess - (price - q) * (lines (n - 1)).min_black) := by
    have ⟨hT, hF⟩ := hsingle (n - 1) (by omega)
    cases hs : sB (n - 1) with
    | true => have ⟨_, _, hbnd⟩ := hT hs; exact Int.le_trans hbnd (Int.le_max_left _ _)
    | false => have ⟨_, _, hbnd⟩ := hF hs; exact Int.le_trans hbnd (Int.le_max_right _ _)
  have hpair_le : ∀ j, j < n - 1 →
      term j + term (n + j) ≤
      (let k := j + 1
       let a := lines (k - 1)
       let b := lines (n - 1 + k)
       let min3 := min (a.max_black + b.max_black) (min (rows : Int) (cols : Int))
       let both_black := (p - price) * min3
       let both_white := q * ((n : Int) - (rows : Int) - (cols : Int)) - (price - q) * (a.min_black + b.min_black)
       max (max both_black both_white)
           (max ((p - price) * a.max_black + (q * b.max_excess - (price - q) * b.min_black))
                ((q * a.max_excess - (price - q) * a.min_black) + (p - price) * b.max_black))) := by
    intro j hj
    have hj_n : j < n := by omega
    have hnj_lt : n + j < 2 * n - 1 := by omega
    have hidx_a : j + 1 - 1 = j := by omega
    have hidx_b : n - 1 + (j + 1) = n + j := by omega
    simp only []
    rw [hidx_a, hidx_b]
    have ⟨hTa, hFa⟩ := hsingle j (by omega)
    have ⟨hTb, hFb⟩ := hsingle (n + j) hnj_lt
    have ⟨hmaxBa, hminBa, _⟩ := hvalid j (by omega)
    have ⟨hmaxBb, hminBb, _⟩ := hvalid (n + j) hnj_lt
    change (lines j).min_black ≤ (diagCount n Bcell j : Int) at hminBa
    change (lines (n + j)).min_black ≤ (diagCount n Bcell (n + j) : Int) at hminBb
    cases hsa : sB j <;> cases hsb : sB (n + j)
    · have ⟨hba0, hwa, _⟩ := hFa hsa
      have ⟨hbb0, hwb, _⟩ := hFb hsb
      have hp_diff := diag_diff_prefix n j hj_n rB cB
      have hs_diff := diag_diff_suffix n j hj_n rB cB
      dsimp only at hp_diff hs_diff
      have hrw_eq : (countRange n (fun y => !rB y) : Int) = (n : Int) - (rows : Int) := by
        rw [countRange_compl]; have := countRange_le n rB; dsimp [rows]; omega
      rw [hrw_eq] at hs_diff
      have hex_sum : ((diagCount n Wcell j : Int) + (diagCount n Wcell (n + j) : Int)) -
          ((diagCount n Bcell j : Int) + (diagCount n Bcell (n + j) : Int)) =
          (n : Int) - (rows : Int) - (cols : Int) := by
        dsimp [Wcell, Bcell, cols] at hp_diff hs_diff ⊢; omega
      have h1 : q * ((diagCount n W j : Int) + (diagCount n W (n + j) : Int)) ≤
          q * ((diagCount n Wcell j : Int) + (diagCount n Wcell (n + j) : Int)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : (price - q) * ((lines j).min_black + (lines (n + j)).min_black) ≤
          (price - q) * ((diagCount n Bcell j : Int) + (diagCount n Bcell (n + j) : Int)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h3 : q * ((diagCount n Wcell j : Int) + (diagCount n Wcell (n + j) : Int)) -
          price * ((diagCount n Bcell j : Int) + (diagCount n Bcell (n + j) : Int)) =
          q * (((diagCount n Wcell j : Int) + (diagCount n Wcell (n + j) : Int)) -
               ((diagCount n Bcell j : Int) + (diagCount n Bcell (n + j) : Int))) -
          (price - q) * ((diagCount n Bcell j : Int) + (diagCount n Bcell (n + j) : Int)) := by
        rw [Int.mul_sub, Int.sub_mul]; omega
      rw [hex_sum] at h3
      have h4 : q * (diagCount n W j : Int) + q * (diagCount n W (n + j) : Int) =
          q * ((diagCount n W j : Int) + (diagCount n W (n + j) : Int)) := (Int.mul_add _ _ _).symm
      have h5 : price * (diagCount n Bcell j : Int) + price * (diagCount n Bcell (n + j) : Int) =
          price * ((diagCount n Bcell j : Int) + (diagCount n Bcell (n + j) : Int)) := (Int.mul_add _ _ _).symm
      have hbw : term j + term (n + j) ≤
          q * ((n : Int) - (rows : Int) - (cols : Int)) - (price - q) * ((lines j).min_black + (lines (n + j)).min_black) := by
        dsimp [term]; rw [hba0, hbb0]; omega
      exact Int.le_trans hbw (Int.le_trans (Int.le_max_right _ _) (Int.le_max_left _ _))
    · have ⟨_, _, ha_bnd⟩ := hFa hsa
      have ⟨_, _, hb_bnd⟩ := hTb hsb
      have hwb : term j + term (n + j) ≤
          (q * (lines j).max_excess - (price - q) * (lines j).min_black) + (p - price) * (lines (n + j)).max_black := by
        dsimp [term]; omega
      exact Int.le_trans hwb (Int.le_trans (Int.le_max_right _ _) (Int.le_max_right _ _))
    · have ⟨_, _, ha_bnd⟩ := hTa hsa
      have ⟨_, _, hb_bnd⟩ := hFb hsb
      have hbw : term j + term (n + j) ≤
          (p - price) * (lines j).max_black + (q * (lines (n + j)).max_excess - (price - q) * (lines (n + j)).min_black) := by
        dsimp [term]; omega
      exact Int.le_trans hbw (Int.le_trans (Int.le_max_left _ _) (Int.le_max_right _ _))
    · have ⟨hwa0, hba, _⟩ := hTa hsa
      have ⟨hwb0, hbb, _⟩ := hTb hsb
      have ⟨h_rc_r, h_rc_c⟩ := paired_diag_Bcell_le_rows_cols n j (by omega) rB cB
      have hb_min3 : (diagCount n B j : Int) + (diagCount n B (n + j) : Int) ≤
          min ((lines j).max_black + (lines (n + j)).max_black) (min (rows : Int) (cols : Int)) := by
        dsimp [Bcell, rows, cols] at hba hbb h_rc_r h_rc_c ⊢; omega
      have h1 : price * ((diagCount n B j : Int) + (diagCount n B (n + j) : Int)) ≤
          price * ((diagCount n Bcell j : Int) + (diagCount n Bcell (n + j) : Int)) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : (p - price) * ((diagCount n B j : Int) + (diagCount n B (n + j) : Int)) ≤
          (p - price) * min ((lines j).max_black + (lines (n + j)).max_black) (min (rows : Int) (cols : Int)) :=
        Int.mul_le_mul_of_nonneg_left hb_min3 (by omega)
      have h3 : p * ((diagCount n B j : Int) + (diagCount n B (n + j) : Int)) -
          price * ((diagCount n B j : Int) + (diagCount n B (n + j) : Int)) =
          (p - price) * ((diagCount n B j : Int) + (diagCount n B (n + j) : Int)) := by
        rw [Int.sub_mul]
      have h4 : p * (diagCount n B j : Int) + p * (diagCount n B (n + j) : Int) =
          p * ((diagCount n B j : Int) + (diagCount n B (n + j) : Int)) := (Int.mul_add _ _ _).symm
      have h5 : price * (diagCount n Bcell j : Int) + price * (diagCount n Bcell (n + j) : Int) =
          price * ((diagCount n Bcell j : Int) + (diagCount n Bcell (n + j) : Int)) := (Int.mul_add _ _ _).symm
      have hbb_bnd : term j + term (n + j) ≤
          (p - price) * min ((lines j).max_black + (lines (n + j)).max_black) (min (rows : Int) (cols : Int)) := by
        dsimp [term]; rw [hwa0, hwb0]; omega
      exact Int.le_trans hbb_bnd (Int.le_trans (Int.le_max_left _ _) (Int.le_max_left _ _))
  have hsum_pair := sumRange_le (n - 1) _ _ hpair_le
  have hlin_term : ∀ m, sumRange m term =
      p * sumRange m (fun s => (diagCount n B s : Int)) +
      q * sumRange m (fun s => (diagCount n W s : Int)) -
      price * sumRange m (fun s => (diagCount n Bcell s : Int)) := by
    intro m; induction m with
    | zero => simp [sumRange]
    | succ k ih =>
      simp only [sumRange, ih]
      dsimp [term]
      rw [Int.mul_add, Int.mul_add, Int.mul_add]
      omega
  have hB_tot := sum_diagCount_eq_armyCount n B
  have hW_tot := sum_diagCount_eq_armyCount n W
  have hBc_tot := sum_diagCount_eq_armyCount n Bcell
  rw [htot_Bc] at hBc_tot
  have htot_eq : sumRange (2 * n) term =
      p * (armyCount n B : Int) + q * (armyCount n W : Int) - price * (rows : Int) * (cols : Int) := by
    rw [hlin_term (2 * n), ← sumRangeNat_toInt, ← sumRangeNat_toInt, ← sumRangeNat_toInt,
        hB_tot, hW_tot, hBc_tot, Int.natCast_mul, ← Int.mul_assoc]
  have hupper : p * (armyCount n B : Int) + q * (armyCount n W : Int) ≤
      scoreUpper n rows cols lines p q price := by
    unfold scoreUpper
    have hmul_assoc : price * (rows : Int) * (cols : Int) = price * ((rows : Int) * (cols : Int)) :=
      Int.mul_assoc _ _ _
    dsimp only at hsum_pair hmid_le hsplit_2n htot_eq ⊢
    omega
  have hlow_B : p * (target : Int) ≤ p * (armyCount n B : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hlow_W : q * (target : Int) ≤ q * (armyCount n W : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hpq_tgt : (p + q) * (target : Int) ≤ scoreUpper n rows cols lines p q price := by
    rw [Int.add_mul]; omega
  have hge := tdiv_ge_of_mul_le (scoreUpper n rows cols lines p q price) (p + q) (target : Int)
    (by omega) (by omega) hpq_tgt
  unfold scoreCpp at hex
  dsimp [rows, cols] at hge
  omega

end PeaceableQueens
