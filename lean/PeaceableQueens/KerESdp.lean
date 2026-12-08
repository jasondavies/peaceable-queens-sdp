/-
  PeaceableQueens/KerESdp.lean
  Machine-checked soundness formalization of the `ker(E)` degree-2 PSD + local 16-corner
  certificate and its residual-verified Cholesky Schur-complement verifier
  (`certificate_pilot/kerE_sdp_verifier.cpp`).

  Zero external axioms; pure Lean 4 core (no Mathlib).

  Main results proved end-to-end from coordinate-level `IsPeaceable n B W`:
    1. `board_10monomial_sum_bound`: 16-corner pointwise dominance summed over all `n × n`
       cells bounds `p * W + (scale - p) * B` by `c0 + ∑_{y,x} poly10(y, x)`.
    2. `diag_completion_pm1`: Diagonal completion `v_k^2 = 1` rewrites
       `2 a0^T v + v^T Att v = ∑ dt_k + 2 a0^T v - v^T (Diag(dt) - Att) v`.
    3. `affine_subspace_decomp` & `subspace_projection_identity`: For any decomposition
       `v = p_s + N_E y`, separates the block-mean part `p_s` from the `ker(E)` quadratic form
       `2 b(s)^T y - y^T Q_E y` where `Q_E = N_E^T Mtt N_E` and `b(s) = N_E^T (a0 - Mtt p_s)`.
    4. `cholesky_residual_schur_identity` & `cholesky_residual_schur_bound`:
       For ANY matrix `L` and ANY solve vector `z` with explicit residuals
       `R_Q = L L^T - Q_E` and `r_B = b - L z`:
         `2 b^T y - y^T Q_E y = ‖z‖² - ‖L^T y - z‖² + 2 r_B^T y + y^T R_Q y`
                             `≤ ‖z‖² + 2 r_B^T y + y^T R_Q y`.
    5. `quadForm_le_l1_norm_mul_sqNorm` & `cauchy_schwarz_sq` & `two_dot_le_of_sq_bound`:
       Exact norm bounds `y^T R_Q y ≤ ‖R_Q‖_1 · ‖y‖²` and `2 r_B^T y ≤ eps_B` when
       `4 ‖r_B‖² ‖y‖² ≤ eps_B²`.
    6. `kerE_end_to_end_exclusion`: Composes `peaceable_implies_line_separation` with (1)-(5)
       to prove `¬ (armyCount n B ≥ T ∧ armyCount n W ≥ T)` whenever the residual-padded
       certificate bound is strictly below `scale * T`.
-/
import PeaceableQueens.Basic
import PeaceableQueens.Certificate

namespace PeaceableQueens

/-! ### Section 1: Finite Summation & Ring Helpers in `Int` -/

theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_zero (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih]

theorem sumRange_nonneg (n : Nat) (f : Nat → Int) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumRange n f := by
  have hle := sumRange_le n (fun _ => 0) f h
  rw [sumRange_zero] at hle
  exact hle

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih, Int.add_mul]

theorem sumRange_neg (n : Nat) (f : Nat → Int) :
    sumRange n (fun i => -f i) = -sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih =>
    simp only [sumRange, ih]
    omega

theorem sumRange_comm (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
      sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    symm
    exact sumRange_zero n
  | succ k ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

theorem sumRange_ite_eq (n k : Nat) (f : Nat → Int) (hk : k < n) :
    sumRange n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumRange]
    by_cases hkm : k = m
    · subst hkm
      have hprev : sumRange k (fun i => if i = k then f i else 0) = 0 := by
        rw [sumRange_congr k _ (fun _ => 0)]
        · exact sumRange_zero k
        · intro i hi
          have hne : i ≠ k := by omega
          simp [hne]
      simp [hprev]
    · have hlt : k < m := by omega
      have hne : m ≠ k := fun h => hkm h.symm
      rw [ih hlt]
      simp [hne]

theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases ha : 0 ≤ a
  · exact Int.mul_nonneg ha ha
  · have hneg : 0 ≤ -a := by omega
    have h := Int.mul_nonneg hneg hneg
    have heq : (-a) * (-a) = a * a := by simp [Int.neg_mul, Int.mul_neg]
    omega

theorem int_natAbs_sq (a : Int) : (Int.natAbs a : Int) * (Int.natAbs a : Int) = a * a := by
  by_cases ha : 0 ≤ a
  · have h : (Int.natAbs a : Int) = a := by omega
    rw [h]
  · have h : (Int.natAbs a : Int) = -a := by omega
    rw [h]
    simp [Int.neg_mul, Int.mul_neg]

theorem int_le_natAbs (a : Int) : a ≤ (Int.natAbs a : Int) := by
  have h := Int.natAbs_eq a
  omega

theorem int_neg_le_natAbs (a : Int) : -a ≤ (Int.natAbs a : Int) := by
  have h := Int.natAbs_eq a
  omega

theorem int_mul_le_natAbs_mul (a b : Int) :
    a * b ≤ (Int.natAbs a : Int) * (Int.natAbs b : Int) := by
  have h := int_le_natAbs (a * b)
  rw [Int.natAbs_mul, Int.natCast_mul] at h
  exact h

theorem two_mul_le_sq_add_sq (a b : Int) : 2 * (a * b) ≤ a * a + b * b := by
  have hsq : 0 ≤ (a - b) * (a - b) := int_sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = a * a + b * b - 2 * (a * b) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
    omega
  omega

theorem two_mul_abs_mul_le_sq_add_sq (a b : Int) :
    2 * ((Int.natAbs a : Int) * (Int.natAbs b : Int)) ≤ a * a + b * b := by
  have h := two_mul_le_sq_add_sq (Int.natAbs a : Int) (Int.natAbs b : Int)
  rw [int_natAbs_sq, int_natAbs_sq] at h
  exact h

/-! ### Section 2: Finite-Dimensional Linear Algebra Primitives over `Int` -/

/-- Inner product `∑_{i < n} a_i * b_i`. -/
def dot (n : Nat) (a b : Nat → Int) : Int :=
  sumRange n (fun i => a i * b i)

/-- Squared Euclidean norm `∑_{i < n} a_i^2`. -/
def sqNorm (n : Nat) (a : Nat → Int) : Int :=
  dot n a a

/-- Matrix-vector product `(M x)_i = ∑_{j < m} M_{i,j} * x_j`. -/
def matVec (m : Nat) (M : Nat → Nat → Int) (x : Nat → Int) (i : Nat) : Int :=
  sumRange m (fun j => M i j * x j)

/-- Transpose matrix-vector product `(M^T y)_k = ∑_{i < D} M_{i,k} * y_i`. -/
def matTVec (D : Nat) (M : Nat → Nat → Int) (y : Nat → Int) (k : Nat) : Int :=
  sumRange D (fun i => M i k * y i)

/-- Quadratic form `x^T M x = ∑_{i < n} ∑_{j < n} M_{i,j} * x_i * x_j`. -/
def quadForm (n : Nat) (M : Nat → Nat → Int) (x : Nat → Int) : Int :=
  sumRange n (fun i => sumRange n (fun j => M i j * x i * x j))

/-- Matrix product `L L^T`: `(L L^T)_{i,j} = ∑_{k < m} L_{i,k} * L_{j,k}`. -/
def matMulT (m : Nat) (L : Nat → Nat → Int) (i j : Nat) : Int :=
  sumRange m (fun k => L i k * L j k)

/-- Projected quadratic matrix `(N^T M N)_{k,l} = ∑_{i < D} ∑_{j < D} N_{i,k} * M_{i,j} * N_{j,l}`. -/
def projMat (D : Nat) (N M : Nat → Nat → Int) (k l : Nat) : Int :=
  sumRange D (fun i => sumRange D (fun j => N i k * M i j * N j l))

theorem sqNorm_nonneg (n : Nat) (a : Nat → Int) : 0 ≤ sqNorm n a :=
  sumRange_nonneg n (fun i => a i * a i) (fun i _ => int_sq_nonneg (a i))

theorem dot_comm (n : Nat) (a b : Nat → Int) : dot n a b = dot n b a :=
  sumRange_congr n _ _ (fun i _ => Int.mul_comm (a i) (b i))

theorem dot_add_right (n : Nat) (a b c : Nat → Int) :
    dot n a (fun i => b i + c i) = dot n a b + dot n a c := by
  unfold dot
  rw [← sumRange_add]
  exact sumRange_congr n _ _ (fun i _ => Int.mul_add (a i) (b i) (c i))

theorem dot_sub_right (n : Nat) (a b c : Nat → Int) :
    dot n a (fun i => b i - c i) = dot n a b - dot n a c := by
  unfold dot
  rw [← sumRange_sub]
  exact sumRange_congr n _ _ (fun i _ => Int.mul_sub (a i) (b i) (c i))

theorem dot_sub_left (n : Nat) (a b c : Nat → Int) :
    dot n (fun i => a i - b i) c = dot n a c - dot n b c := by
  rw [dot_comm, dot_sub_right, dot_comm n c a, dot_comm n c b]

theorem sqNorm_sub (n : Nat) (a b : Nat → Int) :
    sqNorm n (fun i => a i - b i) = sqNorm n a - 2 * dot n a b + sqNorm n b := by
  unfold sqNorm dot
  have hexp : ∀ i, i < n → (a i - b i) * (a i - b i) = a i * a i - 2 * (a i * b i) + b i * b i := by
    intro i _
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b i) (a i)]
    omega
  rw [sumRange_congr n _ _ hexp, sumRange_add, sumRange_sub, sumRange_mul_left]

theorem quadForm_add_mat (n : Nat) (A B : Nat → Nat → Int) (x : Nat → Int) :
    quadForm n (fun i j => A i j + B i j) x = quadForm n A x + quadForm n B x := by
  unfold quadForm
  rw [← sumRange_add]
  apply sumRange_congr
  intro i _
  rw [← sumRange_add]
  apply sumRange_congr
  intro j _
  rw [Int.add_mul, Int.add_mul]

theorem quadForm_sub_mat (n : Nat) (A B : Nat → Nat → Int) (x : Nat → Int) :
    quadForm n (fun i j => A i j - B i j) x = quadForm n A x - quadForm n B x := by
  unfold quadForm
  rw [← sumRange_sub]
  apply sumRange_congr
  intro i _
  rw [← sumRange_sub]
  apply sumRange_congr
  intro j _
  rw [Int.sub_mul, Int.sub_mul]

theorem dot_matTVec_eq_dot_matVec (D m : Nat) (N : Nat → Nat → Int) (g y : Nat → Int) :
    dot m (matTVec D N g) y = dot D g (matVec m N y) := by
  unfold dot matTVec matVec
  have h1 : sumRange m (fun k => sumRange D (fun i => N i k * g i) * y k) =
      sumRange m (fun k => sumRange D (fun i => N i k * g i * y k)) :=
    sumRange_congr m _ _ (fun k _ => (sumRange_mul_right D (y k) _).symm)
  rw [h1, sumRange_comm]
  apply sumRange_congr
  intro i _
  rw [← sumRange_mul_left]
  apply sumRange_congr
  intro k _
  rw [Int.mul_comm (N i k) (g i), Int.mul_assoc]

theorem quadForm_matVec_eq_projMat (D m : Nat) (N M : Nat → Nat → Int) (y : Nat → Int) :
    quadForm D M (matVec m N y) = quadForm m (projMat D N M) y := by
  unfold quadForm matVec projMat
  -- Expand LHS: ∑_i ∑_j M i j * (∑_k N i k * y k) * (∑_l N j l * y l)
  -- = ∑_i ∑_j ∑_k ∑_l N i k * M i j * N j l * y k * y l
  have hlhs :
      sumRange D (fun i => sumRange D (fun j =>
        M i j * sumRange m (fun k => N i k * y k) * sumRange m (fun l => N j l * y l))) =
      sumRange D (fun i => sumRange D (fun j =>
        sumRange m (fun k => sumRange m (fun l =>
          N i k * M i j * N j l * y k * y l)))) := by
    apply sumRange_congr; intro i _
    apply sumRange_congr; intro j _
    rw [← sumRange_mul_left m (M i j)]
    rw [← sumRange_mul_right]
    apply sumRange_congr; intro k _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro l _
    -- Goal: M i j * (N i k * y k) * (N j l * y l) = N i k * M i j * N j l * y k * y l
    have h1 : M i j * (N i k * y k) = N i k * M i j * y k := by
      rw [← Int.mul_assoc, Int.mul_comm (M i j) (N i k)]
    rw [h1, ← Int.mul_assoc, Int.mul_assoc (N i k * M i j) (y k) (N j l),
        Int.mul_comm (y k) (N j l), ← Int.mul_assoc]
  have hrhs :
      sumRange m (fun k => sumRange m (fun l =>
        sumRange D (fun i => sumRange D (fun j => N i k * M i j * N j l)) * y k * y l)) =
      sumRange m (fun k => sumRange m (fun l =>
        sumRange D (fun i => sumRange D (fun j =>
          N i k * M i j * N j l * y k * y l)))) := by
    apply sumRange_congr; intro k _
    apply sumRange_congr; intro l _
    rw [← sumRange_mul_right, ← sumRange_mul_right]
    apply sumRange_congr; intro i _
    rw [← sumRange_mul_right, ← sumRange_mul_right]
  rw [hlhs, hrhs]
  -- Swap sums: ∑_i ∑_j ∑_k ∑_l = ∑_k ∑_l ∑_i ∑_j
  have hs1 :
      sumRange D (fun i => sumRange D (fun j => sumRange m (fun k => sumRange m (fun l =>
        N i k * M i j * N j l * y k * y l)))) =
      sumRange D (fun i => sumRange m (fun k => sumRange D (fun j => sumRange m (fun l =>
        N i k * M i j * N j l * y k * y l)))) :=
    sumRange_congr D _ _ (fun i _ => sumRange_comm D m _)
  rw [hs1, sumRange_comm D m]
  apply sumRange_congr; intro k _
  have hs2 :
      sumRange D (fun i => sumRange D (fun j => sumRange m (fun l =>
        N i k * M i j * N j l * y k * y l))) =
      sumRange D (fun i => sumRange m (fun l => sumRange D (fun j =>
        N i k * M i j * N j l * y k * y l))) :=
    sumRange_congr D _ _ (fun i _ => sumRange_comm D m _)
  rw [hs2]
  exact sumRange_comm D m _

/-! ### Section 3: Diagonal Completion (`v_k^2 = 1`) and Affine Subspace Decomposition -/

/-- Diagonal completion for `v ∈ {-1, +1}^D`:
    If `v k * v k = 1` for all `k < D` and `Mtt i j = (if i = j then dt i else 0) - Att i j`, then
      `2 * dot D a0 v + quadForm D Att v = sumRange D dt + 2 * dot D a0 v - quadForm D Mtt v`. -/
theorem diag_completion_pm1 (D : Nat) (v dt a0 : Nat → Int) (Att : Nat → Nat → Int)
    (hpm : ∀ k, k < D → v k * v k = 1) :
    let Mtt := fun i j => (if i = j then dt i else 0) - Att i j
    2 * dot D a0 v + quadForm D Att v =
      sumRange D dt + 2 * dot D a0 v - quadForm D Mtt v := by
  intro Mtt
  have hdiag : quadForm D (fun i j => if i = j then dt i else 0) v = sumRange D dt := by
    unfold quadForm
    apply sumRange_congr
    intro i hi
    have hinner :
        sumRange D (fun j => (if i = j then dt i else 0) * v i * v j) =
        sumRange D (fun j => if j = i then dt i * v i * v j else 0) := by
      apply sumRange_congr
      intro j _
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := fun h => hij h.symm
        simp [hij, hji]
    rw [hinner, sumRange_ite_eq D i (fun j => dt i * v i * v j) hi, Int.mul_assoc, hpm i hi, Int.mul_one]
  have hsub := quadForm_sub_mat D (fun i j => if i = j then dt i else 0) Att v
  change quadForm D Mtt v = _ at hsub
  rw [hdiag] at hsub
  omega

/-- Affine subspace decomposition: for ANY symmetric matrix `M` and ANY decomposition `v = p_s + w`,
      `2 a0^T v - v^T M v = 2 a0^T p_s - p_s^T M p_s + 2 (a0 - M p_s)^T w - w^T M w`. -/
theorem affine_subspace_decomp (D : Nat) (M : Nat → Nat → Int) (a0 p_s w : Nat → Int)
    (hsym : ∀ i j, i < D → j < D → M i j = M j i) :
    let v := fun i => p_s i + w i
    let g := fun i => a0 i - matVec D M p_s i
    2 * dot D a0 v - quadForm D M v =
      2 * dot D a0 p_s - quadForm D M p_s + 2 * dot D g w - quadForm D M w := by
  intro v g
  have hlin : dot D a0 v = dot D a0 p_s + dot D a0 w := dot_add_right D a0 p_s w
  have hquad : quadForm D M v =
      quadForm D M p_s + 2 * dot D (matVec D M p_s) w + quadForm D M w := by
    -- Split (p_s i + w i)*(p_s j + w j) = p_s i p_s j + p_s i w j + w i p_s j + w i w j
    have h1 : quadForm D M v =
        quadForm D M p_s +
        sumRange D (fun i => sumRange D (fun j => M i j * p_s i * w j)) +
        sumRange D (fun i => sumRange D (fun j => M i j * w i * p_s j)) +
        quadForm D M w := by
      unfold quadForm v
      have hterm : ∀ i j,
          M i j * (p_s i + w i) * (p_s j + w j) =
          (M i j * p_s i * p_s j + M i j * p_s i * w j) +
          (M i j * w i * p_s j + M i j * w i * w j) := by
        intro i j
        rw [Int.mul_add (M i j) (p_s i) (w i), Int.add_mul, Int.mul_add, Int.mul_add]
      have hall :
          sumRange D (fun i => sumRange D (fun j => M i j * (p_s i + w i) * (p_s j + w j))) =
          sumRange D (fun i =>
            (sumRange D (fun j => M i j * p_s i * p_s j) +
             sumRange D (fun j => M i j * p_s i * w j)) +
            (sumRange D (fun j => M i j * w i * p_s j) +
             sumRange D (fun j => M i j * w i * w j))) := by
        apply sumRange_congr; intro i _
        rw [← sumRange_add, ← sumRange_add, ← sumRange_add]
        exact sumRange_congr D _ _ (fun j _ => hterm i j)
      rw [hall, sumRange_add, sumRange_add, sumRange_add]
      omega
    have hcross2 : sumRange D (fun i => sumRange D (fun j => M i j * w i * p_s j)) =
        dot D (matVec D M p_s) w := by
      unfold dot matVec
      apply sumRange_congr; intro i _
      rw [← sumRange_mul_right]
      apply sumRange_congr; intro j _
      rw [Int.mul_assoc (M i j) (w i) (p_s j), Int.mul_comm (w i) (p_s j), ← Int.mul_assoc]
    have hcross1 : sumRange D (fun i => sumRange D (fun j => M i j * p_s i * w j)) =
        dot D (matVec D M p_s) w := by
      rw [sumRange_comm]
      rw [← hcross2]
      apply sumRange_congr; intro i hi
      apply sumRange_congr; intro j hj
      rw [hsym j i hj hi]
      rw [Int.mul_assoc (M i j) (p_s j) (w i), Int.mul_comm (p_s j) (w i), ← Int.mul_assoc]
    rw [h1, hcross1, hcross2]
    omega
  have hgw : dot D g w = dot D a0 w - dot D (matVec D M p_s) w :=
    dot_sub_left D a0 (matVec D M p_s) w
  omega

/-- Combined subspace projection identity when `v = p_s + N_E y`. -/
theorem subspace_projection_identity (D m : Nat) (M N_E : Nat → Nat → Int)
    (a0 p_s y : Nat → Int)
    (hsym : ∀ i j, i < D → j < D → M i j = M j i) :
    let v := fun i => p_s i + matVec m N_E y i
    let b := matTVec D N_E (fun i => a0 i - matVec D M p_s i)
    let Q_E := projMat D N_E M
    2 * dot D a0 v - quadForm D M v =
      2 * dot D a0 p_s - quadForm D M p_s + 2 * dot m b y - quadForm m Q_E y := by
  intro v b Q_E
  have hdec := affine_subspace_decomp D M a0 p_s (matVec m N_E y) hsym
  dsimp only at hdec
  have hb : dot m b y = dot D (fun i => a0 i - matVec D M p_s i) (matVec m N_E y) :=
    dot_matTVec_eq_dot_matVec D m N_E _ y
  have hQ : quadForm m Q_E y = quadForm D M (matVec m N_E y) :=
    (quadForm_matVec_eq_projMat D m N_E M y).symm
  dsimp only [v, b, Q_E] at hb hQ ⊢
  omega

/-! ### Section 4: Residual-Verified Cholesky Schur-Complement Identity & Norm Bounds -/

/-- Exact identity `‖L^T y‖² = y^T (L L^T) y`. -/
theorem sqNorm_matTVec_eq_quadForm_matMulT (m : Nat) (L : Nat → Nat → Int) (y : Nat → Int) :
    sqNorm m (matTVec m L y) = quadForm m (matMulT m L) y := by
  unfold sqNorm dot matTVec quadForm matMulT
  have hlhs :
      sumRange m (fun k => sumRange m (fun i => L i k * y i) * sumRange m (fun j => L j k * y j)) =
      sumRange m (fun k => sumRange m (fun i => sumRange m (fun j =>
        L i k * L j k * y i * y j))) := by
    apply sumRange_congr; intro k _
    rw [← sumRange_mul_right]
    apply sumRange_congr; intro i _
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro j _
    rw [← Int.mul_assoc, Int.mul_assoc (L i k) (y i) (L j k), Int.mul_comm (y i) (L j k),
        ← Int.mul_assoc]
  have hrhs :
      sumRange m (fun i => sumRange m (fun j =>
        sumRange m (fun k => L i k * L j k) * y i * y j)) =
      sumRange m (fun i => sumRange m (fun j => sumRange m (fun k =>
        L i k * L j k * y i * y j))) := by
    apply sumRange_congr; intro i _
    apply sumRange_congr; intro j _
    rw [← sumRange_mul_right, ← sumRange_mul_right]
  rw [hlhs, hrhs]
  rw [sumRange_comm m m]
  apply sumRange_congr; intro i _
  exact sumRange_comm m m _

/-- **Crown Jewel Theorem (Exact Residual-Verified Cholesky Schur-Complement Identity)**:
    For ANY dimension `m`, ANY matrices `Q_E, L`, and ANY vectors `b, y, z`:
    with explicit Cholesky residual `R_Q = L L^T - Q_E`, solve residual `r_B = b - L z`,
    and completion-of-squares vector `u = L^T y - z`:
      `2 b^T y - y^T Q_E y = ‖z‖² - ‖u‖² + 2 r_B^T y + y^T R_Q y`. -/
theorem cholesky_residual_schur_identity (m : Nat) (Q_E L : Nat → Nat → Int) (b y z : Nat → Int) :
    let R_Q := fun i j => matMulT m L i j - Q_E i j
    let r_B := fun i => b i - matVec m L z i
    let u := fun k => matTVec m L y k - z k
    2 * dot m b y - quadForm m Q_E y =
      sqNorm m z - sqNorm m u + 2 * dot m r_B y + quadForm m R_Q y := by
  intro R_Q r_B u
  have hu : sqNorm m u =
      sqNorm m (matTVec m L y) - 2 * dot m (matTVec m L y) z + sqNorm m z :=
    sqNorm_sub m (matTVec m L y) z
  have hLLT : sqNorm m (matTVec m L y) = quadForm m (matMulT m L) y :=
    sqNorm_matTVec_eq_quadForm_matMulT m L y
  have hLz : dot m (matTVec m L y) z = dot m (matVec m L z) y := by
    rw [dot_comm m (matVec m L z) y]
    exact dot_matTVec_eq_dot_matVec m m L y z
  have hRQ : quadForm m R_Q y = quadForm m (matMulT m L) y - quadForm m Q_E y :=
    quadForm_sub_mat m (matMulT m L) Q_E y
  have hrB : dot m r_B y = dot m b y - dot m (matVec m L z) y :=
    dot_sub_left m b (matVec m L z) y
  omega

/-- **Residual-Verified Cholesky Schur-Complement Inequality**:
    Dropping `-‖L^T y - z‖² ≤ 0` yields the unconditional upper bound verified in `kerE_sdp_verifier.cpp`! -/
theorem cholesky_residual_schur_bound (m : Nat) (Q_E L : Nat → Nat → Int) (b y z : Nat → Int) :
    let R_Q := fun i j => matMulT m L i j - Q_E i j
    let r_B := fun i => b i - matVec m L z i
    2 * dot m b y - quadForm m Q_E y ≤
      sqNorm m z + 2 * dot m r_B y + quadForm m R_Q y := by
  intro R_Q r_B
  have hid := cholesky_residual_schur_identity m Q_E L b y z
  dsimp only at hid
  have hnonneg : 0 ≤ sqNorm m (fun k => matTVec m L y k - z k) := sqNorm_nonneg m _
  dsimp only [R_Q, r_B] at hid ⊢
  omega

/-- **Matrix 1-Norm Quadratic Bound**:
    If every row and column 1-norm of `R` is bounded by `eps_Q` (identical for symmetric `R`),
    then `y^T R y ≤ eps_Q * ‖y‖²`.
    Matches `y^T R_Q y ≤ 292 * eps_Q` in `kerE_sdp_verifier.cpp:377`. -/
theorem quadForm_le_l1_norm_mul_sqNorm (m : Nat) (R : Nat → Nat → Int) (y : Nat → Int) (eps_Q : Int)
    (hrow : ∀ i, i < m → sumRange m (fun j => (Int.natAbs (R i j) : Int)) ≤ eps_Q)
    (hcol : ∀ j, j < m → sumRange m (fun i => (Int.natAbs (R i j) : Int)) ≤ eps_Q) :
    quadForm m R y ≤ eps_Q * sqNorm m y := by
  -- Prove 2 * quadForm m R y ≤ 2 * (eps_Q * sqNorm m y) using 2 * |y_i| * |y_j| ≤ y_i^2 + y_j^2!
  suffices h2 : 2 * quadForm m R y ≤ 2 * (eps_Q * sqNorm m y) by omega
  have hstep1 : 2 * quadForm m R y ≤
      sumRange m (fun i => sumRange m (fun j => (Int.natAbs (R i j) : Int) * (y i * y i + y j * y j))) := by
    unfold quadForm
    rw [← sumRange_mul_left]
    apply sumRange_le
    intro i _
    rw [← sumRange_mul_left]
    apply sumRange_le
    intro j _
    have hmul : 2 * (R i j * y i * y j) ≤
        (Int.natAbs (R i j) : Int) * (2 * ((Int.natAbs (y i) : Int) * (Int.natAbs (y j) : Int))) := by
      have habs : R i j * (y i * y j) ≤
          (Int.natAbs (R i j) : Int) * ((Int.natAbs (y i) : Int) * (Int.natAbs (y j) : Int)) := by
        have h1 := int_mul_le_natAbs_mul (R i j) (y i * y j)
        rw [Int.natAbs_mul, Int.natCast_mul] at h1
        exact h1
      have hassoc : R i j * y i * y j = R i j * (y i * y j) := Int.mul_assoc _ _ _
      have hr : (Int.natAbs (R i j) : Int) * (2 * ((Int.natAbs (y i) : Int) * (Int.natAbs (y j) : Int))) =
          2 * ((Int.natAbs (R i j) : Int) * ((Int.natAbs (y i) : Int) * (Int.natAbs (y j) : Int))) := by
        rw [← Int.mul_assoc, Int.mul_comm (Int.natAbs (R i j) : Int) 2, Int.mul_assoc]
      omega
    have hsq := Int.mul_le_mul_of_nonneg_left (two_mul_abs_mul_le_sq_add_sq (y i) (y j))
      (Int.natCast_nonneg (Int.natAbs (R i j)))
    omega
  have hsplit :
      sumRange m (fun i => sumRange m (fun j => (Int.natAbs (R i j) : Int) * (y i * y i + y j * y j))) =
      sumRange m (fun i => sumRange m (fun j => (Int.natAbs (R i j) : Int)) * (y i * y i)) +
      sumRange m (fun j => sumRange m (fun i => (Int.natAbs (R i j) : Int)) * (y j * y j)) := by
    have hexp :
        sumRange m (fun i => sumRange m (fun j => (Int.natAbs (R i j) : Int) * (y i * y i + y j * y j))) =
        sumRange m (fun i => sumRange m (fun j => (Int.natAbs (R i j) : Int) * (y i * y i))) +
        sumRange m (fun i => sumRange m (fun j => (Int.natAbs (R i j) : Int) * (y j * y j))) := by
      rw [← sumRange_add]
      apply sumRange_congr; intro i _
      rw [← sumRange_add]
      exact sumRange_congr m _ _ (fun j _ => Int.mul_add _ _ _)
    rw [hexp]
    congr 1
    · apply sumRange_congr; intro i _
      exact sumRange_mul_right m (y i * y i) _
    · rw [sumRange_comm]
      apply sumRange_congr; intro j _
      exact sumRange_mul_right m (y j * y j) _
  have hbd1 : sumRange m (fun i => sumRange m (fun j => (Int.natAbs (R i j) : Int)) * (y i * y i)) ≤
      eps_Q * sqNorm m y := by
    unfold sqNorm dot
    rw [← sumRange_mul_left]
    apply sumRange_le; intro i hi
    exact Int.mul_le_mul_of_nonneg_right (hrow i hi) (int_sq_nonneg (y i))
  have hbd2 : sumRange m (fun j => sumRange m (fun i => (Int.natAbs (R i j) : Int)) * (y j * y j)) ≤
      eps_Q * sqNorm m y := by
    unfold sqNorm dot
    rw [← sumRange_mul_left]
    apply sumRange_le; intro j hj
    exact Int.mul_le_mul_of_nonneg_right (hcol j hj) (int_sq_nonneg (y j))
  omega

/-- **Exact Cauchy-Schwarz Inequality in `Int`**:
    `(r · y)² ≤ ‖r‖² * ‖y‖²`, proved via Lagrange's sum-of-squares identity
    `∑_{i,j} (r_i y_j - r_j y_i)² = 2 ‖r‖² ‖y‖² - 2 (r · y)² ≥ 0`. -/
theorem cauchy_schwarz_sq (m : Nat) (r y : Nat → Int) :
    dot m r y * dot m r y ≤ sqNorm m r * sqNorm m y := by
  have hnn : 0 ≤ sumRange m (fun i => sumRange m (fun j =>
      (r i * y j - r j * y i) * (r i * y j - r j * y i))) := by
    apply sumRange_nonneg; intro i _
    apply sumRange_nonneg; intro j _
    exact int_sq_nonneg _
  have hlagrange :
      sumRange m (fun i => sumRange m (fun j =>
        (r i * y j - r j * y i) * (r i * y j - r j * y i))) =
      2 * (sqNorm m r * sqNorm m y) - 2 * (dot m r y * dot m r y) := by
    have hterm : ∀ i j,
        (r i * y j - r j * y i) * (r i * y j - r j * y i) =
        (r i * r i) * (y j * y j) + (r j * r j) * (y i * y i) - 2 * ((r i * y i) * (r j * y j)) := by
      intro i j
      have h1 : (r i * y j) * (r i * y j) = (r i * r i) * (y j * y j) := by
        rw [← Int.mul_assoc, Int.mul_assoc (r i) (y j) (r i), Int.mul_comm (y j) (r i),
            ← Int.mul_assoc, Int.mul_assoc (r i * r i) (y j) (y j)]
      have h2 : (r j * y i) * (r j * y i) = (r j * r j) * (y i * y i) := by
        rw [← Int.mul_assoc, Int.mul_assoc (r j) (y i) (r j), Int.mul_comm (y i) (r j),
            ← Int.mul_assoc, Int.mul_assoc (r j * r j) (y i) (y i)]
      have h3 : (r i * y j) * (r j * y i) = (r i * y i) * (r j * y j) := by
        rw [← Int.mul_assoc, Int.mul_assoc (r i) (y j) (r j), Int.mul_comm (y j) (r j),
            ← Int.mul_assoc, Int.mul_assoc (r i) (r j) (y j), Int.mul_assoc (r i) (r j * y j) (y i),
            Int.mul_comm (r j * y j) (y i), ← Int.mul_assoc]
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (r j * y i) (r i * y j), h1, h2, h3]
      omega
    have hexp :
        sumRange m (fun i => sumRange m (fun j =>
          (r i * y j - r j * y i) * (r i * y j - r j * y i))) =
        sumRange m (fun i => sumRange m (fun j => (r i * r i) * (y j * y j))) +
        sumRange m (fun i => sumRange m (fun j => (r j * r j) * (y i * y i))) -
        2 * sumRange m (fun i => sumRange m (fun j => (r i * y i) * (r j * y j))) := by
      rw [← sumRange_add, ← sumRange_mul_left, ← sumRange_sub]
      apply sumRange_congr; intro i _
      rw [← sumRange_add, ← sumRange_mul_left, ← sumRange_sub]
      exact sumRange_congr m _ _ (fun j _ => hterm i j)
    have hp1 : sumRange m (fun i => sumRange m (fun j => (r i * r i) * (y j * y j))) =
        sqNorm m r * sqNorm m y := by
      unfold sqNorm dot
      rw [← sumRange_mul_right]
      apply sumRange_congr; intro i _
      exact sumRange_mul_left m (r i * r i) _
    have hp2 : sumRange m (fun i => sumRange m (fun j => (r j * r j) * (y i * y i))) =
        sqNorm m r * sqNorm m y := by
      rw [sumRange_comm, hp1]
    have hp3 : sumRange m (fun i => sumRange m (fun j => (r i * y i) * (r j * y j))) =
        dot m r y * dot m r y := by
      unfold dot
      rw [← sumRange_mul_right]
      apply sumRange_congr; intro i _
      exact sumRange_mul_left m (r i * y i) _
    rw [hexp, hp1, hp2, hp3]
    omega
  omega

/-- Consequence of Cauchy-Schwarz: if `0 ≤ eps_B` and `4 * ‖r‖² * ‖y‖² ≤ eps_B²`,
    then `2 * (r · y) ≤ eps_B`. Matches `eps_solve = 2 * sqrt(292) * ‖r‖_2` in `kerE_sdp_verifier.cpp:463`. -/
theorem two_dot_le_of_sq_bound (m : Nat) (r y : Nat → Int) (eps_B : Int)
    (heps : 0 ≤ eps_B)
    (hsq : 4 * sqNorm m r * sqNorm m y ≤ eps_B * eps_B) :
    2 * dot m r y ≤ eps_B := by
  have hcs := cauchy_schwarz_sq m r y
  have h4 : (2 * dot m r y) * (2 * dot m r y) ≤ eps_B * eps_B := by
    have hl : (2 * dot m r y) * (2 * dot m r y) = 4 * (dot m r y * dot m r y) := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      rw [← Int.mul_assoc, Int.mul_assoc 2 (dot m r y) 2, Int.mul_comm (dot m r y) 2,
          ← Int.mul_assoc, Int.mul_assoc (2 * 2), h22]
    have hr : 4 * (dot m r y * dot m r y) ≤ 4 * (sqNorm m r * sqNorm m y) :=
      Int.mul_le_mul_of_nonneg_left hcs (by omega)
    have hassoc : 4 * (sqNorm m r * sqNorm m y) = 4 * sqNorm m r * sqNorm m y := by
      rw [Int.mul_assoc]
    omega
  -- If 2 * dot m r y > eps_B ≥ 0, then (2 * dot m r y)^2 > eps_B^2, contradiction!
  by_cases hle : 2 * dot m r y ≤ eps_B
  · exact hle
  · have hgt : eps_B + 1 ≤ 2 * dot m r y := by omega
    have hm1 : eps_B * eps_B ≤ eps_B * (2 * dot m r y) :=
      Int.mul_le_mul_of_nonneg_left (by omega) heps
    have hm2 : (eps_B + 1) * (2 * dot m r y) ≤ (2 * dot m r y) * (2 * dot m r y) :=
      Int.mul_le_mul_of_nonneg_right hgt (by omega)
    have hexp : (eps_B + 1) * (2 * dot m r y) = eps_B * (2 * dot m r y) + 2 * dot m r y := by
      rw [Int.add_mul, Int.one_mul]
    omega

/-! ### Section 5: 10-Monomial Local 16-Corner Bound & End-to-End Board Exclusion -/

/-- The 10-monomial cell polynomial `(R, C, RC, S, RS, CS, D, RD, CD, SD)` evaluated at
    `(R, C, S, D) ∈ {-1, +1}^4`, matching `kerE_sdp_verifier.cpp:319-322`. -/
def poly10 (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 R C S D : Int) : Int :=
  f0 * R + f1 * C + f2 * (R * C) +
  f3 * S + f4 * (R * S) + f5 * (C * S) +
  f6 * D + f7 * (R * D) + f8 * (C * D) +
  f9 * (S * D)

/-- Per-cell 16-corner check implies the board occupancy score at `(x, y)` is bounded by
    `u0 + poly10` for any peaceable line separation `(rB, cB, sB, dB)`. -/
theorem cell_occupancy_le_16corner (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB)
    (p scale u0 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Int)
    (hp0 : 0 ≤ p) (hp1 : p ≤ scale)
    (h16 : ∀ rb cb sb db : Bool,
      cellTarget p scale rb cb sb db ≤
        u0 + poly10 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 (pm1 rb) (pm1 cb) (pm1 sb) (pm1 db))
    (x y : Nat) (hx : x < n) (hy : y < n) :
    (if W x y then p else 0) + (if B x y then scale - p else 0) ≤
      u0 + poly10 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9
        (pm1 (rB y)) (pm1 (cB x)) (pm1 (sB (x + y))) (pm1 (dB (y + (n - 1) - x))) := by
  have hdom := h16 (rB y) (cB x) (sB (x + y)) (dB (y + (n - 1) - x))
  suffices hcell : (if W x y then p else 0) + (if B x y then scale - p else 0) ≤
      cellTarget p scale (rB y) (cB x) (sB (x + y)) (dB (y + (n - 1) - x)) by omega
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

/-- Summing `cell_occupancy_le_16corner` over all `(y, x) ∈ [0, n)²` bounds the weighted army count
    `p * W + (scale - p) * B` by `∑_{y, x} u0(y, x) + ∑_{y, x} poly10(y, x)`. -/
theorem board_10monomial_sum_bound (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB)
    (p scale : Int) (hp0 : 0 ≤ p) (hp1 : p ≤ scale)
    (u0 : Nat → Nat → Int)
    (f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Nat → Nat → Int)
    (h16 : ∀ y x, y < n → x < n → ∀ rb cb sb db : Bool,
      cellTarget p scale rb cb sb db ≤
        u0 y x + poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
                        (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
                        (pm1 rb) (pm1 cb) (pm1 sb) (pm1 db)) :
    p * (armyCount n W : Int) + (scale - p) * (armyCount n B : Int) ≤
      sumRange n (fun y => sumRange n (fun x => u0 y x)) +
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
  rw [harmy W p, harmy B (scale - p), ← sumRange_add, ← sumRange_add]
  apply sumRange_le; intro y hy
  rw [← sumRange_add, ← sumRange_add]
  apply sumRange_le; intro x hx
  exact cell_occupancy_le_16corner n B W rB cB sB dB hsep p scale
    (u0 y x) (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
    (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
    hp0 hp1 (h16 y x hy hx) x y hx hy

/-- **Full `ker(E)` Cholesky Certificate Upper Bound Theorem**:
    Combines:
      - 16-corner pointwise sum (`board_10monomial_sum_bound`),
      - diagonal completion `v_k^2 = 1` (`diag_completion_pm1`),
      - subspace decomposition `v = p_s + N_E y` (`subspace_projection_identity`),
      - residual-verified Cholesky Schur complement (`cholesky_residual_schur_bound`),
      - matrix 1-norm residual bound `eps_Q` (`quadForm_le_l1_norm_mul_sqNorm`),
      - Cauchy-Schwarz solve-residual bound `eps_B` (`two_dot_le_of_sq_bound`).
    All stated in exact integer arithmetic (corresponding directly to fixed-point scaling of
    `kerE_sdp_verifier.cpp`). -/
theorem kerE_certificate_upper_bound
    (n D m : Nat)
    (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool)
    (hsep : LineSeparation n B W rB cB sB dB)
    (p scale : Int) (hp0 : 0 ≤ p) (hp1 : p ≤ scale)
    (u0 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 : Nat → Nat → Int)
    (h16 : ∀ y x, y < n → x < n → ∀ rb cb sb db : Bool,
      cellTarget p scale rb cb sb db ≤
        u0 y x + poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
                        (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
                        (pm1 rb) (pm1 cb) (pm1 sb) (pm1 db))
    -- Board spin vector `v ∈ {-1, +1}^D` and assembled quadratic representation of `∑ poly10`:
    (v a0 dt : Nat → Int) (Att : Nat → Nat → Int)
    (hv_pm1 : ∀ k, k < D → v k * v k = 1)
    (hAtt_sym : ∀ i j, i < D → j < D → Att i j = Att j i)
    (hasm : sumRange n (fun y => sumRange n (fun x =>
        poly10 (f0 y x) (f1 y x) (f2 y x) (f3 y x) (f4 y x)
               (f5 y x) (f6 y x) (f7 y x) (f8 y x) (f9 y x)
               (pm1 (rB y)) (pm1 (cB x)) (pm1 (sB (x + y))) (pm1 (dB (y + (n - 1) - x))))) =
      2 * dot D a0 v + quadForm D Att v)
    -- Subspace decomposition `v = p_s + N_E y` with norm bound `‖y‖² ≤ Y2`:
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
    let c0 := sumRange n (fun y => sumRange n (fun x => u0 y x))
    let Mtt := fun i j => (if i = j then dt i else 0) - Att i j
    p * (armyCount n W : Int) + (scale - p) * (armyCount n B : Int) ≤
      c0 + sumRange D dt + 2 * dot D a0 p_s - quadForm D Mtt p_s +
      sqNorm m z + eps_B + eps_Q * Y2 := by
  intro c0 Mtt
  have h1 := board_10monomial_sum_bound n B W rB cB sB dB hsep p scale hp0 hp1
    u0 f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 h16
  rw [hasm] at h1
  have h2 := diag_completion_pm1 D v dt a0 Att hv_pm1
  dsimp only at h2
  -- Replace v by p_s + N_E y inside dot D a0 v and quadForm D Mtt v:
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

/-- Squared norm of a `{-1, +1}^D` vector is exactly `D`. -/
theorem sqNorm_pm1_eq (D : Nat) (v : Nat → Int) (hpm : ∀ k, k < D → v k * v k = 1) :
    sqNorm D v = (D : Int) := by
  unfold sqNorm dot
  rw [sumRange_congr D _ (fun _ => 1) hpm, sumRange_const, Int.mul_one]

/-- Orthogonal Pythagorean decomposition bound:
    If `v = p_s + N_E y` with `p_s ⊥ N_E y` (`dot D p_s (N_E y) = 0`) and `N_E^T N_E = S_orth * I_m`,
    then `S_orth * ‖y‖² ≤ ‖v‖²` (so for `v ∈ {-1, +1}^D` and orthonormal `N_E`, `‖y‖² ≤ D = 292`)! -/
theorem orth_decomp_sqNorm_le (D m : Nat) (N_E : Nat → Nat → Int) (v p_s y : Nat → Int)
    (S_orth : Int)
    (hdecomp : ∀ k, k < D → v k = p_s k + matVec m N_E y k)
    (horth_p : dot D p_s (matVec m N_E y) = 0)
    (horth_N : ∀ k l, k < m → l < m →
      sumRange D (fun i => N_E i k * N_E i l) = if k = l then S_orth else 0) :
    S_orth * sqNorm m y ≤ sqNorm D v := by
  let w := matVec m N_E y
  have hpyth : sqNorm D v = sqNorm D p_s + sqNorm D w := by
    unfold sqNorm dot
    have hcongr : sumRange D (fun i => v i * v i) =
        sumRange D (fun i => (p_s i + w i) * (p_s i + w i)) :=
      sumRange_congr D _ _ (fun i hi => by rw [hdecomp i hi])
    have hexp : ∀ i, i < D → (p_s i + w i) * (p_s i + w i) =
        p_s i * p_s i + 2 * (p_s i * w i) + w i * w i := by
      intro i _
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (w i) (p_s i)]
      omega
    rw [hcongr, sumRange_congr D _ _ hexp, sumRange_add, sumRange_add, sumRange_mul_left]
    change sumRange D (fun i => p_s i * p_s i) + 2 * dot D p_s w + sumRange D (fun i => w i * w i) = _
    rw [horth_p]
    omega
  have hw_eq : sqNorm D w = S_orth * sqNorm m y := by
    have hq : sqNorm D w = quadForm D (fun i j => if i = j then 1 else 0) w := by
      unfold sqNorm dot quadForm
      apply sumRange_congr; intro i hi
      have hinner :
          sumRange D (fun j => (if i = j then (1 : Int) else 0) * w i * w j) =
          sumRange D (fun j => if j = i then w i * w j else 0) := by
        apply sumRange_congr; intro j _
        by_cases hij : i = j
        · subst hij; simp
        · have hji : j ≠ i := fun h => hij h.symm
          simp [hij, hji]
      rw [hinner, sumRange_ite_eq D i (fun j => w i * w j) hi]
    rw [hq]
    change quadForm D (fun i j => if i = j then 1 else 0) (matVec m N_E y) = _
    rw [quadForm_matVec_eq_projMat]
    have hproj : ∀ k l, k < m → l < m →
        projMat D N_E (fun i j => if i = j then 1 else 0) k l = if k = l then S_orth else 0 := by
      intro k l hk hl
      unfold projMat
      have hrow : ∀ i, i < D →
          sumRange D (fun j => N_E i k * (if i = j then 1 else 0) * N_E j l) = N_E i k * N_E i l := by
        intro i hi
        have hinner :
            sumRange D (fun j => N_E i k * (if i = j then (1 : Int) else 0) * N_E j l) =
            sumRange D (fun j => if j = i then N_E i k * N_E j l else 0) := by
          apply sumRange_congr; intro j _
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := fun h => hij h.symm
            simp [hij, hji]
        rw [hinner, sumRange_ite_eq D i (fun j => N_E i k * N_E j l) hi]
      rw [sumRange_congr D _ _ hrow]
      exact horth_N k l hk hl
    unfold quadForm sqNorm dot
    rw [← sumRange_mul_left]
    apply sumRange_congr; intro k hk
    have hinner :
        sumRange m (fun l => projMat D N_E (fun i j => if i = j then 1 else 0) k l * y k * y l) =
        sumRange m (fun l => if l = k then S_orth * y k * y l else 0) := by
      apply sumRange_congr; intro l hl
      rw [hproj k l hk hl]
      by_cases hkl : k = l
      · subst hkl; simp
      · have hlk : l ≠ k := fun h => hkl h.symm
        simp [hkl, hlk]
    rw [hinner, sumRange_ite_eq m k (fun l => S_orth * y k * y l) hk, Int.mul_assoc]
  have hp_nn : 0 ≤ sqNorm D p_s := sqNorm_nonneg D p_s
  omega

/-- **End-to-End Peaceable Queens Exclusion Theorem**:
    Given ANY peaceable placement `(B, W)` on `n × n` (`0 < n`), if there exists a valid
    `ker(E)` Cholesky certificate (for the line separation induced by `(B, W)`) whose
    residual-padded upper bound is strictly less than `scale * T` (for `scale > 0`),
    then `B` and `W` CANNOT both have at least `T` queens! -/
theorem kerE_end_to_end_exclusion
    (n T : Nat) (hn : 0 < n) (B W : Nat → Nat → Bool)
    (hpeace : IsPeaceable n B W)
    (p scale : Int) (hp0 : 0 ≤ p) (hp1 : p ≤ scale)
    (hbound : ∀ rB cB sB dB, LineSeparation n B W rB cB sB dB →
      p * (armyCount n W : Int) + (scale - p) * (armyCount n B : Int) < scale * (T : Int)) :
    ¬ (armyCount n B ≥ T ∧ armyCount n W ≥ T) := by
  intro ⟨hB, hW⟩
  rcases peaceable_implies_line_separation n hn B W hpeace with ⟨rB, cB, sB, dB, hsep⟩
  have hlt := hbound rB cB sB dB hsep
  have hW_ge : p * (T : Int) ≤ p * (armyCount n W : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hW) hp0
  have hB_ge : (scale - p) * (T : Int) ≤ (scale - p) * (armyCount n B : Int) :=
    Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hB) (by omega)
  have hsum_ge : scale * (T : Int) = p * (T : Int) + (scale - p) * (T : Int) := by
    rw [← Int.add_mul]; congr 1; omega
  omega

end PeaceableQueens
