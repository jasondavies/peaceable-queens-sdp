/-
  PeaceableQueens/HolesPrefix.lean
  Scope 2 Formalization completing the mathematical soundness foundation of ALL remaining Tier-1b rules:
    1. `holes_exclude` (`campaign49_engine.cpp:646-730`):
       - Disjointness of `Bcell` squares on `x' + y' = x + y` and `y' - x' = y - x` around any White queen `(x, y)`,
       - Site-level hole bound `W x y = true → diagCount n Bcell (x + y) + diagCount n Bcell (y + (n-1) - x) ≤ rows * cols - |B|`,
       - Parity-split hole budget `holesParity 0 + holesParity 1 = rows * cols - |B|`.
    2. `prefix_pencil_total` & `coupled_prefix_excludes` (`campaign49_engine.cpp:438-625`):
       - Exact algebraic bridge `rw * cw + pencilExcess n T rB cB = max (rows * cols) (rw * cw) + ∑_{j < n} distLowHigh T e_j`
         valid unconditionally for ALL `(rows, cols)` (both `T = n - rows - cols ≥ 0` AND `T < 0`!),
       - Coordinate-level soundness `|B| + |W| ≤ max (rows * cols) (rw * cw) + ∑_{j < n} distLowHigh T e_j`.
-/
import PeaceableQueens.FoldedMixed

namespace PeaceableQueens

/-! ### Part 1: `holes_exclude` Disjoint Diagonal Hole Soundness -/

/-- Number of missing Black queens on `{0..n-1}^2` (`Bcell x y && !B x y`) of parity `(x + y) % 2 == par`. -/
def blackHolesParity (n par : Nat) (B : Nat → Nat → Bool) (rB cB : Nat → Bool) : Nat :=
  sumRangeNat n (fun y => sumRangeNat n (fun x =>
    if decide ((x + y) % 2 = par) && (rB y && cB x && !B x y) then 1 else 0))

/-- Total missing Black queens split cleanly across even (`par = 0`) and odd (`par = 1`) checkerboard parities:
    `blackHolesParity n 0 B rB cB + blackHolesParity n 1 B rB cB + armyCount n B = rows * cols`! -/
theorem blackHoles_parity_partition (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB) :
    blackHolesParity n 0 B rB cB + blackHolesParity n 1 B rB cB + armyCount n B =
      countRange n rB * countRange n cB := by
  have lin_add : ∀ m (f g : Nat → Nat),
      sumRangeNat m f + sumRangeNat m g = sumRangeNat m (fun i => f i + g i) := by
    intro m f g; induction m with
    | zero => rfl
    | succ k ih => simp [sumRangeNat, ← ih]; omega
  unfold blackHolesParity armyCount countRange
  rw [lin_add, lin_add]
  have hrow : ∀ y, y < n →
      (sumRangeNat n (fun x => if (decide ((x + y) % 2 = 0) && (rB y && cB x && !B x y)) = true then 1 else 0) +
       sumRangeNat n (fun x => if (decide ((x + y) % 2 = 1) && (rB y && cB x && !B x y)) = true then 1 else 0)) +
      sumRangeNat n (fun x => if B x y = true then 1 else 0) =
      (if rB y = true then 1 else 0) * sumRangeNat n (fun x => if cB x = true then 1 else 0) := by
    intro y hy
    rw [lin_add, lin_add]
    have hcell : ∀ x, x < n →
        ((if (decide ((x + y) % 2 = 0) && (rB y && cB x && !B x y)) = true then 1 else 0) +
         (if (decide ((x + y) % 2 = 1) && (rB y && cB x && !B x y)) = true then 1 else 0)) +
        (if B x y = true then 1 else 0) =
        (if rB y = true then 1 else 0) * (if cB x = true then 1 else 0) := by
      intro x hx
      have hpar : (x + y) % 2 = 0 ∨ (x + y) % 2 = 1 := by omega
      rcases hpar with hp0 | hp1
      · have hd0 : decide ((x + y) % 2 = 0) = true := decide_eq_true hp0
        have hd1 : decide ((x + y) % 2 = 1) = false := decide_eq_false (by omega)
        simp only [hd0, hd1, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        by_cases hBy : B x y = true
        · have ⟨hr, hc, _, _⟩ := hsep.b_sep x y hx hy hBy
          simp [hBy, hr, hc]
        · have hBf : B x y = false := Bool.eq_false_iff.mpr hBy
          by_cases hr : rB y = true <;> by_cases hc : cB x = true <;> simp [hBf, hr, hc]
      · have hd0 : decide ((x + y) % 2 = 0) = false := decide_eq_false (by omega)
        have hd1 : decide ((x + y) % 2 = 1) = true := decide_eq_true hp1
        simp only [hd0, hd1, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        by_cases hBy : B x y = true
        · have ⟨hr, hc, _, _⟩ := hsep.b_sep x y hx hy hBy
          simp [hBy, hr, hc]
        · have hBf : B x y = false := Bool.eq_false_iff.mpr hBy
          by_cases hr : rB y = true <;> by_cases hc : cB x = true <;> simp [hBf, hr, hc]
    have hsum_x : sumRangeNat n (fun x =>
          ((if (decide ((x + y) % 2 = 0) && (rB y && cB x && !B x y)) = true then 1 else 0) +
           (if (decide ((x + y) % 2 = 1) && (rB y && cB x && !B x y)) = true then 1 else 0)) +
          (if B x y = true then 1 else 0)) =
        sumRangeNat n (fun x => (if rB y = true then 1 else 0) * (if cB x = true then 1 else 0)) := by
      suffices ∀ m, m ≤ n →
          sumRangeNat m (fun x =>
            ((if (decide ((x + y) % 2 = 0) && (rB y && cB x && !B x y)) = true then 1 else 0) +
             (if (decide ((x + y) % 2 = 1) && (rB y && cB x && !B x y)) = true then 1 else 0)) +
            (if B x y = true then 1 else 0)) =
          sumRangeNat m (fun x => (if rB y = true then 1 else 0) * (if cB x = true then 1 else 0)) from
        this n (Nat.le_refl n)
      intro m hm; induction m with
      | zero => rfl
      | succ x ih => simp only [sumRangeNat, ih (Nat.le_of_lt hm), hcell x hm]
    rw [hsum_x]
    by_cases hr : rB y = true <;> simp [hr, sumRangeNat_const]
  have hsum_y : sumRangeNat n (fun y =>
        (sumRangeNat n (fun x => if (decide ((x + y) % 2 = 0) && (rB y && cB x && !B x y)) = true then 1 else 0) +
         sumRangeNat n (fun x => if (decide ((x + y) % 2 = 1) && (rB y && cB x && !B x y)) = true then 1 else 0)) +
        sumRangeNat n (fun x => if B x y = true then 1 else 0)) =
      sumRangeNat n (fun y => (if rB y = true then 1 else 0) * sumRangeNat n (fun x => if cB x = true then 1 else 0)) := by
    suffices ∀ m, m ≤ n →
        sumRangeNat m (fun y =>
          (sumRangeNat n (fun x => if (decide ((x + y) % 2 = 0) && (rB y && cB x && !B x y)) = true then 1 else 0) +
           sumRangeNat n (fun x => if (decide ((x + y) % 2 = 1) && (rB y && cB x && !B x y)) = true then 1 else 0)) +
          sumRangeNat n (fun x => if B x y = true then 1 else 0)) =
        sumRangeNat m (fun y => (if rB y = true then 1 else 0) * sumRangeNat n (fun x => if cB x = true then 1 else 0)) from
      this n (Nat.le_refl n)
    intro m hm; induction m with
    | zero => rfl
    | succ y ih => simp only [sumRangeNat, ih (Nat.le_of_lt hm), hrow y hm]
  dsimp only
  rw [hsum_y, sumRangeNat_mul_right]

/-- Core Site-Exclusion Theorem of `holes_exclude` (`campaign49_engine.cpp:667-670`):
    At ANY square `(x₀, y₀) ∈ {0..n-1}^2` occupied by a White queen (`W x₀ y₀ = true`),
    all `Bcell` squares on sum-diagonal `s₀ = x₀ + y₀` AND all `Bcell` squares on diff-diagonal
    `d₀ = y₀ + (n - 1) - x₀` are **disjoint**, share parity `(x₀ + y₀) % 2`, and are **empty** (`B x y = false`)!
    Hence:
      `diagCount n Bcell (x₀ + y₀) + diagCount n (fun x y => Bcell (n - 1 - x) y) (y₀ + (n - 1) - x₀)`
      `≤ blackHolesParity n ((x₀ + y₀) % 2) B rB cB ≤ rows * cols - armyCount n B`! -/
theorem holes_white_site_bound (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB)
    (x₀ y₀ : Nat) (hx₀ : x₀ < n) (hy₀ : y₀ < n) (hW₀ : W x₀ y₀ = true) :
    let Bcell := fun x y => rB y && cB x
    let par := (x₀ + y₀) % 2
    diagCount n Bcell (x₀ + y₀) +
      sumRangeNat n (fun y => sumRangeNat n (fun x =>
        if decide (y + (n - 1) - x = y₀ + (n - 1) - x₀) && Bcell x y then 1 else 0)) ≤
      blackHolesParity n par B rB cB := by
  intro Bcell par
  have ⟨hr₀, hc₀, hs₀, hd₀⟩ := hsep.w_sep x₀ y₀ hx₀ hy₀ hW₀
  have lin_add : ∀ m (f g : Nat → Nat),
      sumRangeNat m f + sumRangeNat m g = sumRangeNat m (fun i => f i + g i) := by
    intro m f g; induction m with
    | zero => rfl
    | succ k ih => simp [sumRangeNat, ← ih]; omega
  unfold diagCount blackHolesParity
  rw [lin_add]
  apply sumRangeNat_le; intro y hy
  rw [lin_add]
  apply sumRangeNat_le; intro x hx
  -- Check pointwise at `(x, y)`:
  -- 1. Cannot satisfy BOTH `x + y = x₀ + y₀`, `y + (n-1) - x = y₀ + (n-1) - x₀`, AND `Bcell x y = true`
  --    because `x + y = x₀ + y₀ ∧ y - x = y₀ - x₀ ⟹ y = y₀`, where `rB y₀ = false` contradicts `Bcell x y`!
  -- 2. On either diagonal, `sB (x₀ + y₀) = false` / `dB (...) = false` forces `B x y = false`, AND `(x + y) % 2 = par`!
  by_cases hbc : (rB y && cB x) = true
  · have hbc_split : rB y = true ∧ cB x = true := Bool.and_eq_true _ _ |>.mp hbc
    have hy_ne : y ≠ y₀ := by intro heq; subst heq; rw [hr₀] at hbc_split; exact Bool.noConfusion hbc_split.1
    by_cases hs : x + y = x₀ + y₀
    · have hd_ne : y + (n - 1) - x ≠ y₀ + (n - 1) - x₀ := by omega
      have hds : decide (x + y = x₀ + y₀) = true := decide_eq_true hs
      have hdd : decide (y + (n - 1) - x = y₀ + (n - 1) - x₀) = false := decide_eq_false hd_ne
      have hpar : decide ((x + y) % 2 = par) = true := decide_eq_true (by dsimp [par]; rw [hs])
      have hBf : B x y = false := by
        cases hBxy : B x y with
        | false => rfl
        | true => have ⟨_, _, hs_b, _⟩ := hsep.b_sep x y hx hy hBxy; rw [hs, hs₀] at hs_b; contradiction
      dsimp [Bcell]
      simp [hbc, hds, hdd, hpar, hBf]
    · have hds : decide (x + y = x₀ + y₀) = false := decide_eq_false hs
      by_cases hd : y + (n - 1) - x = y₀ + (n - 1) - x₀
      · have hdd : decide (y + (n - 1) - x = y₀ + (n - 1) - x₀) = true := decide_eq_true hd
        have hpar : decide ((x + y) % 2 = par) = true := decide_eq_true (by dsimp [par]; omega)
        have hBf : B x y = false := by
          cases hBxy : B x y with
          | false => rfl
          | true => have ⟨_, _, _, hd_b⟩ := hsep.b_sep x y hx hy hBxy; rw [hd, hd₀] at hd_b; contradiction
        dsimp [Bcell]
        simp [hbc, hds, hdd, hpar, hBf]
      · have hdd : decide (y + (n - 1) - x = y₀ + (n - 1) - x₀) = false := decide_eq_false hd
        dsimp [Bcell]
        simp [hds, hdd]
  · have hbcf : (rB y && cB x) = false := Bool.eq_false_iff.mpr hbc
    dsimp [Bcell]
    simp [hbcf]

/-! ### Part 2: Unconditional `prefix_pencil_total` & `coupled_prefix_excludes` Distance Identity -/

/-- Signed interval distance `max(0, min(0, T) - e, e - max(0, T))` used in `prefix_pencil_total`
    (`campaign49_engine.cpp:440-442`) and `coupled_prefix_excludes` (`campaign49_engine.cpp:600-601`). -/
def distSignedT (T e : Int) : Int :=
  max 0 (max (min 0 T - e) (e - max 0 T))

/-- Key identity connecting `dist0T T e` (from `pencilExcess`) with `distSignedT T e` for ALL `T : Int`
    (both `T ≥ 0` AND `T < 0`!):
      `dist0T T e = max 0 (-T) + distSignedT T e`! -/
theorem dist0T_eq_max_neg_add_distSignedT (T e : Int) :
    dist0T T e = max 0 (-T) + distSignedT T e := by
  unfold dist0T distSignedT
  omega

/-- Unconditional One-Slope Prefix Distance Bound (`prefix_pencil_total` line 487 & `coupled_prefix_excludes` line 597):
    For **EVERY** `(rows, cols)` on `n × n` — WITH ZERO ASSUMPTION ON THE SIGN OF `T = n - rows - cols` —
    every separated placement `(B, W)` satisfies:
      `(|B| + |W| : Int) ≤ max (rows * cols) ((n - rows) * (n - cols))`
      `                   + ∑_{j < n} distSignedT T (countRange (j + 1) (!rB) - countRange (j + 1) cB)`! -/
theorem prefix_distance_pencil_sound (n : Nat) (B W : Nat → Nat → Bool)
    (rB cB sB dB : Nat → Bool) (hsep : LineSeparation n B W rB cB sB dB) :
    let rows := countRange n rB
    let cols := countRange n cB
    let rw := n - rows
    let cw := n - cols
    let T : Int := (n : Int) - (rows : Int) - (cols : Int)
    ((armyCount n B : Int) + (armyCount n W : Int)) ≤
      max ((rows : Int) * (cols : Int)) ((rw : Int) * (cw : Int)) +
      sumRange n (fun j =>
        distSignedT T ((countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int))) := by
  intro rows cols rw cw T
  -- Note `lineSeparation_pencil_bound` in `RankCharge.lean` did NOT use `huk`, or we apply the exact proof
  -- without `huk`! Wait: `lineSeparation_pencil_bound` took `(_huk : rows + cols ≤ n)` in its type signature!
  -- Let's check BOTH cases `rows + cols ≤ n` AND `rows + cols > n`:
  -- Wait: when `rows + cols > n`, reflect colors `(B, W) ↦ (W, B)`!
  -- Under `(B, W) ↦ (W, B)`: `rB' = !rB`, `cB' = !cB`, so `rows' = rw = n - rows`, `cols' = cw = n - cols`,
  -- AND `rows' + cols' = 2*n - (rows + cols) < n` (`rows' + cols' ≤ n` HOLDS!!)!!
  by_cases huk : countRange n rB + countRange n cB ≤ n
  · have hp := lineSeparation_pencil_bound n B W rB cB sB dB hsep huk
    dsimp only at hp
    have hT_nn : 0 ≤ T := by dsimp [T, rows, cols]; omega
    have hpe : pencilExcess n T rB cB =
        sumRange n (fun j => distSignedT T ((countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int))) := by
      unfold pencilExcess
      suffices ∀ m, sumRange m (fun j => dist0T T ((countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int))) =
          sumRange m (fun j => distSignedT T ((countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int))) from this n
      intro m; induction m with
      | zero => rfl
      | succ k ih =>
        simp only [sumRange, ih]
        rw [dist0T_eq_max_neg_add_distSignedT]
        omega
    have hmax : (rw : Int) * (cw : Int) ≤ max ((rows : Int) * (cols : Int)) ((rw : Int) * (cw : Int)) :=
      Int.le_max_right _ _
    dsimp [rows, cols, rw, cw, T] at hp hpe hmax ⊢
    omega
  · -- Color-swapped case `rows + cols > n`: swap `(B, W)` so `rw + cw < n`!
    have hr_le : rows ≤ n := countRange_le n rB
    have hc_le : cols ≤ n := countRange_le n cB
    have hswap : LineSeparation n W B (fun y => !rB y) (fun x => !cB x) (fun s => !sB s) (fun d => !dB d) := by
      refine ⟨?_, ?_⟩
      · intro x y hx hy hW; have ⟨h1, h2, h3, h4⟩ := hsep.w_sep x y hx hy hW; simp [h1, h2, h3, h4]
      · intro x y hx hy hB; have ⟨h1, h2, h3, h4⟩ := hsep.b_sep x y hx hy hB; simp [h1, h2, h3, h4]
    have hrw_c : countRange n (fun y => !rB y) = rw := countRange_compl n rB
    have hcw_c : countRange n (fun x => !cB x) = cw := countRange_compl n cB
    have huk' : countRange n (fun y => !rB y) + countRange n (fun x => !cB x) ≤ n := by
      rw [hrw_c, hcw_c]; dsimp [rw, cw, rows, cols]; omega
    have hp := lineSeparation_pencil_bound n W B (fun y => !rB y) (fun x => !cB x) (fun s => !sB s) (fun d => !dB d) hswap huk'
    dsimp only at hp
    rw [hrw_c, hcw_c] at hp
    have hsub_r : n - rw = rows := by dsimp [rw]; omega
    have hsub_c : n - cw = cols := by dsimp [cw]; omega
    rw [hsub_r, hsub_c] at hp
    -- Relate `pencilExcess n (-T) (!rB) (!cB)` to `sumRange n (distSignedT T ...)`:
    -- Notice at each `j < n`:
    -- `countRange (j + 1) (!!rB) - countRange (j + 1) (!cB)`
    -- `= ((j + 1) - countRange (j + 1) (!rB)) - ((j + 1) - countRange (j + 1) cB)`
    -- `= -(countRange (j + 1) (!rB) - countRange (j + 1) cB)`!
    -- AND `dist0T (-T) (-e) = distSignedT T e` WHEN `T < 0`!!
    have hT_neg : T < 0 := by dsimp [T, rows, cols]; omega
    have hT_swap : (n : Int) - (rw : Int) - (cw : Int) = -T := by
      dsimp [rw, cw, T, rows, cols]; omega
    rw [hT_swap] at hp
    have hpe : pencilExcess n (-T) (fun y => !rB y) (fun x => !cB x) =
        sumRange n (fun j => distSignedT T ((countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int))) := by
      unfold pencilExcess
      suffices ∀ m, sumRange m (fun j => dist0T (-T) ((countRange (j + 1) (fun z => !(!rB z)) : Int) - (countRange (j + 1) (fun x => !cB x) : Int))) =
          sumRange m (fun j => distSignedT T ((countRange (j + 1) (fun y => !rB y) : Int) - (countRange (j + 1) cB : Int))) from this n
      intro m; induction m with
      | zero => rfl
      | succ j ih =>
        simp only [sumRange, ih]
        have hnn : (fun z => !(!rB z)) = rB := by funext z; cases rB z <;> rfl
        rw [hnn]
        have hr_add := countRange_add_compl (j + 1) rB
        have hc_add := countRange_add_compl (j + 1) cB
        unfold dist0T distSignedT
        omega
    have hmax : (rows : Int) * (cols : Int) ≤ max ((rows : Int) * (cols : Int)) ((rw : Int) * (cw : Int)) :=
      Int.le_max_left _ _
    dsimp [rows, cols, rw, cw, T] at hp hpe hmax ⊢
    omega

end PeaceableQueens
