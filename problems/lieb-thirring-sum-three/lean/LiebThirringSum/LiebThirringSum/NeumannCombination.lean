import LiebThirringSum.TrapezoidWave

/-!
# The Neumann combination is false

The Neumann combination asks, for every `1`-periodic density `ρ = φ² > 0`, a partition of a window
of `n` periods into intervals `I_k` with masses `m_k = ∫_{I_k} ρ` and levels `0 ≤ h_k ≤ ρ` on `I_k`
such that `K₃^cl X³ ≤ max (9 Y² N) (3 N² (∫₀¹ φ'² + (1/n) ∑_k h_k² NB(m_k)))`, where
`NB(m) = (π/m)² ∑_{q ≥ 1} q² min(1, (m - q)₊)` is the Neumann bathtub of the interval of length `m`
at density one. The levels `h_k = inf_{I_k} ρ` are one admissible choice, and `n = 1` is the form on
one period.

A level is a value of `ρ` on its piece, so a piece that reaches a trough of `ρ` pays the trough to
first order in the amplitude, while `∫ φ'²` is of second order. At
`ρ = (20 + cos 2πx)/21 ∈ [19/21, 1]` a piece shorter than one period carries mass below `1`, where
`NB = 0` (one free Neumann mode per piece), and a longer piece contains a point `j + 1/2` where
`ρ = 19/21`. Every piece pays at most `(19/21)² (π²/3) m_k`, and both branches stay below
`K₃^cl X³`.

* `neumannBathtub`, `neumannBathtub_eq_zero`, `neumannBathtub_nonneg`, `neumannBathtub_le`;
* `NeumannCombination`: the Neumann combination on windows of `n` periods with levels;
* `cosineDensity`, `cosineRoot`, `cosineRootDeriv`: the density and its square root;
* `piece_le`: the bound of one piece;
* `not_neumannCombination`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The Neumann bathtub of the interval of length `m` at density one,
`NB(m) = (π/m)² ∑_{q ≥ 1} q² min(1, (m - q)₊)`: the least kinetic energy of `m` particles with
occupations in `[0, 1]` of the Neumann modes `cos (π q y/m)`; the term `q = 0` is zero and the
terms with `q ≥ ⌈m⌉` vanish. -/
noncomputable def neumannBathtub (m : ℝ) : ℝ :=
  (π / m) ^ 2 * ∑ q ∈ Finset.range ⌈m⌉₊, (q : ℝ) ^ 2 * min 1 (max (m - q) 0)

/-- At most one particle fills only the free mode: `NB(m) = 0` for `m ≤ 1`. -/
theorem neumannBathtub_eq_zero {m : ℝ} (hm : m ≤ 1) : neumannBathtub m = 0 := by
  unfold neumannBathtub
  have hc : ⌈m⌉₊ ≤ 1 := Nat.ceil_le.2 (by simpa using hm)
  rw [Finset.sum_eq_zero, mul_zero]
  intro q hq
  have hq0 : q = 0 := by
    have := Finset.mem_range.1 hq
    omega
  subst hq0
  simp

/-- The partial sums of the Neumann bathtub are nonnegative. -/
theorem neumannSum_nonneg (m : ℝ) (K : ℕ) :
    0 ≤ ∑ q ∈ Finset.range K, (q : ℝ) ^ 2 * min 1 (max (m - q) 0) :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (le_min zero_le_one (le_max_right _ _))

/-- `NB(m) ≥ 0`. -/
theorem neumannBathtub_nonneg (m : ℝ) : 0 ≤ neumannBathtub m :=
  mul_nonneg (sq_nonneg _) (neumannSum_nonneg m _)

/-- The cell law of the Neumann sum: `∑_{q < K} q² min(1, (m - q)₊) ≤ (min m K)³/3`. -/
theorem neumannSum_le {m : ℝ} (hm : 0 ≤ m) (K : ℕ) :
    ∑ q ∈ Finset.range K, (q : ℝ) ^ 2 * min 1 (max (m - q) 0) ≤ (min m K) ^ 3 / 3 := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, min_eq_right hm]
    norm_num
  | succ K ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hK0 : (0 : ℝ) ≤ K := K.cast_nonneg
    rcases le_or_gt m K with h1 | h1
    · rw [min_eq_left h1] at ih
      rw [min_eq_left (by linarith : m ≤ (K : ℝ) + 1), max_eq_right (by linarith : m - K ≤ 0),
        min_eq_right zero_le_one, mul_zero, add_zero]
      exact ih
    · rw [min_eq_right h1.le] at ih
      rcases le_or_gt m (K + 1) with h2 | h2
      · rw [min_eq_left h2, max_eq_left (by linarith : (0 : ℝ) ≤ m - K),
          min_eq_right (by linarith : m - K ≤ 1)]
        nlinarith [mul_nonneg (sq_nonneg (m - K)) (by linarith : (0 : ℝ) ≤ m + 2 * K)]
      · rw [min_eq_right h2.le, max_eq_left (by linarith : (0 : ℝ) ≤ m - K),
          min_eq_left (by linarith : (1 : ℝ) ≤ m - K)]
        nlinarith

/-- The Weyl bound of the Neumann bathtub: `NB(m) ≤ (π²/3) m`. -/
theorem neumannBathtub_le {m : ℝ} (hm : 0 ≤ m) : neumannBathtub m ≤ π ^ 2 / 3 * m := by
  unfold neumannBathtub
  rcases hm.eq_or_lt with h0 | h0
  · subst h0
    simp
  · have hS := neumannSum_le hm ⌈m⌉₊
    rw [min_eq_left (Nat.le_ceil m)] at hS
    calc (π / m) ^ 2 * ∑ q ∈ Finset.range ⌈m⌉₊, (q : ℝ) ^ 2 * min 1 (max (m - q) 0)
        ≤ (π / m) ^ 2 * (m ^ 3 / 3) := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
      _ = π ^ 2 / 3 * m := by field_simp

/-- The Neumann combination on windows of `n` periods with levels: every `1`-periodic `φ > 0` of
class `C¹` with derivative `φ'` has a window `[s, s + n]`, `n ≥ 1`, a partition
`s = t₀ ≤ t₁ ≤ ⋯ ≤ t_K = s + n` and levels `0 ≤ h_k ≤ φ²` on `[t_k, t_{k+1}]` with
`K₃^cl X³ ≤ max (9 Y² N) (3 N² (∫₀¹ φ'² + (1/n) ∑_k h_k² NB(∫_{t_k}^{t_{k+1}} φ²)))`. -/
def NeumannCombination : Prop :=
  ∀ φ φ' : ℝ → ℝ, Function.Periodic φ 1 → (∀ x, 0 < φ x) → ContDiff ℝ 1 φ →
    (∀ x, HasDerivAt φ (φ' x) x) →
    ∃ n : ℕ, 0 < n ∧ ∃ s : ℝ, ∃ K : ℕ, ∃ t h : ℕ → ℝ, t 0 = s ∧ t K = s + n ∧
      (∀ k < K, t k ≤ t (k + 1)) ∧
      (∀ k < K, 0 ≤ h k ∧ ∀ x ∈ Icc (t k) (t (k + 1)), h k ≤ φ x ^ 2) ∧
      Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
        ≤ max (9 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2) ^ 2 * ∫ x in (0 : ℝ)..1, φ x ^ 2)
          (3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
            * ((∫ x in (0 : ℝ)..1, φ' x ^ 2)
              + (∑ k ∈ Finset.range K,
                  h k ^ 2 * neumannBathtub (∫ x in t k..t (k + 1), φ x ^ 2)) / n))

/-- `∫ₐᵇ (p + q cos 2πx) = p (b - a) + q (sin 2πb - sin 2πa)/(2π)`. -/
theorem integral_affine_cos (p q a b : ℝ) :
    ∫ x in a..b, (p + q * cos (2 * π * x)) =
      p * (b - a) + q * ((sin (2 * π * b) - sin (2 * π * a)) / (2 * π)) := by
  have h2 : (2 * π) ≠ 0 := by positivity
  have hc : ∫ x in a..b, cos (2 * π * x) = (sin (2 * π * b) - sin (2 * π * a)) / (2 * π) := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos h2, integral_cos, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) a b),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hc, smul_eq_mul]
  ring

/-- Over one period, `∫₀¹ (p + q cos 2πx) = p`. -/
theorem integral_affine_cos_unit (p q : ℝ) :
    ∫ x in (0 : ℝ)..1, (p + q * cos (2 * π * x)) = p := by
  rw [integral_affine_cos]
  simp

/-- Over `n` periods, `∫ₛ^{s+n} (p + q cos 2πx) = p n`. -/
theorem integral_affine_cos_window (p q s : ℝ) (n : ℕ) :
    ∫ x in s..s + n, (p + q * cos (2 * π * x)) = p * n := by
  rw [integral_affine_cos, show 2 * π * (s + n) = 2 * π * s + n * (2 * π) by ring,
    sin_add_nat_mul_two_pi]
  ring

/-- The density `ρ = (20 + cos 2πx)/21`. -/
noncomputable def cosineDensity (x : ℝ) : ℝ := 20 / 21 + 1 / 21 * cos (2 * π * x)

/-- `φ = √ρ`. -/
noncomputable def cosineRoot (x : ℝ) : ℝ := √(cosineDensity x)

/-- `φ' = -π sin (2πx)/(21 φ)`. -/
noncomputable def cosineRootDeriv (x : ℝ) : ℝ := -(π * sin (2 * π * x)) / (21 * cosineRoot x)

/-- `ρ ≥ 19/21`. -/
theorem cosineDensity_ge (x : ℝ) : 19 / 21 ≤ cosineDensity x := by
  unfold cosineDensity
  linarith [neg_one_le_cos (2 * π * x)]

/-- `ρ ≤ 1`. -/
theorem cosineDensity_le (x : ℝ) : cosineDensity x ≤ 1 := by
  unfold cosineDensity
  linarith [cos_le_one (2 * π * x)]

/-- `ρ > 0`. -/
theorem cosineDensity_pos (x : ℝ) : 0 < cosineDensity x :=
  lt_of_lt_of_le (by norm_num) (cosineDensity_ge x)

/-- `ρ` is continuous. -/
theorem cosineDensity_continuous : Continuous cosineDensity := by
  unfold cosineDensity
  fun_prop

/-- `φ² = ρ`. -/
theorem cosineRoot_sq (x : ℝ) : cosineRoot x ^ 2 = cosineDensity x :=
  Real.sq_sqrt (cosineDensity_pos x).le

/-- `φ > 0`. -/
theorem cosineRoot_pos (x : ℝ) : 0 < cosineRoot x :=
  Real.sqrt_pos.2 (cosineDensity_pos x)

/-- `φ` has period `1`. -/
theorem cosineRoot_periodic : Function.Periodic cosineRoot 1 := fun x ↦ by
  unfold cosineRoot cosineDensity
  rw [show 2 * π * (x + 1) = 2 * π * x + 2 * π by ring, cos_add_two_pi]

/-- `ρ' = -2π sin (2πx)/21`. -/
theorem cosineDensity_hasDerivAt (x : ℝ) :
    HasDerivAt cosineDensity (1 / 21 * (-sin (2 * π * x) * (2 * π))) x := by
  have h1 : HasDerivAt (fun y ↦ 2 * π * y) (2 * π) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * π)
  exact ((h1.cos).const_mul (1 / 21)).const_add (20 / 21)

/-- `φ` has the derivative `φ'`. -/
theorem cosineRoot_hasDerivAt (x : ℝ) : HasDerivAt cosineRoot (cosineRootDeriv x) x := by
  have h := (cosineDensity_hasDerivAt x).sqrt (cosineDensity_pos x).ne'
  have hs : 0 < √(cosineDensity x) := Real.sqrt_pos.2 (cosineDensity_pos x)
  have e : cosineRootDeriv x =
      1 / 21 * (-sin (2 * π * x) * (2 * π)) / (2 * √(cosineDensity x)) := by
    unfold cosineRootDeriv cosineRoot
    field_simp
  rw [e]
  exact h

/-- `φ` is of class `C¹`. -/
theorem cosineRoot_contDiff : ContDiff ℝ 1 cosineRoot := by
  have h : ContDiff ℝ 1 cosineDensity := by
    unfold cosineDensity
    fun_prop
  exact h.sqrt fun x ↦ (cosineDensity_pos x).ne'

/-- `φ'² ≤ π²/399`. -/
theorem cosineRootDeriv_sq_le (x : ℝ) : cosineRootDeriv x ^ 2 ≤ π ^ 2 / 399 := by
  have hρ := cosineDensity_ge x
  have hs : sin (2 * π * x) ^ 2 ≤ 1 := sin_sq_le_one (x := 2 * π * x)
  have hπ : 0 ≤ π ^ 2 := sq_nonneg π
  have hd : 0 < (21 * cosineRoot x) ^ 2 := by
    have := cosineRoot_pos x
    positivity
  unfold cosineRootDeriv
  rw [div_pow, neg_sq, div_le_div_iff₀ hd (by norm_num), mul_pow, mul_pow, cosineRoot_sq]
  nlinarith [mul_le_mul_of_nonneg_left hs hπ,
    mul_nonneg hπ (by linarith : (0 : ℝ) ≤ 21 ^ 2 * cosineDensity x - 399)]

/-- `φ'` is continuous. -/
theorem cosineRootDeriv_continuous : Continuous cosineRootDeriv := by
  have hr : Continuous cosineRoot := cosineRoot_contDiff.continuous
  exact (by fun_prop : Continuous fun x ↦ -(π * sin (2 * π * x))).div (continuous_const.mul hr)
    fun x ↦ by
      have := cosineRoot_pos x
      positivity

/-- Bernoulli at the density: `ρ^{5/3} ≥ A + (A/12) cos 2πx`, `A = (20/21)^{5/3}`. -/
theorem cosineDensity_rpow_ge (x : ℝ) :
    (20 / 21 : ℝ) ^ ((5 : ℝ) / 3) + (20 / 21 : ℝ) ^ ((5 : ℝ) / 3) / 12 * cos (2 * π * x)
      ≤ cosineDensity x ^ ((5 : ℝ) / 3) := by
  have hc := neg_one_le_cos (2 * π * x)
  have e : cosineDensity x = 20 / 21 * (1 + cos (2 * π * x) / 20) := by
    unfold cosineDensity
    ring
  have hB := one_add_mul_self_le_rpow_one_add (s := cos (2 * π * x) / 20) (p := (5 : ℝ) / 3)
    (by linarith) (by norm_num)
  have hA : 0 ≤ (20 / 21 : ℝ) ^ ((5 : ℝ) / 3) := by positivity
  rw [e, Real.mul_rpow (by norm_num) (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hB hA]

/-- One piece pays at most `(19/21)² (π²/3) m`: a piece shorter than one period holds mass at
most `1`, where `NB = 0`, and a longer one contains a trough `j + 1/2` where `ρ = 19/21`. -/
theorem piece_le {a b h : ℝ} (hab : a ≤ b) (h0 : 0 ≤ h)
    (hh : ∀ x ∈ Icc a b, h ≤ cosineDensity x) :
    h ^ 2 * neumannBathtub (∫ x in a..b, cosineDensity x)
      ≤ (19 / 21) ^ 2 * (π ^ 2 / 3 * ∫ x in a..b, cosineDensity x) := by
  have hm0 : 0 ≤ ∫ x in a..b, cosineDensity x :=
    intervalIntegral.integral_nonneg hab fun x _ ↦ (cosineDensity_pos x).le
  rcases lt_or_ge (b - a) 1 with hl | hl
  · have hm1 : ∫ x in a..b, cosineDensity x ≤ 1 := by
      calc ∫ x in a..b, cosineDensity x ≤ ∫ _ in a..b, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hab (cosineDensity_continuous.intervalIntegrable a b)
              intervalIntegrable_const fun x _ ↦ cosineDensity_le x
        _ = b - a := by simp
        _ ≤ 1 := hl.le
    rw [neumannBathtub_eq_zero hm1, mul_zero]
    positivity
  · have hj1 : a - 1 / 2 ≤ (⌈a - 1 / 2⌉ : ℝ) := Int.le_ceil _
    have hj2 : (⌈a - 1 / 2⌉ : ℝ) < a - 1 / 2 + 1 := Int.ceil_lt_add_one _
    have hx : (⌈a - 1 / 2⌉ : ℝ) + 1 / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
    have hval : cosineDensity ((⌈a - 1 / 2⌉ : ℝ) + 1 / 2) = 19 / 21 := by
      unfold cosineDensity
      rw [show 2 * π * ((⌈a - 1 / 2⌉ : ℝ) + 1 / 2) = (⌈a - 1 / 2⌉ : ℝ) * (2 * π) + π by ring,
        cos_int_mul_two_pi_add_pi]
      norm_num
    have hh' : h ≤ 19 / 21 := by
      have := hh _ hx
      rwa [hval] at this
    have hsq : h ^ 2 ≤ (19 / 21) ^ 2 := pow_le_pow_left₀ h0 hh' 2
    calc h ^ 2 * neumannBathtub (∫ x in a..b, cosineDensity x)
        ≤ (19 / 21) ^ 2 * neumannBathtub (∫ x in a..b, cosineDensity x) :=
          mul_le_mul_of_nonneg_right hsq (neumannBathtub_nonneg _)
      _ ≤ (19 / 21) ^ 2 * (π ^ 2 / 3 * ∫ x in a..b, cosineDensity x) :=
          mul_le_mul_of_nonneg_left (neumannBathtub_le hm0) (by positivity)

/-- The Neumann combination is false: at `ρ = (20 + cos 2πx)/21` every window, every partition and
every choice of levels leave the `3/2` branch and the Neumann branch below `K₃^cl X³`. -/
theorem not_neumannCombination : ¬ NeumannCombination := by
  intro hC
  obtain ⟨n, hn, s, K, t, h, ht0, htK, htm, hth, hK⟩ :=
    hC cosineRoot cosineRootDeriv cosineRoot_periodic cosineRoot_pos cosineRoot_contDiff
      cosineRoot_hasDerivAt
  simp only [cosineRoot_sq] at hK hth
  have hN : ∫ x in (0 : ℝ)..1, cosineDensity x = 20 / 21 := integral_affine_cos_unit _ _
  rw [hN] at hK
  have hY0 : 0 ≤ ∫ x in (0 : ℝ)..1, cosineDensity x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ sq_nonneg _
  have hY : ∫ x in (0 : ℝ)..1, cosineDensity x ^ 2 ≤ 401 / 441 := by
    calc ∫ x in (0 : ℝ)..1, cosineDensity x ^ 2
        ≤ ∫ x in (0 : ℝ)..1, (401 / 441 + 40 / 441 * cos (2 * π * x)) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((cosineDensity_continuous.pow 2).intervalIntegrable _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦ by
              unfold cosineDensity
              nlinarith [cos_sq_le_one (x := 2 * π * x)]
      _ = 401 / 441 := integral_affine_cos_unit _ _
  have hX1 : (20 / 21 : ℝ) ^ ((5 : ℝ) / 3)
      ≤ ∫ x in (0 : ℝ)..1, cosineDensity x ^ ((5 : ℝ) / 3) := by
    calc (20 / 21 : ℝ) ^ ((5 : ℝ) / 3)
        = ∫ x in (0 : ℝ)..1, ((20 / 21 : ℝ) ^ ((5 : ℝ) / 3)
            + (20 / 21 : ℝ) ^ ((5 : ℝ) / 3) / 12 * cos (2 * π * x)) :=
          (integral_affine_cos_unit _ _).symm
      _ ≤ _ := intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          ((cosineDensity_continuous.rpow_const fun _ ↦ Or.inr (by norm_num)).intervalIntegrable
            _ _) fun x _ ↦ cosineDensity_rpow_ge x
  have hA5 : ((20 / 21 : ℝ) ^ ((5 : ℝ) / 3)) ^ 3 = (20 / 21) ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show (5 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hX3 : (20 / 21 : ℝ) ^ 5 ≤ (∫ x in (0 : ℝ)..1, cosineDensity x ^ ((5 : ℝ) / 3)) ^ 3 := by
    rw [← hA5]
    exact pow_le_pow_left₀ (by positivity) hX1 3
  have hV : ∫ x in (0 : ℝ)..1, cosineRootDeriv x ^ 2 ≤ π ^ 2 / 399 := by
    calc ∫ x in (0 : ℝ)..1, cosineRootDeriv x ^ 2 ≤ ∫ _ in (0 : ℝ)..1, π ^ 2 / 399 :=
          intervalIntegral.integral_mono_on zero_le_one
            ((cosineRootDeriv_continuous.pow 2).intervalIntegrable _ _) intervalIntegrable_const
            fun x _ ↦ cosineRootDeriv_sq_le x
      _ = π ^ 2 / 399 := by simp
  have hsum : ∑ k ∈ Finset.range K,
      h k ^ 2 * neumannBathtub (∫ x in t k..t (k + 1), cosineDensity x)
      ≤ (19 / 21) ^ 2 * (π ^ 2 / 3 *
        ∑ k ∈ Finset.range K, ∫ x in t k..t (k + 1), cosineDensity x) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' := Finset.mem_range.1 hk
    exact piece_le (htm k hk') (hth k hk').1 (hth k hk').2
  have hmass : ∑ k ∈ Finset.range K, ∫ x in t k..t (k + 1), cosineDensity x = 20 / 21 * n := by
    rw [intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦
      cosineDensity_continuous.intervalIntegrable _ _, ht0, htK]
    exact integral_affine_cos_window _ _ _ _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hS : (∑ k ∈ Finset.range K,
      h k ^ 2 * neumannBathtub (∫ x in t k..t (k + 1), cosineDensity x)) / n
      ≤ (19 / 21) ^ 2 * (π ^ 2 / 3 * (20 / 21)) := by
    rw [div_le_iff₀ hn']
    rw [hmass] at hsum
    linarith
  have hπ2 : π ^ 2 < 98697 / 10000 := by
    have := Real.pi_lt_d6
    nlinarith [Real.pi_pos]
  have hK3 := Kcl3_gt_sharp
  have hT : 1823 / 200 * (20 / 21 : ℝ) ^ 5
      ≤ Kcl3 * (∫ x in (0 : ℝ)..1, cosineDensity x ^ ((5 : ℝ) / 3)) ^ 3 :=
    calc 1823 / 200 * (20 / 21 : ℝ) ^ 5 ≤ Kcl3 * (20 / 21) ^ 5 :=
          mul_le_mul_of_nonneg_right hK3.le (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left hX3 (by linarith)
  have hY2 : (∫ x in (0 : ℝ)..1, cosineDensity x ^ 2) ^ 2 ≤ (401 / 441) ^ 2 :=
    pow_le_pow_left₀ hY0 hY 2
  have hA : 9 * (∫ x in (0 : ℝ)..1, cosineDensity x ^ 2) ^ 2 * (20 / 21)
      < 1823 / 200 * (20 / 21 : ℝ) ^ 5 := by
    linarith
  have hB : 3 * (20 / 21 : ℝ) ^ 2 * ((∫ x in (0 : ℝ)..1, cosineRootDeriv x ^ 2)
      + (∑ k ∈ Finset.range K,
          h k ^ 2 * neumannBathtub (∫ x in t k..t (k + 1), cosineDensity x)) / n)
      < 1823 / 200 * (20 / 21 : ℝ) ^ 5 := by
    linarith
  exact lt_irrefl _ (lt_of_le_of_lt hK (max_lt (hA.trans_le hT) (hB.trans_le hT)))

end LiebThirringSum
