import Mathlib

set_option autoImplicit false

/-!
# The pair law of the two-point rotation design, the frozen dimer and the cell average

* `pair_quartic`: `a⁴ + b⁴ + (c(a+b))⁴ + (c(b-a))⁴ = (3/2)(a² + b²)²` when `c² = 1/2`.
* `pair_of_single`: on a real linear space `W` mapped linearly to functions, with a kinetic form
  `T` satisfying the parallelogram law and `T (c • w) = c² T w`, if `J ∫ u⁴ ≤ T` for every
  normalised `u` (the case `N = 1` with constant `J`, a theorem argument), then every orthonormal
  pair satisfies `(3/4) J ∫ (u₁² + u₂²)² ≤ T w₁ + T w₂`. The pairs `(u₁, u₂)` and
  `((u₁ + u₂)/√2, (u₂ - u₁)/√2)` have the same density and the same total kinetic energy.
* `dimer_defect`: the exact defect `T - J* ∫ ρ²` of the frozen dimer of two Townes profiles, in
  terms of `N = ‖Q‖²`, `s = ⟨Q₁, Q₂⟩ / N`, `M = ∫ Q₁³ Q₂`, `I = ∫ Q₁² Q₂²`; the terms `∓ 2 s²`
  cancel at `γ = 1`.
* `homogenized_le`: `(3p)^{5/2} ≤ Σ_m C(3,m) p^m (1-p)^{3-m} m^{5/2}` (Jensen), the cell average
  of the separable Kronig–Penney potential in the homogenisation limit.
-/

open MeasureTheory

namespace LiebThirringSum

/-- The quartic identity of the two-point rotation design. -/
theorem pair_quartic {c : ℝ} (hc : c ^ 2 = 1 / 2) (a b : ℝ) :
    a ^ 4 + b ^ 4 + (c * (a + b)) ^ 4 + (c * (b - a)) ^ 4 = 3 / 2 * (a ^ 2 + b ^ 2) ^ 2 := by
  have h4 : c ^ 4 = 1 / 4 := by
    rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]
    norm_num
  rw [mul_pow, mul_pow, h4]
  ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The conditional pair law: a constant `J` for one normalised function gives `(3/4) J` for
every orthonormal pair. -/
theorem pair_of_single (f : W →ₗ[ℝ] (α → ℝ)) (T : W → ℝ)
    (hT : ∀ x y : W, T (x + y) + T (x - y) = 2 * T x + 2 * T y)
    (hTs : ∀ (c : ℝ) (x : W), T (c • x) = c ^ 2 * T x)
    (hi2 : ∀ w : W, Integrable (fun x ↦ f w x ^ 2) μ)
    (hi4 : ∀ w : W, Integrable (fun x ↦ f w x ^ 4) μ)
    {J : ℝ} (hJ : ∀ w : W, ∫ x, f w x ^ 2 ∂μ = 1 → J * ∫ x, f w x ^ 4 ∂μ ≤ T w)
    {w₁ w₂ : W} (h₁ : ∫ x, f w₁ x ^ 2 ∂μ = 1) (h₂ : ∫ x, f w₂ x ^ 2 ∂μ = 1)
    (h₁₂ : ∫ x, f w₁ x * f w₂ x ∂μ = 0) :
    3 / 4 * J * ∫ x, (f w₁ x ^ 2 + f w₂ x ^ 2) ^ 2 ∂μ ≤ T w₁ + T w₂ := by
  set c : ℝ := (√2)⁻¹ with hc_def
  have hc : c ^ 2 = 1 / 2 := by
    rw [hc_def, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  set v₁ : W := c • (w₁ + w₂) with hv₁
  set v₂ : W := c • (w₂ - w₁) with hv₂
  have e₁ : ∀ x, f v₁ x = c * (f w₁ x + f w₂ x) := fun x ↦ by
    simp [hv₁, map_smul, map_add]
    ring
  have e₂ : ∀ x, f v₂ x = c * (f w₂ x - f w₁ x) := fun x ↦ by
    simp [hv₂, map_smul, map_sub]
  have hcross : Integrable (fun x ↦ f w₁ x * f w₂ x) μ := by
    refine (((hi2 (w₁ + w₂)).sub ((hi2 w₁).add (hi2 w₂))).div_const 2).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [map_add, Pi.add_apply, Pi.sub_apply]
    ring
  have hA : Integrable (fun x ↦ 1 / 2 * (f w₁ x ^ 2 + f w₂ x ^ 2)) μ :=
    ((hi2 w₁).add (hi2 w₂)).const_mul _
  have hB : ∫ x, 1 / 2 * (f w₁ x ^ 2 + f w₂ x ^ 2) ∂μ = 1 := by
    rw [integral_const_mul, integral_add (hi2 w₁) (hi2 w₂), h₁, h₂]
    norm_num
  have n₁ : ∫ x, f v₁ x ^ 2 ∂μ = 1 := by
    have : ∀ x, f v₁ x ^ 2 = 1 / 2 * (f w₁ x ^ 2 + f w₂ x ^ 2) + f w₁ x * f w₂ x := fun x ↦ by
      rw [e₁, mul_pow, hc]
      ring
    simp_rw [this]
    rw [integral_add hA hcross, hB, h₁₂]
    norm_num
  have n₂ : ∫ x, f v₂ x ^ 2 ∂μ = 1 := by
    have : ∀ x, f v₂ x ^ 2 = 1 / 2 * (f w₁ x ^ 2 + f w₂ x ^ 2) - f w₁ x * f w₂ x := fun x ↦ by
      rw [e₂, mul_pow, hc]
      ring
    simp_rw [this]
    rw [integral_sub hA hcross, hB, h₁₂]
    norm_num
  have hkin : T v₁ + T v₂ = T w₁ + T w₂ := by
    have hneg : w₂ - w₁ = (-1 : ℝ) • (w₁ - w₂) := by
      rw [neg_one_smul, neg_sub]
    have h3 : T (w₂ - w₁) = T (w₁ - w₂) := by
      rw [hneg, hTs]
      norm_num
    rw [hv₁, hv₂, hTs, hTs, hc, h3]
    have := hT w₁ w₂
    linarith
  have i12 : Integrable (fun x ↦ f w₁ x ^ 4 + f w₂ x ^ 4) μ := (hi4 w₁).add (hi4 w₂)
  have i123 : Integrable (fun x ↦ f w₁ x ^ 4 + f w₂ x ^ 4 + f v₁ x ^ 4) μ := i12.add (hi4 v₁)
  have a1 := integral_add (hi4 w₁) (hi4 w₂)
  have a2 := integral_add i12 (hi4 v₁)
  have a3 := integral_add i123 (hi4 v₂)
  have a4 : ∫ x, (f w₁ x ^ 4 + f w₂ x ^ 4 + f v₁ x ^ 4 + f v₂ x ^ 4) ∂μ =
      ∫ x, 3 / 2 * (f w₁ x ^ 2 + f w₂ x ^ 2) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      beta_reduce
      rw [e₁, e₂]
      exact pair_quartic hc _ _)
  rw [integral_const_mul] at a4
  have hq : ∫ x, f w₁ x ^ 4 ∂μ + ∫ x, f w₂ x ^ 4 ∂μ + ∫ x, f v₁ x ^ 4 ∂μ + ∫ x, f v₂ x ^ 4 ∂μ =
      3 / 2 * ∫ x, (f w₁ x ^ 2 + f w₂ x ^ 2) ^ 2 ∂μ := by
    linarith
  have k₁ := hJ w₁ h₁
  have k₂ := hJ w₂ h₂
  have k₃ := hJ v₁ n₁
  have k₄ := hJ v₂ n₂
  have hsum : J * (3 / 2 * ∫ x, (f w₁ x ^ 2 + f w₂ x ^ 2) ^ 2 ∂μ) =
      J * ∫ x, f w₁ x ^ 4 ∂μ + J * ∫ x, f w₂ x ^ 4 ∂μ + J * ∫ x, f v₁ x ^ 4 ∂μ +
        J * ∫ x, f v₂ x ^ 4 ∂μ := by
    rw [← hq]
    ring
  have hfin : 3 / 4 * J * ∫ x, (f w₁ x ^ 2 + f w₂ x ^ 2) ^ 2 ∂μ =
      J * (3 / 2 * ∫ x, (f w₁ x ^ 2 + f w₂ x ^ 2) ^ 2 ∂μ) / 2 := by
    ring
  linarith

/-- The frozen Townes dimer: the exact defect of the pair `(Q₁ ± Q₂)/√(2N(1 ± s))` against
`J* = N/2`, with `‖∇Q‖² = N`, `∫ Q⁴ = 2N`, `⟨∇Q₁, ∇Q₂⟩ = -sN + M`. -/
theorem dimer_defect {N s M I : ℝ} (hN : 0 < N) (hs : s ^ 2 < 1) :
    (2 * N - 2 * (-s * N + M) * s) / (N * (1 - s ^ 2)) -
        N / 2 * ((4 * N + 2 * I - 8 * s * M + 4 * s ^ 2 * I) / (N ^ 2 * (1 - s ^ 2) ^ 2)) =
      (2 * s * M * (1 + s ^ 2) - I * (1 + 2 * s ^ 2) - 2 * N * s ^ 4) /
        (N * (1 - s ^ 2) ^ 2) := by
  have h1 : 1 - s ^ 2 ≠ 0 := (sub_pos.2 hs).ne'
  have hN0 : N ≠ 0 := hN.ne'
  field_simp
  ring

/-- The cell average of the separable Kronig–Penney potential dominates the homogenised value:
`(3p)^{5/2} ≤ Σ_m C(3,m) p^m (1-p)^{3-m} m^{5/2}` for `0 ≤ p ≤ 1` (Jensen). -/
theorem homogenized_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (3 * p) ^ ((5 : ℝ) / 2) ≤
      ∑ m ∈ Finset.range 4,
        ((Nat.choose 3 m : ℝ) * p ^ m * (1 - p) ^ (3 - m)) * (m : ℝ) ^ ((5 : ℝ) / 2) := by
  have hq : 0 ≤ 1 - p := by linarith
  have hconv := convexOn_rpow (show (1 : ℝ) ≤ 5 / 2 by norm_num)
  have hw0 : ∀ m ∈ Finset.range 4, 0 ≤ (Nat.choose 3 m : ℝ) * p ^ m * (1 - p) ^ (3 - m) :=
    fun m _ ↦ by positivity
  have hw1 : ∑ m ∈ Finset.range 4, (Nat.choose 3 m : ℝ) * p ^ m * (1 - p) ^ (3 - m) = 1 := by
    simp [Finset.sum_range_succ, Nat.choose]
    ring
  have hmem : ∀ m ∈ Finset.range 4, ((m : ℕ) : ℝ) ∈ Set.Ici (0 : ℝ) :=
    fun m _ ↦ Set.mem_Ici.2 (Nat.cast_nonneg m)
  have h := hconv.map_sum_le hw0 hw1 hmem
  have hmean : ∑ m ∈ Finset.range 4,
      ((Nat.choose 3 m : ℝ) * p ^ m * (1 - p) ^ (3 - m)) • ((m : ℕ) : ℝ) = 3 * p := by
    simp [Finset.sum_range_succ, Nat.choose]
    ring
  rw [hmean] at h
  simpa only [smul_eq_mul] using h

end LiebThirringSum
