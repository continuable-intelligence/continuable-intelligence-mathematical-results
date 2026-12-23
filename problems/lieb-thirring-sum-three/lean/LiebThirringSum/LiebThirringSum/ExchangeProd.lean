import LiebThirringSum.Kinetic

set_option autoImplicit false

/-!
# The exchange identity, the Hölder step for product states and the free endpoint

* `exchange_identity`: `(a² + b²)(‖g‖² + ‖h‖²) = ‖a • g + b • h‖² + ‖a • h - b • g‖²` in a real
  inner product space. With `a = u₁(x)`, `b = u₂(x)`, `g = ∇u₁(x)`, `h = ∇u₂(x)` it splits the
  kinetic density of an orthonormal pair into the von Weizsäcker part `|∇ρ|²/4` and the exchange
  part `|u₁∇u₂ - u₂∇u₁|²`, the derivative on the diagonal of `u₁ ⊗ u₂ - u₂ ⊗ u₁`.
* `holder_five_thirds`: `(∫ ρ^{5/3})³ ≤ (∫ ρ)² ∫ ρ³` for `ρ ≥ 0`.
* `prod_of_band`: a one-dimensional law `K₁ ∫ ρ³ ≤ T` with `K ≤ 3 K₁` gives
  `K (∫ ρ^{5/3})³ ≤ 3 T (∫ ρ)²`, the kinetic inequality for a product of three band projections.
* `Kcl3_lt_pi_sq`: `Kcl3 < π²`, the product of three one-dimensional Fermi seas.
-/

open MeasureTheory

namespace LiebThirringSum

/-- The exchange identity (Lagrange's identity for a pair). -/
theorem exchange_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (g h : E) :
    (a ^ 2 + b ^ 2) * (‖g‖ ^ 2 + ‖h‖ ^ 2) = ‖a • g + b • h‖ ^ 2 + ‖a • h - b • g‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_sub_sq_real, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm h g]
  ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Hölder with exponents `3/2` and `3` on `ρ^{2/3} · ρ`. -/
theorem holder_five_thirds {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (h1 : Integrable ρ μ) (h3 : Integrable (fun x ↦ ρ x ^ 3) μ) :
    (∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ) ^ 3 ≤ (∫ x, ρ x ∂μ) ^ 2 * ∫ x, ρ x ^ 3 ∂μ := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hf : MemLp (fun x ↦ ρ x ^ ((2 : ℝ) / 3)) (ENNReal.ofReal (3 / 2)) μ := by
    refine (integrable_norm_rpow_iff (hm.pow_const _).aestronglyMeasurable (by norm_num)
      (by norm_num)).1 ?_
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only
    rw [ENNReal.toReal_ofReal (by norm_num), Real.norm_of_nonneg (Real.rpow_nonneg (h0 x) _),
      ← Real.rpow_mul (h0 x)]
    norm_num
  have hg : MemLp ρ (ENNReal.ofReal 3) μ := by
    refine (integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by norm_num)).1 ?_
    refine h3.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only
    rw [ENNReal.toReal_ofReal (by norm_num), Real.norm_of_nonneg (h0 x)]
    exact_mod_cast (Real.rpow_natCast (ρ x) 3).symm
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (h0 x) _)
    (Filter.Eventually.of_forall h0) hf hg
  have e1 : ∀ x, ρ x ^ ((5 : ℝ) / 3) = ρ x ^ ((2 : ℝ) / 3) * ρ x := fun x ↦ by
    rw [show (5 : ℝ) / 3 = 2 / 3 + 1 by norm_num, Real.rpow_add' (h0 x) (by norm_num),
      Real.rpow_one]
  have e2 : ∀ x, (ρ x ^ ((2 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = ρ x := fun x ↦ by
    rw [← Real.rpow_mul (h0 x)]
    norm_num
  have e3 : ∀ x, ρ x ^ (3 : ℝ) = ρ x ^ 3 := fun x ↦ by
    exact_mod_cast Real.rpow_natCast (ρ x) 3
  simp_rw [e2, e3] at hH
  simp_rw [e1]
  have hA : 0 ≤ ∫ x, ρ x ^ ((2 : ℝ) / 3) * ρ x ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (h0 x) _) (h0 x)
  have hB : 0 ≤ ∫ x, ρ x ∂μ := integral_nonneg h0
  have hC : 0 ≤ ∫ x, ρ x ^ 3 ∂μ := integral_nonneg fun x ↦ pow_nonneg (h0 x) 3
  calc (∫ x, ρ x ^ ((2 : ℝ) / 3) * ρ x ∂μ) ^ 3
      ≤ ((∫ x, ρ x ∂μ) ^ (1 / ((3 : ℝ) / 2)) * (∫ x, ρ x ^ 3 ∂μ) ^ (1 / (3 : ℝ))) ^ 3 :=
        pow_le_pow_left₀ hA hH 3
    _ = (∫ x, ρ x ∂μ) ^ 2 * ∫ x, ρ x ^ 3 ∂μ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hB, ← Real.rpow_mul_natCast hC]
        norm_num

/-- The product inequality from a one-dimensional law: `K₁ ∫ ρ³ ≤ T` and `K ≤ 3 K₁` give
`K (∫ ρ^{5/3})³ ≤ 3 T (∫ ρ)²`. -/
theorem prod_of_band {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (h1 : Integrable ρ μ) (h3 : Integrable (fun x ↦ ρ x ^ 3) μ) {T K K₁ : ℝ} (hK0 : 0 ≤ K)
    (hK : K ≤ 3 * K₁) (hT : K₁ * ∫ x, ρ x ^ 3 ∂μ ≤ T) :
    K * (∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ) ^ 3 ≤ 3 * T * (∫ x, ρ x ∂μ) ^ 2 := by
  have hH := holder_five_thirds h0 hm h1 h3
  have hB : 0 ≤ (∫ x, ρ x ∂μ) ^ 2 := sq_nonneg _
  have hC : 0 ≤ ∫ x, ρ x ^ 3 ∂μ := integral_nonneg fun x ↦ pow_nonneg (h0 x) 3
  calc K * (∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ) ^ 3
      ≤ K * ((∫ x, ρ x ∂μ) ^ 2 * ∫ x, ρ x ^ 3 ∂μ) := mul_le_mul_of_nonneg_left hH hK0
    _ ≤ 3 * K₁ * ((∫ x, ρ x ∂μ) ^ 2 * ∫ x, ρ x ^ 3 ∂μ) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg hB hC)
    _ = 3 * (∫ x, ρ x ∂μ) ^ 2 * (K₁ * ∫ x, ρ x ^ 3 ∂μ) := by ring
    _ ≤ 3 * (∫ x, ρ x ∂μ) ^ 2 * T := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = 3 * T * (∫ x, ρ x ∂μ) ^ 2 := by ring

/-- The free endpoint: `Kcl3 < π²`. -/
theorem Kcl3_lt_pi_sq : Kcl3 < Real.pi ^ 2 := by
  have h6 : (0 : ℝ) ≤ 6 * Real.pi ^ 2 := by positivity
  have hy : ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 = (6 * Real.pi ^ 2) ^ 2 := by
    rw [← Real.rpow_mul_natCast h6]
    norm_num
  have hp : (972 : ℝ) / 125 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have h4 : 0 < Real.pi ^ 4 := by positivity
  refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
  rw [Kcl3, mul_pow, hy]
  nlinarith

end LiebThirringSum
