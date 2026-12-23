import LiebThirringSum.Statement

set_option autoImplicit false

/-!
# Sanity of the statement

* the constant: `L^cl_{1,3} = Γ(2) / ((4π)^{3/2} Γ(7/2)) = 1/(15 π²)`;
* the measure: `volume` on `EuclideanSpace ℝ (Fin 3)` gives the unit ball the volume
  `4π/3`;
* the integrals of the eigenvalue equation are integrals of integrable functions, and every smooth
  compactly supported function lies in the form domain when `V ∈ L^{5/2}` (so the equation holds in
  particular against every test function, the distributional form of `-Δu - Vu = Eu`);
* the right side `L^cl_{1,3} ∫ V^{5/2}` is finite for `V ∈ L^{5/2}`;
* the sum is a sum: each eigenvalue contributes `|E| · mult(E)` and no more than the whole; with
  finitely many negative eigenvalues it is the finite sum; an infinite dimensional eigenspace of a
  negative `E` makes it `⊤`; a finite dimensional eigenspace counts its dimension;
* `V = 0`: `-Δ` has no negative eigenvalue, and the sum is `0`;
* satisfiability: the indicator of the unit ball is a potential `V ≥ 0` in `L^{5/2}` with
  `∫ V^{5/2} = 4π/3 > 0`.
-/

open MeasureTheory
open scoped ContDiff ENNReal

namespace LiebThirringSum

/-! ## The constant -/

theorem Lcl13_pos : 0 < Lcl13 := by
  unfold Lcl13
  positivity

theorem Gamma_seven_halves : Real.Gamma (7 / 2) = 15 / 8 * √Real.pi := by
  have h1 : Real.Gamma (3 / 2) = 1 / 2 * Real.Gamma (1 / 2) := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h2 : Real.Gamma (5 / 2) = 3 / 2 * Real.Gamma (3 / 2) := by
    rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h3 : Real.Gamma (7 / 2) = 5 / 2 * Real.Gamma (5 / 2) := by
    rw [show (7 : ℝ) / 2 = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  rw [h3, h2, h1, Real.Gamma_one_half_eq]
  ring

/-- The semiclassical constant `L^cl_{γ,d} = Γ(γ + 1) / ((4π)^{d/2} Γ(γ + 1 + d/2))` at `γ = 1`,
`d = 3` is `L^cl_{1,3} = 1/(15 π²)`. -/
theorem Lcl13_eq :
    Real.Gamma 2 / ((4 * Real.pi) ^ ((3 : ℝ) / 2) * Real.Gamma (7 / 2)) = Lcl13 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs : (4 * Real.pi) ^ ((3 : ℝ) / 2) = 8 * Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    ring
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  have hspos : 0 < √Real.pi := Real.sqrt_pos.2 hpi
  rw [Lcl13, Real.Gamma_two, hs, Gamma_seven_halves]
  field_simp
  nlinarith [hsq]

/-! ## The measure -/

/-- Lebesgue measure on `ℝ³`: the unit ball has volume `4π/3`. -/
theorem volume_unitBall : volume (Metric.ball (0 : E3) 1) = ENNReal.ofReal (4 / 3 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h52 : Real.Gamma (5 / 2) = 3 / 4 * √Real.pi := by
    have h1 : Real.Gamma (3 / 2) = 1 / 2 * Real.Gamma (1 / 2) := by
      rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have h2 : Real.Gamma (5 / 2) = 3 / 2 * Real.Gamma (3 / 2) := by
      rw [show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    rw [h2, h1, Real.Gamma_one_half_eq]
    ring
  have hsq : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt hpi.le
  have hspos : 0 < √Real.pi := Real.sqrt_pos.2 hpi
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  congr 1
  rw [show ((3 : ℕ) : ℝ) / 2 + 1 = 5 / 2 by norm_num, h52]
  field_simp
  nlinarith [hsq]

/-! ## The integrals of the eigenvalue equation are integrals of integrable functions -/

theorem integrable_l2Inner {u v : E3 → ℂ} (hu : MemLp u 2) (hv : MemLp v 2) :
    Integrable (fun x ↦ starRingEnd ℂ (u x) * v x) :=
  hu.star.integrable_mul (q := 2) hv

theorem integrable_weak_left {u : E3 → ℂ} (hu : MemLp u 2) {φ : E3 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (i : Fin 3) :
    Integrable (fun x ↦ u x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
  have hd : MemLp (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _)
  exact hu.integrable_mul (q := 2) hd

theorem integrable_weak_right {g : E3 → ℂ} (hg : MemLp g 2) {φ : E3 → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x ↦ g x * φ x) :=
  hg.integrable_mul (q := 2) (hφ.continuous.memLp_of_hasCompactSupport hφc)

/-- The potential term `V φ̄ u` is integrable for `φ, u` in the form domain:
`|V φ̄ u| ≤ V |φ|² + V |u|²`. -/
theorem integrable_potential {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVm : AEStronglyMeasurable V)
    {u φ : E3 → ℂ} (hu : MemLp u 2) (hφ : MemLp φ 2) (hVu : Integrable fun x ↦ V x * ‖u x‖ ^ 2)
    (hVφ : Integrable fun x ↦ V x * ‖φ x‖ ^ 2) :
    Integrable (fun x ↦ (V x : ℂ) * (starRingEnd ℂ (φ x) * u x)) := by
  refine Integrable.mono' (hVφ.add hVu) ?_ ?_
  · exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hVm).mul
      ((Complex.continuous_conj.comp_aestronglyMeasurable hφ.1).mul hu.1)
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hV0 x), Complex.norm_conj]
    have ha := norm_nonneg (φ x)
    have hb := norm_nonneg (u x)
    have hab : ‖φ x‖ * ‖u x‖ ≤ ‖φ x‖ ^ 2 + ‖u x‖ ^ 2 := by nlinarith [sq_nonneg (‖φ x‖ - ‖u x‖)]
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_left hab (hV0 x)]

/-- Every smooth compactly supported function lies in `H¹(ℝ³)`, with its classical partial
derivatives as weak gradient. -/
theorem isH1_of_contDiff {φ : E3 → ℂ} (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    IsH1WithGradient φ (fun i x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
  refine ⟨hc.continuous.memLp_of_hasCompactSupport hs, fun i ↦ ⟨?_, ?_⟩⟩
  · exact ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hs.fderiv_apply (𝕜 := ℝ) _)
  · intro ψ hψ hψc
    have hdψ : Continuous fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single i 1) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdu : Continuous fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      (hc.continuous_fderiv (by simp)).clm_apply continuous_const
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := φ) (g := ψ) (v := EuclideanSpace.single i 1)
      ((hdu.mul hψ.continuous).integrable_of_hasCompactSupport (hψc.mul_left))
      ((hc.continuous.mul hdψ).integrable_of_hasCompactSupport (hs.mul_right))
      ((hc.continuous.mul hψ.continuous).integrable_of_hasCompactSupport (hs.mul_right))
      (fun x _ ↦ (hc.differentiable (by simp)) x) (fun x _ ↦ (hψ.differentiable (by simp)) x)

/-- For `V ∈ L^{5/2}(ℝ³)` every smooth compactly supported function lies in the form domain, so a
weak eigenfunction satisfies `-Δu - Vu = Eu` in the sense of distributions. -/
theorem isInFormDomain_of_contDiff {V : E3 → ℝ} (hV : MemLp V (5 / 2)) {φ : E3 → ℂ}
    (hc : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    IsInFormDomain V φ (fun i x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)) := by
  refine ⟨isH1_of_contDiff hc hs, ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ 5 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have hloc := hV.locallyIntegrable h1
  have hK : IntegrableOn V (tsupport φ) := hloc.integrableOn_isCompact hs
  have hcont : ContinuousOn (fun x ↦ ‖φ x‖ ^ 2) (tsupport φ) :=
    (hc.continuous.norm.pow 2).continuousOn
  refine (hK.mul_continuousOn hcont hs).integrable_of_forall_notMem_eq_zero fun x hx ↦ ?_
  simp [image_eq_zero_of_notMem_tsupport hx]

/-! ## The right side is finite -/

/-- For `0 ≤ V ∈ L^{5/2}(ℝ³)` the integral `∫ V^{5/2}` is finite, so `Statement` compares the sum
with a real number. -/
theorem lintegral_rpow_lt_top {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hV : MemLp V (5 / 2)) :
    ∫⁻ x, ENNReal.ofReal (V x ^ ((5 : ℝ) / 2)) < ⊤ := by
  have hp : ((5 / 2 : ℝ≥0∞)).toReal = 5 / 2 := by
    rw [ENNReal.toReal_div]
    norm_num
  have hi := (hV.integrable_norm_rpow (by norm_num)
    (ENNReal.div_ne_top (by norm_num) (by norm_num))).lintegral_lt_top
  rw [hp] at hi
  convert hi using 4 with x
  rw [Real.norm_of_nonneg (hV0 x)]

/-! ## The sum is a sum -/

/-- The contribution `|E| · mult(E)` of one negative `E` is at most the sum. -/
theorem term_le_negEigenvalueSum (V : E3 → ℝ) {E : ℝ} (hE : E < 0) :
    ENNReal.ofReal |E| * eigenMultiplicity V E ≤ negEigenvalueSum V :=
  ENNReal.le_tsum (f := fun E : Set.Iio (0 : ℝ) ↦ ENNReal.ofReal |(E : ℝ)| * eigenMultiplicity V E)
    ⟨E, hE⟩

/-- With finitely many negative eigenvalues the sum is the finite sum of `|E| · mult(E)`. -/
theorem negEigenvalueSum_eq_finsetSum (V : E3 → ℝ) (s : Finset (Set.Iio (0 : ℝ)))
    (hs : ∀ E ∉ s, eigenMultiplicity V E = 0) :
    negEigenvalueSum V = ∑ E ∈ s, ENNReal.ofReal |(E : ℝ)| * eigenMultiplicity V E :=
  tsum_eq_sum fun E hE ↦ by rw [hs E hE, mul_zero]

/-- A finite dimensional eigenspace counts its dimension. -/
theorem eigenMultiplicity_eq_finrank (V : E3 → ℝ) (E : ℝ) [FiniteDimensional ℂ (eigenspace V E)] :
    eigenMultiplicity V E = Module.finrank ℂ (eigenspace V E) := by
  rw [eigenMultiplicity, ← Module.finrank_eq_rank, Cardinal.toENat_nat, ENat.toENNReal_coe]

/-- An infinite dimensional eigenspace has multiplicity `⊤`. -/
theorem eigenMultiplicity_eq_top_iff (V : E3 → ℝ) (E : ℝ) :
    eigenMultiplicity V E = ⊤ ↔ Cardinal.aleph0 ≤ Module.rank ℂ (eigenspace V E) := by
  rw [eigenMultiplicity, ENat.toENNReal_eq_top, Cardinal.toENat_eq_top]

/-- An infinite dimensional eigenspace of a negative `E` does not drop out of the sum: it makes
the sum infinite. -/
theorem negEigenvalueSum_eq_top (V : E3 → ℝ) {E : ℝ} (hE : E < 0)
    (h : Cardinal.aleph0 ≤ Module.rank ℂ (eigenspace V E)) : negEigenvalueSum V = ⊤ := by
  refine top_le_iff.1 (le_trans ?_ (term_le_negEigenvalueSum V hE))
  rw [(eigenMultiplicity_eq_top_iff V E).2 h, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.2 (abs_pos.2 hE.ne)).ne'

/-! ## `V = 0`: no negative eigenvalue -/

theorem ae_eq_zero_of_isWeakEigenfunction_zero {E : ℝ} (hE : E < 0) {u : E3 → ℂ}
    (h : IsWeakEigenfunction 0 E u) : u =ᵐ[volume] 0 := by
  obtain ⟨G, hG, hq⟩ := h
  have key := hq u G hG
  have hc : ∀ f : E3 → ℂ, (fun x ↦ starRingEnd ℂ (f x) * f x) = fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    intro f
    funext x
    rw [Complex.conj_mul']
    push_cast
    rfl
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, integral_zero, sub_zero, hc,
    integral_complex_ofReal] at key
  have key' : ∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2 = E * ∫ x, ‖u x‖ ^ 2 := by exact_mod_cast key
  have h1 : 0 ≤ ∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ by positivity
  have h2 : 0 ≤ ∫ x, ‖u x‖ ^ 2 := integral_nonneg fun x ↦ by positivity
  have h3 : ∫ x, ‖u x‖ ^ 2 = 0 := by nlinarith
  have hint : Integrable (fun x ↦ ‖u x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hG.1.1.1).1 hG.1.1
  rw [integral_eq_zero_iff_of_nonneg (fun x ↦ by positivity) hint] at h3
  filter_upwards [h3] with x hx
  simpa using hx

theorem eigenspace_zero_eq_bot {E : ℝ} (hE : E < 0) : eigenspace 0 E = ⊥ := by
  rw [eigenspace, Submodule.span_eq_bot]
  intro f hf
  exact Lp.eq_zero_iff_ae_eq_zero.2 (ae_eq_zero_of_isWeakEigenfunction_zero hE hf)

/-- For `V = 0` the sum of the negative eigenvalues is `0`. -/
theorem negEigenvalueSum_zero : negEigenvalueSum 0 = 0 := by
  refine ENNReal.tsum_eq_zero.2 fun E ↦ ?_
  rw [eigenMultiplicity, eigenspace_zero_eq_bot E.2, rank_bot]
  simp

/-- `Statement` holds at `V = 0`. -/
theorem statement_at_zero :
    negEigenvalueSum 0 ≤
      ENNReal.ofReal Lcl13 * ∫⁻ x, ENNReal.ofReal ((0 : E3 → ℝ) x ^ ((5 : ℝ) / 2)) := by
  rw [negEigenvalueSum_zero]
  exact bot_le

/-! ## Satisfiability: the indicator of the unit ball -/

/-- The potential `V₀ = 1` on the unit ball, `0` outside. -/
noncomputable def V₀ : E3 → ℝ := (Metric.ball (0 : E3) 1).indicator fun _ ↦ 1

theorem V₀_nonneg : ∀ x, 0 ≤ V₀ x := fun x ↦
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

theorem V₀_memLp : MemLp V₀ (5 / 2) :=
  memLp_indicator_const _ measurableSet_ball 1 (Or.inr measure_ball_lt_top.ne)

theorem lintegral_V₀ :
    ∫⁻ x, ENNReal.ofReal (V₀ x ^ ((5 : ℝ) / 2)) = ENNReal.ofReal (4 / 3 * Real.pi) := by
  have h : (fun x ↦ ENNReal.ofReal (V₀ x ^ ((5 : ℝ) / 2))) =
      (Metric.ball (0 : E3) 1).indicator 1 := by
    funext x
    by_cases hx : x ∈ Metric.ball (0 : E3) 1
    · simp [V₀, hx]
    · simp [V₀, hx, Real.zero_rpow (show (5 : ℝ) / 2 ≠ 0 by norm_num)]
  rw [h, lintegral_indicator_one measurableSet_ball, volume_unitBall]

/-- The right side at `V₀` is positive: `Statement` is not an inequality between zeros there. -/
theorem rhs_V₀_pos :
    0 < ENNReal.ofReal Lcl13 * ∫⁻ x, ENNReal.ofReal (V₀ x ^ ((5 : ℝ) / 2)) := by
  rw [lintegral_V₀]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 Lcl13_pos).ne'
    (ENNReal.ofReal_pos.2 (by positivity)).ne'

/-- Every hypothesis of `Statement` is satisfiable at once. -/
theorem statement_witness :
    ∃ V : E3 → ℝ, ∃ _ : (∀ x, 0 ≤ V x), ∃ _ : MemLp V (5 / 2), True :=
  ⟨V₀, V₀_nonneg, V₀_memLp, trivial⟩

end LiebThirringSum
