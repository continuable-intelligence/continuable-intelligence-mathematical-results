import LiebThirringSum.FibreProjection

set_option autoImplicit false

/-!
# The slab floor over a split `ℝ × W ≃ X`, and the plane and line steps of the lift

For a measure-preserving split `e : ℝ × W ≃ X` the unit well floor along the first factor is one
law (`slab_floor_of_approx`): Fubini along the slices `s ↦ u (e (s, w))`, the one-dimensional
bound `unitWell_form_lower_bound_complex` on differentiable slices, and the `L²` passage along
approximants `U_k → u` whose slice derivatives `D_k` satisfy `‖D_k‖₂ ≤ ‖g‖₂`:
`∫ |g|² - t ∫_{e([0,1] × A)} |u|² ≥ -∑_n d_n ∫_A |∫ ψ_n(s) u(e(s, w)) ds|² dw / m_n`,
`m_n = 1/2 + 1/√d_n`, `n ≤ wellCount t`.

* `e = fibreEquiv`, `W = ℝ²`: the first step on `ℝ³` (`fibre_form_cylSlab_lower_bound`;
  `fibreCoeff ψ u = sliceCoeff fibreEquiv ψ u`).
* `e = finTwoArrow.symm`, `W = ℝ`: the plane step (`plane_slab_floor`). For `c ∈ H¹(ℝ²)` with weak
  gradient `H` the coefficients `b_n(y) = ∫ ψ_n(s) c(s, y) ds` lie in `H¹(ℝ)` with weak derivative
  `∫ ψ_n(s) H₁(s, y) ds` (`isH1WithDerivLine_planeCoeff`).
* `e = prodPUnit`, `W` a point: the line step, the unit well form on the weak class `H¹(ℝ)`
  (`line_form_lower_bound`).

The three steps compose: the square well of depth `t` on the plane is bounded below by the levels
`d_j(d_n(t))` (`plane_square_form_lower_bound`), and the cube well `g 1_{[0,1]³}` on `ℝ³` by the
levels `d_j(d_l(d_m(g)))` of `cubeLevelSum g` (`cube_form_lower_bound`).

The approximants are mollifications `ρ_k ⋆ u`; on a finite-dimensional space their derivative in a
direction `v` is the mollification of the weak derivative in that direction
(`fderiv_convolution_apply_of_weak`), and the weak identity extends from smooth compactly supported
tests to differentiable square integrable tests (`integral_mul_fderiv_of_weak`).
-/

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped Topology ENNReal Convolution ContDiff

namespace LiebThirringSum

section Slices

variable {W X : Type*} [MeasurableSpace W] [MeasurableSpace X] {ν : Measure W} [SFinite ν]
  {μ : Measure X}

/-- The coefficient of the slice of `u` through `w` along a profile `ψ`:
`∫ ψ(s) u(e(s, w)) ds`. -/
noncomputable def sliceCoeff (e : ℝ × W ≃ᵐ X) (ψ : ℝ → ℝ) (u : X → ℂ) (w : W) : ℂ :=
  ∫ s, (ψ s : ℂ) * u (e (s, w))

theorem fibreCoeff_eq_sliceCoeff (ψ : ℝ → ℝ) (u : E3 → ℂ) :
    fibreCoeff ψ u = sliceCoeff fibreEquiv ψ u := rfl

/-- `∫ |f|²` as the real part of the square of the `L²` seminorm. -/
theorem integral_sq_norm_eq_toReal {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y} {f : Y → ℂ}
    (hf : AEStronglyMeasurable f ρ) : ∫ x, ‖f x‖ ^ 2 ∂ρ = (eLpNorm f 2 ρ ^ 2).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ ‖f x‖ ^ 2)
    (ae_of_all _ fun x ↦ by positivity) (hf.norm.pow 2)]
  congr 1
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_two, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' two_pos]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]


/-- The product of two `L²` functions is integrable. -/
theorem integrable_mul_of_sq_integrable {Y : Type*} [MeasurableSpace Y] {ρ : Measure Y}
    {a b : Y → ℂ} (ha : MemLp a 2 ρ) (hb : MemLp b 2 ρ) : Integrable (fun x ↦ a x * b x) ρ := by
  have hn : Integrable (fun x ↦ ‖a x‖ * ‖b x‖) ρ := by
    refine ⟨ha.1.norm.mul hb.1.norm, ?_⟩
    have h0 := lintegral_enorm_mul_le_eLpNorm ha.1 hb.1
    have e1 : ∀ x, ‖‖a x‖ * ‖b x‖‖ₑ = ‖a x‖ₑ * ‖b x‖ₑ := fun x ↦ by
      rw [enorm_mul, enorm_norm, enorm_norm]
    change ∫⁻ x, ‖‖a x‖ * ‖b x‖‖ₑ ∂ρ < ⊤
    simp_rw [e1]
    exact h0.trans_lt (ENNReal.mul_lt_top ha.2 hb.2)
  exact hn.mono' (ha.1.mul hb.1) (ae_of_all _ fun _ ↦ (norm_mul _ _).le)

variable {e : ℝ × W ≃ᵐ X}

/-- Fubini along the first factor of a measure-preserving split. -/
theorem integral_eq_integral_slices {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (he : MeasurePreserving e (volume.prod ν) μ) {F : X → E}
    (hF : Integrable F μ) : ∫ x, F x ∂μ = ∫ w, (∫ s, F (e (s, w))) ∂ν := by
  rw [← he.integral_comp' F]
  exact integral_prod_symm (fun p ↦ F (e p))
    ((he.integrable_comp_emb e.measurableEmbedding).2 hF)

/-- Almost every slice of an integrable function is integrable. -/
theorem ae_integrable_slice (he : MeasurePreserving e (volume.prod ν) μ) {F : X → ℝ}
    (hF : Integrable F μ) : ∀ᵐ w ∂ν, Integrable fun s ↦ F (e (s, w)) :=
  ((he.integrable_comp_emb e.measurableEmbedding).2 hF).prod_left_ae

/-- The slice integrals of an integrable function are integrable. -/
theorem integrable_integral_slices (he : MeasurePreserving e (volume.prod ν) μ) {F : X → ℝ}
    (hF : Integrable F μ) : Integrable (fun w ↦ ∫ s, F (e (s, w))) ν :=
  ((he.integrable_comp_emb e.measurableEmbedding).2 hF).integral_prod_right

/-- Almost every slice of an `L²` function is in `L²`. -/
theorem ae_memLp_slice (he : MeasurePreserving e (volume.prod ν) μ) {u : X → ℂ}
    (hu : MemLp u 2 μ) : ∀ᵐ w ∂ν, MemLp (fun s ↦ u (e (s, w))) 2 := by
  have hm : AEStronglyMeasurable (fun p : ℝ × W ↦ u (e p)) (volume.prod ν) :=
    hu.1.comp_measurePreserving he
  filter_upwards [hm.prodMk_right,
    ae_integrable_slice he ((memLp_two_iff_integrable_sq_norm hu.1).1 hu)] with w hw hiw
  exact (memLp_two_iff_integrable_sq_norm hw).2 hiw

theorem aestronglyMeasurable_sliceCoeff (he : MeasurePreserving e (volume.prod ν) μ)
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) {u : X → ℂ} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (sliceCoeff e ψ u) ν := by
  have hm : AEStronglyMeasurable (fun p : ℝ × W ↦ (ψ p.1 : ℂ) * u (e p)) (volume.prod ν) :=
    (Complex.measurable_ofReal.comp (hψc.measurable.comp measurable_fst)).aestronglyMeasurable.mul
      (hu.comp_measurePreserving he)
  exact hm.prod_swap.integral_prod_right'

/-- The projections of the slices of an `L²` function along an `L²` profile:
`∫ |∫ ψ(s) u(e(s, w)) ds|² dw ≤ ∫ ψ² ∫ |u|²`, the left side integrable. -/
theorem integrable_sliceCoeff_sq (he : MeasurePreserving e (volume.prod ν) μ) {ψ : ℝ → ℝ}
    (hψc : Continuous ψ) (hψ : MemLp ψ 2) {u : X → ℂ} (hu : MemLp u 2 μ) :
    Integrable (fun w ↦ ‖sliceCoeff e ψ u w‖ ^ 2) ν ∧
      ∫ w, ‖sliceCoeff e ψ u w‖ ^ 2 ∂ν ≤ (∫ s, ψ s ^ 2) * ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hu2 : Integrable (fun x ↦ ‖u x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hu.1).1 hu
  have hg := (integrable_integral_slices he hu2).const_mul (∫ s, ψ s ^ 2)
  have hcm := aestronglyMeasurable_sliceCoeff he hψc hu.1
  have hb : ∀ᵐ w ∂ν, ‖sliceCoeff e ψ u w‖ ^ 2 ≤
      (∫ s, ψ s ^ 2) * ∫ s, ‖u (e (s, w))‖ ^ 2 := by
    filter_upwards [ae_memLp_slice he hu] with w hw
    exact norm_integral_ofReal_mul_sq_le hψ hw
  have hi : Integrable (fun w ↦ ‖sliceCoeff e ψ u w‖ ^ 2) ν :=
    hg.mono' (hcm.norm.pow 2) (hb.mono fun w hw ↦ by
      rwa [Real.norm_of_nonneg (by positivity)])
  refine ⟨hi, ?_⟩
  calc ∫ w, ‖sliceCoeff e ψ u w‖ ^ 2 ∂ν
      ≤ ∫ w, (∫ s, ψ s ^ 2) * (∫ s, ‖u (e (s, w))‖ ^ 2) ∂ν := integral_mono_ae hi hg hb
    _ = (∫ s, ψ s ^ 2) * ∫ x, ‖u x‖ ^ 2 ∂μ := by
      rw [integral_const_mul, ← integral_eq_integral_slices he hu2]

theorem memLp_sliceCoeff (he : MeasurePreserving e (volume.prod ν) μ) {ψ : ℝ → ℝ}
    (hψc : Continuous ψ) (hψ : MemLp ψ 2) {u : X → ℂ} (hu : MemLp u 2 μ) :
    MemLp (sliceCoeff e ψ u) 2 ν :=
  (memLp_two_iff_integrable_sq_norm (aestronglyMeasurable_sliceCoeff he hψc hu.1)).2
    (integrable_sliceCoeff_sq he hψc hψ hu).1

/-- **Bessel's inequality on the slices.** For `t > 0` and `u ∈ L²`:
`∑_{n=1}^{N} ∫ |∫ ψ_n(s) u(e(s, w)) ds|² dw / (1/2 + 1/√d_n) ≤ ∫ |u|²`, `N = wellCount t`. -/
theorem sum_integral_sliceCoeff_sq_div_le (he : MeasurePreserving e (volume.prod ν) μ) {t : ℝ}
    (ht : 0 < t) {u : X → ℂ} (hu : MemLp u 2 μ) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), (∫ w, ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 ∂ν) /
        (1 / 2 + 1 / √(wellDepth t n)) ≤ ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hu2 : Integrable (fun x ↦ ‖u x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hu.1).1 hu
  have hci : ∀ n ∈ Finset.Icc 1 (wellCount t), Integrable (fun w ↦
      ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n))) ν := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    exact (integrable_sliceCoeff_sq he (continuous_unitWellState ht h1 h2)
      (memLp_unitWellState ht h1 h2) hu).1.div_const _
  have hpt : ∀ᵐ w ∂ν, ∑ n ∈ Finset.Icc 1 (wellCount t),
      ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) ≤
        ∫ s, ‖u (e (s, w))‖ ^ 2 := by
    filter_upwards [ae_memLp_slice he hu] with w hw
    exact sum_norm_integral_unitWellState_mul_sq_div_le ht hw
  have hmono := integral_mono_ae (integrable_finsetSum _ hci)
    (integrable_integral_slices he hu2) hpt
  rw [integral_finsetSum _ hci, ← integral_eq_integral_slices he hu2] at hmono
  exact le_of_eq_of_le (Finset.sum_congr rfl fun n _ ↦ (integral_div _ _).symm) hmono

/-- The slice of the slab `e([0, 1] × A)`: `∫ 1_slab F (e(s, w)) ds = 1_A(w) ∫₀¹ F (e(s, w)) ds`. -/
theorem integral_indicator_slab_slice (e : ℝ × W ≃ᵐ X) {A : Set W} (F : X → ℝ) (w : W) :
    ∫ s, (e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A)).indicator F (e (s, w)) =
      A.indicator (fun w ↦ ∫ s in (0 : ℝ)..1, F (e (s, w))) w := by
  by_cases hw : w ∈ A
  · rw [indicator_of_mem hw, intervalIntegral.integral_of_le zero_le_one,
      ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
    congr 1
    funext s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hs, indicator_of_mem]
      rw [mem_preimage, MeasurableEquiv.symm_apply_apply]
      exact ⟨hs, hw⟩
    · rw [indicator_of_notMem hs, indicator_of_notMem]
      intro h
      rw [mem_preimage, MeasurableEquiv.symm_apply_apply] at h
      exact hs h.1
  · rw [indicator_of_notMem hw]
    refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ indicator_of_notMem ?_ _)
    intro h
    rw [mem_preimage, MeasurableEquiv.symm_apply_apply] at h
    exact hw h.2

/-- **The slab floor for differentiable slices.** For `t > 0`, `A ⊆ W` measurable and `U, D ∈ L²`
with `s ↦ U(e(s, w))` differentiable with derivative `D(e(s, w))` on every slice:
`∫ |D|² - t ∫_{e([0,1] × A)} |U|² ≥ -∑_n d_n ∫_A |∫ ψ_n(s) U(e(s, w)) ds|² dw / (1/2 + 1/√d_n)`. -/
theorem slab_floor_of_hasDerivAt (he : MeasurePreserving e (volume.prod ν) μ) {t : ℝ}
    (ht : 0 < t) {A : Set W} (hA : MeasurableSet A) {U D : X → ℂ} (hU2 : MemLp U 2 μ)
    (hD2 : MemLp D 2 μ) (hder : ∀ w s, HasDerivAt (fun s ↦ U (e (s, w))) (D (e (s, w))) s) :
    -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ w in A, ‖sliceCoeff e (unitWellState t n) U w‖ ^ 2 ∂ν) /
          (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ x, ‖D x‖ ^ 2 ∂μ) - t * ∫ x in e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A), ‖U x‖ ^ 2 ∂μ := by
  have hU2i : Integrable (fun x ↦ ‖U x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hU2.1).1 hU2
  have hD2i : Integrable (fun x ↦ ‖D x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hD2.1).1 hD2
  have hSm : MeasurableSet (e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A)) :=
    e.symm.measurable (measurableSet_Icc.prod hA)
  have hSi : Integrable ((e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A)).indicator fun x ↦ ‖U x‖ ^ 2) μ :=
    hU2i.indicator hSm
  set F : W → ℝ := fun w ↦ -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
    ‖sliceCoeff e (unitWellState t n) U w‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) with hFdef
  have hpt : ∀ᵐ w ∂ν, A.indicator F w ≤ (∫ s, ‖D (e (s, w))‖ ^ 2) -
      t * ∫ s, (e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A)).indicator (fun x ↦ ‖U x‖ ^ 2) (e (s, w)) := by
    filter_upwards [ae_memLp_slice he hU2, ae_memLp_slice he hD2] with w hw1 hw2
    rw [integral_indicator_slab_slice]
    by_cases hwA : w ∈ A
    · rw [indicator_of_mem hwA, indicator_of_mem hwA]
      exact unitWell_form_lower_bound_complex (f := fun s ↦ U (e (s, w)))
        (f' := fun s ↦ D (e (s, w))) ht (hder w) hw1 hw2
    · rw [indicator_of_notMem hwA, indicator_of_notMem hwA, mul_zero, sub_zero]
      exact integral_nonneg fun s ↦ by positivity
  have hci : ∀ n ∈ Finset.Icc 1 (wellCount t),
      Integrable (fun w ↦ ‖sliceCoeff e (unitWellState t n) U w‖ ^ 2) ν := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    exact (integrable_sliceCoeff_sq he (continuous_unitWellState ht h1 h2)
      (memLp_unitWellState ht h1 h2) hU2).1
  have hci' : ∀ n ∈ Finset.Icc 1 (wellCount t), Integrable (fun w ↦ wellDepth t n *
      ‖sliceCoeff e (unitWellState t n) U w‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n))) ν :=
    fun n hn ↦ ((hci n hn).const_mul _).div_const _
  have hFi : Integrable F ν := (integrable_finsetSum _ hci').neg
  have hA' := integrable_integral_slices he hD2i
  have hB := (integrable_integral_slices he hSi).const_mul t
  have hR : Integrable (fun w ↦ (∫ s, ‖D (e (s, w))‖ ^ 2) -
      t * ∫ s, (e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A)).indicator (fun x ↦ ‖U x‖ ^ 2) (e (s, w))) ν :=
    hA'.sub hB
  have hmono := integral_mono_ae (hFi.indicator hA) hR hpt
  rw [integral_indicator hA, integral_sub hA' hB, integral_const_mul,
    ← integral_eq_integral_slices he hD2i, ← integral_eq_integral_slices he hSi,
    integral_indicator hSm] at hmono
  refine le_of_eq_of_le ?_ hmono
  rw [hFdef, integral_neg, integral_finsetSum _ fun n hn ↦ (hci' n hn).integrableOn]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_div, integral_const_mul]

/-- **The slab floor over a split.** For `t > 0`, `A ⊆ W` measurable and `u, g ∈ L²`, if
approximants `U_k → u` in `L²` have slices `s ↦ U_k(e(s, w))` with derivatives `D_k(e(s, w))` and
`‖D_k‖₂ ≤ ‖g‖₂`, then
`∫ |g|² - t ∫_{e([0,1] × A)} |u|² ≥ -∑_n d_n ∫_A |∫ ψ_n(s) u(e(s, w)) ds|² dw / (1/2 + 1/√d_n)`. -/
theorem slab_floor_of_approx (he : MeasurePreserving e (volume.prod ν) μ) {t : ℝ} (ht : 0 < t)
    {A : Set W} (hA : MeasurableSet A) {u g : X → ℂ} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    {U D : ℕ → X → ℂ} (hU2 : ∀ k, MemLp (U k) 2 μ) (hD2 : ∀ k, MemLp (D k) 2 μ)
    (hder : ∀ k w s, HasDerivAt (fun s ↦ U k (e (s, w))) (D k (e (s, w))) s)
    (hK : ∀ k, eLpNorm (D k) 2 μ ≤ eLpNorm g 2 μ)
    (hδ : Tendsto (fun k ↦ eLpNorm (U k - u) 2 μ) atTop (𝓝 0)) :
    -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ w in A, ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 ∂ν) /
          (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ x, ‖g x‖ ^ 2 ∂μ) - t * ∫ x in e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A), ‖u x‖ ^ 2 ∂μ := by
  have hK' : ∀ k, ∫ x, ‖D k x‖ ^ 2 ∂μ ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
    intro k
    rw [integral_sq_norm_eq_toReal (hD2 k).1, integral_sq_norm_eq_toReal hg.1]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top hg.2.ne)
      (pow_le_pow_left₀ (by positivity) (hK k) 2)
  set δ : ℕ → ℝ := fun k ↦ ∫ x, ‖(U k - u) x‖ ^ 2 ∂μ with hδdef
  have hδ' : Tendsto δ atTop (𝓝 0) := by
    have h2 : Tendsto (fun k ↦ eLpNorm (U k - u) 2 μ ^ 2) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.pow (n := 2) hδ
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).congr fun k ↦ ?_
    simp only [Function.comp_apply]
    exact (integral_sq_norm_eq_toReal ((hU2 k).sub hu).1).symm
  have hu2i : Integrable (fun x ↦ ‖u x‖ ^ 2) μ := (memLp_two_iff_integrable_sq_norm hu.1).1 hu
  have hUi : ∀ k, Integrable (fun x ↦ ‖U k x‖ ^ 2) μ := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hU2 k).1).1 (hU2 k)
  have hdi : ∀ k, Integrable (fun x ↦ ‖(U k - u) x‖ ^ 2) μ := fun k ↦
    (memLp_two_iff_integrable_sq_norm ((hU2 k).sub hu).1).1 ((hU2 k).sub hu)
  have hS : ∀ k, ∀ ε > 0, ∫ x in e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A), ‖u x‖ ^ 2 ∂μ ≤
      (1 + ε) * (∫ x in e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A), ‖U k x‖ ^ 2 ∂μ) +
        (1 + ε⁻¹) * δ k := by
    intro k ε hε
    have hpt : (fun x ↦ ‖u x‖ ^ 2) ≤
        fun x ↦ (1 + ε) * ‖U k x‖ ^ 2 + (1 + ε⁻¹) * ‖(U k - u) x‖ ^ 2 :=
      fun x ↦ norm_sq_le_add_of_pos hε (u x) (U k x)
    have hle : ∫ x in e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A), ‖(U k - u) x‖ ^ 2 ∂μ ≤ δ k :=
      setIntegral_le_integral (hdi k) (ae_of_all _ fun x ↦ by positivity)
    calc ∫ x in e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A), ‖u x‖ ^ 2 ∂μ
        ≤ ∫ x in e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A),
            ((1 + ε) * ‖U k x‖ ^ 2 + (1 + ε⁻¹) * ‖(U k - u) x‖ ^ 2) ∂μ :=
          setIntegral_mono hu2i.integrableOn
            (((hUi k).const_mul _).add ((hdi k).const_mul _)).integrableOn hpt
      _ = (1 + ε) * (∫ x in e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A), ‖U k x‖ ^ 2 ∂μ) +
          (1 + ε⁻¹) * ∫ x in e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A), ‖(U k - u) x‖ ^ 2 ∂μ := by
          rw [integral_add ((hUi k).const_mul _).integrableOn ((hdi k).const_mul _).integrableOn,
            integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hle (add_pos one_pos (inv_pos.2 hε)).le)
  have hP : ∀ k, ∀ ε > 0, ∀ n ∈ Finset.Icc 1 (wellCount t),
      ∫ w in A, ‖sliceCoeff e (unitWellState t n) (U k) w‖ ^ 2 ∂ν ≤
        (1 + ε) * (∫ w in A, ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 ∂ν) +
          (1 + ε⁻¹) * ((∫ s, unitWellState t n s ^ 2) * δ k) := by
    intro k ε hε n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have hψc := continuous_unitWellState ht h1 h2
    have hψ := memLp_unitWellState ht h1 h2
    obtain ⟨iU, -⟩ := integrable_sliceCoeff_sq he hψc hψ (hU2 k)
    obtain ⟨iu, -⟩ := integrable_sliceCoeff_sq he hψc hψ hu
    obtain ⟨iD, bd⟩ := integrable_sliceCoeff_sq he hψc hψ (hu.sub (hU2 k))
    have hpt : ∀ᵐ w ∂ν, ‖sliceCoeff e (unitWellState t n) (U k) w‖ ^ 2 ≤
        (1 + ε) * ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 +
          (1 + ε⁻¹) * ‖sliceCoeff e (unitWellState t n) (u - U k) w‖ ^ 2 := by
      filter_upwards [ae_memLp_slice he hu, ae_memLp_slice he (hU2 k)] with w hw1 hw2
      have e1 : sliceCoeff e (unitWellState t n) (u - U k) w =
          sliceCoeff e (unitWellState t n) u w - sliceCoeff e (unitWellState t n) (U k) w := by
        simp only [sliceCoeff, Pi.sub_apply, mul_sub]
        exact integral_sub (integrable_ofReal_mul hψc hψ hw1) (integrable_ofReal_mul hψc hψ hw2)
      rw [e1]
      exact norm_sq_le_add_of_pos hε _ _
    have hd : ∫ x, ‖(u - U k) x‖ ^ 2 ∂μ = δ k :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, norm_sub_rev])
    have hA2 : ∫ w in A, ‖sliceCoeff e (unitWellState t n) (u - U k) w‖ ^ 2 ∂ν ≤
        (∫ s, unitWellState t n s ^ 2) * δ k := by
      rw [← hd]
      exact (setIntegral_le_integral iD (ae_of_all _ fun w ↦ by positivity)).trans bd
    have hI2 : Integrable (fun w ↦ (1 + ε) * ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 +
        (1 + ε⁻¹) * ‖sliceCoeff e (unitWellState t n) (u - U k) w‖ ^ 2) ν :=
      (iu.const_mul _).add (iD.const_mul _)
    calc ∫ w in A, ‖sliceCoeff e (unitWellState t n) (U k) w‖ ^ 2 ∂ν
        ≤ ∫ w in A, ((1 + ε) * ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 +
          (1 + ε⁻¹) * ‖sliceCoeff e (unitWellState t n) (u - U k) w‖ ^ 2) ∂ν :=
          integral_mono_ae iU.integrableOn hI2.integrableOn (ae_restrict_of_ae hpt)
      _ = (1 + ε) * (∫ w in A, ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 ∂ν) +
          (1 + ε⁻¹) * ∫ w in A, ‖sliceCoeff e (unitWellState t n) (u - U k) w‖ ^ 2 ∂ν := by
          rw [integral_add (iu.const_mul _).integrableOn (iD.const_mul _).integrableOn,
            integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hA2 (add_pos one_pos (inv_pos.2 hε)).le)
  have hPi : ∀ k, ∀ ε > 0, ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ w in A, ‖sliceCoeff e (unitWellState t n) (U k) w‖ ^ 2 ∂ν) /
          (1 / 2 + 1 / √(wellDepth t n)) ≤
      (1 + ε) * (∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ w in A, ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 ∂ν) /
          (1 / 2 + 1 / √(wellDepth t n))) +
      (1 + ε⁻¹) * (∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ s, unitWellState t n s ^ 2) / (1 / 2 + 1 / √(wellDepth t n))) * δ k := by
    intro k ε hε
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have hd := wellDepth_pos ht h1 h2
    have hm : 0 < 1 / 2 + 1 / √(wellDepth t n) := by positivity
    calc wellDepth t n * (∫ w in A, ‖sliceCoeff e (unitWellState t n) (U k) w‖ ^ 2 ∂ν) /
          (1 / 2 + 1 / √(wellDepth t n))
        ≤ wellDepth t n * ((1 + ε) * (∫ w in A, ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 ∂ν) +
          (1 + ε⁻¹) * ((∫ s, unitWellState t n s ^ 2) * δ k)) /
          (1 / 2 + 1 / √(wellDepth t n)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hP k ε hε n hn) hd.le) hm.le
      _ = _ := by ring
  have key : t * ∫ x in e.symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ A), ‖u x‖ ^ 2 ∂μ ≤
      (∫ x, ‖g x‖ ^ 2 ∂μ) + ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ w in A, ‖sliceCoeff e (unitWellState t n) u w‖ ^ 2 ∂ν) /
          (1 / 2 + 1 / √(wellDepth t n)) := by
    refine le_add_of_forall_approx hδ' fun ε hε ↦ ⟨(1 + ε) * (1 + ε⁻¹) *
      (∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ s, unitWellState t n s ^ 2) / (1 / 2 + 1 / √(wellDepth t n))) + t * (1 + ε⁻¹),
      fun k ↦ ?_⟩
    have hA' := slab_floor_of_hasDerivAt he ht hA (hU2 k) (hD2 k) (hder k)
    have hε1 : 0 ≤ 1 + ε := by positivity
    have i1 := mul_le_mul_of_nonneg_left (hS k ε hε) ht.le
    have i2 := mul_le_mul_of_nonneg_left (hK' k) hε1
    have i3 := mul_le_mul_of_nonneg_left (hPi k ε hε) hε1
    have i4 := mul_le_mul_of_nonneg_left hA' hε1
    nlinarith [i1, i2, i3, i4]
  linarith

/-- Pairing with `ψ(s) χ(w)` read through the split: if `Ψ(e(s, w)) = ψ(s) χ(w)`, then
`∫ u Ψ = ∫ b χ` with `b = sliceCoeff e ψ u`. -/
theorem integral_mul_eq_integral_sliceCoeff_mul (he : MeasurePreserving e (volume.prod ν) μ)
    {u Ψ : X → ℂ} {ψ : ℝ → ℝ} {χ : W → ℂ} (hΨ : ∀ p, Ψ (e p) = (ψ p.1 : ℂ) * χ p.2)
    (hi : Integrable (fun x ↦ u x * Ψ x) μ) :
    ∫ x, u x * Ψ x ∂μ = ∫ w, sliceCoeff e ψ u w * χ w ∂ν := by
  rw [integral_eq_integral_slices he hi]
  congr 1
  funext w
  simp only [hΨ, sliceCoeff]
  rw [← integral_mul_const]
  congr 1
  funext s
  ring

omit [SFinite ν] in
/-- A function that reads `ψ(s) χ(w)` through the split is in `L²` when `ψ` and `χ` are. -/
theorem memLp_of_comp_split_eq_mul (he : MeasurePreserving e (volume.prod ν) μ) {Ψ : X → ℂ}
    (hΨm : AEStronglyMeasurable Ψ μ) {ψ : ℝ → ℝ} (hψ : MemLp ψ 2) {χ : W → ℂ}
    (hχ : MemLp χ 2 ν) (hΨ : ∀ p, Ψ (e p) = (ψ p.1 : ℂ) * χ p.2) : MemLp Ψ 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm hΨm).2 ?_
  have hprod : Integrable (fun p : ℝ × W ↦ ψ p.1 ^ 2 * ‖χ p.2‖ ^ 2) (volume.prod ν) :=
    hψ.integrable_sq.mul_prod ((memLp_two_iff_integrable_sq_norm hχ.1).1 hχ)
  have e1 : (fun x ↦ ‖Ψ x‖ ^ 2) ∘ e = fun p : ℝ × W ↦ ψ p.1 ^ 2 * ‖χ p.2‖ ^ 2 := by
    funext p
    simp only [comp_apply, hΨ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← e1] at hprod
  exact (he.integrable_comp_emb e.measurableEmbedding).1 hprod

end Slices

section Directional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The derivative of a mollification in a direction `v`: if `g` is the weak derivative of `u`
in the direction `v` (`∫ u ∂_v φ = -∫ g φ` for smooth compactly supported `φ`), then
`∂_v (ρ ⋆ u) = ρ ⋆ g` for every normed bump `ρ`. -/
theorem fderiv_convolution_apply_of_weak {u g : E → ℂ} {v : E} (hu : LocallyIntegrable u μ)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, u x * fderiv ℝ φ x v ∂μ = -∫ x, g x * φ x ∂μ)
    (φ : ContDiffBump (0 : E)) (x : E) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) x v = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x := by
  set ρ : E → ℝ := φ.normed μ with hρ_def
  have hρc : HasCompactSupport ρ := φ.hasCompactSupport_normed
  have hρd : ContDiff ℝ ∞ ρ := φ.contDiff_normed
  have hρ1 : ContDiff ℝ 1 ρ := hρd.of_le (by exact_mod_cast le_top)
  rw [(hρc.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hρ1 hu x).fderiv]
  have hex : ConvolutionExistsAt (fderiv ℝ ρ) u x ((lsmul ℝ ℝ).precompL E) μ :=
    (hρc.fderiv ℝ).convolutionExists_left _ (hρ1.continuous_fderiv one_ne_zero) hu x
  rw [convolution_eq_swap, ContinuousLinearMap.integral_apply hex.integrable_swap,
    convolution_lsmul_swap]
  simp only [precompL_apply, lsmul_apply]
  set ψ : E → ℂ := fun y ↦ ((ρ (x - y) : ℝ) : ℂ) with hψ_def
  have hsub : ∀ y : E, HasFDerivAt (fun y : E ↦ x - y) (-ContinuousLinearMap.id ℝ E) y :=
    fun y ↦ (hasFDerivAt_id y).const_sub x
  have hψd : ContDiff ℝ ∞ ψ :=
    Complex.ofRealCLM.contDiff.comp (hρd.comp (contDiff_const.sub contDiff_id))
  have hψc : HasCompactSupport ψ := by
    have h1 : HasCompactSupport (fun y : E ↦ ρ (x - y)) := by
      simpa [Function.comp_def] using hρc.comp_homeomorph (Homeomorph.subLeft x)
    exact h1.comp_left Complex.ofReal_zero
  have hψ' : ∀ y, fderiv ℝ ψ y v = -((fderiv ℝ ρ (x - y) v : ℝ) : ℂ) := by
    intro y
    have hρy : HasFDerivAt ρ (fderiv ℝ ρ (x - y)) (x - y) :=
      (hρd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hc : HasFDerivAt ψ (Complex.ofRealCLM.comp ((fderiv ℝ ρ (x - y)).comp
        (-ContinuousLinearMap.id ℝ E))) y :=
      (Complex.ofRealCLM.hasFDerivAt).comp y (hρy.comp y (hsub y))
    rw [hc.fderiv]
    simp
  have hw := h ψ hψd hψc
  simp only [hψ', mul_neg, integral_neg, neg_inj] at hw
  refine Eq.trans ?_ (hw.trans ?_)
  · congr 1
    ext t
    rw [Complex.real_smul, mul_comm]
  · congr 1
    ext t
    rw [Complex.real_smul, mul_comm]

/-- A mollification of a locally integrable function is differentiable. -/
theorem differentiable_convolution_normed (φ : ContDiffBump (0 : E)) {u : E → ℂ}
    (hu : LocallyIntegrable u μ) : Differentiable ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) := by
  have h : ContDiff ℝ ∞ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] u) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hu
  exact h.differentiable (by simp)

/-- **The weak identity for differentiable `L²` tests.** If `u, g ∈ L²` and `g` is the weak
derivative of `u` in the direction `v`, then `∫ u ∂_v Ψ = -∫ g Ψ` for every differentiable `Ψ`
with `Ψ, ∂_v Ψ ∈ L²`. -/
theorem integral_mul_fderiv_of_weak {u g : E → ℂ} {v : E} (hu : MemLp u 2 μ) (hg : MemLp g 2 μ)
    (h : ∀ φ : E → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, u x * fderiv ℝ φ x v ∂μ = -∫ x, g x * φ x ∂μ)
    {Ψ : E → ℂ} (hΨd : Differentiable ℝ Ψ) (hΨ : MemLp Ψ 2 μ)
    (hΨ' : MemLp (fun x ↦ fderiv ℝ Ψ x v) 2 μ) :
    ∫ x, u x * fderiv ℝ Ψ x v ∂μ = -∫ x, g x * Ψ x ∂μ := by
  have hloc : LocallyIntegrable u μ := hu.locallyIntegrable (by norm_num)
  have hlim : ∀ {a : ℕ → E → ℂ} {a₀ b : E → ℂ}, (∀ k, MemLp (a k) 2 μ) → MemLp a₀ 2 μ →
      MemLp b 2 μ → Tendsto (fun k ↦ eLpNorm (a k - a₀) 2 μ) atTop (𝓝 0) →
      Tendsto (fun k ↦ ∫ x, a k x * b x ∂μ) atTop (𝓝 (∫ x, a₀ x * b x ∂μ)) := by
    intro a a₀ b ha ha₀ hb hc
    refine tendsto_integral_of_L1 _ (integrable_mul_of_sq_integrable ha₀ hb).1
      (Eventually.of_forall fun k ↦ integrable_mul_of_sq_integrable (ha k) hb) ?_
    have hle : ∀ k, ∫⁻ x, ‖a k x * b x - a₀ x * b x‖ₑ ∂μ ≤
        eLpNorm (a k - a₀) 2 μ * eLpNorm b 2 μ := by
      intro k
      have e1 : ∀ x, ‖a k x * b x - a₀ x * b x‖ₑ = ‖(a k - a₀) x‖ₑ * ‖b x‖ₑ := fun x ↦ by
        rw [← sub_mul, enorm_mul, Pi.sub_apply]
      simp_rw [e1]
      exact lintegral_enorm_mul_le_eLpNorm ((ha k).1.sub ha₀.1) hb.1
    have hl : Tendsto (fun k ↦ eLpNorm (a k - a₀) 2 μ * eLpNorm b 2 μ) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.mul_const hc (Or.inr hb.eLpNorm_lt_top.ne)
      rwa [zero_mul] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ ↦ zero_le) hle
  set U : ℕ → E → ℂ := fun k ↦
    (mollBump k : ContDiffBump (0 : E)).normed μ ⋆[lsmul ℝ ℝ, μ] u with hUdef
  set V : ℕ → E → ℂ := fun k ↦
    (mollBump k : ContDiffBump (0 : E)).normed μ ⋆[lsmul ℝ ℝ, μ] g with hVdef
  have hUd : ∀ k, Differentiable ℝ (U k) := fun k ↦ differentiable_convolution_normed _ hloc
  have hDk : ∀ k x, fderiv ℝ (U k) x v = V k x :=
    fun k x ↦ fderiv_convolution_apply_of_weak hloc h _ x
  have hU2 : ∀ k, MemLp (U k) 2 μ := fun k ↦
    ⟨(hUd k).continuous.aestronglyMeasurable,
      (eLpNorm_convolution_le μ _ hu.1).trans_lt hu.2⟩
  have hV2 : ∀ k, MemLp (V k) 2 μ := by
    intro k
    refine ⟨?_, (eLpNorm_convolution_le μ _ hg.1).trans_lt hg.2⟩
    have := (measurable_fderiv_apply_const ℝ (U k) v).aestronglyMeasurable (μ := μ)
    rwa [funext (hDk k)] at this
  have hIBP : ∀ k, ∫ x, U k x * fderiv ℝ Ψ x v ∂μ = -∫ x, V k x * Ψ x ∂μ := by
    intro k
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := μ) (f := U k)
      (g := Ψ) (v := v) ?_ ?_ ?_ (fun x _ ↦ hUd k x) (fun x _ ↦ hΨd x)
    · simp_rw [hDk k] at key
      exact key
    · simp_rw [hDk k]
      exact integrable_mul_of_sq_integrable (hV2 k) hΨ
    · exact integrable_mul_of_sq_integrable (hU2 k) hΨ'
    · exact integrable_mul_of_sq_integrable (hU2 k) hΨ
  have hL := hlim hU2 hu hΨ' (tendsto_eLpNorm_mollify_sub μ hu)
  have hR := hlim hV2 hg hΨ (tendsto_eLpNorm_mollify_sub μ hg)
  exact tendsto_nhds_unique (hL.congr hIBP) hR.neg

end Directional

section Plane

/-- The split `ℝ × ℝ ≃ ℝ²`, `(s, y) ↦ (s, y)`, preserves Lebesgue measure. -/
theorem measurePreserving_finTwoArrow_symm :
    MeasurePreserving (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ))
      (volume.prod volume) volume :=
  (volume_preserving_finTwoArrow ℝ).symm

theorem finTwoArrow_symm_apply_zero (p : ℝ × ℝ) :
    (MeasurableEquiv.finTwoArrow.symm p : Fin 2 → ℝ) 0 = p.1 := rfl

theorem finTwoArrow_symm_apply_one (p : ℝ × ℝ) :
    (MeasurableEquiv.finTwoArrow.symm p : Fin 2 → ℝ) 1 = p.2 := rfl

theorem finTwoArrow_symm_apply_eq (s y : ℝ) :
    (MeasurableEquiv.finTwoArrow.symm (s, y) : Fin 2 → ℝ) = ![s, y] := by
  funext i
  fin_cases i <;> rfl

/-- The coefficient of the line `y` of a function on the plane along a profile `ψ` in the first
coordinate: `∫ ψ(s) c(s, y) ds`. -/
noncomputable def planeCoeff (ψ : ℝ → ℝ) (c : (Fin 2 → ℝ) → ℂ) (y : ℝ) : ℂ :=
  ∫ s, (ψ s : ℂ) * c ![s, y]

theorem planeCoeff_eq_sliceCoeff (ψ : ℝ → ℝ) (c : (Fin 2 → ℝ) → ℂ) :
    planeCoeff ψ c = sliceCoeff MeasurableEquiv.finTwoArrow.symm ψ c := by
  funext y
  simp only [planeCoeff, sliceCoeff, finTwoArrow_symm_apply_eq]

theorem preimage_finTwoArrow_Icc_prod (B : Set ℝ) :
    (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ)).symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ B) =
      {z : Fin 2 → ℝ | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ B} := by
  ext z
  exact Iff.rfl

/-- The line `s ↦ (s, y)` of the plane has velocity `(1, 0)`. -/
theorem hasDerivAt_finTwoArrow_symm (s y : ℝ) :
    HasDerivAt (fun s ↦ (MeasurableEquiv.finTwoArrow.symm (s, y) : Fin 2 → ℝ))
      (Pi.single 0 1) s := by
  rw [hasDerivAt_pi]
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [finTwoArrow_symm_apply_zero, Pi.single_eq_same]
    exact hasDerivAt_id' s
  · simp only [finTwoArrow_symm_apply_one, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    exact hasDerivAt_const s y

/-- **The plane step of the slab floor.** For `t > 0`, `B ⊆ ℝ` measurable and `c ∈ H¹(ℝ²)` with weak
gradient `H`:
`∫ |H₀|² - t ∫_{[0,1] × B} |c|² ≥ -∑_n d_n ∫_B |∫ ψ_n(s) c(s, y) ds|² dy / (1/2 + 1/√d_n)`,
`N = wellCount t`: the coupling `t 1_{[0,1]}(z₀) 1_B(z₁)`. -/
theorem plane_slab_floor {t : ℝ} (ht : 0 < t) {B : Set ℝ} (hB : MeasurableSet B)
    {c : (Fin 2 → ℝ) → ℂ} {H : Fin 2 → (Fin 2 → ℝ) → ℂ} (hc : IsH1WithGradientPlane c H) :
    -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ y in B, ‖planeCoeff (unitWellState t n) c y‖ ^ 2) / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ z, ‖H 0 z‖ ^ 2) -
        t * ∫ z in {z : Fin 2 → ℝ | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ B}, ‖c z‖ ^ 2 := by
  obtain ⟨hH2, hHw⟩ := hc.2 0
  have hloc : LocallyIntegrable c volume := hc.1.locallyIntegrable (by norm_num)
  set U : ℕ → (Fin 2 → ℝ) → ℂ := fun k ↦
    (mollBump k : ContDiffBump (0 : Fin 2 → ℝ)).normed volume ⋆[lsmul ℝ ℝ, volume] c with hUdef
  set D : ℕ → (Fin 2 → ℝ) → ℂ := fun k ↦
    (mollBump k : ContDiffBump (0 : Fin 2 → ℝ)).normed volume ⋆[lsmul ℝ ℝ, volume] H 0
    with hDdef
  have hUd : ∀ k, Differentiable ℝ (U k) := fun k ↦ differentiable_convolution_normed _ hloc
  have hDk : ∀ k z, fderiv ℝ (U k) z (Pi.single 0 1) = D k z :=
    fun k z ↦ fderiv_convolution_apply_of_weak hloc hHw _ z
  have hU2 : ∀ k, MemLp (U k) 2 volume := fun k ↦
    ⟨(hUd k).continuous.aestronglyMeasurable,
      (eLpNorm_convolution_le volume _ hc.1.1).trans_lt hc.1.2⟩
  have hD2 : ∀ k, MemLp (D k) 2 volume := by
    intro k
    refine ⟨?_, (eLpNorm_convolution_le volume _ hH2.1).trans_lt hH2.2⟩
    have := (measurable_fderiv_apply_const ℝ (U k)
      (Pi.single (0 : Fin 2) (1 : ℝ))).aestronglyMeasurable (μ := volume)
    rwa [funext (hDk k)] at this
  have hder : ∀ k y s, HasDerivAt (fun s ↦ U k (MeasurableEquiv.finTwoArrow.symm (s, y)))
      (D k (MeasurableEquiv.finTwoArrow.symm (s, y))) s := by
    intro k y s
    rw [← hDk k]
    exact (hUd k _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_finTwoArrow_symm s y)
  have h := slab_floor_of_approx measurePreserving_finTwoArrow_symm ht hB hc.1 hH2 hU2 hD2 hder
    (fun k ↦ eLpNorm_convolution_le volume _ hH2.1) (tendsto_eLpNorm_mollify_sub volume hc.1)
  rw [preimage_finTwoArrow_Icc_prod] at h
  simpa only [planeCoeff_eq_sliceCoeff] using h

/-- **Bessel's inequality on the lines of the plane.** For `t > 0` and `w ∈ L²(ℝ²)`:
`∑_n ∫ |∫ ψ_n(s) w(s, y) ds|² dy / (1/2 + 1/√d_n) ≤ ∫ |w|²`. -/
theorem sum_integral_planeCoeff_sq_div_le {t : ℝ} (ht : 0 < t) {w : (Fin 2 → ℝ) → ℂ}
    (hw : MemLp w 2) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), (∫ y, ‖planeCoeff (unitWellState t n) w y‖ ^ 2) /
        (1 / 2 + 1 / √(wellDepth t n)) ≤ ∫ z, ‖w z‖ ^ 2 := by
  simpa only [planeCoeff_eq_sliceCoeff] using
    sum_integral_sliceCoeff_sq_div_le measurePreserving_finTwoArrow_symm ht hw

/-- `h` is the weak derivative of `b` on the line: `∫ b φ' = -∫ h φ` for every smooth compactly
supported `φ`. -/
def IsWeakDerivLine (b h : ℝ → ℂ) : Prop :=
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ y, b y * deriv φ y = -∫ y, h y * φ y

/-- `b ∈ H¹(ℝ)` with weak derivative `h`: `b, h ∈ L²(ℝ)` and `IsWeakDerivLine b h`. -/
def IsH1WithDerivLine (b h : ℝ → ℂ) : Prop :=
  MemLp b 2 ∧ MemLp h 2 ∧ IsWeakDerivLine b h

/-- **The line coefficients are in `H¹(ℝ)`.** For `t > 0`, `1 ≤ n ≤ wellCount t` and `c ∈ H¹(ℝ²)`
with weak gradient `H`, `b_n(y) = ∫ ψ_n(s) c(s, y) ds` lies in `L²(ℝ)` with weak derivative
`∫ ψ_n(s) H₁(s, y) ds`. -/
theorem isH1WithDerivLine_planeCoeff {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) {c : (Fin 2 → ℝ) → ℂ} {H : Fin 2 → (Fin 2 → ℝ) → ℂ}
    (hc : IsH1WithGradientPlane c H) :
    IsH1WithDerivLine (planeCoeff (unitWellState t n) c)
      (planeCoeff (unitWellState t n) (H 1)) := by
  have he := measurePreserving_finTwoArrow_symm
  have hψc := continuous_unitWellState ht hn hN
  have hψ := memLp_unitWellState ht hn hN
  have hψd := hasDerivAt_unitWellState ht hn hN
  rw [planeCoeff_eq_sliceCoeff, planeCoeff_eq_sliceCoeff]
  refine ⟨memLp_sliceCoeff he hψc hψ hc.1, memLp_sliceCoeff he hψc hψ (hc.2 1).1,
    fun φ hφd hφc ↦ ?_⟩
  have hφdiff : Differentiable ℝ φ := hφd.differentiable (by simp)
  have hφ'c : Continuous (deriv φ) := hφd.continuous_deriv (by simp)
  have hφ2 : MemLp φ 2 volume := hφd.continuous.memLp_of_hasCompactSupport hφc
  have hφ'2 : MemLp (deriv φ) 2 volume := hφ'c.memLp_of_hasCompactSupport hφc.deriv
  have hΨd : ∀ z : Fin 2 → ℝ,
      HasFDerivAt (fun z : Fin 2 → ℝ ↦ (unitWellState t n (z 0) : ℂ) * φ (z 1))
        ((unitWellState t n (z 0) : ℂ) •
            (fderiv ℝ φ (z 1)).comp (ContinuousLinearMap.proj (R := ℝ) 1) +
          φ (z 1) • Complex.ofRealCLM.comp
            (unitWellStateDeriv t n (z 0) • ContinuousLinearMap.proj (R := ℝ) 0)) z := by
    intro z
    have h0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ unitWellState t n (z 0))
        (unitWellStateDeriv t n (z 0) • ContinuousLinearMap.proj (R := ℝ) 0) z :=
      (hψd (z 0)).comp_hasFDerivAt z (hasFDerivAt_apply 0 z)
    have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (unitWellState t n (z 0) : ℂ))
        (Complex.ofRealCLM.comp
          (unitWellStateDeriv t n (z 0) • ContinuousLinearMap.proj (R := ℝ) 0)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z h0
    have h2 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ φ (z 1))
        ((fderiv ℝ φ (z 1)).comp (ContinuousLinearMap.proj (R := ℝ) 1)) z :=
      (hφdiff _).hasFDerivAt.comp z (hasFDerivAt_apply 1 z)
    exact h1.mul h2
  have hΨ' : ∀ z : Fin 2 → ℝ,
      fderiv ℝ (fun z : Fin 2 → ℝ ↦ (unitWellState t n (z 0) : ℂ) * φ (z 1)) z (Pi.single 1 1) =
        (unitWellState t n (z 0) : ℂ) * deriv φ (z 1) := by
    intro z
    rw [(hΨd z).fderiv]
    have h10 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by simp
    have h11 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 1 := by simp
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, h10, h11, fderiv_apply_one_eq_deriv, smul_eq_mul, mul_zero,
      map_zero, add_zero]
  have hΨm : Continuous fun z : Fin 2 → ℝ ↦ (unitWellState t n (z 0) : ℂ) * φ (z 1) :=
    (Complex.continuous_ofReal.comp (hψc.comp (continuous_apply 0))).mul
      (hφd.continuous.comp (continuous_apply 1))
  have hΨ'm : Continuous fun z : Fin 2 → ℝ ↦ (unitWellState t n (z 0) : ℂ) * deriv φ (z 1) :=
    (Complex.continuous_ofReal.comp (hψc.comp (continuous_apply 0))).mul
      (hφ'c.comp (continuous_apply 1))
  have hΨ2 : MemLp (fun z : Fin 2 → ℝ ↦ (unitWellState t n (z 0) : ℂ) * φ (z 1)) 2 volume :=
    memLp_of_comp_split_eq_mul he hΨm.aestronglyMeasurable hψ hφ2 fun p ↦ by
      simp only [finTwoArrow_symm_apply_zero, finTwoArrow_symm_apply_one]
  have hΨ'2 : MemLp (fun z : Fin 2 → ℝ ↦ (unitWellState t n (z 0) : ℂ) * deriv φ (z 1)) 2
      volume :=
    memLp_of_comp_split_eq_mul he hΨ'm.aestronglyMeasurable hψ hφ'2 fun p ↦ by
      simp only [finTwoArrow_symm_apply_zero, finTwoArrow_symm_apply_one]
  have hΨ'2' : MemLp (fun z : Fin 2 → ℝ ↦ fderiv ℝ
      (fun z : Fin 2 → ℝ ↦ (unitWellState t n (z 0) : ℂ) * φ (z 1)) z (Pi.single 1 1)) 2
      volume := by
    simp_rw [hΨ']
    exact hΨ'2
  have key := integral_mul_fderiv_of_weak hc.1 (hc.2 1).1 (hc.2 1).2
    (fun z ↦ (hΨd z).differentiableAt) hΨ2 hΨ'2'
  simp_rw [hΨ'] at key
  have p1 := integral_mul_eq_integral_sliceCoeff_mul he (u := c)
    (Ψ := fun z : Fin 2 → ℝ ↦ (unitWellState t n (z 0) : ℂ) * deriv φ (z 1))
    (ψ := unitWellState t n) (χ := deriv φ)
    (fun p ↦ by simp only [finTwoArrow_symm_apply_zero, finTwoArrow_symm_apply_one])
    (integrable_mul_of_sq_integrable hc.1 hΨ'2)
  have p2 := integral_mul_eq_integral_sliceCoeff_mul he (u := H 1)
    (Ψ := fun z : Fin 2 → ℝ ↦ (unitWellState t n (z 0) : ℂ) * φ (z 1))
    (ψ := unitWellState t n) (χ := φ)
    (fun p ↦ by simp only [finTwoArrow_symm_apply_zero, finTwoArrow_symm_apply_one])
    (integrable_mul_of_sq_integrable (hc.2 1).1 hΨ2)
  rw [p1, p2] at key
  exact key

end Plane

section Line

/-- The split `ℝ × {pt} ≃ ℝ` preserves Lebesgue measure. -/
theorem measurePreserving_prodPUnit :
    MeasurePreserving (MeasurableEquiv.prodPUnit : ℝ × PUnit.{1} ≃ᵐ ℝ)
      (volume.prod (Measure.dirac PUnit.unit)) volume := by
  refine ⟨MeasurableEquiv.prodPUnit.measurable, ?_⟩
  rw [Measure.prod_dirac, Measure.map_map MeasurableEquiv.prodPUnit.measurable
    measurable_prodMk_right]
  exact Measure.map_id

/-- **The unit well form on the weak class `H¹(ℝ)`.** For `t > 0` and `b ∈ L²(ℝ)` with weak
derivative `h ∈ L²(ℝ)`:
`∫ |h|² - t ∫₀¹ |b|² ≥ -∑_n d_n |∫ ψ_n b|² / (1/2 + 1/√d_n)`, `N = wellCount t`. -/
theorem line_form_lower_bound {t : ℝ} (ht : 0 < t) {b h : ℝ → ℂ} (hb : IsH1WithDerivLine b h) :
    -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        ‖∫ s, (unitWellState t n s : ℂ) * b s‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ s, ‖h s‖ ^ 2) - t * ∫ s in (0 : ℝ)..1, ‖b s‖ ^ 2 := by
  obtain ⟨hb2, hh2, hw⟩ := hb
  have hloc : LocallyIntegrable b volume := hb2.locallyIntegrable (by norm_num)
  set U : ℕ → ℝ → ℂ := fun k ↦
    (mollBump k : ContDiffBump (0 : ℝ)).normed volume ⋆[lsmul ℝ ℝ, volume] b with hUdef
  set D : ℕ → ℝ → ℂ := fun k ↦
    (mollBump k : ContDiffBump (0 : ℝ)).normed volume ⋆[lsmul ℝ ℝ, volume] h with hDdef
  have hUd : ∀ k, Differentiable ℝ (U k) := fun k ↦ differentiable_convolution_normed _ hloc
  have hDk : ∀ k s, fderiv ℝ (U k) s 1 = D k s :=
    fun k s ↦ fderiv_convolution_apply_of_weak hloc hw _ s
  have hU2 : ∀ k, MemLp (U k) 2 volume := fun k ↦
    ⟨(hUd k).continuous.aestronglyMeasurable,
      (eLpNorm_convolution_le volume _ hb2.1).trans_lt hb2.2⟩
  have hD2 : ∀ k, MemLp (D k) 2 volume := by
    intro k
    refine ⟨?_, (eLpNorm_convolution_le volume _ hh2.1).trans_lt hh2.2⟩
    have := (measurable_fderiv_apply_const ℝ (U k) (1 : ℝ)).aestronglyMeasurable (μ := volume)
    rwa [funext (hDk k)] at this
  have hder : ∀ k (w : PUnit.{1}) s, HasDerivAt (fun s ↦ U k (MeasurableEquiv.prodPUnit (s, w)))
      (D k (MeasurableEquiv.prodPUnit (s, w))) s := by
    intro k w s
    rw [← hDk k]
    exact (hUd k s).hasDerivAt
  have hmain := slab_floor_of_approx measurePreserving_prodPUnit ht MeasurableSet.univ hb2 hh2
    hU2 hD2 hder (fun k ↦ eLpNorm_convolution_le volume _ hh2.1)
    (tendsto_eLpNorm_mollify_sub volume hb2)
  have hS : (MeasurableEquiv.prodPUnit : ℝ × PUnit.{1} ≃ᵐ ℝ).symm ⁻¹' (Icc (0 : ℝ) 1 ×ˢ univ) =
      Icc 0 1 := by
    ext x
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, trivial⟩⟩
  rw [hS, Measure.restrict_univ] at hmain
  simp only [integral_dirac] at hmain
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact hmain

end Line

section Lift

/-- **One step of the lift on the plane.** For `t > 0`, `B ⊆ ℝ` measurable and `c ∈ H¹(ℝ²)` with
weak gradient `H`:
`∑_n (∫ |∂ b_n|² - d_n ∫_B |b_n|²) / m_n ≤ ∫ |H₀|² + ∫ |H₁|² - t ∫_{[0,1] × B} |c|²`,
`b_n = planeCoeff ψ_n c`, `∂ b_n = planeCoeff ψ_n H₁` (`isH1WithDerivLine_planeCoeff`). -/
theorem plane_lift_slab_lower_bound {t : ℝ} (ht : 0 < t) {B : Set ℝ} (hB : MeasurableSet B)
    {c : (Fin 2 → ℝ) → ℂ} {H : Fin 2 → (Fin 2 → ℝ) → ℂ} (hc : IsH1WithGradientPlane c H) :
    ∑ n ∈ Finset.Icc 1 (wellCount t),
        ((∫ y, ‖planeCoeff (unitWellState t n) (H 1) y‖ ^ 2) -
          wellDepth t n * ∫ y in B, ‖planeCoeff (unitWellState t n) c y‖ ^ 2) /
        (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∑ j : Fin 2, ∫ z, ‖H j z‖ ^ 2) -
        t * ∫ z in {z : Fin 2 → ℝ | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ B}, ‖c z‖ ^ 2 := by
  have h0 := plane_slab_floor ht hB hc
  have h1 := sum_integral_planeCoeff_sq_div_le ht (hc.2 1).1
  rw [Fin.sum_univ_two]
  simp only [sub_div, Finset.sum_sub_distrib]
  linarith

/-- **The square well on the plane.** For `t > 0` and `c ∈ H¹(ℝ²)` with weak gradient `H`:
`∫ |H₀|² + ∫ |H₁|² - t ∫_{[0,1]²} |c|² ≥
-∑_n (∑_j d_j(d_n) |∫ ψ_j^{(d_n)}(y) b_n(y) dy|² / m_j(d_n)) / m_n`,
`b_n = planeCoeff ψ_n c`: the levels `d_j(d_n(t))` of the lift. -/
theorem plane_square_form_lower_bound {t : ℝ} (ht : 0 < t) {c : (Fin 2 → ℝ) → ℂ}
    {H : Fin 2 → (Fin 2 → ℝ) → ℂ} (hc : IsH1WithGradientPlane c H) :
    -∑ n ∈ Finset.Icc 1 (wellCount t),
        (∑ j ∈ Finset.Icc 1 (wellCount (wellDepth t n)), wellDepth (wellDepth t n) j *
          ‖∫ y, (unitWellState (wellDepth t n) j y : ℂ) *
            planeCoeff (unitWellState t n) c y‖ ^ 2 /
            (1 / 2 + 1 / √(wellDepth (wellDepth t n) j))) / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∑ j : Fin 2, ∫ z, ‖H j z‖ ^ 2) - t * ∫ z in Icc (0 : Fin 2 → ℝ) 1, ‖c z‖ ^ 2 := by
  have hsq : {z : Fin 2 → ℝ | z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1} =
      Icc (0 : Fin 2 → ℝ) 1 := by
    ext z
    change (z 0 ∈ Icc (0 : ℝ) 1 ∧ z 1 ∈ Icc (0 : ℝ) 1) ↔ z ∈ Icc (0 : Fin 2 → ℝ) 1
    simp only [mem_Icc, Pi.le_def, Fin.forall_fin_two, Pi.zero_apply, Pi.one_apply]
    tauto
  have hlift := plane_lift_slab_lower_bound (B := Icc (0 : ℝ) 1) ht measurableSet_Icc hc
  rw [hsq] at hlift
  refine le_trans ?_ hlift
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
  have hl := line_form_lower_bound (wellDepth_pos ht h1 h2)
    (isH1WithDerivLine_planeCoeff ht h1 h2 hc)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hl
  rw [← neg_div]
  exact div_le_div_of_nonneg_right hl (unitWellMass_pos ht h1 h2).le

/-- **The cube well form through the lift.** For `g > 0` and `u ∈ H¹(ℝ³)` with weak gradient `G`:
`∑_i ∫ |G_i|² - ∫ g 1_{[0,1]³} |u|² ≥ -∑_m (∑_l (∑_j d_{mlj} |a_{mlj}|² / m_j) / m_l) / m_m`,
`d_{mlj} = d_j(d_l(d_m(g)))` the levels of `cubeLevelSum g` and
`a_{mlj} = ∫ ψ_j(y) ∫ ψ_l(s) ∫ ψ_m(r) u(r, s, y) dr ds dy` the coefficients on the products of the
bound states, each `ψ` the unit well state of the depth of its level. -/
theorem cube_form_lower_bound {g : ℝ} (hg : 0 < g) {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ}
    (hu : IsH1WithGradient u G) :
    -∑ m ∈ Finset.Icc 1 (wellCount g),
        (∑ l ∈ Finset.Icc 1 (wellCount (wellDepth g m)),
          (∑ j ∈ Finset.Icc 1 (wellCount (wellDepth (wellDepth g m) l)),
            wellDepth (wellDepth (wellDepth g m) l) j *
              ‖∫ y, (unitWellState (wellDepth (wellDepth g m) l) j y : ℂ) *
                planeCoeff (unitWellState (wellDepth g m) l)
                  (fibreCoeff (unitWellState g m) u) y‖ ^ 2 /
              (1 / 2 + 1 / √(wellDepth (wellDepth (wellDepth g m) l) j))) /
            (1 / 2 + 1 / √(wellDepth (wellDepth g m) l))) /
          (1 / 2 + 1 / √(wellDepth g m)) ≤
      (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) -
        ∫ x, prodPot g ((Icc (0 : ℝ) 1).indicator 1) x * ‖u x‖ ^ 2 := by
  refine le_trans ?_ (fibre_lift_cube_lower_bound hg hu)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hm
  have hp := plane_square_form_lower_bound (wellDepth_pos hg h1 h2)
    (isH1WithGradientPlane_fibreCoeff hg h1 h2 hu)
  simp only [Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at hp
  rw [← neg_div]
  exact div_le_div_of_nonneg_right hp (unitWellMass_pos hg h1 h2).le

end Lift

end LiebThirringSum
