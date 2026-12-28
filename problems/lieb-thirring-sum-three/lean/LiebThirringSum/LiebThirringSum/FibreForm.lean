import LiebThirringSum.UnitWellForm
import LiebThirringSum.ProductGradient
import LiebThirringSum.KatoChain
import LiebThirringSum.ThreeHalvesProd

set_option autoImplicit false

/-!
# The unit well form along the first axis of `ℝ³`

For `t > 0` and `u ∈ H¹(ℝ³)` with weak gradient `G` (`IsH1WithGradient`), the form of
`-∂₁² - t 1_{[0,1]}(x₁)` is bounded below by the weighted projections of the fibres
`s ↦ u(s, z)` on the bound states `ψ_n` of the unit well (`fibre_form_lower_bound`):
`∫ |G₀|² - t ∫_{0 ≤ x₁ ≤ 1} |u|² ≥ -∑_{n ≤ N} d_n ∫ |∫ ψ_n(s) u(s, z) ds|² dz / (1/2 + 1/√d_n)`,
`N = wellCount t`.

* For `U` differentiable with `U, ∂₁U ∈ L²`, almost every fibre is differentiable on the line
  with the fibre and its derivative in `L²`; the one-dimensional bound
  `unitWell_form_lower_bound_complex` holds on it and Fubini integrates it over the transverse
  plane (`fibre_form_lower_bound_of_differentiable`).
* For `u ∈ H¹` the mollifications `ρ_k ⋆ u` are smooth with `∂₁(ρ_k ⋆ u) = ρ_k ⋆ G₀`; Young's
  inequality bounds their kinetic part by `∫ |G₀|²`, and the slab term and the projections,
  continuous in `L²` by Cauchy–Schwarz on each fibre, pass to the limit `ρ_k ⋆ u → u`.
-/

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped Topology ENNReal Convolution ContDiff

namespace LiebThirringSum

/-- The point of `ℝ³` with first coordinate `s` and transverse coordinates `z`. -/
noncomputable def fibrePoint (s : ℝ) (z : Fin 2 → ℝ) : E3 :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) 0 s z)

/-- The coefficient of the fibre of `u` through `z` along a profile `ψ`: `∫ ψ(s) u(s, z) ds`. -/
noncomputable def fibreCoeff (ψ : ℝ → ℝ) (u : E3 → ℂ) (z : Fin 2 → ℝ) : ℂ :=
  ∫ s, (ψ s : ℂ) * u (fibrePoint s z)

/-- The slab `0 ≤ x₁ ≤ 1` of `ℝ³`. -/
def unitSlab : Set E3 := {x | x 0 ∈ Icc (0 : ℝ) 1}

/-- The split `ℝ × ℝ² ≃ ℝ³` along the first axis. -/
noncomputable def fibreEquiv : ℝ × (Fin 2 → ℝ) ≃ᵐ E3 :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

theorem fibreEquiv_apply (p : ℝ × (Fin 2 → ℝ)) : fibreEquiv p = fibrePoint p.1 p.2 := rfl

theorem measurePreserving_fibreEquiv :
    MeasurePreserving fibreEquiv (volume.prod volume) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm

theorem fibrePoint_apply_zero (s : ℝ) (z : Fin 2 → ℝ) : fibrePoint s z 0 = s := by
  simp [fibrePoint]

theorem continuous_fibrePoint (z : Fin 2 → ℝ) : Continuous fun s ↦ fibrePoint s z := by
  unfold fibrePoint
  fun_prop

theorem measurableSet_unitSlab : MeasurableSet unitSlab :=
  measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable

/-- An integrable function on `ℝ³` composed with the split is integrable on `ℝ × ℝ²`. -/
theorem integrable_comp_fibreEquiv {F : E3 → ℝ} (hF : Integrable F) :
    Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ F (fibrePoint p.1 p.2)) (volume.prod volume) :=
  (measurePreserving_fibreEquiv.integrable_comp_emb fibreEquiv.measurableEmbedding).2 hF

/-- Fubini along the first axis. -/
theorem integral_fibre {F : E3 → ℝ} (hF : Integrable F) :
    ∫ x, F x = ∫ z, ∫ s, F (fibrePoint s z) := by
  rw [← measurePreserving_fibreEquiv.integral_comp' F]
  exact integral_prod_symm (fun p ↦ F (fibreEquiv p)) (integrable_comp_fibreEquiv hF)

/-- Almost every fibre of an integrable function is integrable. -/
theorem ae_integrable_fibre {F : E3 → ℝ} (hF : Integrable F) :
    ∀ᵐ z, Integrable fun s ↦ F (fibrePoint s z) :=
  (integrable_comp_fibreEquiv hF).prod_left_ae

/-- The fibre integrals of an integrable function are integrable over the transverse plane. -/
theorem integrable_integral_fibre {F : E3 → ℝ} (hF : Integrable F) :
    Integrable fun z ↦ ∫ s, F (fibrePoint s z) :=
  (integrable_comp_fibreEquiv hF).integral_prod_right

/-- Almost every fibre of an `L²` function is in `L²`. -/
theorem ae_memLp_fibre {w : E3 → ℂ} (hw : MemLp w 2) :
    ∀ᵐ z, MemLp (fun s ↦ w (fibrePoint s z)) 2 := by
  have hm : AEStronglyMeasurable (fun p : ℝ × (Fin 2 → ℝ) ↦ w (fibrePoint p.1 p.2))
      (volume.prod volume) :=
    hw.1.comp_measurePreserving measurePreserving_fibreEquiv
  filter_upwards [hm.prodMk_right,
    ae_integrable_fibre ((memLp_two_iff_integrable_sq_norm hw.1).1 hw)] with z hz hiz
  exact (memLp_two_iff_integrable_sq_norm hz).2 hiz

/-- Cauchy–Schwarz on the line: `|∫ ψ v|² ≤ ∫ ψ² ∫ |v|²`. -/
theorem norm_integral_ofReal_mul_sq_le {ψ : ℝ → ℝ} {v : ℝ → ℂ} (hψ : MemLp ψ 2)
    (hv : MemLp v 2) : ‖∫ s, (ψ s : ℂ) * v s‖ ^ 2 ≤ (∫ s, ψ s ^ 2) * ∫ s, ‖v s‖ ^ 2 := by
  have h1 : ‖∫ s, (ψ s : ℂ) * v s‖ ≤ ∫ s, ‖ψ s‖ * ‖v s‖ :=
    (norm_integral_le_integral_norm _).trans_eq (by simp only [norm_mul, Complex.norm_real])
  have h2 := sq_integral_mul_le (fun s ↦ norm_nonneg (ψ s)) (fun s ↦ norm_nonneg (v s))
    hψ.norm hv.norm
  have e : ∫ s, ‖ψ s‖ ^ 2 = ∫ s, ψ s ^ 2 := by simp only [Real.norm_eq_abs, sq_abs]
  rw [e] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- The product of two `L²` functions on the line is integrable. -/
theorem integrable_ofReal_mul {ψ : ℝ → ℝ} {v : ℝ → ℂ} (hψc : Continuous ψ) (hψ : MemLp ψ 2)
    (hv : MemLp v 2) : Integrable fun s ↦ (ψ s : ℂ) * v s := by
  have hb : Integrable fun s ↦ (ψ s ^ 2 + ‖v s‖ ^ 2) / 2 :=
    (hψ.integrable_sq.add ((memLp_two_iff_integrable_sq_norm hv.1).1 hv)).div_const 2
  refine hb.mono' ((Complex.continuous_ofReal.comp hψc).aestronglyMeasurable.mul hv.1)
    (ae_of_all _ fun s ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  nlinarith [sq_abs (ψ s), sq_nonneg (|ψ s| - ‖v s‖)]

/-- The projections of the fibres of an `L²` function along an `L²` profile:
`∫ |∫ ψ(s) w(s, z) ds|² dz ≤ ∫ ψ² ∫ |w|²`, the left side integrable. -/
theorem integrable_fibreCoeff_sq {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψ : MemLp ψ 2)
    {w : E3 → ℂ} (hw : MemLp w 2) :
    Integrable (fun z ↦ ‖fibreCoeff ψ w z‖ ^ 2) ∧
      ∫ z, ‖fibreCoeff ψ w z‖ ^ 2 ≤ (∫ s, ψ s ^ 2) * ∫ x, ‖w x‖ ^ 2 := by
  have hw2 : Integrable fun x ↦ ‖w x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hw.1).1 hw
  have hg := (integrable_integral_fibre hw2).const_mul (∫ s, ψ s ^ 2)
  have hm : AEStronglyMeasurable (fun p : ℝ × (Fin 2 → ℝ) ↦
      (ψ p.1 : ℂ) * w (fibrePoint p.1 p.2)) (volume.prod volume) :=
    (Complex.continuous_ofReal.comp (hψc.comp continuous_fst)).aestronglyMeasurable.mul
      (hw.1.comp_measurePreserving measurePreserving_fibreEquiv)
  have hcm : AEStronglyMeasurable (fun z ↦ fibreCoeff ψ w z) volume :=
    hm.prod_swap.integral_prod_right'
  have hb : ∀ᵐ z, ‖fibreCoeff ψ w z‖ ^ 2 ≤
      (∫ s, ψ s ^ 2) * ∫ s, ‖w (fibrePoint s z)‖ ^ 2 := by
    filter_upwards [ae_memLp_fibre hw] with z hz
    exact norm_integral_ofReal_mul_sq_le hψ hz
  have hi : Integrable fun z ↦ ‖fibreCoeff ψ w z‖ ^ 2 :=
    hg.mono' (hcm.norm.pow 2) (hb.mono fun z hz ↦ by
      rwa [Real.norm_of_nonneg (by positivity)])
  refine ⟨hi, ?_⟩
  calc ∫ z, ‖fibreCoeff ψ w z‖ ^ 2
      ≤ ∫ z, (∫ s, ψ s ^ 2) * ∫ s, ‖w (fibrePoint s z)‖ ^ 2 := integral_mono_ae hi hg hb
    _ = (∫ s, ψ s ^ 2) * ∫ x, ‖w x‖ ^ 2 := by
      rw [integral_const_mul, ← integral_fibre hw2]

/-- The slab term on one fibre: `∫₀¹ |U(s, z)|² ds` is the fibre integral of `1_slab |U|²`. -/
theorem intervalIntegral_fibre_eq (U : E3 → ℂ) (z : Fin 2 → ℝ) :
    ∫ s in (0 : ℝ)..1, ‖U (fibrePoint s z)‖ ^ 2 =
      ∫ s, unitSlab.indicator (fun x ↦ ‖U x‖ ^ 2) (fibrePoint s z) := by
  have e : (fun s ↦ unitSlab.indicator (fun x ↦ ‖U x‖ ^ 2) (fibrePoint s z)) =
      (Icc (0 : ℝ) 1).indicator (fun s ↦ ‖U (fibrePoint s z)‖ ^ 2) := by
    ext s
    simp only [indicator, unitSlab, Set.mem_ofPred_eq, fibrePoint_apply_zero]
  rw [e, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- **The fibre form for differentiable functions.** For `t > 0` and `U` differentiable on `ℝ³`
with `U, ∂₁U ∈ L²`: `∫ |∂₁U|² - t ∫_{0 ≤ x₁ ≤ 1} |U|² ≥
-∑_{n=1}^{N} d_n ∫ |∫ ψ_n(s) U(s, z) ds|² dz / (1/2 + 1/√d_n)`, `N = wellCount t`. -/
theorem fibre_form_lower_bound_of_differentiable {t : ℝ} (ht : 0 < t) {U : E3 → ℂ}
    (hU : Differentiable ℝ U) (hU2 : MemLp U 2)
    (hD2 : MemLp (fun x ↦ fderiv ℝ U x (EuclideanSpace.single 0 1)) 2) :
    -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ z, ‖fibreCoeff (unitWellState t n) U z‖ ^ 2) / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ x, ‖fderiv ℝ U x (EuclideanSpace.single 0 1)‖ ^ 2) -
        t * ∫ x in unitSlab, ‖U x‖ ^ 2 := by
  have hU2i : Integrable fun x ↦ ‖U x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hU2.1).1 hU2
  have hD2i : Integrable fun x ↦ ‖fderiv ℝ U x (EuclideanSpace.single 0 1)‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hD2.1).1 hD2
  have hSi : Integrable (unitSlab.indicator fun x ↦ ‖U x‖ ^ 2) :=
    hU2i.indicator measurableSet_unitSlab
  have hDm : Measurable fun x ↦ fderiv ℝ U x (EuclideanSpace.single 0 1) :=
    measurable_fderiv_apply_const ℝ U _
  have hfib : ∀ᵐ z, MemLp (fun s ↦ U (fibrePoint s z)) 2 ∧
      MemLp (fun s ↦ fderiv ℝ U (fibrePoint s z) (EuclideanSpace.single 0 1)) 2 := by
    filter_upwards [ae_integrable_fibre hU2i, ae_integrable_fibre hD2i] with z h1 h2
    exact ⟨(memLp_two_iff_integrable_sq_norm
        (hU.continuous.comp (continuous_fibrePoint z)).aestronglyMeasurable).2 h1,
      (memLp_two_iff_integrable_sq_norm
        (hDm.comp (continuous_fibrePoint z).measurable).aestronglyMeasurable).2 h2⟩
  have hpt : ∀ᵐ z, -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        ‖fibreCoeff (unitWellState t n) U z‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ s, ‖fderiv ℝ U (fibrePoint s z) (EuclideanSpace.single 0 1)‖ ^ 2) -
        t * ∫ s, unitSlab.indicator (fun x ↦ ‖U x‖ ^ 2) (fibrePoint s z) := by
    filter_upwards [hfib] with z hz
    rw [← intervalIntegral_fibre_eq]
    exact unitWell_form_lower_bound_complex (f := fun s ↦ U (fibrePoint s z))
      (f' := fun s ↦ fderiv ℝ U (fibrePoint s z) (EuclideanSpace.single 0 1)) ht
      (fun s ↦ hasDerivAt_slice hU 0 z s) hz.1 hz.2
  have hci : ∀ n ∈ Finset.Icc 1 (wellCount t),
      Integrable fun z ↦ ‖fibreCoeff (unitWellState t n) U z‖ ^ 2 := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    exact (integrable_fibreCoeff_sq (continuous_unitWellState ht h1 h2)
      (memLp_unitWellState ht h1 h2) hU2).1
  have hci' : ∀ n ∈ Finset.Icc 1 (wellCount t), Integrable fun z ↦ wellDepth t n *
      ‖fibreCoeff (unitWellState t n) U z‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) :=
    fun n hn ↦ ((hci n hn).const_mul _).div_const _
  have hA := integrable_integral_fibre hD2i
  have hB := (integrable_integral_fibre hSi).const_mul t
  have hL : Integrable fun z ↦ -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
      ‖fibreCoeff (unitWellState t n) U z‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) :=
    (integrable_finsetSum _ hci').neg
  have hR : Integrable fun z ↦
      (∫ s, ‖fderiv ℝ U (fibrePoint s z) (EuclideanSpace.single 0 1)‖ ^ 2) -
        t * ∫ s, unitSlab.indicator (fun x ↦ ‖U x‖ ^ 2) (fibrePoint s z) := hA.sub hB
  have hmono := integral_mono_ae hL hR hpt
  rw [integral_neg, integral_finsetSum _ hci', integral_sub hA hB, integral_const_mul,
    ← integral_fibre hD2i, ← integral_fibre hSi, integral_indicator measurableSet_unitSlab]
    at hmono
  refine le_of_eq_of_le ?_ hmono
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_div, integral_const_mul]

/-- For `ε > 0`: `|a|² ≤ (1 + ε) |b|² + (1 + ε⁻¹) |b - a|²`. -/
theorem norm_sq_le_add_of_pos {ε : ℝ} (hε : 0 < ε) (a b : ℂ) :
    ‖a‖ ^ 2 ≤ (1 + ε) * ‖b‖ ^ 2 + (1 + ε⁻¹) * ‖b - a‖ ^ 2 := by
  have h1 : ‖a‖ ≤ ‖b‖ + ‖b - a‖ := by
    have := norm_sub_norm_le a b
    rw [norm_sub_rev] at this
    linarith
  have hw : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
  have key : 0 ≤ ε⁻¹ * (ε * ‖b‖ - ‖b - a‖) ^ 2 := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg _)
  have e : ε⁻¹ * (ε * ‖b‖ - ‖b - a‖) ^ 2 =
      ε * ‖b‖ ^ 2 - 2 * ‖b‖ * ‖b - a‖ + ε⁻¹ * ‖b - a‖ ^ 2 := by
    linear_combination (‖b‖ ^ 2 * ε - 2 * ‖b‖ * ‖b - a‖) * hw
  have h2 := pow_le_pow_left₀ (norm_nonneg a) h1 2
  nlinarith [key, e, h2]

/-- `∫ |f|²` as the real part of the lower integral of `‖f‖ₑ²`. -/
theorem integral_norm_sq_eq_toReal {f : E3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    ∫ x, ‖f x‖ ^ 2 = (∫⁻ x, ‖f x‖ₑ ^ 2).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ ‖f x‖ ^ 2)
    (ae_of_all _ fun x ↦ by positivity) (hf.norm.pow 2)]
  congr 1
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The lower integral of `‖f‖ₑ²` is the square of the `L²` seminorm. -/
theorem lintegral_enorm_sq_eq_eLpNorm_sq (f : E3 → ℂ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 = eLpNorm f 2 volume ^ 2 := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_two, ← lintegral_rpow_enorm_eq_rpow_eLpNorm' two_pos]
  simp only [ENNReal.rpow_two]

/-- If `a ≤ (1 + ε) b + (1 + ε)² c + C_ε δ_k` for every `ε > 0` and every `k`, with `δ_k → 0`,
then `a ≤ b + c`. -/
theorem le_add_of_forall_approx {a b c : ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ ε > 0, ∃ C, ∀ k, a ≤ (1 + ε) * b + (1 + ε) ^ 2 * c + C * δ k) : a ≤ b + c := by
  have h1 : ∀ ε > 0, a ≤ (1 + ε) * b + (1 + ε) ^ 2 * c := by
    intro ε hε
    obtain ⟨C, hC⟩ := h ε hε
    have hl : Tendsto (fun k ↦ (1 + ε) * b + (1 + ε) ^ 2 * c + C * δ k) atTop
        (𝓝 ((1 + ε) * b + (1 + ε) ^ 2 * c + C * 0)) :=
      tendsto_const_nhds.add (hδ.const_mul C)
    rw [mul_zero, add_zero] at hl
    exact ge_of_tendsto' hl hC
  have hc : Continuous fun ε : ℝ ↦ (1 + ε) * b + (1 + ε) ^ 2 * c := by fun_prop
  have hl : Tendsto (fun ε : ℝ ↦ (1 + ε) * b + (1 + ε) ^ 2 * c) (𝓝[>] 0) (𝓝 (b + c)) := by
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using this
  exact ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun ε hε ↦ h1 ε hε)

/-- **The fibre form on `H¹(ℝ³)`.** For `t > 0` and `u ∈ H¹(ℝ³)` with weak gradient `G`:
`∫ |G₀|² - t ∫_{0 ≤ x₁ ≤ 1} |u|² ≥ -∑_{n=1}^{N} d_n ∫ |∫ ψ_n(s) u(s, z) ds|² dz / (1/2 + 1/√d_n)`,
`N = wellCount t`. -/
theorem fibre_form_lower_bound {t : ℝ} (ht : 0 < t) {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ}
    (hu : IsH1WithGradient u G) :
    -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ z, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ x, ‖G 0 x‖ ^ 2) - t * ∫ x in unitSlab, ‖u x‖ ^ 2 := by
  obtain ⟨hG2, hGw⟩ := hu.2 0
  have hloc : LocallyIntegrable u volume := hu.1.locallyIntegrable (by norm_num)
  set U : ℕ → E3 → ℂ := fun k ↦
    (mollBump k : ContDiffBump (0 : E3)).normed volume ⋆[lsmul ℝ ℝ, volume] u with hUdef
  have hUd : ∀ k, Differentiable ℝ (U k) := fun k ↦
    (contDiff_mollify hloc _).differentiable (by simp)
  have hDk : ∀ k x, fderiv ℝ (U k) x (EuclideanSpace.single 0 1) =
      ((mollBump k : ContDiffBump (0 : E3)).normed volume ⋆[lsmul ℝ ℝ, volume] G 0) x :=
    fun k x ↦ fderiv_mollify_apply hloc hGw _ x
  have hU2 : ∀ k, MemLp (U k) 2 := fun k ↦
    ⟨(hUd k).continuous.aestronglyMeasurable,
      (eLpNorm_convolution_le volume _ hu.1.1).trans_lt hu.1.2⟩
  have hD2 : ∀ k, MemLp (fun x ↦ fderiv ℝ (U k) x (EuclideanSpace.single 0 1)) 2 := by
    intro k
    refine ⟨(measurable_fderiv_apply_const ℝ (U k) _).aestronglyMeasurable, ?_⟩
    simp_rw [hDk k]
    exact (eLpNorm_convolution_le volume _ hG2.1).trans_lt hG2.2
  have hK : ∀ k, ∫ x, ‖fderiv ℝ (U k) x (EuclideanSpace.single 0 1)‖ ^ 2 ≤
      ∫ x, ‖G 0 x‖ ^ 2 := by
    intro k
    have hm : AEStronglyMeasurable
        ((mollBump k : ContDiffBump (0 : E3)).normed volume ⋆[lsmul ℝ ℝ, volume] G 0) volume := by
      have := (measurable_fderiv_apply_const ℝ (U k)
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).aestronglyMeasurable (μ := volume)
      rwa [funext (hDk k)] at this
    simp_rw [hDk k]
    rw [integral_norm_sq_eq_toReal hm, integral_norm_sq_eq_toReal hG2.1]
    refine ENNReal.toReal_mono ?_ (lintegral_enorm_convolution_sq_le volume _ hG2.1)
    rw [lintegral_enorm_sq_eq_eLpNorm_sq]
    exact ENNReal.pow_ne_top hG2.2.ne
  set δ : ℕ → ℝ := fun k ↦ ∫ x, ‖(U k - u) x‖ ^ 2 with hδdef
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_mollify_sub volume hu.1
    have h2 : Tendsto (fun k ↦ eLpNorm (U k - u) 2 volume ^ 2) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.pow (n := 2) h
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).congr fun k ↦ ?_
    rw [Function.comp_apply, ← lintegral_enorm_sq_eq_eLpNorm_sq,
      ← integral_norm_sq_eq_toReal ((hU2 k).1.sub hu.1.1)]
  have hu2i : Integrable fun x ↦ ‖u x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hu.1.1).1 hu.1
  have hUi : ∀ k, Integrable fun x ↦ ‖U k x‖ ^ 2 := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hU2 k).1).1 (hU2 k)
  have hdi : ∀ k, Integrable fun x ↦ ‖(U k - u) x‖ ^ 2 := fun k ↦
    (memLp_two_iff_integrable_sq_norm ((hU2 k).sub hu.1).1).1 ((hU2 k).sub hu.1)
  have hS : ∀ k, ∀ ε > 0, ∫ x in unitSlab, ‖u x‖ ^ 2 ≤
      (1 + ε) * (∫ x in unitSlab, ‖U k x‖ ^ 2) + (1 + ε⁻¹) * δ k := by
    intro k ε hε
    have hpt : (fun x ↦ ‖u x‖ ^ 2) ≤
        fun x ↦ (1 + ε) * ‖U k x‖ ^ 2 + (1 + ε⁻¹) * ‖(U k - u) x‖ ^ 2 :=
      fun x ↦ norm_sq_le_add_of_pos hε (u x) (U k x)
    have hle : ∫ x in unitSlab, ‖(U k - u) x‖ ^ 2 ≤ δ k :=
      setIntegral_le_integral (hdi k) (ae_of_all _ fun x ↦ by positivity)
    calc ∫ x in unitSlab, ‖u x‖ ^ 2
        ≤ ∫ x in unitSlab, ((1 + ε) * ‖U k x‖ ^ 2 + (1 + ε⁻¹) * ‖(U k - u) x‖ ^ 2) :=
          setIntegral_mono hu2i.integrableOn
            (((hUi k).const_mul _).add ((hdi k).const_mul _)).integrableOn hpt
      _ = (1 + ε) * (∫ x in unitSlab, ‖U k x‖ ^ 2) +
          (1 + ε⁻¹) * ∫ x in unitSlab, ‖(U k - u) x‖ ^ 2 := by
          rw [integral_add ((hUi k).const_mul _).integrableOn ((hdi k).const_mul _).integrableOn,
            integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hle (add_pos one_pos (inv_pos.2 hε)).le)
  have hP : ∀ k, ∀ ε > 0, ∀ n ∈ Finset.Icc 1 (wellCount t),
      ∫ z, ‖fibreCoeff (unitWellState t n) (U k) z‖ ^ 2 ≤
        (1 + ε) * (∫ z, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) +
          (1 + ε⁻¹) * ((∫ s, unitWellState t n s ^ 2) * δ k) := by
    intro k ε hε n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have hψc := continuous_unitWellState ht h1 h2
    have hψ := memLp_unitWellState ht h1 h2
    obtain ⟨iU, -⟩ := integrable_fibreCoeff_sq hψc hψ (hU2 k)
    obtain ⟨iu, -⟩ := integrable_fibreCoeff_sq hψc hψ hu.1
    obtain ⟨id, bd⟩ := integrable_fibreCoeff_sq hψc hψ (hu.1.sub (hU2 k))
    have hpt : ∀ᵐ z, ‖fibreCoeff (unitWellState t n) (U k) z‖ ^ 2 ≤
        (1 + ε) * ‖fibreCoeff (unitWellState t n) u z‖ ^ 2 +
          (1 + ε⁻¹) * ‖fibreCoeff (unitWellState t n) (u - U k) z‖ ^ 2 := by
      filter_upwards [ae_memLp_fibre hu.1, ae_memLp_fibre (hU2 k)] with z hz1 hz2
      have e : fibreCoeff (unitWellState t n) (u - U k) z =
          fibreCoeff (unitWellState t n) u z - fibreCoeff (unitWellState t n) (U k) z := by
        simp only [fibreCoeff, Pi.sub_apply, mul_sub]
        exact integral_sub (integrable_ofReal_mul hψc hψ hz1) (integrable_ofReal_mul hψc hψ hz2)
      rw [e]
      exact norm_sq_le_add_of_pos hε _ _
    have hd : ∫ x, ‖(u - U k) x‖ ^ 2 = δ k :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, norm_sub_rev])
    calc ∫ z, ‖fibreCoeff (unitWellState t n) (U k) z‖ ^ 2
        ≤ ∫ z, ((1 + ε) * ‖fibreCoeff (unitWellState t n) u z‖ ^ 2 +
          (1 + ε⁻¹) * ‖fibreCoeff (unitWellState t n) (u - U k) z‖ ^ 2) :=
          integral_mono_ae iU ((iu.const_mul _).add (id.const_mul _)) hpt
      _ = (1 + ε) * (∫ z, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) +
          (1 + ε⁻¹) * ∫ z, ‖fibreCoeff (unitWellState t n) (u - U k) z‖ ^ 2 := by
          rw [integral_add (iu.const_mul _) (id.const_mul _), integral_const_mul,
            integral_const_mul]
      _ ≤ _ := by
          rw [← hd]
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left bd (add_pos one_pos (inv_pos.2 hε)).le)
  have hPi : ∀ k, ∀ ε > 0, ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ z, ‖fibreCoeff (unitWellState t n) (U k) z‖ ^ 2) / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (1 + ε) * (∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ z, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) / (1 / 2 + 1 / √(wellDepth t n))) +
      (1 + ε⁻¹) * (∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ s, unitWellState t n s ^ 2) / (1 / 2 + 1 / √(wellDepth t n))) * δ k := by
    intro k ε hε
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have hd := wellDepth_pos ht h1 h2
    have hm : 0 < 1 / 2 + 1 / √(wellDepth t n) := by positivity
    calc wellDepth t n * (∫ z, ‖fibreCoeff (unitWellState t n) (U k) z‖ ^ 2) /
          (1 / 2 + 1 / √(wellDepth t n))
        ≤ wellDepth t n * ((1 + ε) * (∫ z, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) +
          (1 + ε⁻¹) * ((∫ s, unitWellState t n s ^ 2) * δ k)) /
          (1 / 2 + 1 / √(wellDepth t n)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hP k ε hε n hn) hd.le) hm.le
      _ = _ := by ring
  have key : t * ∫ x in unitSlab, ‖u x‖ ^ 2 ≤ (∫ x, ‖G 0 x‖ ^ 2) +
      ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ z, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) / (1 / 2 + 1 / √(wellDepth t n)) := by
    refine le_add_of_forall_approx hδ fun ε hε ↦ ⟨(1 + ε) * (1 + ε⁻¹) *
      (∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ s, unitWellState t n s ^ 2) / (1 / 2 + 1 / √(wellDepth t n))) + t * (1 + ε⁻¹),
      fun k ↦ ?_⟩
    have hA := fibre_form_lower_bound_of_differentiable ht (hUd k) (hU2 k) (hD2 k)
    have hε1 : 0 ≤ 1 + ε := by positivity
    have i1 := mul_le_mul_of_nonneg_left (hS k ε hε) ht.le
    have i2 := mul_le_mul_of_nonneg_left (hK k) hε1
    have i3 := mul_le_mul_of_nonneg_left (hPi k ε hε) hε1
    have i4 := mul_le_mul_of_nonneg_left hA hε1
    nlinarith [i1, i2, i3, i4]
  linarith

end LiebThirringSum
