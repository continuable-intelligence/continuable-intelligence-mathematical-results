import BalancedNymanPositive.AH.FourierBridge

/-! Spectral localization of the modulated, dilated packets in (NBS22),
using cycles rather than angular frequency in Mathlib's Fourier convention. -/
namespace ArithmeticHeight.PacketLocalization
open MeasureTheory Set Filter Complex FourierTransform Topology
noncomputable section

/-- In logarithmic time this is the physical input packet; a profile supported
on [0,1] is automatically supported on [0,T] after dilation. -/
def wave (ν T : ℝ) (q : ℝ → ℂ) (y : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * y * ν : ℝ):ℂ) * Complex.I) * q (y / T)

theorem fourier_wave (ν T : ℝ) (hT : 0 < T) (q : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (wave ν T q) ξ = (T:ℂ) * 𝓕 q (T * (ξ-ν)) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  let f : ℝ → ℂ := fun x => exp (((-2 * Real.pi * x * (T*(ξ-ν)) : ℝ):ℂ) * I) * q x
  calc
    _ = ∫ x, f (x / T) := by
      congr 1; funext x
      change _ * (exp _ * q (x/T)) = exp _ * q (x/T)
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hT.ne']
      ring
    _ = _ := by
      rw [Measure.integral_comp_div, abs_of_pos hT, Complex.real_smul]
      rfl

/-- Moving coordinates for the Fourier-side error energy. The change of
variables includes both the translation and its Jacobian. -/
theorem normalized_error (q : ℝ → ℂ) (a : ℝ → ℂ) (ν T : ℝ) (hT : 0 < T) :
    (∫ ξ : ℝ, ‖(a ξ - a ν) * 𝓕 (wave ν T q) ξ‖ ^ 2) / T =
      ∫ x : ℝ, ‖a (ν + x/T) - a ν‖ ^ 2 * ‖𝓕 q x‖ ^ 2 := by
  let F : ℝ → ℝ := fun x => ‖a (ν + x/T) - a ν‖ ^ 2 * ‖𝓕 q x‖ ^ 2
  have e : (∫ ξ : ℝ, ‖(a ξ - a ν) * 𝓕 (wave ν T q) ξ‖ ^ 2) =
      T^2 * ∫ ξ : ℝ, F (T * (ξ - ν)) := by
    rw [← integral_const_mul]; congr 1; funext ξ
    have he : ν + (T*(ξ-ν))/T = ξ := by field_simp; ring
    rw [fourier_wave ν T hT, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    dsimp only [F]; rw [he]; ring
  rw [e]
  have hshift : (∫ ξ : ℝ, F (T * (ξ-ν))) = ∫ ξ : ℝ, F (T*ξ) :=
    integral_sub_right_eq_self (fun ξ => F (T*ξ)) ν
  rw [hshift, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hT)]
  change T ^ 2 * (T⁻¹ * ∫ x, F x) / T = ∫ x, F x
  field_simp

/-- The normalized squared multiplier error of the actual time packets tends
to zero. The symbol need only be continuous at the carrier frequency. -/
theorem fourier_multiplier_localizes (q : ℝ → ℂ) (hq₁ : Integrable q) (hq₂ : MemLp q 2)
    (a : ℝ → ℂ) (ha : Measurable a) (ν : ℝ) (hν : ContinuousAt a ν)
    (C : ℝ) (hC : ∀ x, ‖a x‖ ≤ C) :
    Tendsto (fun T : ℝ => (∫ ξ : ℝ, ‖(a ξ-a ν) * 𝓕 (wave ν T q) ξ‖ ^ 2) / T)
      atTop (𝓝 0) := by
  have hf := FourierBridge.memLp_fourier hq₁ hq₂
  have hs := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  let G : ℝ → ℝ → ℝ := fun T x => ‖a (ν+x/T)-a ν‖^2 * ‖𝓕 q x‖^2
  have hd : Tendsto (fun T => ∫ x, G T x) atTop (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => (2*C)^2 * ‖𝓕 q x‖^2)
    · apply Eventually.of_forall
      intro T
      exact (((ha.comp (measurable_const.add (measurable_id.div_const T))).sub
          measurable_const).norm.pow_const 2).aestronglyMeasurable.mul
        (hf.1.norm.pow 2)
    · apply Eventually.of_forall
      intro T
      apply ae_of_all
      intro x
      change ‖‖a (ν+x/T)-a ν‖^2 * ‖𝓕 q x‖^2‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply pow_le_pow_left₀ (norm_nonneg _)
      linarith [norm_sub_le (a (ν+x/T)) (a ν), hC (ν+x/T), hC ν]
    · exact hs.const_mul _
    · apply ae_of_all
      intro x
      have hx : Tendsto (fun T : ℝ => ν+x/T) atTop (𝓝 ν) := by
        simpa using (tendsto_const_nhds (x := ν)).add ((tendsto_const_nhds (x := x)).div_atTop
            (tendsto_id : Tendsto (fun T : ℝ => T) atTop atTop))
      have hh := (((hν.tendsto.comp hx).sub (tendsto_const_nhds (x:=a ν))).norm.pow 2).mul
        (tendsto_const_nhds (x:=‖𝓕 q x‖ ^ 2))
      simpa [G] using hh
  simp only [integral_zero] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  exact (normalized_error q a ν T hT).symm

end
end ArithmeticHeight.PacketLocalization
