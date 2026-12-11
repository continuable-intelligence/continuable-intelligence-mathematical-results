import BalancedNymanPositive.AH.CriticalSymbols

/-! Unitary realization of each critical-line symbol, including W and V. -/
namespace ArithmeticHeight.CriticalSymbols
open MeasureTheory Complex Filter
open scoped ComplexConjugate
noncomputable section
open PacketLocalization (LogSpace)

private theorem phaseMul_integrable (a : ℝ → ℂ) (ha : Measurable a) (hunit : ∀ ξ, ‖a ξ‖ = 1)
    (f : LogSpace) : MemLp (fun ξ => a ξ * f ξ) 2 volume := by
  refine (Lp.memLp f).norm.mono' (ha.aestronglyMeasurable.mul (Lp.memLp f).1) (ae_of_all _ (fun ξ
      => ?_))
  simp [hunit]

private def phaseMul (a : ℝ → ℂ) (ha : Measurable a) (hunit : ∀ ξ, ‖a ξ‖ = 1)
    (f : LogSpace) : LogSpace := (phaseMul_integrable a ha hunit f).toLp _

private theorem phaseMul_rep (a : ℝ → ℂ) (ha : Measurable a) (hunit : ∀ ξ, ‖a ξ‖ = 1)
    (f : LogSpace) :
    ⇑(phaseMul a ha hunit f) =ᵐ[volume] fun ξ => a ξ * f ξ := MemLp.coeFn_toLp _

private theorem phaseMul_inverse (a b : ℝ → ℂ) (ha : Measurable a) (hb : Measurable b)
    (hu : ∀ ξ, ‖a ξ‖ = 1) (hv : ∀ ξ, ‖b ξ‖ = 1) (hba : ∀ ξ, b ξ * a ξ = 1)
    (f : LogSpace) : phaseMul b hb hv (phaseMul a ha hu f) = f := by
  apply Lp.ext
  filter_upwards [phaseMul_rep b hb hv (phaseMul a ha hu f), phaseMul_rep a ha hu f] with ξ h1 h2
  rw [h1,h2, ← mul_assoc,hba, one_mul]

def unitaryPhase (a : ℝ → ℂ) (ha : Measurable a) (hunit : ∀ ξ, ‖a ξ‖ = 1) :
    LogSpace ≃ₗᵢ[ℂ] LogSpace where
  toFun := phaseMul a ha hunit
  invFun := phaseMul (fun ξ => (a ξ)⁻¹) ha.inv (fun ξ => by simp [hunit])
  left_inv := phaseMul_inverse _ _ _ _ _ _ (fun ξ => inv_mul_cancel₀ (norm_ne_zero_iff.mp
      (by simp [hunit])))
  right_inv := phaseMul_inverse _ _ _ _ _ _ (fun ξ => mul_inv_cancel₀ (norm_ne_zero_iff.mp
      (by simp [hunit])))
  map_add' f g := by
    apply Lp.ext
    filter_upwards [phaseMul_rep a ha hunit (f+g), Lp.coeFn_add f g, phaseMul_rep a ha hunit f,
      phaseMul_rep a ha hunit g, Lp.coeFn_add (phaseMul a ha hunit f) (phaseMul a ha hunit g)]
      with ξ h1 h2 h3 h4 h5
    rw [h1,h2,h5]; change a ξ * (f ξ + g ξ) = phaseMul a ha hunit f ξ + phaseMul a ha hunit g ξ
    rw [h3,h4,mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [phaseMul_rep a ha hunit (c • f), Lp.coeFn_smul c f, phaseMul_rep a ha hunit f,
      Lp.coeFn_smul c (phaseMul a ha hunit f)] with ξ h1 h2 h3 h4
    rw [h1,h2]; change a ξ * (c * f ξ) = (c • phaseMul a ha hunit f) ξ
    rw [h4]; change a ξ * (c * f ξ) = c * phaseMul a ha hunit f ξ
    rw [h3]; ring
  norm_map' f := by
    have he : ‖phaseMul a ha hunit f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [FourierBridge.L2_norm_sq_eq_integral, FourierBridge.L2_norm_sq_eq_integral]
      apply integral_congr_ae
      filter_upwards [phaseMul_rep a ha hunit f] with ξ hx
      rw [hx,norm_mul,hunit,one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

/-- Fourier conjugation transports the true unitary symbol onto logarithmic
time, with its inverse and norm preservation built into the type. -/
def unitaryMultiplier (a : ℝ → ℂ) (ha : Measurable a) (hunit : ∀ ξ, ‖a ξ‖ = 1) :
    LogSpace ≃ₗᵢ[ℂ] LogSpace :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).trans ((unitaryPhase a ha hunit).trans (Lp.fourierTransformₗᵢ ℝ
      ℂ).symm)

theorem fourier_unitaryMultiplier (a : ℝ → ℂ) (ha : Measurable a) (hunit : ∀ ξ, ‖a ξ‖ = 1)
    (g : LogSpace) :
    ⇑(Lp.fourierTransformₗᵢ ℝ ℂ (unitaryMultiplier a ha hunit g)) =ᵐ[volume]
      fun ξ => a ξ * (Lp.fourierTransformₗᵢ ℝ ℂ g) ξ := by
  let FT := Lp.fourierTransformₗᵢ ℝ ℂ
  change ⇑(FT (FT.symm (phaseMul a ha hunit (FT g)))) =ᵐ[volume] _
  rw [FT.apply_symm_apply]
  exact phaseMul_rep _ _ _ _

def W : LogSpace ≃ₗᵢ[ℂ] LogSpace := unitaryMultiplier w w_continuous.measurable w_norm

def V : LogSpace ≃ₗᵢ[ℂ] LogSpace := unitaryMultiplier v v_continuous.measurable v_norm

theorem W_apply (g : LogSpace) : W g = PacketLocalization.multiplier w
    w_continuous.measurable 1 (fun ξ => (w_norm ξ).le) g := rfl

theorem V_apply (g : LogSpace) : V g = PacketLocalization.multiplier v
    v_continuous.measurable 1 (fun ξ => (v_norm ξ).le) g := rfl
end
end ArithmeticHeight.CriticalSymbols
