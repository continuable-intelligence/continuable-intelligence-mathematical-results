import BalancedNymanPositive.AH.AbelJets

/-! The genuine polynomially weighted, unilaterally damped plane waves in logarithmic L². -/
namespace ArithmeticHeight.AbelPacket
open MeasureTheory Complex Set FourierTransform
open PacketLocalization (LogSpace)
noncomputable section

private theorem jet_indicator (k : ℕ) (ν δ : ℝ) :
    jet k ν δ = (Ioi (0:ℝ)).indicator (pexp k (-(δ:ℂ)+↑(2*Real.pi*ν)*I)) := by
  funext y
  by_cases hy : y ∈ Ioi (0:ℝ) <;> simp [jet,initial,pexp,hy]

theorem jet_integrable (k : ℕ) (ν δ : ℝ) (hδ : 0 < δ) : Integrable (jet k ν δ) := by
  rw [jet_indicator,integrable_indicator_iff measurableSet_Ioi]
  exact pexp_integrable k _ (by simpa)

theorem jet_memLp (k : ℕ) (ν δ : ℝ) (hδ : 0 < δ) : MemLp (jet k ν δ) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (jet_integrable k ν δ hδ).1]
  let z := -(δ:ℂ)+↑(2*Real.pi*ν)*I
  have hz : z.re = -δ := by simp [z]
  have h := (pexp_integrable (2*k) (2*z) (by simp [hz]; linarith)).norm
  rw [jet_indicator]
  have he : (fun y => ‖(Ioi (0:ℝ)).indicator (pexp k z) y‖^2) =
      (Ioi (0:ℝ)).indicator (fun y => ‖pexp (2*k) (2*z) y‖) := by
    funext y
    by_cases hy : y ∈ Ioi (0:ℝ)
    · simp only [indicator_of_mem hy,norm_pexp _ _ (le_of_lt hy), mul_pow, ←Real.exp_nat_mul]
      rw [←pow_mul,Nat.mul_comm k 2]
      congr 2
      norm_num
      ring
    · simp [hy]
  rw [he,integrable_indicator_iff measurableSet_Ioi]
  exact h

def jetL2 (k : ℕ) (ν δ : ℝ) (hδ : 0 < δ) : LogSpace := (jet_memLp k ν δ hδ).toLp _

theorem jet_fourier_rep (k : ℕ) (ν δ : ℝ) (hδ : 0 < δ) :
    ⇑((Lp.fourierTransformₗᵢ ℝ ℂ) (jetL2 k ν δ hδ)) =ᵐ[volume] fun ξ =>
      (k.factorial:ℂ) / ((δ:ℂ)+↑(2*Real.pi*(ξ-ν))*I)^(k+1) := by
  apply (FourierBridge.fourier_ae_eq_toLp (jet_integrable k ν δ hδ) (jet_memLp k ν δ hδ)).symm.trans
  exact ae_of_all _ (fourier_jet k ν δ hδ)

end
end ArithmeticHeight.AbelPacket
