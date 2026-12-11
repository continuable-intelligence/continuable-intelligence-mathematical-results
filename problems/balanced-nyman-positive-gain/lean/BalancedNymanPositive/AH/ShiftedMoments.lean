import BalancedNymanPositive.AH.GeneratorMoments
import BalancedNymanPositive.AH.DilatedSupport

/-! Exact zeros of every polynomially weighted shifted generator integral. -/
namespace ArithmeticHeight.CompactGenerator
open MeasureTheory Complex Set Filter FourierTransform Topology LogCoordinate CriticalSymbols
noncomputable section

private def term (j : ℕ) (y : ℝ) : ℂ := ((-y:ℝ):ℂ)^j * lg rawA y
private def coef (h : ℝ) (k j : ℕ) : ℂ := (-1:ℂ)^j * (-↑h)^(k-j) * (k.choose j : ℂ)
private def base (h : ℝ) (k : ℕ) (y : ℝ) : ℂ := ((y:ℂ)-h)^k * lg rawA y

private theorem term_int (j : ℕ) : Integrable (term j) := by
  have he : term j = lg (logPower rawA j) := funext fun x => (lg_moment j x).symm
  rw [he]; exact lg_moment_integrable j

private theorem base_expand (h : ℝ) (k : ℕ) (y : ℝ) :
    base h k y = ∑ j ∈ Finset.range (k+1), coef h k j * term j y := by
  unfold base
  rw [show (y:ℂ)-(h:ℂ) = (-1:ℂ)*(-y) + (-↑h) by ring, add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  simp only [coef,term,mul_pow,ofReal_neg]; ring

private theorem base_int (h : ℝ) (k : ℕ) : Integrable (base h k) := by
  have he : base h k = fun y => ∑ j ∈ Finset.range (k+1), coef h k j * term j y :=
    funext (base_expand h k)
  rw [he]; exact integrable_finsetSum _ (fun j _ => (term_int j).const_mul _)

def shiftedMoment (h : ℝ) (k : ℕ) (y : ℝ) : ℂ := (y:ℂ)^k * lg rawA (y+h)

private theorem shift_identity (h : ℝ) (k : ℕ) :
    shiftedMoment h k = base h k ∘ (fun x => x+h) := by
  ext y
  simp [shiftedMoment,base]

theorem shiftedMoment_integrable (h : ℝ) (k : ℕ) : Integrable (shiftedMoment h k) := by
  rw [shift_identity]; exact (base_int h k).comp_add_right _

private theorem summand_int (j : ℕ) (ν : ℝ) :
    Integrable (fun y : ℝ => exp (↑(-2*Real.pi*y*ν)*I) * term j y) := by
  have hm : Continuous (fun y : ℝ => exp (↑(-2*Real.pi*y*ν)*I)) := by fun_prop
  apply (term_int j).norm.mono' (hm.aestronglyMeasurable.mul (term_int j).1)
  exact ae_of_all _ (fun y => by simp only [Pi.mul_apply,norm_mul,Complex.norm_exp_ofReal_mul_I,
      one_mul,le_refl])

theorem shiftedMoment_zero (h ν : ℝ) {m k : ℕ}
    (hm : (m : ℕ∞) ≤ analyticOrderAt riemannZeta (coordinate ν)) (hk : k < m) :
    𝓕 (shiftedMoment h k) ν = 0 := by
  rw [shift_identity]
  have he := congrFun (Fourier.fourierIntegral_comp_add_right Real.fourierChar volume (base h k)
      h) ν
  have et : 𝓕 ((base h k) ∘ (fun y : ℝ => y+h)) ν = Real.fourierChar (h*ν) • 𝓕 (base h k) ν := by
    simpa only [Real.fourier_real_eq,Fourier.fourierIntegral_def] using he
  rw [et]; apply smul_eq_zero_of_right
  let phase := fun y : ℝ => exp (↑(-2*Real.pi*y*ν)*I)
  have hz (j : ℕ) (hj : j ∈ Finset.range (k+1)) : ∫ y, phase y * term j y = 0 := by
    have hs := critical_frequency_moment ν hm (lt_of_le_of_lt (Finset.mem_range_succ_iff.mp hj) hk)
    simpa only [Real.fourier_real_eq_integral_exp_smul,smul_eq_mul,phase,term] using hs
  rw [Real.fourier_real_eq_integral_exp_smul]
  calc _ = ∫ y : ℝ, ∑ j ∈ Finset.range (k+1), coef h k j * (phase y * term j y) := by
          congr 1; funext y
          change phase y * base h k y = _
          rw [base_expand,Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
       _ = ∑ j ∈ Finset.range (k+1), coef h k j * ∫ y, phase y * term j y := by
          rw [integral_finsetSum _ (fun j _ => (summand_int j ν).const_mul _)]
          simp_rw [integral_const_mul]; rfl
       _ = 0 := Finset.sum_eq_zero (fun j hj => by rw [hz j hj,mul_zero])

end
end ArithmeticHeight.CompactGenerator
