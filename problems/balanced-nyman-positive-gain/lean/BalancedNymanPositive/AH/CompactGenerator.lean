import BalancedNymanPositive.AH.Mellin

/-! The exact half-line support identities in NBS10. -/
namespace ArithmeticHeight.CompactGenerator
open MeasureTheory Set
noncomputable section

/-- The original-coordinate compact generator A = −(I−H*)ρ₁. -/
def generator (t : ℝ) : ℝ :=
  (∫ u in Ioi t, ArithmeticHeight.Cutoff.fr u / u) - ArithmeticHeight.Cutoff.fr t

theorem integral_tail {t : ℝ} (ht : 1 ≤ t) :
    ∫ u in Ioi t, ArithmeticHeight.Cutoff.fr u / u = t⁻¹ := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have he : EqOn (fun u => ArithmeticHeight.Cutoff.fr u / u) (fun u : ℝ => u ^ (-2:ℝ)) (Ioi t) := by
    intro u hu
    have h : 1 < u := lt_of_le_of_lt ht hu
    have h' : 0 < u := zero_lt_one.trans h
    change Int.fract u⁻¹ / u = _
    rw [Int.fract_eq_self.mpr ⟨(inv_pos.mpr h').le, (inv_lt_one₀ h').mpr h⟩]
    change u⁻¹ / u = u ^ (-2:ℝ)
    rw [Real.rpow_neg h'.le, Real.rpow_two, div_eq_mul_inv, ← inv_pow, sq]
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt (by norm_num) ht0]
  norm_num [Real.rpow_neg_one]

/-- A vanishes strictly beyond 1 (its value at the endpoint is allowed). -/
theorem vanishes {t : ℝ} (ht : 1 < t) : generator t = 0 := by
  rw [generator, integral_tail ht.le, ArithmeticHeight.Cutoff.fr, Int.fract_eq_self.mpr]
  · simp
  · have ht0 := zero_lt_one.trans ht
    exact ⟨(inv_pos.mpr ht0).le, (inv_lt_one₀ ht0).mpr ht⟩

/-- The reflected, dilated compact generator is supported above θ. -/
theorem reflected_dilate_vanishes {θ t : ℝ} (ht : 0 < t) (h : t < θ) :
    θ ^ (-(1/2:ℝ)) * ((t / θ)⁻¹ * generator ((t / θ)⁻¹)) = 0 := by
  have he : 1 < (t / θ)⁻¹ := by rw [inv_div]; exact (one_lt_div ht).mpr h
  rw [vanishes he, mul_zero, mul_zero]

end
end ArithmeticHeight.CompactGenerator
