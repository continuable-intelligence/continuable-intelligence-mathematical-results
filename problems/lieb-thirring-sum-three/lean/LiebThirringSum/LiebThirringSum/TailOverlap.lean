import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

/-!
# Overlap of two exponential tails in the integral of `ρ ^ (5/3)`

For `1 ≤ p` the map `t ↦ t ^ p` is superadditive on `[0, ∞)`; in Bernoulli form
`(p - 1) a ^ (p - 1) b ≤ (a + b) ^ p - a ^ p - b ^ p` for `0 ≤ b ≤ a`. For two densities on a gap
`[0, g]` whose tails lie above `c e^{-2 q x}` and `c e^{-2 q (g - x)}`, the excess of
`∫ (f + h) ^ (5/3)` over `∫ f ^ (5/3) + ∫ h ^ (5/3)` is at least
`(c ^ (5/3) / q) (e^{-(5/3) q g} - e^{-2 q g})`: the exponent is `(5/3) q g`.

* `rpow_superadd_defect_ge`: the Bernoulli form;
* `rpow_superadd_defect_ge_of_le`: the same bound under lower bounds `B ≤ A ≤ a`, `B ≤ b`;
* `tail_product_eq`: the product of the two tails in closed form;
* `integral_tail_lower`: its integral over `[0, g / 2]`;
* `tailOverlap_ge`: the bound on `[0, g]`.
-/

open Set Real

namespace LiebThirringSum

/-- Bernoulli form of the superadditivity of `t ^ p`, `1 ≤ p`. -/
theorem rpow_superadd_defect_ge {p a b : ℝ} (hp : 1 ≤ p) (hb : 0 ≤ b) (hba : b ≤ a) :
    (p - 1) * a ^ (p - 1) * b ≤ (a + b) ^ p - a ^ p - b ^ p := by
  have hp0 : p ≠ 0 := by linarith
  rcases hb.eq_or_lt with rfl | hb'
  · simp [Real.zero_rpow hp0]
  have ha : 0 < a := lt_of_lt_of_le hb' hba
  have hs : -1 ≤ b / a := by
    have : 0 ≤ b / a := div_nonneg hb ha.le
    linarith
  have hbern := one_add_mul_self_le_rpow_one_add hs hp
  have hsplit : (a + b) ^ p = a ^ p * (1 + b / a) ^ p := by
    rw [← Real.mul_rpow ha.le (by linarith)]
    congr 1
    field_simp
  have hap : a ^ p = a ^ (p - 1) * a := by
    rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
  have hbp : b ^ p = b ^ (p - 1) * b := by
    rw [← Real.rpow_add_one hb'.ne', sub_add_cancel]
  have hmono : b ^ (p - 1) ≤ a ^ (p - 1) := Real.rpow_le_rpow hb hba (by linarith)
  have h1 : a ^ p * (1 + p * (b / a)) = a ^ p + p * (a ^ (p - 1) * b) := by
    rw [hap]
    field_simp
  have h2 : a ^ p * (1 + p * (b / a)) ≤ (a + b) ^ p := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hbern (Real.rpow_nonneg ha.le _)
  have h3 : b ^ p ≤ a ^ (p - 1) * b := by
    rw [hbp]
    exact mul_le_mul_of_nonneg_right hmono hb
  have h4 : (p - 1) * a ^ (p - 1) * b = p * (a ^ (p - 1) * b) - a ^ (p - 1) * b := by ring
  linarith

/-- The Bernoulli bound under lower bounds of both arguments. -/
theorem rpow_superadd_defect_ge_of_le {p a b A B : ℝ} (hp : 1 ≤ p) (hB : 0 ≤ B) (hBA : B ≤ A)
    (hAa : A ≤ a) (hBb : B ≤ b) :
    (p - 1) * A ^ (p - 1) * B ≤ (a + b) ^ p - a ^ p - b ^ p := by
  have hA : 0 ≤ A := hB.trans hBA
  have hp1 : 0 ≤ p - 1 := by linarith
  rcases le_total b a with hba | hab
  · have h := rpow_superadd_defect_ge hp (hB.trans hBb) hba
    have hm : A ^ (p - 1) ≤ a ^ (p - 1) := Real.rpow_le_rpow hA hAa hp1
    have h' : (p - 1) * A ^ (p - 1) * B ≤ (p - 1) * a ^ (p - 1) * b :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm hp1) hBb hB
        (mul_nonneg hp1 (Real.rpow_nonneg (hA.trans hAa) _))
    linarith
  · have h := rpow_superadd_defect_ge hp (hA.trans hAa) hab
    have hm : A ^ (p - 1) ≤ b ^ (p - 1) := Real.rpow_le_rpow hA (hAa.trans hab) hp1
    have h' : (p - 1) * A ^ (p - 1) * B ≤ (p - 1) * b ^ (p - 1) * a :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm hp1) (hBA.trans hAa) hB
        (mul_nonneg hp1 (Real.rpow_nonneg ((hA.trans hAa).trans hab) _))
    rw [add_comm b a] at h
    linarith

/-- The product of the two tails at the exponent `5/3` in closed form. -/
theorem tail_product_eq {c q g x : ℝ} (hc : 0 ≤ c) :
    ((5 : ℝ) / 3 - 1) * (c * exp (-2 * q * x)) ^ ((5 : ℝ) / 3 - 1) *
        (c * exp (-2 * q * (g - x))) =
      2 / 3 * c ^ ((5 : ℝ) / 3) * exp (-2 * q * g + 2 / 3 * q * x) := by
  have e1 : ((5 : ℝ) / 3 - 1) = 2 / 3 := by norm_num
  rw [e1, Real.mul_rpow hc (exp_pos _).le, ← Real.exp_mul]
  have e2 : c ^ ((5 : ℝ) / 3) = c ^ ((2 : ℝ) / 3) * c := by
    rw [show ((5 : ℝ) / 3) = 2 / 3 + 1 by norm_num, Real.rpow_add' hc (by norm_num),
      Real.rpow_one]
  have e3 : exp (-2 * q * g + 2 / 3 * q * x) =
      exp (-2 * q * x * (2 / 3)) * exp (-2 * q * (g - x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e2, e3]
  ring

/-- The integral of the product of the tails over `[0, g / 2]`. -/
theorem integral_tail_lower {c q g : ℝ} (hq : 0 < q) :
    ∫ x in (0 : ℝ)..g / 2, 2 / 3 * c ^ ((5 : ℝ) / 3) * exp (-2 * q * g + 2 / 3 * q * x) =
      c ^ ((5 : ℝ) / 3) / q * (exp (-(5 / 3) * q * g) - exp (-2 * q * g)) := by
  have hq0 : q ≠ 0 := hq.ne'
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (g / 2),
      HasDerivAt (fun x ↦ c ^ ((5 : ℝ) / 3) / q * exp (-2 * q * g + 2 / 3 * q * x))
        (2 / 3 * c ^ ((5 : ℝ) / 3) * exp (-2 * q * g + 2 / 3 * q * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x ↦ -2 * q * g + 2 / 3 * q * x) (2 / 3 * q) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 / 3 * q)).const_add (-2 * q * g)
    have h2 := (h1.exp).const_mul (c ^ ((5 : ℝ) / 3) / q)
    refine h2.congr_deriv ?_
    have e : c ^ ((5 : ℝ) / 3) / q * (exp (-2 * q * g + 2 / 3 * q * x) * (2 / 3 * q)) =
        2 / 3 * c ^ ((5 : ℝ) / 3) * exp (-2 * q * g + 2 / 3 * q * x) * (q / q) := by ring
    rw [e, div_self hq0, mul_one]
  have hcont : Continuous fun x : ℝ ↦
      2 / 3 * c ^ ((5 : ℝ) / 3) * exp (-2 * q * g + 2 / 3 * q * x) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have e1 : -2 * q * g + 2 / 3 * q * (g / 2) = -(5 / 3) * q * g := by ring
  have e2 : -2 * q * g + 2 / 3 * q * 0 = -2 * q * g := by ring
  simp only [e1, e2]
  ring

/-- Two tails on the gap `[0, g]`, above `c e^{-2 q x}` and `c e^{-2 q (g - x)}`: the excess of
`∫ (f + h) ^ (5/3)` over `∫ f ^ (5/3) + ∫ h ^ (5/3)` is at least
`(c ^ (5/3) / q) (e^{-(5/3) q g} - e^{-2 q g})`. -/
theorem tailOverlap_ge {c q g : ℝ} (hc : 0 ≤ c) (hq : 0 < q) (hg : 0 ≤ g) {f h : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 g)) (hh : ContinuousOn h (Icc 0 g))
    (hfl : ∀ x ∈ Icc 0 g, c * exp (-2 * q * x) ≤ f x)
    (hhl : ∀ x ∈ Icc 0 g, c * exp (-2 * q * (g - x)) ≤ h x) :
    c ^ ((5 : ℝ) / 3) / q * (exp (-(5 / 3) * q * g) - exp (-2 * q * g)) ≤
      ∫ x in (0 : ℝ)..g, ((f x + h x) ^ ((5 : ℝ) / 3) - f x ^ ((5 : ℝ) / 3) -
        h x ^ ((5 : ℝ) / 3)) := by
  have hf0 : ∀ x ∈ Icc 0 g, 0 ≤ f x := fun x hx ↦
    (mul_nonneg hc (exp_pos _).le).trans (hfl x hx)
  have hh0 : ∀ x ∈ Icc 0 g, 0 ≤ h x := fun x hx ↦
    (mul_nonneg hc (exp_pos _).le).trans (hhl x hx)
  have hp : (1 : ℝ) ≤ 5 / 3 := by norm_num
  have h5 : (0 : ℝ) ≤ 5 / 3 := by norm_num
  have hDc : ContinuousOn (fun x ↦ (f x + h x) ^ ((5 : ℝ) / 3) - f x ^ ((5 : ℝ) / 3) -
      h x ^ ((5 : ℝ) / 3)) (Icc 0 g) :=
    (((hf.add hh).rpow_const fun _ _ ↦ Or.inr h5).sub
      (hf.rpow_const fun _ _ ↦ Or.inr h5)).sub (hh.rpow_const fun _ _ ↦ Or.inr h5)
  have hg2 : 0 ≤ g / 2 := by linarith
  have hsub1 : uIcc 0 (g / 2) ⊆ Icc 0 g := by
    rw [uIcc_of_le hg2]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : uIcc (g / 2) g ⊆ Icc 0 g := by
    rw [uIcc_of_le (by linarith)]
    exact Icc_subset_Icc hg2 le_rfl
  have hi1 := (hDc.mono hsub1).intervalIntegrable (μ := MeasureTheory.volume)
  have hi2 := (hDc.mono hsub2).intervalIntegrable (μ := MeasureTheory.volume)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hnn : 0 ≤ ∫ x in (g / 2)..g, ((f x + h x) ^ ((5 : ℝ) / 3) - f x ^ ((5 : ℝ) / 3) -
      h x ^ ((5 : ℝ) / 3)) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    have hx' : x ∈ Icc 0 g := ⟨by linarith [hx.1], hx.2⟩
    have h0 := rpow_superadd_defect_ge_of_le (A := 0) (B := 0) hp le_rfl le_rfl
      (hf0 x hx') (hh0 x hx')
    have hz : ((5 : ℝ) / 3 - 1) * (0 : ℝ) ^ ((5 : ℝ) / 3 - 1) * 0 = 0 := by ring
    linarith
  have hcont : Continuous fun x : ℝ ↦
      2 / 3 * c ^ ((5 : ℝ) / 3) * exp (-2 * q * g + 2 / 3 * q * x) := by fun_prop
  have hlow : ∫ x in (0 : ℝ)..g / 2, 2 / 3 * c ^ ((5 : ℝ) / 3) * exp (-2 * q * g + 2 / 3 * q * x) ≤
      ∫ x in (0 : ℝ)..g / 2, ((f x + h x) ^ ((5 : ℝ) / 3) - f x ^ ((5 : ℝ) / 3) -
        h x ^ ((5 : ℝ) / 3)) := by
    apply intervalIntegral.integral_mono_on hg2 (hcont.intervalIntegrable _ _) hi1
    intro x hx
    have hx' : x ∈ Icc 0 g := ⟨hx.1, by linarith [hx.2]⟩
    have hgx : 0 ≤ q * (g - 2 * x) := mul_nonneg hq.le (by linarith [hx.2])
    have hBA : c * exp (-2 * q * (g - x)) ≤ c * exp (-2 * q * x) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hc
    have hd := rpow_superadd_defect_ge_of_le hp (mul_nonneg hc (exp_pos _).le) hBA
      (hfl x hx') (hhl x hx')
    rw [tail_product_eq hc] at hd
    exact hd
  rw [integral_tail_lower hq] at hlow
  linarith

end LiebThirringSum
