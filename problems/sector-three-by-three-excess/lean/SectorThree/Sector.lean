import SectorThree.Statement

/-! # The sector of opening `π/16`: membership and the Blaschke factors -/

set_option autoImplicit false

namespace SectorThree

open Real
open scoped ComplexConjugate

theorem sqrt_two_add_le : √(2 + √2) ≤ 184776 / 100000 := by
  have h2 : √2 ≤ 1414214 / 1000000 := by
    rw [show (1414214 / 1000000 : ℝ) = √((1414214 / 1000000) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  rw [show (184776 / 100000 : ℝ) = √((184776 / 100000) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem sin_sq_pi_div_sixteen : sin (π / 16) ^ 2 = (2 - √(2 + √2)) / 4 := by
  have h1 := sqrt_two_add_le
  rw [sin_pi_div_sixteen, div_pow, Real.sq_sqrt (by linarith)]
  norm_num

/-- A number with `|Im z| ≤ 0.1989 Re z` lies in the sector of opening `π/16`. -/
theorem mem_sector_of {z : ℂ} (hre : 0 ≤ z.re) (him : |z.im| ≤ 1989 / 10000 * z.re) :
    z ∈ sector (π / 16) := by
  by_cases hz : z = 0
  · exact Or.inl hz
  right
  rw [Complex.arg_of_re_nonneg hre]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hs0 : 0 ≤ sin (π / 16) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  have hs2 := sin_sq_pi_div_sixteen
  have hr := sqrt_two_add_le
  have him2 : z.im ^ 2 ≤ (1989 / 10000) ^ 2 * z.re ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) him 2
    rw [sq_abs, mul_pow] at h1
    exact h1
  have hv : (z.im / ‖z‖) ^ 2 ≤ sin (π / 16) ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity), hsq, hs2]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  obtain ⟨hv1, hv2⟩ := abs_le_of_sq_le_sq' hv hs0
  have hpi : -(π / 2) ≤ π / 16 := by linarith [pi_pos]
  have hpi' : π / 16 ≤ π / 2 := by linarith [pi_pos]
  have e := Real.arcsin_sin hpi hpi'
  refine abs_le.2 ⟨?_, ?_⟩
  · have := Real.arcsin_le_arcsin hv1
    rw [Real.arcsin_neg, e] at this
    exact this
  · have := Real.arcsin_le_arcsin hv2
    rw [e] at this
    exact this

/-- On the sector of opening `π/16` the eighth power has nonnegative real part. -/
theorem re_pow_eight_nonneg {z : ℂ} (hz : z ∈ sector (π / 16)) : 0 ≤ (z ^ 8).re := by
  rcases hz with rfl | h
  · simp
  have e : z ^ 8 = ((‖z‖ ^ 8 : ℝ) : ℂ) * Complex.exp ((8 * Complex.arg z : ℝ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  obtain ⟨h1, h2⟩ := abs_le.1 h
  exact mul_nonneg (by positivity)
    (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)

/-- A Blaschke factor of the right half plane. -/
theorem norm_sub_le_norm_add {w g : ℂ} (hw : 0 ≤ w.re) (hg : 0 ≤ g.re) :
    ‖w - g‖ ≤ ‖w + conj g‖ := by
  have h : ‖w - g‖ ^ 2 ≤ ‖w + conj g‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_nonneg hw hg]
  exact (abs_le_of_sq_le_sq' h (norm_nonneg _)).2

theorem add_conj_ne_zero {w g : ℂ} (hw : 0 ≤ w.re) (hg : 0 < g.re) : w + conj g ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  rw [Complex.add_re, Complex.conj_re, Complex.zero_re] at this
  linarith

end SectorThree
