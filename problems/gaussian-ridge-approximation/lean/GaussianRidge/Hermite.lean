import GaussianRidge.Basic

set_option autoImplicit false

/-!
# Hermite polynomials under the Gaussian measure of the line
-/

namespace GaussianRidge

open MeasureTheory ProbabilityTheory Polynomial

/-- The Hermite polynomial of degree `n` with real coefficients. -/
noncomputable def her (n : ℕ) : ℝ[X] := (hermite n).map (Int.castRingHom ℝ)

theorem her_zero : her 0 = 1 := by simp [her]

theorem her_succ (n : ℕ) : her (n + 1) = X * her n - derivative (her n) := by
  simp [her, hermite_succ, Polynomial.derivative_map]

theorem her_monic (n : ℕ) : (her n).Monic := (hermite_monic n).map _

theorem natDegree_her (n : ℕ) : (her n).natDegree = n := by
  rw [her, (hermite_monic n).natDegree_map, natDegree_hermite]

theorem coeff_her_self (n : ℕ) : (her n).coeff n = 1 := by
  have := (her_monic n).coeff_natDegree
  rwa [natDegree_her] at this

theorem coeff_her_odd {n k : ℕ} (h : Odd (n + k)) : (her n).coeff k = 0 := by
  rw [her, coeff_map, coeff_hermite_of_odd_add h]; simp

/-- The Gaussian measure of the line. -/
noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

theorem integrable_poly (p : ℝ[X]) : Integrable (fun s => p.eval s) γ := by
  simp only [eval_eq_sum_range]
  refine integrable_finsetSum _ fun i _ => Integrable.const_mul ?_ _
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (i : ENNReal)
    (ENNReal.natCast_ne_top i)).integrable_norm_pow'
  exact h.mono' (by fun_prop) (by filter_upwards with s using by simp)

theorem integrable_poly_mul_pdf (p : ℝ[X]) :
    Integrable (fun s => p.eval s * gaussianPDFReal 0 1 s) := by
  have h := integrable_poly p
  rw [γ, gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (by filter_upwards with x using gaussianPDF_lt_top)] at h
  refine h.congr (ae_of_all _ fun s => ?_)
  simp [toReal_gaussianPDF, mul_comm]

/-- Gaussian integration by parts for polynomials. -/
theorem stein (p : ℝ[X]) : ∫ s, s * p.eval s ∂γ = ∫ s, (derivative p).eval s ∂γ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  have hd : ∀ s : ℝ, HasDerivAt (gaussianPDFReal 0 1) (-(s * gaussianPDFReal 0 1 s)) s := by
    intro s
    unfold gaussianPDFReal
    have h1 : HasDerivAt (fun x : ℝ => -(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) (-s) s := by
      have := ((((hasDerivAt_id s).sub_const 0).pow 2).neg).div_const (2 * ((1 : NNReal) : ℝ))
      refine this.congr_deriv ?_
      simp
      ring
    refine (h1.exp.const_mul _).congr_deriv ?_
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := fun s => p.eval s)
    (u' := fun s => (derivative p).eval s) (v := gaussianPDFReal 0 1)
    (v' := fun s => -(s * gaussianPDFReal 0 1 s)) (fun s _ => p.hasDerivAt s) (fun s _ => hd s)
    (by
      refine (integrable_poly_mul_pdf (-(X * p))).congr (ae_of_all _ fun s => ?_)
      simp; ring)
    (integrable_poly_mul_pdf _) (integrable_poly_mul_pdf p)
  have e1 : ∫ s, gaussianPDFReal 0 1 s * (s * p.eval s) =
      -∫ s, p.eval s * -(s * gaussianPDFReal 0 1 s) := by
    rw [← integral_neg]
    congr 1 with s; ring
  rw [e1, h, neg_neg]
  congr 1 with s; ring

/-- `E[H_n q] = E[q^(n)]`. -/
theorem integral_her_mul (n : ℕ) (q : ℝ[X]) :
    ∫ s, (her n).eval s * q.eval s ∂γ = ∫ s, (derivative^[n] q).eval s ∂γ := by
  induction n generalizing q with
  | zero => simp [her_zero]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih, her_succ]
    have h1 := stein (her n * q)
    have i1 := integrable_poly (X * (her n * q))
    have i2 := integrable_poly (derivative (her n) * q)
    have i3 := integrable_poly (her n * derivative q)
    simp only [derivative_mul, eval_add, eval_mul, eval_X] at h1 i1 i2 i3
    rw [integral_add i2 i3] at h1
    simp only [eval_sub, eval_mul, eval_X]
    rw [show (fun s => (s * (her n).eval s - (derivative (her n)).eval s) * q.eval s) =
      fun s => s * ((her n).eval s * q.eval s) - (derivative (her n)).eval s * q.eval s from
        funext fun s => by ring, integral_sub i1 i2, h1]
    ring

theorem integral_her_mul_of_lt {n : ℕ} {q : ℝ[X]} (h : q.degree < n) :
    ∫ s, (her n).eval s * q.eval s ∂γ = 0 := by
  rw [integral_her_mul, iterate_derivative_eq_zero_of_degree_lt h]; simp

theorem integral_her_sq (n : ℕ) : ∫ s, (her n).eval s * (her n).eval s ∂γ = n.factorial := by
  have h : derivative^[n] (her n) = C (n.factorial : ℝ) := by
    ext k
    rw [coeff_iterate_derivative, coeff_C]
    split_ifs with hk
    · subst hk; simp [coeff_her_self, Nat.descFactorial_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_her]; omega), smul_zero]
  rw [integral_her_mul, h]; simp

end GaussianRidge
