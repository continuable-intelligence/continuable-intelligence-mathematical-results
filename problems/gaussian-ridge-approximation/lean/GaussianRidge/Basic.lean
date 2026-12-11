import GaussianRidge.Statement

set_option autoImplicit false

/-!
# Moments and the orthogonal splitting of the standard Gaussian measure
-/

namespace GaussianRidge

open MeasureTheory ProbabilityTheory

variable {d : ℕ}

instance : IsProbabilityMeasure (gauss d) := inferInstanceAs (IsProbabilityMeasure (stdGaussian _))
instance : IsGaussian (gauss d) := inferInstanceAs (IsGaussian (stdGaussian _))

/-- The product of two square integrable functions is integrable. -/
theorem int_mul {f g : Space d → ℝ} (hf : MemLp f 2 (gauss d)) (hg : MemLp g 2 (gauss d)) :
    Integrable (fun x => f x * g x) (gauss d) := hf.integrable_mul hg

/-- Every power of the norm is square integrable. -/
theorem memLp_norm_pow (k : ℕ) : MemLp (fun x : Space d => ‖x‖ ^ k) 2 (gauss d) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using memLp_const 1
  have h := IsGaussian.memLp_id (gauss d) (2 * k : ℕ) (ENNReal.natCast_ne_top _)
  have h2 := h.norm_rpow_div (k : ENNReal)
  have e : ((2 * k : ℕ) : ENNReal) / k = 2 := by
    rw [Nat.cast_mul, mul_div_assoc, ENNReal.div_self (by simpa using hk.ne') (by simp)]
    simp
  rw [e] at h2
  simpa using h2

/-- Continuous functions of polynomial growth are square integrable. -/
theorem memLp_of_le {f : Space d → ℝ} (hf : Continuous f) {C : ℝ} {k : ℕ}
    (h : ∀ x, |f x| ≤ C * ‖x‖ ^ k) : MemLp f 2 (gauss d) :=
  ((memLp_norm_pow k).const_mul C).mono' hf.aestronglyMeasurable (by
    filter_upwards with x using by simpa using h x)

theorem memLp_ridge_pow (v : Space d) (k : ℕ) :
    MemLp (fun x : Space d => (inner ℝ v x) ^ k) 2 (gauss d) :=
  memLp_of_le (by fun_prop) (C := ‖v‖ ^ k) (k := k) fun x => by
    rw [abs_pow, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v x) k

theorem memLp_poly {f : Space d → ℝ} (h : ∀ k : ℕ, MemLp (fun x => f x ^ k) 2 (gauss d))
    (p : Polynomial ℝ) : MemLp (fun x => p.eval (f x)) 2 (gauss d) := by
  simp only [Polynomial.eval_eq_sum_range]
  exact memLp_finsetSum _ fun i _ => (h i).const_mul _

theorem memLp_ridge_poly (v : Space d) (p : Polynomial ℝ) :
    MemLp (fun x : Space d => p.eval (inner ℝ v x)) 2 (gauss d) :=
  memLp_poly (memLp_ridge_pow v) p

theorem memLp_radial_poly (p : Polynomial ℝ) :
    MemLp (fun x : Space d => p.eval (‖x‖ ^ 2)) 2 (gauss d) :=
  memLp_poly (fun k => by simpa only [← pow_mul] using memLp_norm_pow (2 * k)) p

theorem memLp_mvPolynomial (P : MvPolynomial (Fin d) ℝ) :
    MemLp (fun x : Space d => MvPolynomial.eval (fun i => x i) P) 2 (gauss d) := by
  simp only [MvPolynomial.eval_eq']
  refine memLp_finsetSum _ fun s _ => MemLp.const_mul ?_ _
  refine memLp_of_le (by fun_prop) (C := 1) (k := ∑ i, s i) fun x => ?_
  rw [Finset.abs_prod, one_mul, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using PiLp.norm_apply_le x i) _

end GaussianRidge
