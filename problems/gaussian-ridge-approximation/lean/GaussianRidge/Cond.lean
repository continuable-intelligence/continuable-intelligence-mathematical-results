import GaussianRidge.Profile
import GaussianRidge.Hermite

set_option autoImplicit false

/-!
# Conditional expectations with respect to one direction

Under the Gaussian measure `⟨v, x⟩` and `x - ⟨v, x⟩ v` are independent for a unit vector `v`.
Hence the conditional expectation of `⟨u, x⟩^k` or of `‖x‖^(2k)` given `⟨v, x⟩` is a polynomial.
-/

namespace GaussianRidge

open MeasureTheory ProbabilityTheory Polynomial

variable {d : ℕ}

/-- `∫ p(⟨v, x⟩)` is a one-dimensional Gaussian integral. -/
theorem map_inner {v : Space d} (hv : ‖v‖ = 1) : (gauss d).map (fun x => inner ℝ v x) = γ := by
  have h := IsGaussian.map_eq_gaussianReal (μ := gauss d) (innerSL ℝ v)
  have h1 : (gauss d)[innerSL ℝ v] = 0 := integral_strongDual_stdGaussian _
  have h2 : Var[innerSL ℝ v; gauss d] = 1 := by
    rw [gauss, variance_dual_stdGaussian, innerSL_apply_norm, hv, one_pow]
  rw [h1, h2, Real.toNNReal_one] at h
  exact h

theorem integral_inner {v : Space d} (hv : ‖v‖ = 1) (p : ℝ[X]) :
    ∫ x, p.eval (inner ℝ v x) ∂gauss d = ∫ s, p.eval s ∂γ := by
  rw [← map_inner hv, integral_map (by fun_prop) p.continuous.aestronglyMeasurable]

/-- Independence of a coordinate and of the orthogonal part. -/
theorem indep_split {v : Space d} (hv : ‖v‖ = 1) :
    IndepFun (fun x : Space d => inner ℝ v x) (fun x => x - inner ℝ v x • v) (gauss d) := by
  set L : Space d →L[ℝ] ℝ × Space d :=
    (innerSL ℝ v).prod (ContinuousLinearMap.id ℝ _ - (innerSL ℝ v).smulRight v) with hL
  have hlaw : HasGaussianLaw (fun x : Space d => (inner ℝ v x, x - inner ℝ v x • v)) (gauss d) :=
    ⟨by
      have : (fun x : Space d => (inner ℝ v x, x - inner ℝ v x • v)) = L := by
        ext x <;> simp [hL]
      rw [this]; infer_instance⟩
  refine hlaw.indepFun_of_covariance_inner fun a y => ?_
  have e1 : (fun x : Space d => inner ℝ a (inner ℝ v x)) = fun x => inner ℝ (a • v) x := by
    ext x; simp [real_inner_smul_left, mul_comm]
  have e2 : (fun x : Space d => inner ℝ y (x - inner ℝ v x • v)) =
      fun x => inner ℝ (y - (inner ℝ y v : ℝ) • v) x := by
    ext x
    rw [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left]; ring
  rw [e1, e2, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, gauss,
    covarianceBilin_stdGaussian]
  change inner ℝ (a • v) (y - (inner ℝ y v : ℝ) • v) = (0 : ℝ)
  rw [inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv, real_inner_comm]
  ring

/-- `Q(⟨v, x⟩)` is the conditional expectation of `f` given `⟨v, x⟩`. -/
def Cond (v : Space d) (f : Space d → ℝ) (Q : ℝ[X]) : Prop :=
  MemLp f 2 (gauss d) ∧ ∀ g : ℝ → ℝ, MemLp (fun x => g (inner ℝ v x)) 2 (gauss d) →
    ∫ x, g (inner ℝ v x) * f x ∂gauss d = ∫ x, g (inner ℝ v x) * Q.eval (inner ℝ v x) ∂gauss d

theorem Cond.sum {v : Space d} {ι : Type*} (S : Finset ι) {f : ι → Space d → ℝ} {Q : ι → ℝ[X]}
    (h : ∀ i ∈ S, Cond v (f i) (Q i)) (c : ι → ℝ) :
    Cond v (fun x => ∑ i ∈ S, c i * f i x) (∑ i ∈ S, C (c i) * Q i) := by
  refine ⟨memLp_finsetSum _ fun i hi => (h i hi).1.const_mul _, fun g hg => ?_⟩
  simp only [eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
  rw [integral_finsetSum _ fun i hi => int_mul hg ((h i hi).1.const_mul _),
    integral_finsetSum _ fun i _ => int_mul hg ((memLp_ridge_poly v (Q i)).const_mul _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have e := (h i hi).2 g hg
  calc ∫ x, g (inner ℝ v x) * (c i * f i x) ∂gauss d
      = c i * ∫ x, g (inner ℝ v x) * f i x ∂gauss d := by
        rw [← integral_const_mul]; congr 1 with x; ring
    _ = c i * ∫ x, g (inner ℝ v x) * (Q i).eval (inner ℝ v x) ∂gauss d := by rw [e]
    _ = _ := by rw [← integral_const_mul]; congr 1 with x; ring

theorem Cond.congr {v : Space d} {f f' : Space d → ℝ} {Q : ℝ[X]} (h : Cond v f Q)
    (hf : ∀ x, f x = f' x) : Cond v f' Q := by
  rwa [← funext hf]

/-- The basic case: a power of `⟨v, x⟩` times a function of the orthogonal part. -/
theorem cond_split {v : Space d} (hv : ‖v‖ = 1) (i : ℕ) {h : Space d → ℝ} (hh : Continuous h)
    (hL : MemLp (fun x : Space d => inner ℝ v x ^ i * h (x - inner ℝ v x • v)) 2 (gauss d)) :
    Cond v (fun x => inner ℝ v x ^ i * h (x - inner ℝ v x • v))
      (C (∫ x, h (x - inner ℝ v x • v) ∂gauss d) * X ^ i) := by
  refine ⟨hL, fun g hg => ?_⟩
  obtain ⟨g', hg', hgg⟩ := exists_measurable_profile (μ := gauss d)
    (f := fun x => inner ℝ v x) (by fun_prop) hg.1
  have e1 : ∫ x, g (inner ℝ v x) * (inner ℝ v x ^ i * h (x - inner ℝ v x • v)) ∂gauss d =
      ∫ x, (fun s => g' s * s ^ i) (inner ℝ v x) * h (x - inner ℝ v x • v) ∂gauss d :=
    integral_congr_ae (by filter_upwards [hgg] with x hx; rw [hx]; ring)
  rw [e1, (indep_split hv).integral_fun_comp_mul_comp (f := fun s => g' s * s ^ i) (by fun_prop)
    (by fun_prop)
    (hg'.mul (by fun_prop)).aestronglyMeasurable hh.aestronglyMeasurable, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hgg] with x hx
  rw [hx]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- Assemble conditional expectations of powers into those of a polynomial. -/
theorem cond_poly {v : Space d} {f : Space d → ℝ} {e : ℕ} (he : 0 < e) {Q : ℕ → ℝ[X]}
    (h : ∀ k, Cond v (fun x => f x ^ k) (Q k)) (hd : ∀ k, (Q k).natDegree ≤ e * k) (p : ℝ[X])
    {n : ℕ} (hp : p.natDegree ≤ n) : ∃ P : ℝ[X], P.natDegree ≤ e * n ∧
      P.coeff (e * n) = p.coeff n * (Q n).coeff (e * n) ∧ Cond v (fun x => p.eval (f x)) P := by
  refine ⟨∑ k ∈ Finset.range (n + 1), C (p.coeff k) * Q k, ?_, ?_, ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    refine (natDegree_C_mul_le _ _).trans ((hd k).trans ?_)
    exact Nat.mul_le_mul_left _ (by simpa [Nat.lt_succ_iff] using hk)
  · rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, coeff_C_mul]
    intro k hk
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (p := Q k), mul_zero]
    exact (hd k).trans_lt (Nat.mul_lt_mul_of_pos_left (by simpa using hk) he)
  · exact (Cond.sum (Finset.range (n + 1)) (fun k _ => h k) fun k => p.coeff k).congr fun x =>
      (eval_eq_sum_range' (Nat.lt_succ_of_le hp) (f x)).symm

private theorem norm_orth_le {v : Space d} (hv : ‖v‖ = 1) (x : Space d) :
    ‖x - inner ℝ v x • v‖ ≤ 2 * ‖x‖ := by
  have h1 := abs_real_inner_le_norm v x
  calc ‖x - inner ℝ v x • v‖ ≤ ‖x‖ + ‖inner ℝ v x • v‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖x‖ := by
        rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
        rw [hv, one_mul] at h1
        linarith
    _ = 2 * ‖x‖ := by ring

/-- Square integrability of the products that occur. -/
private theorem memLp_split {v : Space d} (hv : ‖v‖ = 1) (i j : ℕ) {h : Space d → ℝ}
    (hh : Continuous h) {c : ℝ} (hc : ∀ y, |h y| ≤ c * ‖y‖ ^ j) :
    MemLp (fun x : Space d => inner ℝ v x ^ i * h (x - inner ℝ v x • v)) 2 (gauss d) := by
  have hc0 : ∀ y : Space d, 0 ≤ c * ‖y‖ ^ j := fun y => (abs_nonneg _).trans (hc y)
  refine memLp_of_le (by fun_prop) (C := |c| * 2 ^ j) (k := i + j) fun x => ?_
  have h1 := abs_real_inner_le_norm v x
  rw [hv, one_mul] at h1
  rw [abs_mul, abs_pow, pow_add]
  calc |inner ℝ v x| ^ i * |h (x - inner ℝ v x • v)|
      ≤ ‖x‖ ^ i * (|c| * (2 * ‖x‖) ^ j) := by
        refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h1 i) ?_ (abs_nonneg _) (by positivity)
        refine (hc _).trans ?_
        refine mul_le_mul (le_abs_self c) ?_ (by positivity) (abs_nonneg c)
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_orth_le hv x) j
    _ = |c| * 2 ^ j * (‖x‖ ^ i * ‖x‖ ^ j) := by rw [mul_pow]; ring

/-- The conditional expectation of `⟨u, x⟩^k`. -/
theorem cond_ridge_pow {v : Space d} (hv : ‖v‖ = 1) (u : Space d) (k : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧ Q.coeff k = inner ℝ u v ^ k ∧
      Cond v (fun x => inner ℝ u x ^ k) Q := by
  have hs := fun i => cond_split hv i (h := fun y => inner ℝ u y ^ (k - i)) (by fun_prop)
    (memLp_split hv i (k - i) (h := fun y => inner ℝ u y ^ (k - i)) (by fun_prop) (c := ‖u‖ ^
      (k - i)) fun y => by
      rw [abs_pow, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm u y) _)
  refine ⟨_, ?_, ?_, (Cond.sum (Finset.range (k + 1)) (fun i _ => hs i)
    fun i => inner ℝ u v ^ i * (k.choose i : ℝ)).congr fun x => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_X_pow_le _ _).trans ?_)
    simpa [Nat.lt_succ_iff] using hi
  · rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [coeff_C_mul, coeff_C_mul, coeff_X_pow, if_pos rfl]
      simp
    · intro i hi
      rw [coeff_C_mul, coeff_C_mul, coeff_X_pow, if_neg (by simp at hi; omega)]
      simp
  · have e : (inner ℝ u x : ℝ) = inner ℝ u v * inner ℝ v x + inner ℝ u (x - inner ℝ v x • v) := by
      rw [inner_sub_right, real_inner_smul_right]; ring
    conv_rhs => rw [e, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow]; ring

/-- The conditional expectation of `‖x‖^(2k)`. -/
theorem cond_radial_pow {v : Space d} (hv : ‖v‖ = 1) (k : ℕ) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 2 * k ∧ Q.coeff (2 * k) = 1 ∧
      Cond v (fun x => (‖x‖ ^ 2) ^ k) Q := by
  have hs := fun i => cond_split hv (2 * i) (h := fun y => ‖y‖ ^ (2 * (k - i))) (by fun_prop)
    (memLp_split hv (2 * i) (2 * (k - i)) (h := fun y => ‖y‖ ^ (2 * (k - i))) (by fun_prop)
      (c := 1) fun y => by
      rw [abs_of_nonneg (by positivity), one_mul])
  refine ⟨_, ?_, ?_, (Cond.sum (Finset.range (k + 1)) (fun i _ => hs i)
    fun i => (k.choose i : ℝ)).congr fun x => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    refine (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_X_pow_le _ _).trans ?_)
    have : i < k + 1 := by simpa using hi
    omega
  · rw [finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero]
    · rw [coeff_C_mul, coeff_C_mul, coeff_X_pow, if_pos rfl]
      simp
    · intro i hi
      rw [coeff_C_mul, coeff_C_mul, coeff_X_pow, if_neg (by simp at hi; omega)]
      simp
  · have e : ‖x‖ ^ 2 = inner ℝ v x ^ 2 + ‖x - inner ℝ v x • v‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hv, real_inner_comm v x,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    conv_rhs => rw [e, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_mul, pow_mul]; ring

theorem cond_ridge {v : Space d} (hv : ‖v‖ = 1) (u : Space d) {p : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) : ∃ P : ℝ[X], P.natDegree ≤ n ∧
      P.coeff n = p.coeff n * inner ℝ u v ^ n ∧ Cond v (fun x => p.eval (inner ℝ u x)) P := by
  choose Q hQ1 hQ2 hQ3 using cond_ridge_pow hv u
  obtain ⟨P, h1, h2, h3⟩ := cond_poly one_pos hQ3 (fun k => by simpa using hQ1 k) p hp
  exact ⟨P, by simpa using h1, by simpa [hQ2] using h2, h3⟩

theorem cond_radial {v : Space d} (hv : ‖v‖ = 1) {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    ∃ P : ℝ[X], P.natDegree ≤ 2 * n ∧ P.coeff (2 * n) = p.coeff n ∧
      Cond v (fun x => p.eval (‖x‖ ^ 2)) P := by
  choose Q hQ1 hQ2 hQ3 using cond_radial_pow hv
  obtain ⟨P, h1, h2, h3⟩ := cond_poly two_pos hQ3 hQ1 p hp
  exact ⟨P, h1, by simpa [hQ2] using h2, h3⟩

/-- Uniqueness: if `f` has a conditional expectation of degree `≤ n` and is orthogonal to the
polynomials of degree `< n` in `⟨v, x⟩`, the conditional expectation is a multiple of `H_n`. -/
theorem Cond.eq_her {v : Space d} (hv : ‖v‖ = 1) {f : Space d → ℝ} {Q : ℝ[X]} (h : Cond v f Q)
    {n : ℕ} (hQ : Q.natDegree ≤ n)
    (h0 : ∀ p : ℝ[X], p.degree < n → ∫ x, p.eval (inner ℝ v x) * f x ∂gauss d = 0)
    {g : ℝ → ℝ} (hg : MemLp (fun x => g (inner ℝ v x)) 2 (gauss d)) :
    ∫ x, g (inner ℝ v x) * f x ∂gauss d =
      Q.coeff n * ∫ x, g (inner ℝ v x) * (her n).eval (inner ℝ v x) ∂gauss d := by
  set R : ℝ[X] := Q - C (Q.coeff n) * her n with hR
  have hRd : R.degree < n := by
    refine (degree_lt_iff_coeff_zero _ _).2 fun m hm => ?_
    rcases hm.eq_or_lt with rfl | hlt
    · simp [hR, coeff_her_self]
    · rw [hR, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
      (hQ.trans_lt hlt : Q.natDegree < m),
        coeff_eq_zero_of_natDegree_lt (p := her n) (by rwa [natDegree_her]), mul_zero, sub_zero]
  have h1 : ∫ x, R.eval (inner ℝ v x) * Q.eval (inner ℝ v x) ∂gauss d = 0 := by
    rw [← h.2 (fun s => R.eval s) (memLp_ridge_poly v R), h0 R hRd]
  have h2 : ∫ x, R.eval (inner ℝ v x) * (her n).eval (inner ℝ v x) ∂gauss d = 0 := by
    have := integral_inner hv (R * her n)
    simp only [eval_mul] at this
    rw [this, ← integral_her_mul_of_lt hRd]
    congr 1 with s; ring
  have h3 : ∫ x, R.eval (inner ℝ v x) ^ 2 ∂gauss d = 0 := by
    have : ∀ x : Space d, R.eval (inner ℝ v x) ^ 2 = R.eval (inner ℝ v x) * Q.eval (inner ℝ v x) -
        Q.coeff n * (R.eval (inner ℝ v x) * (her n).eval (inner ℝ v x)) := fun x => by
      rw [sq]
      nth_rewrite 2 [hR]
      simp only [eval_sub, eval_mul, eval_C]; ring
    simp only [this]
    rw [integral_sub (int_mul (memLp_ridge_poly v R) (memLp_ridge_poly v Q))
      ((int_mul (memLp_ridge_poly v R) (memLp_ridge_poly v _)).const_mul _), h1,
      integral_const_mul, h2]
    simp
  rw [integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (memLp_ridge_poly v R).integrable_sq] at h3
  rw [h.2 g hg, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h3] with x hx
  have : R.eval (inner ℝ v x) = 0 := by simpa using hx
  rw [hR] at this
  simp only [eval_sub, eval_mul, eval_C] at this
  rw [sub_eq_zero.1 this]; ring

/-- The projection of a ridge function on the Hermite polynomials of another direction. -/
theorem integral_ridge_her {u v : Space d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) {g : ℝ → ℝ}
    (hg : MemLp (fun x => g (inner ℝ v x)) 2 (gauss d)) :
    ∫ x, g (inner ℝ v x) * (her n).eval (inner ℝ u x) ∂gauss d =
      inner ℝ u v ^ n * ∫ x, g (inner ℝ v x) * (her n).eval (inner ℝ v x) ∂gauss d := by
  obtain ⟨Q, hQ1, hQ2, hQ⟩ := cond_ridge hv u (natDegree_her n).le
  rw [hQ.eq_her hv hQ1 ?_ hg, hQ2, coeff_her_self, one_mul]
  intro p hp
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  obtain ⟨P, hP1, -, hP⟩ := cond_ridge hu v (le_refl p.natDegree)
  have h1 := hP.2 (fun s => (her n).eval s) (memLp_ridge_poly u _)
  have h2 := integral_inner hu (her n * P)
  simp only [eval_mul] at h2
  have h3 : P.degree < n :=
    (degree_le_of_natDegree_le hP1).trans_lt (by rwa [← degree_eq_natDegree hp0])
  rw [← integral_her_mul_of_lt h3, ← h2, ← h1]
  congr 1 with x; ring

end GaussianRidge
