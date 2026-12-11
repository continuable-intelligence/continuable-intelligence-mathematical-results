import GaussianRidge.Sanity
import GaussianRidge.Energy

set_option autoImplicit false

/-!
# The distance of a radial function to the polynomials
-/

namespace GaussianRidge

open MeasureTheory ProbabilityTheory Polynomial Filter Topology

variable {d : ℕ}

/-- A monomial as a function. -/
noncomputable def mono (s : Fin d →₀ ℕ) (x : Space d) : ℝ := ∏ i, x i ^ s i

theorem mono_smul (s : Fin d →₀ ℕ) (r : ℝ) (x : Space d) :
    mono s (r • x) = r ^ s.degree * mono s x := by
  simp only [mono, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]

theorem eval_eq_mono (P : MvPolynomial (Fin d) ℝ) (x : Space d) :
    MvPolynomial.eval (fun i => x i) P = ∑ s ∈ P.support, P.coeff s * mono s x :=
  MvPolynomial.eval_eq' _ _

theorem memLp_mono (s : Fin d →₀ ℕ) : MemLp (mono s : Space d → ℝ) 2 (gauss d) := by
  have h := memLp_mvPolynomial (d := d) (MvPolynomial.monomial s 1)
  refine h.ae_eq (ae_of_all _ fun x => ?_)
  simp [mono, MvPolynomial.eval_monomial, Finsupp.prod_fintype]

/-- Against radial functions a polynomial of degree `< n` acts as a radial polynomial. -/
theorem exists_radial_mean (hd : 1 ≤ d) {n : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P ∈ polyLT d n) : ∃ q : ℝ[X], q.degree < ((n + 1) / 2 : ℕ) ∧
      ∀ ψ : ℝ → ℝ, MemLp (fun x : Space d => ψ ‖x‖) 2 (gauss d) →
        ∫ x : Space d, ψ ‖x‖ * MvPolynomial.eval (fun i => x i) P ∂gauss d =
          ∫ x : Space d, ψ ‖x‖ * q.eval (‖x‖ ^ 2) ∂gauss d := by
  classical
  refine ⟨∑ s ∈ P.support with Even s.degree, C (P.coeff s * sphMean (mono s)) * X ^ (s.degree / 2),
    ?_, fun ψ hψ => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun s hs =>
    ?_)
    rw [Finset.mem_filter] at hs
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    have h1 := mem_polyLT.1 hP s hs.1
    have : s.degree / 2 < (n + 1) / 2 := by
      obtain ⟨k, hk⟩ := hs.2
      omega
    exact_mod_cast this
  · simp only [eval_eq_mono, eval_finsetSum, Finset.mul_sum, eval_mul, eval_C, eval_pow, eval_X]
    rw [integral_finsetSum _ fun s _ => int_mul hψ ((memLp_mono s).const_mul _),
      integral_finsetSum _ fun s _ => int_mul hψ (((memLp_norm_pow (2 * (s.degree / 2))).const_mul
        (P.coeff s * sphMean (mono s))).ae_eq (ae_of_all _ fun x => by rw [pow_mul])),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs with he
    · have h1 := integral_radial_mul hd ψ (P := mono s) (k := s.degree) fun r x _ => mono_smul s r x
      have h2 : s.degree = 2 * (s.degree / 2) := (Nat.two_mul_div_two_of_even he).symm
      calc ∫ x : Space d, ψ ‖x‖ * (P.coeff s * mono s x) ∂gauss d
          = P.coeff s * ∫ x : Space d, ψ ‖x‖ * mono s x ∂gauss d := by
            rw [← integral_const_mul]; congr 1 with x; ring
        _ = _ := by
            rw [h1, ← mul_assoc, ← integral_const_mul]
            congr 1 with x
            rw [← pow_mul, ← h2]; ring
    · refine integral_odd fun x => ?_
      have h1 := mono_smul s (-1) x
      rw [neg_one_smul, (Nat.not_even_iff_odd.1 he).neg_one_pow] at h1
      rw [norm_neg, h1]; ring

/-- A radial polynomial is a polynomial. -/
theorem exists_poly_of_radial {n : ℕ} {q : ℝ[X]} (hq : q = 0 ∨ 2 * q.natDegree < n) :
    ∃ P ∈ polyLT d n, ∀ x : Space d, MvPolynomial.eval (fun i => x i) P = q.eval (‖x‖ ^ 2) := by
  rcases hq with rfl | hq
  · exact ⟨0, zero_mem _, by simp⟩
  set N : MvPolynomial (Fin d) ℝ := ∑ i, MvPolynomial.X i ^ 2 with hN
  have hNd : N.totalDegree ≤ 2 := MvPolynomial.totalDegree_finsetSum_le fun i _ =>
    (MvPolynomial.totalDegree_pow _ _).trans (by simp)
  refine ⟨∑ k ∈ Finset.range (q.natDegree + 1), MvPolynomial.C (q.coeff k) * N ^ k, ?_, fun x => ?_⟩
  · refine mem_polyLT.2 fun s hs => lt_of_le_of_lt ?_ hq
    have h1 := MvPolynomial.le_totalDegree hs
    have h2 : s.degree = s.sum fun _ e => e := rfl
    rw [h2]
    refine h1.trans (MvPolynomial.totalDegree_finsetSum_le fun k hk => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have : k ≤ q.natDegree := by simpa [Nat.lt_succ_iff] using hk
    nlinarith
  · have h : MvPolynomial.eval (fun i => x i) N = ‖x‖ ^ 2 := by
      simp [hN, EuclideanSpace.real_norm_sq_eq]
    rw [eval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, h, MvPolynomial.eval_C]

section

variable {φ : ℝ → ℝ}

theorem integral_add_mul_sq {a b : Space d → ℝ} (ha : MemLp a 2 (gauss d))
    (hb : MemLp b 2 (gauss d)) (t : ℝ) : ∫ x, (a x + t * b x) ^ 2 ∂gauss d =
      ∫ x, a x ^ 2 ∂gauss d + 2 * t * ∫ x, a x * b x ∂gauss d +
        t ^ 2 * ∫ x, b x * b x ∂gauss d := by
  have h4 : ∀ x, (a x + t * b x) ^ 2 =
      a x ^ 2 + 2 * t * (a x * b x) + t ^ 2 * (b x * b x) := fun x => by ring
  have i1 : Integrable (fun x => a x ^ 2) (gauss d) := ha.integrable_sq
  have i2 : Integrable (fun x => 2 * t * (a x * b x)) (gauss d) := (int_mul ha hb).const_mul _
  have i3 : Integrable (fun x => t ^ 2 * (b x * b x)) (gauss d) := (int_mul hb hb).const_mul _
  simp only [h4]
  rw [integral_add (f := fun x => a x ^ 2 + 2 * t * (a x * b x)) (i1.add i2) i3,
    integral_add i1 i2, integral_const_mul, integral_const_mul]

theorem memLp_sub_poly (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) (q : ℝ[X]) :
    MemLp (fun x : Space d => φ ‖x‖ - q.eval (‖x‖ ^ 2)) 2 (gauss d) :=
  hφ.sub (memLp_radial_poly q)

/-- The distance to the polynomials is attained on radial polynomials. -/
theorem exists_radial_le (hd : 1 ≤ d) (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) {n : ℕ}
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ polyLT d n) :
    ∃ q : ℝ[X], q.degree < ((n + 1) / 2 : ℕ) ∧
      ∫ x : Space d, (φ ‖x‖ - q.eval (‖x‖ ^ 2)) ^ 2 ∂gauss d ≤
        ∫ x : Space d, (φ ‖x‖ - MvPolynomial.eval (fun i => x i) P) ^ 2 ∂gauss d := by
  obtain ⟨q, hq, h⟩ := exists_radial_mean hd hP
  refine ⟨q, hq, ?_⟩
  have h1 := memLp_sub_poly hφ q
  have h2 : MemLp (fun x : Space d => q.eval (‖x‖ ^ 2) - MvPolynomial.eval (fun i => x i) P) 2
    (gauss d) := (memLp_radial_poly q).sub (memLp_mvPolynomial P)
  have h3 : ∫ x : Space d, (φ ‖x‖ - q.eval (‖x‖ ^ 2)) *
      (q.eval (‖x‖ ^ 2) - MvPolynomial.eval (fun i => x i) P) ∂gauss d = 0 := by
    simp only [mul_sub]
    rw [integral_sub (int_mul h1 (memLp_radial_poly q)) (int_mul h1 (memLp_mvPolynomial P)),
      h (fun r => φ r - q.eval (r ^ 2)) h1, sub_self]
  have h4 := integral_add_mul_sq h1 h2 1
  rw [h3] at h4
  have h5 : 0 ≤ ∫ x : Space d, (q.eval (‖x‖ ^ 2) - MvPolynomial.eval (fun i => x i) P) *
      (q.eval (‖x‖ ^ 2) - MvPolynomial.eval (fun i => x i) P) ∂gauss d :=
    integral_nonneg fun _ => mul_self_nonneg _
  have h6 : ∫ x : Space d, (φ ‖x‖ - MvPolynomial.eval (fun i => x i) P) ^ 2 ∂gauss d =
      ∫ x : Space d, ((φ ‖x‖ - q.eval (‖x‖ ^ 2)) +
        1 * (q.eval (‖x‖ ^ 2) - MvPolynomial.eval (fun i => x i) P)) ^ 2 ∂gauss d := by
    congr 1 with x; ring
  rw [h6, h4]
  linarith

theorem polyDist_le_radial (φ : ℝ → ℝ) {n : ℕ} {q : ℝ[X]} (hq : q.degree < ((n + 1) / 2 : ℕ)) :
    polyDist (fun x : Space d => φ ‖x‖) n ≤
      ∫ x : Space d, (φ ‖x‖ - q.eval (‖x‖ ^ 2)) ^ 2 ∂gauss d := by
  have h0 : q = 0 ∨ 2 * q.natDegree < n := by
    rcases eq_or_ne q 0 with h | h
    · exact Or.inl h
    · right
      rw [degree_eq_natDegree h] at hq
      have : q.natDegree < (n + 1) / 2 := by exact_mod_cast hq
      omega
  obtain ⟨P, hP, hPe⟩ := exists_poly_of_radial (d := d) h0
  have := polyDist_le (fun x : Space d => φ ‖x‖) hP
  simpa only [hPe] using this

/-- The distance to the polynomials is the distance to the radial polynomials. -/
theorem le_polyDist_iff (hd : 1 ≤ d) (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) {n : ℕ}
    {a : ℝ} (h : ∀ q : ℝ[X], q.degree < ((n + 1) / 2 : ℕ) →
      a ≤ ∫ x : Space d, (φ ‖x‖ - q.eval (‖x‖ ^ 2)) ^ 2 ∂gauss d) :
    a ≤ polyDist (fun x : Space d => φ ‖x‖) n :=
  le_ciInf fun P => by
    obtain ⟨q, hq, hle⟩ := exists_radial_le hd hφ P.2
    exact (h q hq).trans hle

/-- The odd chaoses of a radial function carry nothing. -/
theorem polyDist_eq_even (hd : 1 ≤ d) (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) (n : ℕ) :
    polyDist (fun x : Space d => φ ‖x‖) n =
      polyDist (fun x : Space d => φ ‖x‖) (2 * ((n + 1) / 2)) := by
  refine le_antisymm (le_polyDist_iff hd hφ fun q hq => polyDist_le_radial φ ?_)
    (polyDist_antitone _ (by omega))
  rwa [show (2 * ((n + 1) / 2) + 1) / 2 = (n + 1) / 2 by omega] at hq

/-- One step of the distance costs at most the energy of one chaos. -/
theorem polyDist_sub_le (hd : 1 ≤ d) (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) (m : ℕ) :
    polyDist (fun x : Space d => φ ‖x‖) (2 * m) -
        polyDist (fun x : Space d => φ ‖x‖) (2 * m + 2) ≤
      coef d φ m ^ 2 / (sphereMoment d m * (2 * m).factorial) := by
  rw [sub_le_comm]
  refine le_polyDist_iff hd hφ fun q hq => ?_
  rw [show (2 * m + 2 + 1) / 2 = m + 1 by omega] at hq
  have hK := sphereMoment_pos hd m
  set c : ℝ := q.coeff m / sphereMoment d m with hc
  set p : ℝ[X] := q - C c * rad d m with hp
  have hpd : p.degree < m := by
    refine (degree_lt_iff_coeff_zero _ _).2 fun k hk => ?_
    rcases hk.eq_or_lt with rfl | hlt
    · rw [hp, coeff_sub, coeff_C_mul, coeff_rad, hc, div_mul_cancel₀ _ hK.ne', sub_self]
    · rw [hp, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt
        ((natDegree_rad_le d m).trans_lt hlt), mul_zero, sub_zero,
        (degree_lt_iff_coeff_zero _ _).1 hq k hlt]
  have h1 := polyDist_le_radial (d := d) φ (n := 2 * m) (q := p) (by
    rwa [show (2 * m + 1) / 2 = m by omega])
  have hpm := memLp_sub_poly hφ p
  have hr : MemLp (fun x : Space d => (rad d m).eval (‖x‖ ^ 2)) 2 (gauss d) := memLp_radial_poly _
  have h2 : ∫ x : Space d, (φ ‖x‖ - p.eval (‖x‖ ^ 2)) * (rad d m).eval (‖x‖ ^ 2) ∂gauss d =
      coef d φ m := by
    simp only [sub_mul]
    rw [integral_sub (int_mul hφ hr) (int_mul (memLp_radial_poly p) hr), integral_poly_rad hd hpd,
      sub_zero, coef]
  have h4 := integral_add_mul_sq hpm hr (-c)
  rw [h2, integral_rad_sq hd] at h4
  have h6 : ∫ x : Space d, (φ ‖x‖ - q.eval (‖x‖ ^ 2)) ^ 2 ∂gauss d =
      ∫ x : Space d, ((φ ‖x‖ - p.eval (‖x‖ ^ 2)) + -c * (rad d m).eval (‖x‖ ^ 2)) ^ 2 ∂gauss d := by
    congr 1 with x
    have : q.eval (‖x‖ ^ 2) = p.eval (‖x‖ ^ 2) + c * (rad d m).eval (‖x‖ ^ 2) := by
      rw [hp]; simp
    rw [this]; ring
  rw [h6, h4]
  have hh : (0 : ℝ) < sphereMoment d m * (2 * m).factorial := by positivity
  set D := sphereMoment d m * ((2 * m).factorial : ℝ)
  have h5 : 0 ≤ coef d φ m ^ 2 / D + (2 * -c * coef d φ m + (-c) ^ 2 * D) := by
    have : coef d φ m ^ 2 / D + (2 * -c * coef d φ m + (-c) ^ 2 * D) =
        (coef d φ m - c * D) ^ 2 / D := by field_simp; ring
    rw [this]; positivity
  linarith

/-- The law of `‖x‖²` has exponential moments near zero. -/
theorem exp_moments (d : ℕ) :
    0 ∈ interior (integrableExpSet id ((gauss d).map fun x : Space d => ‖x‖ ^ 2)) := by
  obtain ⟨c, hc, h⟩ := IsGaussian.exists_integrable_exp_sq (gauss d)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [Iio_mem_nhds hc] with t ht
  change Integrable (fun s => Real.exp (t * id s)) _
  rw [integrable_map_measure (by fun_prop) (by fun_prop)]
  refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp only [Function.comp, id, Real.norm_eq_abs, Real.abs_exp]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_of_lt ht) (by positivity))

/-- Radial polynomials are dense among the radial square integrable functions. -/
theorem exists_polyDist_lt (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d))
    {ε : ℝ} (hε : 0 < ε) : ∃ M : ℕ, polyDist (fun x : Space d => φ ‖x‖) (2 * M) < ε := by
  obtain ⟨g, hg, hφg⟩ := exists_measurable_profile (μ := gauss d)
    (f := fun x : Space d => ‖x‖ ^ 2) (by fun_prop) (g := fun t => φ √t)
    (by simpa only [Real.sqrt_sq (norm_nonneg _)] using hφ.1)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hφg
  have hgm : MemLp g 2 ((gauss d).map fun x : Space d => ‖x‖ ^ 2) := by
    rw [memLp_map_measure_iff hg.aestronglyMeasurable (by fun_prop)]
    exact (memLp_congr_ae hφg).1 hφ
  obtain ⟨p, hp⟩ := exists_polynomial_near (exp_moments d) hgm hε
  rw [integral_map (f := fun t => (g t - p.eval t) ^ 2) (by fun_prop)
    ((hg.sub p.continuous.measurable).pow_const 2).aestronglyMeasurable] at hp
  refine ⟨p.natDegree + 1, lt_of_le_of_lt (polyDist_le_radial φ (q := p) ?_) (lt_of_eq_of_lt ?_ hp)⟩
  · rw [show (2 * (p.natDegree + 1) + 1) / 2 = p.natDegree + 1 by omega]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_self _)
  · refine integral_congr_ae ?_
    filter_upwards [hφg] with x hx
    rw [hx]

end

end GaussianRidge
