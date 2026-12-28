import LiebThirringSum.BoxDual

/-!
# The Dirichlet sine basis of the unit interval

For a continuous `v` with `v 0 = v 1 = 0`, differentiable off a countable set with `v'` and
`‖v'‖²` integrable on `[0, 1]`, the odd extension of `v` across `1` is continuous with `f 2 = f 0`,
and its Fourier coefficient of index `n` on `[0, 2]` is `-i ∫₀¹ sin(nπy) v(y) dy`. Parseval for the
extension and for its derivative gives `∫₀¹ ‖v‖² = 2 ∑_{k ≥ 1} ‖b_k‖²` and
`∫₀¹ ‖v'‖² = 2 ∑_{k ≥ 1} (kπ)² ‖b_k‖²`, `b_k = ∫₀¹ sin(kπy) v(y) dy`. Pairing the indices `±k`
and cutting the sum at `P` gives the deflated Dirichlet inequality
`∑_{k ≤ P} (kπ)² 2‖b_k‖² + ((P + 1)π)² (∫₀¹ ‖v‖² - ∑_{k ≤ P} 2‖b_k‖²) ≤ ∫₀¹ ‖v'‖²`.

* `oddExt`, `oddExtDeriv`, `sineCoeff`;
* `oddExt_continuous`, `oddExt_hasDerivAt`, `integral_reflect`, `oddExtDeriv_integrable`;
* `fourierCoeffOn_oddExt`;
* `sine_tail`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The odd extension of `v` across `1`: `v y` for `y ≤ 1` and `-v (2 - y)` beyond. -/
noncomputable def oddExt (v : ℝ → ℂ) (y : ℝ) : ℂ := if y ≤ 1 then v y else -v (2 - y)

/-- The derivative of the odd extension: `v' y` for `y ≤ 1` and `v' (2 - y)` beyond. -/
noncomputable def oddExtDeriv (v' : ℝ → ℂ) (y : ℝ) : ℂ := if y ≤ 1 then v' y else v' (2 - y)

/-- The sine coefficient `b_k = ∫₀¹ sin(kπy) v(y) dy`. -/
noncomputable def sineCoeff (v : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ y in (0 : ℝ)..1, (Real.sin (k * π * y) : ℂ) * v y

theorem oddExt_of_le {v : ℝ → ℂ} {y : ℝ} (h : y ≤ 1) : oddExt v y = v y := if_pos h

theorem oddExt_of_ge {v : ℝ → ℂ} (h1 : v 1 = 0) {y : ℝ} (h : 1 ≤ y) :
    oddExt v y = -v (2 - y) := by
  rcases h.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · rw [← h, oddExt, if_pos le_rfl, h1, show (2 : ℝ) - 1 = 1 by norm_num, h1, neg_zero]

theorem oddExtDeriv_of_le {v' : ℝ → ℂ} {y : ℝ} (h : y ≤ 1) : oddExtDeriv v' y = v' y :=
  if_pos h

theorem oddExtDeriv_of_ge {v' : ℝ → ℂ} {y : ℝ} (h : 1 ≤ y) :
    oddExtDeriv v' y = v' (2 - y) := by
  rcases h.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · rw [← h, oddExtDeriv, if_pos le_rfl, show (2 : ℝ) - 1 = 1 by norm_num]

/-- The odd extension of a continuous function vanishing at `1` is continuous. -/
theorem oddExt_continuous {v : ℝ → ℂ} (hv : Continuous v) (h1 : v 1 = 0) :
    Continuous (oddExt v) := by
  have h2 : Continuous fun y : ℝ ↦ -v (2 - y) :=
    (hv.comp (continuous_const.sub continuous_id)).neg
  exact Continuous.if_le (f := fun y : ℝ ↦ y) (g := fun _ ↦ (1 : ℝ)) hv h2 continuous_id'
    continuous_const fun x hx ↦ by
      rw [hx, show (2 : ℝ) - 1 = 1 by norm_num, h1, neg_zero]

/-- The odd extension has the derivative `oddExtDeriv v'` off the countable set
`S ∪ {1} ∪ (2 - ·)⁻¹' S`. -/
theorem oddExt_hasDerivAt {v v' : ℝ → ℂ} {S : Set ℝ} (hd : ∀ x ∉ S, HasDerivAt v (v' x) x)
    {x : ℝ} (hx : x ∉ S ∪ {1} ∪ (fun y ↦ 2 - y) ⁻¹' S) :
    HasDerivAt (oddExt v) (oddExtDeriv v' x) x := by
  simp only [mem_union, mem_singleton_iff, mem_preimage, not_or] at hx
  obtain ⟨⟨hxS, hx1⟩, hx2⟩ := hx
  rcases lt_or_gt_of_ne hx1 with h | h
  · have he : oddExt v =ᶠ[nhds x] v :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy ↦ oddExt_of_le (le_of_lt hy)
    rw [oddExtDeriv_of_le h.le]
    exact (hd x hxS).congr_of_eventuallyEq he
  · have he : oddExt v =ᶠ[nhds x] fun y ↦ -v (2 - y) :=
      Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy ↦ if_neg (not_le.2 hy)
    rw [oddExtDeriv_of_ge h.le]
    have h3 := ((hd (2 - x) hx2).comp_const_sub 2 x).neg
    rw [neg_neg] at h3
    exact h3.congr_of_eventuallyEq he

/-- The exceptional set of the odd extension is countable. -/
theorem oddExt_countable {S : Set ℝ} (hS : S.Countable) :
    (S ∪ {1} ∪ (fun y ↦ 2 - y) ⁻¹' S).Countable :=
  (hS.union (countable_singleton 1)).union (hS.preimage sub_right_injective)

/-- A function equal to `g` on `[0, 1]` and to `g (2 - ·)` on `[1, 2]` is integrable on `[0, 2]`
with twice the integral of `g` over `[0, 1]`. -/
theorem integral_reflect {F g : ℝ → ℝ} (hg : IntervalIntegrable g volume 0 1)
    (h0 : ∀ y ∈ Icc (0 : ℝ) 1, F y = g y) (h1 : ∀ y ∈ Icc (1 : ℝ) 2, F y = g (2 - y)) :
    IntervalIntegrable F volume 0 2 ∧ ∫ y in (0 : ℝ)..2, F y = 2 * ∫ y in (0 : ℝ)..1, g y := by
  have i0 : IntervalIntegrable F volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hg ⊢
    exact hg.congr_fun (fun y hy ↦ (h0 y ⟨hy.1.le, hy.2⟩).symm) measurableSet_Ioc
  have hg2 : IntervalIntegrable (fun y ↦ g (2 - y)) volume 1 2 := by
    have := (hg.comp_sub_left 2).symm
    norm_num at this
    exact this
  have i1 : IntervalIntegrable F volume 1 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two] at hg2 ⊢
    exact hg2.congr_fun (fun y hy ↦ (h1 y ⟨hy.1.le, hy.2⟩).symm) measurableSet_Ioc
  refine ⟨i0.trans i1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i0 i1]
  have e0 : ∫ y in (0 : ℝ)..1, F y = ∫ y in (0 : ℝ)..1, g y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [uIcc_of_le zero_le_one] at hy
      exact h0 y hy
  have e1 : ∫ y in (1 : ℝ)..2, F y = ∫ y in (0 : ℝ)..1, g y := by
    rw [intervalIntegral.integral_congr (g := fun y ↦ g (2 - y)) fun y hy ↦ by
      rw [uIcc_of_le one_le_two] at hy
      exact h1 y hy, intervalIntegral.integral_comp_sub_left g 2]
    norm_num
  rw [e0, e1]
  ring

/-- The derivative of the odd extension and its square are integrable on `[0, 2]`, and
`∫₀² ‖oddExtDeriv v'‖² = 2 ∫₀¹ ‖v'‖²`. -/
theorem oddExtDeriv_integrable {v' : ℝ → ℂ} (hi : IntervalIntegrable v' volume 0 1)
    (hi2 : IntervalIntegrable (fun x ↦ ‖v' x‖ ^ 2) volume 0 1) :
    IntervalIntegrable (oddExtDeriv v') volume 0 2 ∧
      IntervalIntegrable (fun x ↦ ‖oddExtDeriv v' x‖ ^ 2) volume 0 2 ∧
      ∫ x in (0 : ℝ)..2, ‖oddExtDeriv v' x‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..1, ‖v' x‖ ^ 2 := by
  have i0 : IntervalIntegrable (oddExtDeriv v') volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
    exact hi.congr_fun (fun y hy ↦ (oddExtDeriv_of_le hy.2).symm) measurableSet_Ioc
  have hv2 : IntervalIntegrable (fun y ↦ v' (2 - y)) volume 1 2 := by
    have := (hi.comp_sub_left 2).symm
    norm_num at this
    exact this
  have i1 : IntervalIntegrable (oddExtDeriv v') volume 1 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two] at hv2 ⊢
    exact hv2.congr_fun (fun y hy ↦ (oddExtDeriv_of_ge hy.1.le).symm) measurableSet_Ioc
  obtain ⟨h2i, h2e⟩ := integral_reflect (F := fun x ↦ ‖oddExtDeriv v' x‖ ^ 2) hi2
    (fun y hy ↦ by simp only [oddExtDeriv_of_le hy.2])
    (fun y hy ↦ by simp only [oddExtDeriv_of_ge hy.1])
  exact ⟨i0.trans i1, h2i, h2e⟩

/-- The Fourier coefficients on `[0, 2]` of the odd extension:
`c_n = -i ∫₀¹ sin(nπy) v(y) dy`. -/
theorem fourierCoeffOn_oddExt {v : ℝ → ℂ} (hv : Continuous v) (h1 : v 1 = 0) (n : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 2) (oddExt v) n
      = -Complex.I * ∫ y in (0 : ℝ)..1, (Real.sin (n * π * y) : ℂ) * v y := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hc := oddExt_continuous hv h1
  rw [fourierCoeffOn_eq_integral _ _ h2]
  have hE : ∀ x : ℝ, fourier (-n) (x : AddCircle ((2 : ℝ) - 0))
      = Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  simp only [hE, smul_eq_mul, Complex.real_smul]
  have hF : Continuous fun x : ℝ ↦
      Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * oddExt v x := by fun_prop
  have hA : Continuous fun x : ℝ ↦ Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * v x := by
    fun_prop
  have hB : Continuous fun x : ℝ ↦ Complex.exp (((n * π * x : ℝ) : ℂ) * Complex.I) * v x := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 1)
    (hF.intervalIntegrable 1 2)]
  have e1 : ∫ x in (0 : ℝ)..1, Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * oddExt v x
      = ∫ x in (0 : ℝ)..1, Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * v x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      simp only [oddExt_of_le hx.2]
  have e2 : ∫ x in (1 : ℝ)..2, Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * oddExt v x
      = -∫ x in (0 : ℝ)..1, Complex.exp (((n * π * x : ℝ) : ℂ) * Complex.I) * v x := by
    have hcg : ∀ x ∈ uIcc (1 : ℝ) 2,
        Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * oddExt v x
          = (fun t : ℝ ↦ -(Complex.exp (((n * π * t : ℝ) : ℂ) * Complex.I) * v t)) (2 - x) := by
      intro x hx
      rw [uIcc_of_le one_le_two] at hx
      rw [oddExt_of_ge h1 hx.1]
      have hx2 : Complex.exp (((n * π * (2 - x) : ℝ) : ℂ) * Complex.I)
          = Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) := by
        rw [show ((n * π * (2 - x) : ℝ) : ℂ) * Complex.I
            = (n : ℂ) * (2 * π * Complex.I) + -((n * π * x : ℝ) : ℂ) * Complex.I by
          push_cast
          ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      simp only
      rw [hx2]
      ring
    rw [intervalIntegral.integral_congr hcg,
      intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ -(Complex.exp (((n * π * t : ℝ) : ℂ) * Complex.I) * v t)) 2]
    norm_num [intervalIntegral.integral_neg]
  rw [e1, e2, ← sub_eq_add_neg, ← intervalIntegral.integral_sub (hA.intervalIntegrable 0 1)
    (hB.intervalIntegrable 0 1), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Complex.ofReal_sin, Complex.sin]
  have hI := Complex.I_sq
  push_cast
  linear_combination ((Complex.exp (-((n : ℂ) * π * x) * Complex.I)
    - Complex.exp ((n : ℂ) * π * x * Complex.I)) * v x / 2) * hI

/-- The deflated Dirichlet inequality on `[0, 1]`: with `b_k = ∫₀¹ sin(kπy) v(y) dy`,
`∑_{k < P} ((k+1)π)² 2‖b_{k+1}‖² + ((P+1)π)² (∫₀¹ ‖v‖² - ∑_{k < P} 2‖b_{k+1}‖²) ≤ ∫₀¹ ‖v'‖²`. -/
theorem sine_tail {v v' : ℝ → ℂ} {S : Set ℝ} (hS : S.Countable) (hv : Continuous v)
    (hd : ∀ x ∉ S, HasDerivAt v (v' x) x) (hi : IntervalIntegrable v' volume 0 1)
    (hi2 : IntervalIntegrable (fun x ↦ ‖v' x‖ ^ 2) volume 0 1) (h0 : v 0 = 0) (h1 : v 1 = 0)
    (P : ℕ) :
    (∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2 * (2 * ‖sineCoeff v (k + 1)‖ ^ 2))
        + (((P : ℝ) + 1) * π) ^ 2 * ((∫ x in (0 : ℝ)..1, ‖v x‖ ^ 2)
          - ∑ k ∈ Finset.range P, 2 * ‖sineCoeff v (k + 1)‖ ^ 2)
      ≤ ∫ x in (0 : ℝ)..1, ‖v' x‖ ^ 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hc := oddExt_continuous hv h1
  obtain ⟨hdi, hdi2, hde⟩ := oddExtDeriv_integrable hi hi2
  have hp : oddExt v 2 = oddExt v 0 := by
    rw [oddExt_of_ge h1 one_le_two, oddExt_of_le zero_le_one,
      show (2 : ℝ) - 2 = 0 by norm_num, h0, neg_zero]
  have hder := coefficient_derivative_countable h2 (oddExt_countable hS) hc
    (fun x hx ↦ oddExt_hasDerivAt hd hx) hdi hp
  have hP := hasSum_sq_fourierCoeffOn h2 (memLp_two_Ioc hc 0 2)
  obtain ⟨-, hve⟩ := integral_reflect (F := fun x ↦ ‖oddExt v x‖ ^ 2)
    (g := fun x ↦ ‖v x‖ ^ 2) ((by fun_prop : Continuous fun x ↦ ‖v x‖ ^ 2).intervalIntegrable 0 1)
    (fun y hy ↦ by simp only [oddExt_of_le hy.2])
    (fun y hy ↦ by simp only [oddExt_of_ge h1 hy.1, norm_neg])
  rw [hve, sub_zero, smul_eq_mul] at hP
  have hm : MemLp (oddExtDeriv v') 2 (volume.restrict (Ioc 0 2)) :=
    (memLp_two_iff_integrable_sq_norm hdi.1.aestronglyMeasurable).2 hdi2.1
  have hP' := hasSum_sq_fourierCoeffOn h2 hm
  rw [hde, sub_zero, smul_eq_mul] at hP'
  set A : ℝ := ∫ x in (0 : ℝ)..1, ‖v x‖ ^ 2 with hAdef
  set B : ℝ := ∫ x in (0 : ℝ)..1, ‖v' x‖ ^ 2 with hBdef
  set a : ℤ → ℝ := fun n ↦ ‖fourierCoeffOn h2 (oddExt v) n‖ ^ 2 with hadef
  have hPa : HasSum a A := by
    have : (2 : ℝ)⁻¹ * (2 * A) = A := by ring
    rw [this] at hP
    exact hP
  have hk : ∀ n : ℤ, ‖fourierCoeffOn h2 (oddExtDeriv v') n‖ ^ 2 = (π * n) ^ 2 * a n := by
    intro n
    simp only [hadef]
    have hd' := hder n
    rw [hd', norm_mul, mul_pow, norm_sq_momentum 2 n]
    ring
  have hPb : HasSum (fun n : ℤ ↦ (π * n) ^ 2 * a n) B := by
    have : (2 : ℝ)⁻¹ * (2 * B) = B := by ring
    rw [this] at hP'
    simp only [hk] at hP'
    exact hP'
  set μ : ℝ := (((P : ℝ) + 1) * π) ^ 2 with hμ
  set g : ℤ → ℝ := fun n ↦ ((π * n) ^ 2 - μ) * a n with hg
  have hG : HasSum g (B - μ * A) := by
    have := hPb.sub (hPa.mul_left μ)
    refine this.congr_fun fun n ↦ ?_
    simp only [hg]
    ring
  have hcoef : ∀ m : ℕ, a m = ‖sineCoeff v m‖ ^ 2 ∧ a (-m) = ‖sineCoeff v m‖ ^ 2 := by
    intro m
    constructor
    · simp only [hadef]
      rw [fourierCoeffOn_oddExt hv h1, norm_mul, norm_neg, Complex.norm_I, one_mul]
      simp only [sineCoeff, Int.cast_natCast]
    · simp only [hadef]
      rw [fourierCoeffOn_oddExt hv h1, norm_mul, norm_neg, Complex.norm_I, one_mul]
      have : ∫ y in (0 : ℝ)..1, (Real.sin (((-m : ℤ) : ℝ) * π * y) : ℂ) * v y
          = -sineCoeff v m := by
        rw [sineCoeff, ← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg, Complex.ofReal_neg]
      rw [this, norm_neg]
  have hb0 : sineCoeff v 0 = 0 := by simp [sineCoeff]
  have hN := hG.nat_add_neg
  have hg0 : g 0 = 0 := by
    simp only [hg]
    have := (hcoef 0).1
    simp only [Nat.cast_zero] at this
    rw [this, hb0]
    simp
  rw [hg0, add_zero] at hN
  have hpair : ∀ m : ℕ, g m + g (-m) = 2 * ((π * m) ^ 2 - μ) * ‖sineCoeff v m‖ ^ 2 := by
    intro m
    simp only [hg]
    rw [(hcoef m).1, (hcoef m).2]
    push_cast
    ring
  simp only [hpair] at hN
  have hle := sum_le_hasSum (Finset.range (P + 1)) (fun m hm ↦ by
    simp only [Finset.mem_range, not_lt] at hm
    have hm' : ((P : ℝ) + 1) ≤ m := by exact_mod_cast hm
    have hpi := Real.pi_pos
    have hμm : μ ≤ (π * m) ^ 2 := by
      rw [hμ]
      have h1' : 0 ≤ ((P : ℝ) + 1) * π := by positivity
      have h2' : ((P : ℝ) + 1) * π ≤ π * m := by nlinarith
      nlinarith
    have := sq_nonneg ‖sineCoeff v m‖
    nlinarith) hN
  rw [Finset.sum_range_succ'] at hle
  simp only [Nat.cast_zero, mul_zero, hb0, norm_zero] at hle
  have hsum : ∑ k ∈ Finset.range P, 2 * ((π * ((k + 1 : ℕ) : ℝ)) ^ 2 - μ)
        * ‖sineCoeff v (k + 1)‖ ^ 2
      = (∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2 * (2 * ‖sineCoeff v (k + 1)‖ ^ 2))
        - μ * ∑ k ∈ Finset.range P, 2 * ‖sineCoeff v (k + 1)‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [hsum] at hle
  nlinarith [hle]

end LiebThirringSum
