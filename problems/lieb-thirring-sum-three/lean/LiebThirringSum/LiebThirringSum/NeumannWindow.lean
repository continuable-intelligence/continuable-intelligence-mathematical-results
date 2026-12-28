import LiebThirringSum.SineTail
import LiebThirringSum.LocalizedBathtub
import LiebThirringSum.HeightLineCover

/-!
# The Neumann window and the tail of the height line

For a continuous `v` on `[0, 1]`, differentiable off a countable set, the even extension across
`1` is continuous with equal values at `0` and `2`, and its Fourier coefficient of index `n` on
`[0, 2]` is `C_n = ∫₀¹ cos(nπy) v(y) dy`. Parseval for the extension and for its derivative gives
the deflated Neumann inequality
`∑_{k < P} ((k+1)π)² 2‖C_{k+1}‖² + ((P+1)π)² (∫₀¹ ‖v‖² - ‖C_0‖² - ∑_{k < P} 2‖C_{k+1}‖²)
≤ ∫₀¹ ‖v'‖²`.
On a window `[c, ℓ + c]` inside a torus of `n` periods Bessel's inequality bounds the occupation of
every cosine mode of the window by `1`, so states with `0 ≤ ν ≤ 1` and window mass `m` satisfy
`π² (∑_{k ≤ P} k² + (P+1)² (m - P - 1)) ≤ ℓ² T_w`, and the filling `P + 1 = ⌊m⌋` gives
`π² (m³/3 - m²/2 + m/6) ≤ ℓ² T_w`. One window `[1/11, 10/11]` in every period gives `JointLattice`
on the trapezoid line `a = 3/26` at every height `A ≥ 20`.

* `evenExt`, `evenExtDeriv`, `cosCoeff`, `windowCos`;
* `fourierCoeffOn_evenExt`, `cos_tail`;
* `bessel_memLp`, `bessel_window`, `window_bessel`, `window_tail`;
* `occupation_tail`, `neumann_window`, `cubic_le_tail`;
* `jointLattice_of_window`, `trapPhi_window_mass`, `jointLattice_heightTail`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The even extension of `v` across `1`: `v y` for `y ≤ 1` and `v (2 - y)` beyond. -/
noncomputable def evenExt (v : ℝ → ℂ) (y : ℝ) : ℂ := if y ≤ 1 then v y else v (2 - y)

/-- The derivative of the even extension: `v' y` for `y ≤ 1` and `-v' (2 - y)` beyond. -/
noncomputable def evenExtDeriv (v' : ℝ → ℂ) (y : ℝ) : ℂ := if y ≤ 1 then v' y else -v' (2 - y)

/-- The cosine coefficient `C_k = ∫₀¹ cos(kπy) v(y) dy`. -/
noncomputable def cosCoeff (v : ℝ → ℂ) (k : ℕ) : ℂ :=
  ∫ y in (0 : ℝ)..1, (Real.cos (k * π * y) : ℂ) * v y

theorem evenExt_of_le {v : ℝ → ℂ} {y : ℝ} (h : y ≤ 1) : evenExt v y = v y := if_pos h

theorem evenExt_of_ge {v : ℝ → ℂ} {y : ℝ} (h : 1 ≤ y) : evenExt v y = v (2 - y) := by
  rcases h.lt_or_eq with h | h
  · exact if_neg (not_le.2 h)
  · rw [← h, evenExt, if_pos le_rfl, show (2 : ℝ) - 1 = 1 by norm_num]

theorem evenExtDeriv_of_le {v' : ℝ → ℂ} {y : ℝ} (h : y ≤ 1) : evenExtDeriv v' y = v' y :=
  if_pos h

theorem evenExtDeriv_of_gt {v' : ℝ → ℂ} {y : ℝ} (h : 1 < y) :
    evenExtDeriv v' y = -v' (2 - y) :=
  if_neg (not_le.2 h)

theorem norm_evenExtDeriv_of_ge {v' : ℝ → ℂ} {y : ℝ} (h : 1 ≤ y) :
    ‖evenExtDeriv v' y‖ = ‖v' (2 - y)‖ := by
  rcases h.lt_or_eq with h | h
  · rw [evenExtDeriv_of_gt h, norm_neg]
  · rw [← h, evenExtDeriv, if_pos le_rfl, show (2 : ℝ) - 1 = 1 by norm_num]

/-- The even extension of a continuous function is continuous. -/
theorem evenExt_continuous {v : ℝ → ℂ} (hv : Continuous v) : Continuous (evenExt v) := by
  have h2 : Continuous fun y : ℝ ↦ v (2 - y) := hv.comp (continuous_const.sub continuous_id)
  exact Continuous.if_le (f := fun y : ℝ ↦ y) (g := fun _ ↦ (1 : ℝ)) hv h2 continuous_id'
    continuous_const fun x hx ↦ by rw [hx, show (2 : ℝ) - 1 = 1 by norm_num]

/-- The even extension has the derivative `evenExtDeriv v'` off the countable set
`S ∪ {1} ∪ (2 - ·)⁻¹' S`. -/
theorem evenExt_hasDerivAt {v v' : ℝ → ℂ} {S : Set ℝ} (hd : ∀ x ∉ S, HasDerivAt v (v' x) x)
    {x : ℝ} (hx : x ∉ S ∪ {1} ∪ (fun y ↦ 2 - y) ⁻¹' S) :
    HasDerivAt (evenExt v) (evenExtDeriv v' x) x := by
  simp only [mem_union, mem_singleton_iff, mem_preimage, not_or] at hx
  obtain ⟨⟨hxS, hx1⟩, hx2⟩ := hx
  rcases lt_or_gt_of_ne hx1 with h | h
  · have he : evenExt v =ᶠ[nhds x] v :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun y hy ↦ evenExt_of_le (le_of_lt hy)
    rw [evenExtDeriv_of_le h.le]
    exact (hd x hxS).congr_of_eventuallyEq he
  · have he : evenExt v =ᶠ[nhds x] fun y ↦ v (2 - y) :=
      Filter.eventually_of_mem (Ioi_mem_nhds h) fun y hy ↦ if_neg (not_le.2 hy)
    rw [evenExtDeriv_of_gt h]
    exact ((hd (2 - x) hx2).comp_const_sub 2 x).congr_of_eventuallyEq he

/-- The derivative of the even extension and its square are integrable on `[0, 2]`, and
`∫₀² ‖evenExtDeriv v'‖² = 2 ∫₀¹ ‖v'‖²`. -/
theorem evenExtDeriv_integrable {v' : ℝ → ℂ} (hi : IntervalIntegrable v' volume 0 1)
    (hi2 : IntervalIntegrable (fun x ↦ ‖v' x‖ ^ 2) volume 0 1) :
    IntervalIntegrable (evenExtDeriv v') volume 0 2 ∧
      IntervalIntegrable (fun x ↦ ‖evenExtDeriv v' x‖ ^ 2) volume 0 2 ∧
      ∫ x in (0 : ℝ)..2, ‖evenExtDeriv v' x‖ ^ 2 = 2 * ∫ x in (0 : ℝ)..1, ‖v' x‖ ^ 2 := by
  have i0 : IntervalIntegrable (evenExtDeriv v') volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
    exact hi.congr_fun (fun y hy ↦ (evenExtDeriv_of_le hy.2).symm) measurableSet_Ioc
  have hv2 : IntervalIntegrable (fun y ↦ -v' (2 - y)) volume 1 2 := by
    have := (hi.comp_sub_left 2).symm
    norm_num at this
    exact this.neg
  have i1 : IntervalIntegrable (evenExtDeriv v') volume 1 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le one_le_two] at hv2 ⊢
    exact hv2.congr_fun (fun y hy ↦ (evenExtDeriv_of_gt hy.1).symm) measurableSet_Ioc
  obtain ⟨h2i, h2e⟩ := integral_reflect (F := fun x ↦ ‖evenExtDeriv v' x‖ ^ 2) hi2
    (fun y hy ↦ by simp only [evenExtDeriv_of_le hy.2])
    (fun y hy ↦ by simp only [norm_evenExtDeriv_of_ge hy.1])
  exact ⟨i0.trans i1, h2i, h2e⟩

/-- The Fourier coefficients on `[0, 2]` of the even extension:
`c_n = ∫₀¹ cos(nπy) v(y) dy`. -/
theorem fourierCoeffOn_evenExt {v : ℝ → ℂ} (hv : Continuous v) (n : ℤ) :
    fourierCoeffOn (by norm_num : (0 : ℝ) < 2) (evenExt v) n
      = ∫ y in (0 : ℝ)..1, (Real.cos (n * π * y) : ℂ) * v y := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hc := evenExt_continuous hv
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
      Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * evenExt v x := by fun_prop
  have hA : Continuous fun x : ℝ ↦ Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * v x := by
    fun_prop
  have hB : Continuous fun x : ℝ ↦ Complex.exp (((n * π * x : ℝ) : ℂ) * Complex.I) * v x := by
    fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 1)
    (hF.intervalIntegrable 1 2)]
  have e1 : ∫ x in (0 : ℝ)..1, Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * evenExt v x
      = ∫ x in (0 : ℝ)..1, Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * v x :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le zero_le_one] at hx
      simp only [evenExt_of_le hx.2]
  have e2 : ∫ x in (1 : ℝ)..2, Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * evenExt v x
      = ∫ x in (0 : ℝ)..1, Complex.exp (((n * π * x : ℝ) : ℂ) * Complex.I) * v x := by
    have hcg : ∀ x ∈ uIcc (1 : ℝ) 2,
        Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) * evenExt v x
          = (fun t : ℝ ↦ Complex.exp (((n * π * t : ℝ) : ℂ) * Complex.I) * v t) (2 - x) := by
      intro x hx
      rw [uIcc_of_le one_le_two] at hx
      rw [evenExt_of_ge hx.1]
      have hx2 : Complex.exp (((n * π * (2 - x) : ℝ) : ℂ) * Complex.I)
          = Complex.exp (-((n * π * x : ℝ) : ℂ) * Complex.I) := by
        rw [show ((n * π * (2 - x) : ℝ) : ℂ) * Complex.I
            = (n : ℂ) * (2 * π * Complex.I) + -((n * π * x : ℝ) : ℂ) * Complex.I by
          push_cast
          ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
      simp only
      rw [hx2]
    rw [intervalIntegral.integral_congr hcg,
      intervalIntegral.integral_comp_sub_left
        (fun t : ℝ ↦ Complex.exp (((n * π * t : ℝ) : ℂ) * Complex.I) * v t) 2]
    norm_num
  rw [e1, e2, ← intervalIntegral.integral_add (hA.intervalIntegrable 0 1)
    (hB.intervalIntegrable 0 1), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  ring

/-- The deflated Neumann inequality on `[0, 1]`: with `C_k = ∫₀¹ cos(kπy) v(y) dy`,
`∑_{k < P} ((k+1)π)² 2‖C_{k+1}‖² + ((P+1)π)² (∫₀¹ ‖v‖² - ‖C_0‖² - ∑_{k < P} 2‖C_{k+1}‖²)
≤ ∫₀¹ ‖v'‖²`. -/
theorem cos_tail {v v' : ℝ → ℂ} {S : Set ℝ} (hS : S.Countable) (hv : Continuous v)
    (hd : ∀ x ∉ S, HasDerivAt v (v' x) x) (hi : IntervalIntegrable v' volume 0 1)
    (hi2 : IntervalIntegrable (fun x ↦ ‖v' x‖ ^ 2) volume 0 1) (P : ℕ) :
    (∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2 * (2 * ‖cosCoeff v (k + 1)‖ ^ 2))
        + (((P : ℝ) + 1) * π) ^ 2 * ((∫ x in (0 : ℝ)..1, ‖v x‖ ^ 2) - ‖cosCoeff v 0‖ ^ 2
          - ∑ k ∈ Finset.range P, 2 * ‖cosCoeff v (k + 1)‖ ^ 2)
      ≤ ∫ x in (0 : ℝ)..1, ‖v' x‖ ^ 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hc := evenExt_continuous hv
  obtain ⟨hdi, hdi2, hde⟩ := evenExtDeriv_integrable hi hi2
  have hp : evenExt v 2 = evenExt v 0 := by
    rw [evenExt_of_ge one_le_two, evenExt_of_le zero_le_one, show (2 : ℝ) - 2 = 0 by norm_num]
  have hder := coefficient_derivative_countable h2 (oddExt_countable hS) hc
    (fun x hx ↦ evenExt_hasDerivAt hd hx) hdi hp
  have hP := hasSum_sq_fourierCoeffOn h2 (memLp_two_Ioc hc 0 2)
  obtain ⟨-, hve⟩ := integral_reflect (F := fun x ↦ ‖evenExt v x‖ ^ 2)
    (g := fun x ↦ ‖v x‖ ^ 2) ((by fun_prop : Continuous fun x ↦ ‖v x‖ ^ 2).intervalIntegrable 0 1)
    (fun y hy ↦ by simp only [evenExt_of_le hy.2])
    (fun y hy ↦ by simp only [evenExt_of_ge hy.1])
  rw [hve, sub_zero, smul_eq_mul] at hP
  have hm : MemLp (evenExtDeriv v') 2 (volume.restrict (Ioc 0 2)) :=
    (memLp_two_iff_integrable_sq_norm hdi.1.aestronglyMeasurable).2 hdi2.1
  have hP' := hasSum_sq_fourierCoeffOn h2 hm
  rw [hde, sub_zero, smul_eq_mul] at hP'
  set A : ℝ := ∫ x in (0 : ℝ)..1, ‖v x‖ ^ 2 with hAdef
  set B : ℝ := ∫ x in (0 : ℝ)..1, ‖v' x‖ ^ 2 with hBdef
  set a : ℤ → ℝ := fun n ↦ ‖fourierCoeffOn h2 (evenExt v) n‖ ^ 2 with hadef
  have hPa : HasSum a A := by
    have : (2 : ℝ)⁻¹ * (2 * A) = A := by ring
    rw [this] at hP
    exact hP
  have hk : ∀ n : ℤ, ‖fourierCoeffOn h2 (evenExtDeriv v') n‖ ^ 2 = (π * n) ^ 2 * a n := by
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
  have hcoef : ∀ m : ℕ, a m = ‖cosCoeff v m‖ ^ 2 ∧ a (-m) = ‖cosCoeff v m‖ ^ 2 := by
    intro m
    constructor
    · simp only [hadef]
      rw [fourierCoeffOn_evenExt hv]
      simp only [cosCoeff, Int.cast_natCast]
    · simp only [hadef]
      rw [fourierCoeffOn_evenExt hv]
      have : ∫ y in (0 : ℝ)..1, (Real.cos (((-m : ℤ) : ℝ) * π * y) : ℂ) * v y
          = cosCoeff v m := by
        rw [cosCoeff]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
      rw [this]
  have hN := hG.nat_add_neg
  have hg0 : g 0 = -μ * ‖cosCoeff v 0‖ ^ 2 := by
    simp only [hg]
    have := (hcoef 0).1
    simp only [Nat.cast_zero] at this
    rw [this]
    push_cast
    ring
  rw [hg0] at hN
  have hpair : ∀ m : ℕ, g m + g (-m) = 2 * ((π * m) ^ 2 - μ) * ‖cosCoeff v m‖ ^ 2 := by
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
    have := sq_nonneg ‖cosCoeff v m‖
    nlinarith) hN
  rw [Finset.sum_range_succ'] at hle
  simp only [Nat.cast_zero, mul_zero] at hle
  have hsum : ∑ k ∈ Finset.range P, 2 * ((π * ((k + 1 : ℕ) : ℝ)) ^ 2 - μ)
        * ‖cosCoeff v (k + 1)‖ ^ 2
      = (∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2 * (2 * ‖cosCoeff v (k + 1)‖ ^ 2))
        - μ * ∑ k ∈ Finset.range P, 2 * ‖cosCoeff v (k + 1)‖ ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast
    ring
  rw [hsum] at hle
  nlinarith [hle]

/-- Bessel's inequality against a square-integrable function: for continuous `u_j` orthonormal
in `L²(0, L)` and `g ∈ L²(0, L)`, `∑_j |∫₀^L ḡ u_j|² ≤ ∫₀^L |g|²`. -/
theorem bessel_memLp {L : ℝ} (hL : 0 ≤ L) {N : ℕ} (u : Fin N → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Ioc 0 L))) :
    ∑ j, ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (g x) * u j x‖ ^ 2 ≤ ∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 := by
  have hinner : ∀ (φ ψ : ℝ → ℂ) (hφ : MemLp φ 2 (volume.restrict (Ioc 0 L)))
      (hψ : MemLp ψ 2 (volume.restrict (Ioc 0 L))),
      inner ℂ (hφ.toLp φ) (hψ.toLp ψ) = ∫ x in (0 : ℝ)..L, starRingEnd ℂ (φ x) * ψ x := by
    intro φ ψ hφ hψ
    rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hL]
    refine integral_congr_ae ?_
    filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply']
  have hU : ∀ j, MemLp (u j) 2 (volume.restrict (Ioc 0 L)) := fun j ↦ memLp_two_Ioc (hu j) 0 L
  have horthU : Orthonormal ℂ (fun j ↦ (hU j).toLp (u j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner _ _ (hU i) (hU j), horth i j]
  have hb := horthU.sum_inner_products_le (s := Finset.univ) (hg.toLp g)
  have hnorm : ‖hg.toLp g‖ ^ 2 = ∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 := by
    have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hg.toLp g)
    rw [hinner g g hg hg] at h1
    have h2 : ∫ x in (0 : ℝ)..L, starRingEnd ℂ (g x) * g x
        = ((∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [RCLike.conj_mul]
      push_cast
      rfl
    rw [h2] at h1
    apply Complex.ofReal_injective
    push_cast
    exact h1.symm
  calc ∑ j, ‖∫ x in (0 : ℝ)..L, starRingEnd ℂ (g x) * u j x‖ ^ 2
      = ∑ j, ‖inner ℂ ((fun j ↦ (hU j).toLp (u j)) j) (hg.toLp g)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_inner_symm]
        exact congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hinner g (u j) hg (hU j)).symm
    _ ≤ ‖hg.toLp g‖ ^ 2 := hb
    _ = ∫ x in (0 : ℝ)..L, ‖g x‖ ^ 2 := hnorm

/-- The integral over `[0, L]` of the indicator of `(c, d] ⊆ [0, L]` is the integral over
`[c, d]`. -/
theorem integral_indicator_window {c d L : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hdL : d ≤ L)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℝ → E) :
    ∫ x in (0 : ℝ)..L, (Ioc c d).indicator F x = ∫ x in c..d, F x := by
  rw [intervalIntegral.integral_of_le (hc.trans (hcd.trans hdL)),
    intervalIntegral.integral_of_le hcd, MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc hc hdL)]

/-- Bessel's inequality on a window: for continuous `u_j` orthonormal in `L²(0, L)`,
`[c, d] ⊆ [0, L]` and a continuous `g`, `∑_j |∫_c^d ḡ u_j|² ≤ ∫_c^d |g|²`. -/
theorem bessel_window {L c d : ℝ} (hc : 0 ≤ c) (hcd : c ≤ d) (hdL : d ≤ L) {N : ℕ}
    (u : Fin N → ℝ → ℂ) (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    {g : ℝ → ℂ} (hg : Continuous g) :
    ∑ j, ‖∫ x in c..d, starRingEnd ℂ (g x) * u j x‖ ^ 2 ≤ ∫ x in c..d, ‖g x‖ ^ 2 := by
  have hb := bessel_memLp (hc.trans (hcd.trans hdL)) u hu horth
    ((memLp_two_Ioc hg 0 L).indicator (s := Ioc c d) measurableSet_Ioc)
  have e1 : ∀ j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ ((Ioc c d).indicator g x) * u j x
      = ∫ x in c..d, starRingEnd ℂ (g x) * u j x := by
    intro j
    rw [← integral_indicator_window hc hcd hdL]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    by_cases hx : x ∈ Ioc c d
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  have e2 : ∫ x in (0 : ℝ)..L, ‖(Ioc c d).indicator g x‖ ^ 2 = ∫ x in c..d, ‖g x‖ ^ 2 := by
    rw [← integral_indicator_window hc hcd hdL]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    by_cases hx : x ∈ Ioc c d
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      simp
  simp only [e1, e2] at hb
  exact hb

/-- The `k`-th cosine mode of the window `[c, ℓ + c]`: `cos(kπ(x - c)/ℓ)`. -/
noncomputable def windowCos (ℓ c : ℝ) (k : ℕ) (x : ℝ) : ℂ :=
  (Real.cos (k * π * ((x - c) / ℓ)) : ℂ)

theorem windowCos_continuous (ℓ c : ℝ) (k : ℕ) : Continuous (windowCos ℓ c k) := by
  have h : Continuous fun x : ℝ ↦ ((Real.cos (k * π * ((x - c) / ℓ)) : ℝ) : ℂ) := by fun_prop
  exact h

/-- The affine change of a window: `∫_c^{ℓ+c} f = ℓ ∫₀¹ f(ℓy + c)`. -/
theorem window_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ → E) {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) :
    ∫ x in c..ℓ + c, f x = ℓ • ∫ y in (0 : ℝ)..1, f (ℓ * y + c) := by
  rw [intervalIntegral.integral_comp_mul_add f hℓ.ne' c, smul_inv_smul₀ hℓ.ne', mul_zero,
    zero_add, mul_one]

/-- The cosine coefficients of a window: `∫_c^{ℓ+c} cos(kπ(x - c)/ℓ) u = ℓ C_k(u(ℓ · + c))`. -/
theorem window_coeff (u : ℝ → ℂ) {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) (k : ℕ) :
    ∫ x in c..ℓ + c, starRingEnd ℂ (windowCos ℓ c k x) * u x
      = (ℓ : ℂ) * cosCoeff (fun y ↦ u (ℓ * y + c)) k := by
  rw [window_change _ hℓ c, Complex.real_smul, cosCoeff]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [windowCos, Complex.conj_ofReal]
  rw [add_sub_cancel_right, mul_div_cancel_left₀ y hℓ.ne']

theorem window_norm {ℓ : ℝ} (hℓ : 0 < ℓ) (c : ℝ) (k : ℕ) :
    ∫ x in c..ℓ + c, ‖windowCos ℓ c k x‖ ^ 2
      = ℓ * ∫ y in (0 : ℝ)..1, Real.cos (k * π * y) ^ 2 := by
  rw [window_change _ hℓ c, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [windowCos, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [add_sub_cancel_right, mul_div_cancel_left₀ y hℓ.ne']

/-- `∫₀¹ cos²(nπy) dy = 1/2` for `n ≠ 0`. -/
theorem integral_cos_nat_sq {n : ℕ} (hn : n ≠ 0) :
    ∫ y in (0 : ℝ)..1, Real.cos (n * π * y) ^ 2 = 1 / 2 := by
  have hω : (n : ℝ) * π ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hn) Real.pi_ne_zero
  rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x ^ 2) hω, integral_cos_sq,
    mul_zero, mul_one, Real.sin_nat_mul_pi, Real.sin_zero, smul_eq_mul,
    show Real.cos ((n : ℝ) * π) * 0 - Real.cos 0 * 0 + (n : ℝ) * π - 0 = (n : ℝ) * π by ring,
    ← mul_div_assoc, inv_mul_cancel₀ hω]

/-- The occupation of every cosine mode of a window is at most `1`:
`ℓ ∑_j ‖C_k(u_j(ℓ · + c))‖² ≤ ∫₀¹ cos²(kπy) dy`. -/
theorem window_bessel {L ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 ≤ c) (hcL : ℓ + c ≤ L) {N : ℕ}
    (u : Fin N → ℝ → ℂ) (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (k : ℕ) :
    ℓ * ∑ j, ‖cosCoeff (fun y ↦ u j (ℓ * y + c)) k‖ ^ 2
      ≤ ∫ y in (0 : ℝ)..1, Real.cos (k * π * y) ^ 2 := by
  have hb := bessel_window hc (by linarith) hcL u hu horth (windowCos_continuous ℓ c k)
  have e : ∀ j, ‖∫ x in c..ℓ + c, starRingEnd ℂ (windowCos ℓ c k x) * u j x‖ ^ 2
      = ℓ ^ 2 * ‖cosCoeff (fun y ↦ u j (ℓ * y + c)) k‖ ^ 2 := by
    intro j
    rw [window_coeff (u j) hℓ c k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hℓ, mul_pow]
  simp only [e, ← Finset.mul_sum] at hb
  rw [window_norm hℓ c k] at hb
  have h2 : ℓ * (ℓ * ∑ j, ‖cosCoeff (fun y ↦ u j (ℓ * y + c)) k‖ ^ 2)
      ≤ ℓ * ∫ y in (0 : ℝ)..1, Real.cos (k * π * y) ^ 2 := by
    rw [← mul_assoc, ← sq]
    exact hb
  exact le_of_mul_le_mul_left h2 hℓ

/-- The deflated Neumann inequality on the window `[c, ℓ + c]` in the scale of the window. -/
theorem window_tail {u u' : ℝ → ℂ} {S : Set ℝ} (hS : S.Countable) (hu : Continuous u)
    (hd : ∀ x ∉ S, HasDerivAt u (u' x) x) (hi : ∀ a b, IntervalIntegrable u' volume a b)
    (hi2 : ∀ a b, IntervalIntegrable (fun x ↦ ‖u' x‖ ^ 2) volume a b) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (c : ℝ) (P : ℕ) :
    (∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2
          * (ℓ * (2 * ‖cosCoeff (fun y ↦ u (ℓ * y + c)) (k + 1)‖ ^ 2)))
        + (((P : ℝ) + 1) * π) ^ 2 * ((∫ x in c..ℓ + c, ‖u x‖ ^ 2)
          - ℓ * ‖cosCoeff (fun y ↦ u (ℓ * y + c)) 0‖ ^ 2
          - ∑ k ∈ Finset.range P, ℓ * (2 * ‖cosCoeff (fun y ↦ u (ℓ * y + c)) (k + 1)‖ ^ 2))
      ≤ ℓ ^ 2 * ∫ x in c..ℓ + c, ‖u' x‖ ^ 2 := by
  have hℓ0 : ℓ ≠ 0 := hℓ.ne'
  have hS' : ((fun y : ℝ ↦ ℓ * y + c) ⁻¹' S).Countable :=
    hS.preimage fun a b h ↦ by simpa [hℓ0] using h
  have hdv : ∀ y ∉ (fun y : ℝ ↦ ℓ * y + c) ⁻¹' S,
      HasDerivAt (fun y ↦ u (ℓ * y + c)) ((ℓ : ℂ) * u' (ℓ * y + c)) y := by
    intro y hy
    have h1 : HasDerivAt (fun y : ℝ ↦ ℓ * y + c) ℓ y := by
      simpa using ((hasDerivAt_id' (x := y)).const_mul ℓ).add_const c
    have h2 := HasDerivAt.scomp y (h := fun y : ℝ ↦ ℓ * y + c) (hd (ℓ * y + c) hy) h1
    rw [Complex.real_smul] at h2
    exact h2
  have hiv : IntervalIntegrable (fun y ↦ (ℓ : ℂ) * u' (ℓ * y + c)) volume 0 1 := by
    have h1 : IntervalIntegrable (fun x ↦ u' (x + c)) volume 0 ℓ := by
      simpa using (hi c (ℓ + c)).comp_add_right c
    have h2 := h1.comp_mul_left (c := ℓ)
    simp only [zero_div, div_self hℓ0] at h2
    exact h2.const_mul _
  have hn : ∀ y, ‖(ℓ : ℂ) * u' (ℓ * y + c)‖ ^ 2 = ℓ ^ 2 * ‖u' (ℓ * y + c)‖ ^ 2 := fun y ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hℓ, mul_pow]
  have hiv2 : IntervalIntegrable (fun y ↦ ‖(ℓ : ℂ) * u' (ℓ * y + c)‖ ^ 2) volume 0 1 := by
    have h1 : IntervalIntegrable (fun x ↦ ‖u' (x + c)‖ ^ 2) volume 0 ℓ := by
      simpa using (hi2 c (ℓ + c)).comp_add_right c
    have h2 := h1.comp_mul_left (c := ℓ)
    simp only [zero_div, div_self hℓ0] at h2
    simp only [hn]
    exact h2.const_mul _
  have ht : (∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2
          * (2 * ‖cosCoeff (fun y ↦ u (ℓ * y + c)) (k + 1)‖ ^ 2))
        + (((P : ℝ) + 1) * π) ^ 2 * ((∫ y in (0 : ℝ)..1, ‖u (ℓ * y + c)‖ ^ 2)
          - ‖cosCoeff (fun y ↦ u (ℓ * y + c)) 0‖ ^ 2
          - ∑ k ∈ Finset.range P, 2 * ‖cosCoeff (fun y ↦ u (ℓ * y + c)) (k + 1)‖ ^ 2)
      ≤ ∫ y in (0 : ℝ)..1, ‖(ℓ : ℂ) * u' (ℓ * y + c)‖ ^ 2 :=
    cos_tail hS' (by fun_prop : Continuous fun y ↦ u (ℓ * y + c)) hdv hiv hiv2 P
  have hM : ∫ x in c..ℓ + c, ‖u x‖ ^ 2 = ℓ * ∫ y in (0 : ℝ)..1, ‖u (ℓ * y + c)‖ ^ 2 := by
    rw [window_change _ hℓ c, smul_eq_mul]
  have hK : ∫ y in (0 : ℝ)..1, ‖(ℓ : ℂ) * u' (ℓ * y + c)‖ ^ 2
      = ℓ * ∫ x in c..ℓ + c, ‖u' x‖ ^ 2 := by
    rw [window_change _ hℓ c, smul_eq_mul, ← mul_assoc, ← sq,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ hn y
  have hX : ∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2
        * (ℓ * (2 * ‖cosCoeff (fun y ↦ u (ℓ * y + c)) (k + 1)‖ ^ 2))
      = ℓ * ∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2
        * (2 * ‖cosCoeff (fun y ↦ u (ℓ * y + c)) (k + 1)‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hY : ∑ k ∈ Finset.range P, ℓ * (2 * ‖cosCoeff (fun y ↦ u (ℓ * y + c)) (k + 1)‖ ^ 2)
      = ℓ * ∑ k ∈ Finset.range P, 2 * ‖cosCoeff (fun y ↦ u (ℓ * y + c)) (k + 1)‖ ^ 2 := by
    rw [Finset.mul_sum]
  rw [hX, hY, hM]
  have h3 := mul_le_mul_of_nonneg_left ht hℓ.le
  rw [hK] at h3
  nlinarith [h3]

/-- Occupations at most `1` against a deflated tail: if every state satisfies
`∑_{k < P} e_k β_{jk} + μ (M_j - β⁰_j - ∑_{k < P} β_{jk}) ≤ D_j` with `e_k ≤ μ`, the occupations
`∑_j β_{jk}` and `∑_j β⁰_j` are at most `1` and `0 ≤ ν ≤ 1`, then
`∑_{k < P} e_k + μ (∑_j ν_j M_j - 1 - P) ≤ ∑_j ν_j D_j`. -/
theorem occupation_tail {N P : ℕ} (e : ℕ → ℝ) {μ : ℝ} (he : ∀ k < P, e k ≤ μ) (hμ : 0 ≤ μ)
    (ν : Fin N → ℝ) (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1)
    (β : Fin N → ℕ → ℝ) (hβ : ∀ j k, 0 ≤ β j k) (hB : ∀ k, ∑ j, β j k ≤ 1)
    (β0 : Fin N → ℝ) (hβ0 : ∀ j, 0 ≤ β0 j) (hB0 : ∑ j, β0 j ≤ 1) (M D : Fin N → ℝ)
    (h : ∀ j, (∑ k ∈ Finset.range P, e k * β j k)
      + μ * (M j - β0 j - ∑ k ∈ Finset.range P, β j k) ≤ D j) :
    (∑ k ∈ Finset.range P, e k) + μ * ((∑ j, ν j * M j) - 1 - P) ≤ ∑ j, ν j * D j := by
  have hj : ∀ j, (∑ k ∈ Finset.range P, (e k - μ) * (ν j * β j k)) + μ * (ν j * M j)
      - μ * (ν j * β0 j) ≤ ν j * D j := by
    intro j
    have h1 := mul_le_mul_of_nonneg_left (h j) (hν0 j)
    have h2 : ∑ k ∈ Finset.range P, (e k - μ) * (ν j * β j k)
        = ν j * (∑ k ∈ Finset.range P, e k * β j k)
          - μ * (ν j * ∑ k ∈ Finset.range P, β j k) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h2]
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hj j
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  have hk : ∀ k ∈ Finset.range P, e k - μ ≤ ∑ j, (e k - μ) * (ν j * β j k) := by
    intro k hk
    rw [← Finset.mul_sum]
    have hBk : ∑ j, ν j * β j k ≤ 1 :=
      (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (hβ j k) (hν1 j)).trans (hB k)
    have := mul_le_mul_of_nonpos_left hBk (sub_nonpos.2 (he k (Finset.mem_range.1 hk)))
    linarith
  have hK := Finset.sum_le_sum hk
  have hB0' : ∑ j, ν j * β0 j ≤ 1 :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (hβ0 j) (hν1 j)).trans hB0
  have hE : ∑ k ∈ Finset.range P, (e k - μ) = (∑ k ∈ Finset.range P, e k) - P * μ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 := mul_le_mul_of_nonneg_left hB0' hμ
  linarith

/-- The Neumann window: for states on `[0, L]` with occupations `0 ≤ ν ≤ 1` and a window
`[c, ℓ + c] ⊆ [0, L]` of mass `m`,
`π² (∑_{k < P} (k+1)² + (P+1)² (m - (P+1))) ≤ ℓ² ∑_j ν_j ∫_c^{ℓ+c} |u_j'|²` for every `P`. -/
theorem neumann_window {L ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 ≤ c) (hcL : ℓ + c ≤ L) {N : ℕ}
    (u u' : Fin N → ℝ → ℂ) (S : Set ℝ) (ν : Fin N → ℝ) (hS : S.Countable)
    (hu : ∀ j, Continuous (u j)) (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j a b, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j a b, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) (P : ℕ) :
    π ^ 2 * ((∑ k ∈ Finset.range P, ((k : ℝ) + 1) ^ 2)
        + ((P : ℝ) + 1) ^ 2 * ((∑ j, ν j * ∫ x in c..ℓ + c, ‖u j x‖ ^ 2) - ((P : ℝ) + 1)))
      ≤ ℓ ^ 2 * ∑ j, ν j * ∫ x in c..ℓ + c, ‖u' j x‖ ^ 2 := by
  have he : ∀ k < P, (((k : ℝ) + 1) * π) ^ 2 ≤ (((P : ℝ) + 1) * π) ^ 2 := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ (P : ℝ) + 1 := by
      have : (k : ℝ) ≤ P := by exact_mod_cast hk.le
      linarith
    have h1 : 0 ≤ ((k : ℝ) + 1) * π := by positivity
    have h2 : ((k : ℝ) + 1) * π ≤ ((P : ℝ) + 1) * π :=
      mul_le_mul_of_nonneg_right hk' Real.pi_pos.le
    nlinarith
  have hB : ∀ k, ∑ j, ℓ * (2 * ‖cosCoeff (fun y ↦ u j (ℓ * y + c)) (k + 1)‖ ^ 2) ≤ 1 := by
    intro k
    have hb := window_bessel hℓ hc hcL u hu horth (k + 1)
    rw [integral_cos_nat_sq (n := k + 1) (by omega)] at hb
    have e : ∑ j, ℓ * (2 * ‖cosCoeff (fun y ↦ u j (ℓ * y + c)) (k + 1)‖ ^ 2)
        = 2 * (ℓ * ∑ j, ‖cosCoeff (fun y ↦ u j (ℓ * y + c)) (k + 1)‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [e]
    linarith
  have hB0 : ∑ j, ℓ * ‖cosCoeff (fun y ↦ u j (ℓ * y + c)) 0‖ ^ 2 ≤ 1 := by
    have hb := window_bessel hℓ hc hcL u hu horth 0
    have h0 : ∫ y in (0 : ℝ)..1, Real.cos (((0 : ℕ) : ℝ) * π * y) ^ 2 = 1 := by simp
    rw [h0, Finset.mul_sum] at hb
    exact hb
  have ht : (∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2)
      + (((P : ℝ) + 1) * π) ^ 2 * ((∑ j, ν j * ∫ x in c..ℓ + c, ‖u j x‖ ^ 2) - 1 - P)
      ≤ ∑ j, ν j * (ℓ ^ 2 * ∫ x in c..ℓ + c, ‖u' j x‖ ^ 2) :=
    occupation_tail (P := P) (fun k ↦ (((k : ℝ) + 1) * π) ^ 2) he (by positivity) ν hν0 hν1
      (fun j k ↦ ℓ * (2 * ‖cosCoeff (fun y ↦ u j (ℓ * y + c)) (k + 1)‖ ^ 2))
      (fun _ _ ↦ mul_nonneg hℓ.le (by positivity)) hB
      (fun j ↦ ℓ * ‖cosCoeff (fun y ↦ u j (ℓ * y + c)) 0‖ ^ 2)
      (fun _ ↦ mul_nonneg hℓ.le (sq_nonneg _)) hB0 (fun j ↦ ∫ x in c..ℓ + c, ‖u j x‖ ^ 2)
      (fun j ↦ ℓ ^ 2 * ∫ x in c..ℓ + c, ‖u' j x‖ ^ 2)
      (fun j ↦ window_tail hS (hu j) (hd j) (hi j) (hi2 j) hℓ c P)
  have e1 : ∑ k ∈ Finset.range P, (((k : ℝ) + 1) * π) ^ 2
      = π ^ 2 * ∑ k ∈ Finset.range P, ((k : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have e2 : ∑ j, ν j * (ℓ ^ 2 * ∫ x in c..ℓ + c, ‖u' j x‖ ^ 2)
      = ℓ ^ 2 * ∑ j, ν j * ∫ x in c..ℓ + c, ‖u' j x‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e1, e2] at ht
  linarith

theorem sum_succ_sq (P : ℕ) :
    ∑ k ∈ Finset.range P, ((k : ℝ) + 1) ^ 2 = (P : ℝ) * (P + 1) * (2 * P + 1) / 6 := by
  induction P with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The Neumann sea at the filling `P + 1 = ⌊m⌋` dominates the cubic:
`m³/3 - m²/2 + m/6 ≤ ∑_{k < P} (k+1)² + (P+1)² (m - (P+1))` for `m ≥ 1`, since the difference is
`(m - Q)(Q + 1 - m)(m + 2Q - 1/2)/3` with `Q = P + 1`. -/
theorem cubic_le_tail {m : ℝ} (hm : 1 ≤ m) :
    m ^ 3 / 3 - m ^ 2 / 2 + m / 6
      ≤ (∑ k ∈ Finset.range ⌊m - 1⌋₊, ((k : ℝ) + 1) ^ 2)
        + ((⌊m - 1⌋₊ : ℝ) + 1) ^ 2 * (m - ((⌊m - 1⌋₊ : ℝ) + 1)) := by
  have h1 : (⌊m - 1⌋₊ : ℝ) ≤ m - 1 := Nat.floor_le (by linarith)
  have h2 : m - 1 < ⌊m - 1⌋₊ + 1 := Nat.lt_floor_add_one (m - 1)
  have h0 : (0 : ℝ) ≤ ⌊m - 1⌋₊ := Nat.cast_nonneg _
  rw [sum_succ_sq]
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ m - (⌊m - 1⌋₊ + 1))
    (by linarith : (0 : ℝ) ≤ ⌊m - 1⌋₊ + 2 - m))
    (by linarith : (0 : ℝ) ≤ m + 2 * ⌊m - 1⌋₊ + 3 / 2)]

theorem cubic_nonneg {m : ℝ} (hm : 1 ≤ m) : 0 ≤ m ^ 3 / 3 - m ^ 2 / 2 + m / 6 := by
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ m)
    (by linarith : (0 : ℝ) ≤ 2 * m - 1)) (by linarith : (0 : ℝ) ≤ m - 1)]

/-- One Neumann window per period: a `1`-periodic `φ`, a window `[c, ℓ + c] ⊆ [0, 1]` of mass
`m = ∫_c^{ℓ+c} φ² ≥ 1` and `K₃^cl X³ ≤ 3 N² π² (m³/3 - m²/2 + m/6)/ℓ²` give `JointLattice φ`. -/
theorem jointLattice_of_window {φ : ℝ → ℝ} (hper : Function.Periodic φ 1) {ℓ c : ℝ}
    (hℓ : 0 < ℓ) (hc : 0 ≤ c) (hc1 : ℓ + c ≤ 1) (hm : 1 ≤ ∫ x in c..ℓ + c, φ x ^ 2)
    (hnum : Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * (π ^ 2 * ((∫ x in c..ℓ + c, φ x ^ 2) ^ 3 / 3 - (∫ x in c..ℓ + c, φ x ^ 2) ^ 2 / 2
          + (∫ x in c..ℓ + c, φ x ^ 2) / 6) / ℓ ^ 2)) :
    JointLattice φ := by
  generalize hm0 : (∫ x in c..ℓ + c, φ x ^ 2) = m0 at hm hnum
  intro n hn N u u' S ν hS hu _ _ hd hi hi2 horth hν0 hν1 hρ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmass : ∀ i : ℕ, ∑ j, ν j * ∫ x in c + i..ℓ + (c + i), ‖u j x‖ ^ 2 = m0 := by
    intro i
    have e1 : ∑ j, ν j * ∫ x in c + i..ℓ + (c + i), ‖u j x‖ ^ 2
        = ∫ x in c + i..ℓ + (c + i), ∑ j, ν j * ‖u j x‖ ^ 2 := by
      rw [intervalIntegral.integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ ↦ (intervalIntegral.integral_const_mul _ _).symm
      · exact fun j _ ↦ (continuous_const.mul ((hu j).norm.pow 2)).intervalIntegrable _ _
    have hpi : ∀ x, φ (x + i) = φ x := fun x ↦ by simpa using (hper.nat_mul i) x
    have e2 := intervalIntegral.integral_comp_add_right (fun x ↦ φ x ^ 2) (i : ℝ) (a := c)
      (b := ℓ + c)
    simp only [hpi] at e2
    rw [e1, show ℓ + (c + (i : ℝ)) = ℓ + c + i by ring]
    simp only [hρ]
    rw [← e2, hm0]
  have hwin : ∀ i ∈ Finset.range n, π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6)
      ≤ ℓ ^ 2 * ∑ j, ν j * ∫ x in c + i..ℓ + (c + i), ‖u' j x‖ ^ 2 := by
    intro i hi'
    have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hi')
    have hw := neumann_window (L := (n : ℝ)) hℓ (add_nonneg hc (Nat.cast_nonneg i))
      (by linarith) u u' S ν hS hu hd hi hi2 horth hν0 hν1 ⌊m0 - 1⌋₊
    rw [hmass i] at hw
    exact le_trans (mul_le_mul_of_nonneg_left (cubic_le_tail hm) (sq_nonneg π)) hw
  have hkin : ∀ j, ∑ i ∈ Finset.range n, ∫ x in c + i..ℓ + (c + i), ‖u' j x‖ ^ 2
      ≤ ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 := by
    intro j
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (f := fun x ↦ ‖u' j x‖ ^ 2) (a := fun i : ℕ ↦ (i : ℝ)) (n := n) fun _ _ ↦ hi2 j _ _
    simp only [Nat.cast_zero] at hadj
    rw [← hadj]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith)
      (by push_cast; linarith) (ae_of_all _ fun x ↦ sq_nonneg _) (hi2 j _ _)
  have hT : (n : ℝ) * (π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6))
      ≤ ℓ ^ 2 * ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 := by
    calc (n : ℝ) * (π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6))
        = ∑ _i ∈ Finset.range n, π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range n, ℓ ^ 2 * ∑ j, ν j * ∫ x in c + i..ℓ + (c + i), ‖u' j x‖ ^ 2 :=
          Finset.sum_le_sum hwin
      _ = ℓ ^ 2 * ∑ j, ν j * ∑ i ∈ Finset.range n, ∫ x in c + i..ℓ + (c + i), ‖u' j x‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ ℓ ^ 2 * ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hkin j) (hν0 j)) (sq_nonneg ℓ)
  have htw : 0 ≤ π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ j, ν j :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hν0 j)
  have h1 : π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6) / ℓ ^ 2
      ≤ ((∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
        + π ^ 2 / (3 * (n : ℝ) ^ 2) * ∑ j, ν j) / n := by
    rw [div_le_div_iff₀ (pow_pos hℓ 2) hnR]
    nlinarith [mul_nonneg (sq_nonneg ℓ) htw]
  calc Kcl3 * (∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3
      ≤ 3 * (∫ x in (0 : ℝ)..1, φ x ^ 2) ^ 2
        * (π ^ 2 * (m0 ^ 3 / 3 - m0 ^ 2 / 2 + m0 / 6) / ℓ ^ 2) := hnum
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The mass of the window `[α, 1 - α]` of the trapezoid profile for `α ≤ a`:
`∫_α^{1-α} φ_{A,a}² = A ((1 - 2a) + 2 (a³ - α³)/(3a²))`. -/
theorem trapPhi_window_mass {A a α : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha2 : a ≤ 1 / 2)
    (hα : 0 ≤ α) (hαa : α ≤ a) :
    ∫ x in α..1 - α, trapPhi A a x ^ 2
      = A * ((1 - 2 * a) + 2 * (a ^ 3 - α ^ 3) / (3 * a ^ 2)) := by
  have ha0 : a ≠ 0 := ha.ne'
  have e : ∫ x in α..1 - α, trapPhi A a x ^ 2
      = ∫ x in α..1 - α, A * trapProfile a x ^ 2 := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le (by linarith)] at hy
    exact trapPhi_sq_of_mem hA ha ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hc : Continuous fun t ↦ A * trapProfile a t ^ 2 :=
    continuous_const.mul ((trapProfile_continuous a).pow 2)
  have ii : ∀ s t : ℝ, IntervalIntegrable (fun t ↦ A * trapProfile a t ^ 2) volume s t :=
    fun s t ↦ hc.intervalIntegrable s t
  have hramp : ∫ t in α..a, A / a ^ 2 * t ^ 2 = A / a ^ 2 * ((a ^ 3 - α ^ 3) / 3) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hleft : ∫ t in α..a, A * trapProfile a t ^ 2 = A / a ^ 2 * ((a ^ 3 - α ^ 3) / 3) := by
    rw [← hramp]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hαa] at ht
    simp only [trapProfile_left (t := t) ha ha2 ⟨by linarith [ht.1], ht.2⟩]
    ring
  have hmid : ∫ t in a..1 - a, A * trapProfile a t ^ 2 = (1 - 2 * a) * A := by
    have e1 : ∫ t in a..1 - a, A * trapProfile a t ^ 2 = ∫ _ in a..1 - a, A := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [trapProfile_mid (t := t) ha ht]
      ring
    rw [e1, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hright : ∫ t in 1 - a..1 - α, A * trapProfile a t ^ 2
      = A / a ^ 2 * ((a ^ 3 - α ^ 3) / 3) := by
    have e1 : ∫ t in 1 - a..1 - α, A * trapProfile a t ^ 2
        = ∫ t in 1 - a..1 - α, (fun s ↦ A / a ^ 2 * s ^ 2) (1 - t) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith)] at ht
      simp only [trapProfile_right (t := t) ha ha2 ⟨ht.1, by linarith [ht.2]⟩]
      ring
    rw [e1, intervalIntegral.integral_comp_sub_left (fun s ↦ A / a ^ 2 * s ^ 2) 1,
      sub_sub_cancel, sub_sub_cancel, hramp]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (ii α a) (ii a (1 - a))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (ii α (1 - a))
    (ii (1 - a) (1 - α))
  rw [e, ← h2, ← h1, hleft, hmid, hright]
  field_simp
  ring

/-- The tail of the height line: `JointLattice φ_{A, 3/26}` for every `A ≥ 20`, by one Neumann
window `[1/11, 10/11]` per period of mass `κA`, `κ = 377731/467181`, with `K₃^cl < 91157/10000`
and `π² ≥ 98696/10000`; the final inequality is `A³ Q(A) ≥ 0` with
`Q(A) = c₂ (A - 20)² + (40c₂ - c₁)(A - 20) + Q(20)` and positive coefficients. -/
theorem jointLattice_heightTail {A : ℝ} (hA : 20 ≤ A) : JointLattice (trapPhi A (3 / 26)) := by
  have hA0 : 0 ≤ A := by linarith
  have ha : (0 : ℝ) < 3 / 26 := by norm_num
  have ha2 : (3 / 26 : ℝ) ≤ 1 / 2 := by norm_num
  have hmass : ∫ x in (1 / 11 : ℝ)..9 / 11 + 1 / 11, trapPhi A (3 / 26) x ^ 2
      = A * (377731 / 467181) := by
    rw [show (9 / 11 : ℝ) + 1 / 11 = 1 - 1 / 11 by norm_num,
      trapPhi_window_mass (α := 1 / 11) hA0 ha ha2 (by norm_num) (by norm_num)]
    ring
  have hm1 : (1 : ℝ) ≤ A * (377731 / 467181) :=
    calc (1 : ℝ) ≤ 20 * (377731 / 467181) := by norm_num
      _ ≤ A * (377731 / 467181) := mul_le_mul_of_nonneg_right hA (by norm_num)
  refine jointLattice_of_window (trapPhi_periodic A (3 / 26)) (ℓ := 9 / 11) (c := 1 / 11)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · rw [hmass]
    exact hm1
  · rw [hmass, trapPhi_sq_integral hA0 ha ha2, trapPhi_rpow_integral hA0 ha ha2, mul_pow,
      rpow_five_thirds_pow_three hA0,
      show (1 - 20 * (3 / 26 : ℝ) / 13) = 139 / 169 by norm_num,
      show (1 - 4 * (3 / 26 : ℝ) / 3) = 11 / 13 by norm_num]
    have hK := Kcl3_lt_sharp
    have hpi : (98696 / 10000 : ℝ) ≤ π ^ 2 := by
      have h : (3141592 / 1000000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d6
      nlinarith [h, Real.pi_pos]
    have hG := cubic_nonneg hm1
    have hQ : 0 ≤ (6289808934310426131209 / 12393667795772976570000 : ℝ) * A ^ 2
        - 10415691710353 / 1006244167500 * A + 303317993 / 71077500 := by
      have h20 : 0 ≤ A - 20 := by linarith
      calc (0 : ℝ) ≤ (6289808934310426131209 / 12393667795772976570000 : ℝ) * (A - 20) ^ 2
            + (40 * (6289808934310426131209 / 12393667795772976570000 : ℝ)
              - 10415691710353 / 1006244167500) * (A - 20)
            + (400 * (6289808934310426131209 / 12393667795772976570000 : ℝ)
              - 20 * (10415691710353 / 1006244167500) + 303317993 / 71077500) :=
            add_nonneg (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
              (mul_nonneg (by norm_num) h20)) (by norm_num)
        _ = _ := by ring
    calc Kcl3 * (A ^ 5 * (139 / 169) ^ 3)
        ≤ 91157 / 10000 * (A ^ 5 * (139 / 169) ^ 3) :=
          mul_le_mul_of_nonneg_right hK.le (mul_nonneg (pow_nonneg hA0 5) (by norm_num))
      _ ≤ 91157 / 10000 * (A ^ 5 * (139 / 169) ^ 3)
            + A ^ 3 * ((6289808934310426131209 / 12393667795772976570000 : ℝ) * A ^ 2
              - 10415691710353 / 1006244167500 * A + 303317993 / 71077500) :=
          le_add_of_nonneg_right (mul_nonneg (pow_nonneg hA0 3) hQ)
      _ = 3 * (A * (11 / 13)) ^ 2 * (98696 / 10000 * ((A * (377731 / 467181)) ^ 3 / 3
            - (A * (377731 / 467181)) ^ 2 / 2 + A * (377731 / 467181) / 6) / (9 / 11) ^ 2) := by
          ring
      _ ≤ 3 * (A * (11 / 13)) ^ 2 * (π ^ 2 * ((A * (377731 / 467181)) ^ 3 / 3
            - (A * (377731 / 467181)) ^ 2 / 2 + A * (377731 / 467181) / 6) / (9 / 11) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpi hG) (by positivity)) (by positivity)

end LiebThirringSum
