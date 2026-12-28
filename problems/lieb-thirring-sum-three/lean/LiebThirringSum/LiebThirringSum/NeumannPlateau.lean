import LiebThirringSum.PauliPinched
import LiebThirringSum.LocalizedBathtub

/-!
# The Neumann law with one free mode on an interval

Cut the line at the ends of an interval `I = [a, b]` of length `l`: the kinetic form
`∫ |u'|²` is additive over the pieces, so the cut costs nothing, and on `I` the Neumann
inequality holds away from the constants. Bessel's inequality for the unit vector
`l^{-1/2} 1_I` lets the constant mode of `I` hold at most one particle of a family
`γ = ∑_j ν_j |u_j⟩⟨u_j|` with `0 ≤ ν_j ≤ 1` and `u_j` orthonormal. Hence

`∑_j ν_j ∫_I |u_j'|² ≥ 2 α (∫_I ρ - 1)` for `0 < α`, `α l² < 4`, `ρ = ∑_j ν_j |u_j|²`.

The functions are continuous with a derivative off a countable set, so the law applies to
families whose density has corners.

* `bessel_indicator`: `∑_j ‖∫ₐᵇ u_j‖² ≤ b - a` for a family orthonormal on `[s, s + L] ⊇ [a, b]`;
* `neumann_mean_real`: `2 α (∫ₐᵇ p² - (∫ₐᵇ p)²/(b - a)) ≤ ∫ₐᵇ p'²`, through the primitive
  `F = ∫ₐˣ (p - mean)`, which vanishes at both ends, the Dirichlet inequality
  `dirichlet_parabola` for `F`, and `∫ (p - mean)² = -∫ F p'`;
* `neumann_mean`: the same for complex `u`, by the real and imaginary parts;
* `plateau_kinetic`: the law above.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- Bessel's inequality for the indicator of an interval: for a family orthonormal in
`L²(s, s + L)` and `[a, b] ⊆ [s, s + L]`, `∑_j ‖∫ₐᵇ u_j‖² ≤ b - a`. -/
theorem bessel_indicator {s L : ℝ} {N : ℕ} (u : Fin N → ℝ → ℂ) (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in s..s + L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    {a b : ℝ} (hab : a ≤ b) (hsa : s ≤ a) (hbs : b ≤ s + L) :
    ∑ j, ‖∫ x in a..b, u j x‖ ^ 2 ≤ b - a := by
  have hsL : s ≤ s + L := hsa.trans (hab.trans hbs)
  have hinner : ∀ (φ ψ : ℝ → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ),
      inner ℂ ((memLp_two_Ioc hφ s (s + L)).toLp φ) ((memLp_two_Ioc hψ s (s + L)).toLp ψ)
        = ∫ x in s..s + L, starRingEnd ℂ (φ x) * ψ x := by
    intro φ ψ hφ hψ
    rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hsL]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_Ioc hφ s (s + L)).coeFn_toLp,
      (memLp_two_Ioc hψ s (s + L)).coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply']
  have horthU : Orthonormal ℂ (fun j ↦ (memLp_two_Ioc (hu j) s (s + L)).toLp (u j)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [hinner _ _ (hu i) (hu j), horth i j]
  have hsub : Ioc a b ⊆ Ioc s (s + L) := Ioc_subset_Ioc hsa hbs
  have hvol : (volume.restrict (Ioc s (s + L))) (Ioc a b) = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc]
  have hfin : (volume.restrict (Ioc s (s + L))) (Ioc a b) ≠ ⊤ := by
    rw [hvol]
    exact ENNReal.ofReal_ne_top
  have hgi : ∀ j, inner ℂ (indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℂ))
      ((memLp_two_Ioc (hu j) s (s + L)).toLp (u j)) = ∫ x in a..b, u j x := by
    intro j
    rw [L2.inner_indicatorConstLp_one,
      integral_congr_ae (ae_restrict_of_ae (memLp_two_Ioc (hu j) s (s + L)).coeFn_toLp),
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
      intervalIntegral.integral_of_le hab]
  have hgn : ‖indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℂ)‖ ^ 2 = b - a := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, measureReal_def, hvol,
      ENNReal.toReal_ofReal (sub_nonneg.2 hab), norm_one, one_mul, ← Real.rpow_natCast,
      ← Real.rpow_mul (sub_nonneg.2 hab)]
    norm_num
  have hb := horthU.sum_inner_products_le (s := Finset.univ)
    (indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℂ))
  calc ∑ j, ‖∫ x in a..b, u j x‖ ^ 2
      = ∑ j, ‖inner ℂ ((fun j ↦ (memLp_two_Ioc (hu j) s (s + L)).toLp (u j)) j)
          (indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℂ))‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_inner_symm, hgi j]
    _ ≤ ‖indicatorConstLp 2 measurableSet_Ioc hfin (1 : ℂ)‖ ^ 2 := hb
    _ = b - a := hgn


/-- The Neumann inequality on an interval: for a continuous real `p` with derivative `p'` off
a countable set, `0 < α` and `α (b - a)² < 4`,
`2 α (∫ₐᵇ p² - (∫ₐᵇ p)²/(b - a)) ≤ ∫ₐᵇ p'²`. -/
theorem neumann_mean_real {p p' : ℝ → ℝ} (hp : Continuous p) {S : Set ℝ} (hS : S.Countable)
    (hd : ∀ x ∉ S, HasDerivAt p (p' x) x) {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαL : α * (b - a) ^ 2 < 4) (hi : IntervalIntegrable p' volume a b)
    (hi2 : IntervalIntegrable (fun x ↦ p' x ^ 2) volume a b) :
    2 * α * ((∫ x in a..b, p x ^ 2) - (∫ x in a..b, p x) ^ 2 / (b - a))
      ≤ ∫ x in a..b, p' x ^ 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  set c : ℝ := (∫ x in a..b, p x) / (b - a) with hc
  have hq : Continuous fun x ↦ p x - c := hp.sub continuous_const
  set F : ℝ → ℝ := fun x ↦ ∫ t in a..x, (p t - c) with hF
  have hFd : ∀ x, HasDerivAt F (p x - c) x := fun x ↦
    (hq.integral_hasStrictDerivAt a x).hasDerivAt
  have hFderiv : deriv F = fun x ↦ p x - c := funext fun x ↦ (hFd x).deriv
  have hFc : ContDiff ℝ 1 F := by
    rw [contDiff_one_iff_deriv, hFderiv]
    exact ⟨fun x ↦ (hFd x).differentiableAt, hq⟩
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hFb : F b = 0 := by
    simp only [hF]
    rw [intervalIntegral.integral_sub (hp.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hc]
    field_simp
    ring
  have hD := dirichlet_parabola hFc hab.le hFa hFb hα.le hαL
  rw [hFderiv] at hD
  have iq2 : IntervalIntegrable (fun x ↦ (p x - c) ^ 2) volume a b :=
    (hq.pow 2).intervalIntegrable _ _
  have iFp : IntervalIntegrable (fun x ↦ F x * p' x) volume a b :=
    hi.continuousOn_mul hFc.continuous.continuousOn
  have iF2 : IntervalIntegrable (fun x ↦ F x ^ 2) volume a b :=
    (hFc.continuous.pow 2).intervalIntegrable _ _
  have hG : ∫ x in a..b, ((p x - c) ^ 2 + F x * p' x) = F b * (p b - c) - F a * (p a - c) := by
    refine integral_eq_of_hasDerivAt_off_countable_of_le (fun x ↦ F x * (p x - c)) _ hab.le hS
      (hFc.continuous.mul hq).continuousOn (fun x hx ↦ ?_) (iq2.add iFp)
    exact ((hFd x).mul ((hd x hx.2).sub_const c)).congr_deriv (by ring)
  rw [hFa, hFb, zero_mul, zero_mul, sub_zero, intervalIntegral.integral_add iq2 iFp] at hG
  have hsq : 0 ≤ ∫ x in a..b, (α * F x ^ 2 + F x * p' x + p' x ^ 2 / (4 * α)) := by
    refine intervalIntegral.integral_nonneg hab.le fun x _ ↦ ?_
    have h4 : 0 < 4 * α := by positivity
    have e : α * F x ^ 2 + F x * p' x + p' x ^ 2 / (4 * α)
        = (2 * α * F x + p' x) ^ 2 / (4 * α) := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (sq_nonneg _) h4.le
  rw [intervalIntegral.integral_add ((iF2.const_mul α).add iFp) (hi2.div_const (4 * α)),
    intervalIntegral.integral_add (iF2.const_mul α) iFp, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div] at hsq
  have hmean : ∫ x in a..b, (p x - c) ^ 2
      = (∫ x in a..b, p x ^ 2) - (∫ x in a..b, p x) ^ 2 / (b - a) := by
    have e : ∀ x, (p x - c) ^ 2 = p x ^ 2 - 2 * c * p x + c ^ 2 := fun x ↦ by ring
    have i1 : IntervalIntegrable (fun x ↦ p x ^ 2) volume a b :=
      ((hp.pow 2 : Continuous fun x ↦ p x ^ 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x ↦ 2 * c * p x) volume a b :=
      ((continuous_const.mul hp : Continuous fun x ↦ 2 * c * p x)).intervalIntegrable _ _
    have i12 : IntervalIntegrable (fun x ↦ p x ^ 2 - 2 * c * p x) volume a b := i1.sub i2
    simp only [e]
    rw [intervalIntegral.integral_add (f := fun x ↦ p x ^ 2 - 2 * c * p x)
      (g := fun _ ↦ c ^ 2) i12 intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun x ↦ p x ^ 2) (g := fun x ↦ 2 * c * p x) i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hc]
    field_simp
    ring
  have h4 : 0 < 4 * α := by positivity
  have key : 2 * α * ∫ x in a..b, (p x - c) ^ 2 ≤ ∫ x in a..b, p' x ^ 2 := by
    have h5 : (∫ x in a..b, p' x ^ 2) / (4 * α) * (4 * α) = ∫ x in a..b, p' x ^ 2 := by
      field_simp
    nlinarith
  rw [hmean] at key
  exact key

/-- The Neumann inequality for a complex `u`, by its real and imaginary parts:
`2 α (∫ₐᵇ ‖u‖² - ‖∫ₐᵇ u‖²/(b - a)) ≤ ∫ₐᵇ ‖u'‖²`. -/
theorem neumann_mean {u u' : ℝ → ℂ} (hu : Continuous u) {S : Set ℝ} (hS : S.Countable)
    (hd : ∀ x ∉ S, HasDerivAt u (u' x) x) {a b α : ℝ} (hab : a < b) (hα : 0 < α)
    (hαL : α * (b - a) ^ 2 < 4) (hi : IntervalIntegrable u' volume a b)
    (hi2 : IntervalIntegrable (fun x ↦ ‖u' x‖ ^ 2) volume a b) :
    2 * α * ((∫ x in a..b, ‖u x‖ ^ 2) - ‖∫ x in a..b, u x‖ ^ 2 / (b - a))
      ≤ ∫ x in a..b, ‖u' x‖ ^ 2 := by
  have hn : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hre : ∀ x ∉ S, HasDerivAt (fun y ↦ (u y).re) ((u' x).re) x := fun x hx ↦ by
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)
  have him : ∀ x ∉ S, HasDerivAt (fun y ↦ (u y).im) ((u' x).im) x := fun x hx ↦ by
    simpa [Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hd x hx)
  have ire : IntervalIntegrable (fun x ↦ (u' x).re) volume a b := by
    have h : IntervalIntegrable (fun x ↦ Complex.reCLM (u' x)) volume a b :=
      ⟨Complex.reCLM.integrable_comp hi.1, Complex.reCLM.integrable_comp hi.2⟩
    simpa using h
  have iim : IntervalIntegrable (fun x ↦ (u' x).im) volume a b := by
    have h : IntervalIntegrable (fun x ↦ Complex.imCLM (u' x)) volume a b :=
      ⟨Complex.imCLM.integrable_comp hi.1, Complex.imCLM.integrable_comp hi.2⟩
    simpa using h
  have ire2 : IntervalIntegrable (fun x ↦ (u' x).re ^ 2) volume a b := by
    have hm : AEStronglyMeasurable (fun x ↦ (u' x).re ^ 2) (volume.restrict (Set.uIoc a b)) := by
      rw [Set.uIoc_of_le hab.le]
      exact (Complex.continuous_re.comp_aestronglyMeasurable hi.aestronglyMeasurable).pow 2
    refine hi2.mono_fun hm (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [norm_pow, Real.norm_eq_abs, sq_abs, abs_norm]
    nlinarith [hn (u' x), sq_nonneg (u' x).im]
  have iim2 : IntervalIntegrable (fun x ↦ (u' x).im ^ 2) volume a b := by
    have hm : AEStronglyMeasurable (fun x ↦ (u' x).im ^ 2) (volume.restrict (Set.uIoc a b)) := by
      rw [Set.uIoc_of_le hab.le]
      exact (Complex.continuous_im.comp_aestronglyMeasurable hi.aestronglyMeasurable).pow 2
    refine hi2.mono_fun hm (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [norm_pow, Real.norm_eq_abs, sq_abs, abs_norm]
    nlinarith [hn (u' x), sq_nonneg (u' x).re]
  have h1 := neumann_mean_real (Complex.continuous_re.comp hu) hS hre hab hα hαL ire ire2
  have h2 := neumann_mean_real (Complex.continuous_im.comp hu) hS him hab hα hαL iim iim2
  have cre : Continuous fun x ↦ (u x).re := Complex.continuous_re.comp hu
  have cim : Continuous fun x ↦ (u x).im := Complex.continuous_im.comp hu
  have eu : ∫ x in a..b, ‖u x‖ ^ 2 = (∫ x in a..b, (u x).re ^ 2) + ∫ x in a..b, (u x).im ^ 2 := by
    simp only [hn]
    exact intervalIntegral.integral_add ((cre.pow 2).intervalIntegrable _ _)
      ((cim.pow 2).intervalIntegrable _ _)
  have eu' : ∫ x in a..b, ‖u' x‖ ^ 2
      = (∫ x in a..b, (u' x).re ^ 2) + ∫ x in a..b, (u' x).im ^ 2 := by
    simp only [hn]
    exact intervalIntegral.integral_add ire2 iim2
  have hIre : ∫ x in a..b, (u x).re = (∫ x in a..b, u x).re := by
    simpa using Complex.reCLM.intervalIntegral_comp_comm (hu.intervalIntegrable a b)
  have hIim : ∫ x in a..b, (u x).im = (∫ x in a..b, u x).im := by
    simpa using Complex.imCLM.intervalIntegral_comp_comm (hu.intervalIntegrable a b)
  rw [eu, eu', hn (∫ x in a..b, u x), ← hIre, ← hIim]
  have hba : 0 < b - a := sub_pos.2 hab
  have e : 2 * α * ((∫ x in a..b, (u x).re ^ 2) + (∫ x in a..b, (u x).im ^ 2)
      - ((∫ x in a..b, (u x).re) ^ 2 + (∫ x in a..b, (u x).im) ^ 2) / (b - a))
      = 2 * α * ((∫ x in a..b, (u x).re ^ 2) - (∫ x in a..b, (u x).re) ^ 2 / (b - a))
        + 2 * α * ((∫ x in a..b, (u x).im ^ 2) - (∫ x in a..b, (u x).im) ^ 2 / (b - a)) := by
    ring
  rw [e]
  exact add_le_add h1 h2

/-- The Neumann law with one free mode: for a family orthonormal on `[s, s + L]` with
occupations `0 ≤ ν_j ≤ 1`, an interval `[a, b] ⊆ [s, s + L]`, `0 < α` and `α (b - a)² < 4`,
`2 α (∫ₐᵇ ρ - 1) ≤ ∑_j ν_j ∫ₐᵇ ‖u_j'‖²`. -/
theorem plateau_kinetic {s L : ℝ} {N : ℕ} (u u' : Fin N → ℝ → ℂ) (hu : ∀ j, Continuous (u j))
    {S : Set ℝ} (hS : S.Countable) (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (horth : ∀ i j, ∫ x in s..s + L, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (ν : Fin N → ℝ) (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) {a b α : ℝ} (hab : a < b)
    (hsa : s ≤ a) (hbs : b ≤ s + L) (hα : 0 < α) (hαL : α * (b - a) ^ 2 < 4)
    (hi : ∀ j, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b) :
    2 * α * ((∫ x in a..b, ∑ j, ν j * ‖u j x‖ ^ 2) - 1)
      ≤ ∑ j, ν j * ∫ x in a..b, ‖u' j x‖ ^ 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hB := bessel_indicator u hu horth hab.le hsa hbs
  have hρ : ∫ x in a..b, ∑ j, ν j * ‖u j x‖ ^ 2 = ∑ j, ν j * ∫ x in a..b, ‖u j x‖ ^ 2 := by
    rw [intervalIntegral.integral_finsetSum (f := fun j x ↦ ν j * ‖u j x‖ ^ 2) fun j _ ↦
      ((continuous_const.mul ((hu j).norm.pow 2) :
        Continuous fun x ↦ ν j * ‖u j x‖ ^ 2)).intervalIntegrable _ _]
    exact Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _
  have hνB : ∑ j, ν j * (‖∫ x in a..b, u j x‖ ^ 2 / (b - a)) ≤ 1 := by
    calc ∑ j, ν j * (‖∫ x in a..b, u j x‖ ^ 2 / (b - a))
        ≤ ∑ j, ‖∫ x in a..b, u j x‖ ^ 2 / (b - a) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_left (by positivity) (hν1 j)
      _ = (∑ j, ‖∫ x in a..b, u j x‖ ^ 2) / (b - a) := by rw [Finset.sum_div]
      _ ≤ 1 := by rw [div_le_one hba]; exact hB
  have h1 : ∑ j, ν j * (2 * α * ((∫ x in a..b, ‖u j x‖ ^ 2)
      - ‖∫ x in a..b, u j x‖ ^ 2 / (b - a))) ≤ ∑ j, ν j * ∫ x in a..b, ‖u' j x‖ ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (neumann_mean (hu j) hS (hd j) hab hα hαL (hi j) (hi2 j)) (hν0 j)
  have e : ∀ j, ν j * (2 * α * ((∫ x in a..b, ‖u j x‖ ^ 2)
      - ‖∫ x in a..b, u j x‖ ^ 2 / (b - a)))
      = 2 * α * (ν j * ∫ x in a..b, ‖u j x‖ ^ 2)
        - 2 * α * (ν j * (‖∫ x in a..b, u j x‖ ^ 2 / (b - a))) := fun j ↦ by ring
  rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum] at h1
  rw [hρ]
  have h2 := mul_le_mul_of_nonneg_left hνB (by positivity : (0 : ℝ) ≤ 2 * α)
  linarith

end LiebThirringSum
