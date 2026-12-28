import LiebThirringSum.UnitWellState

set_option autoImplicit false

/-!
# Weak eigen-identity and mass of the bound states of the unit well

For `t > 0`, `1 ≤ n ≤ wellCount t`, the bound state `ψ = unitWellState t n` of
`-d²/dx² - t 1_[0,1]` at the energy `-d`, `d = wellDepth t n`, satisfies, for every real Banach
space `E` and every `f : ℝ → E` differentiable on the line with `f, f' ∈ L²`,
`∫ ψ' • f' - t • ∫_0^1 ψ • f = -(d • ∫ ψ • f)`; at `E = ℂ` this is the weak form of
`-ψ'' - t 1_[0,1] ψ = -d ψ` against complex test functions. The mass is
`∫ ψ ^ 2 = 1 / 2 + 1 / √d`, and states of distinct levels are orthogonal.

* `memLp_two_of_well_bounds`: square integrability from the three-piece exponential envelope;
* `memLp_unitWellState`, `memLp_unitWellStateDeriv`, `memLp_unitWellStateSecond`: `ψ`, `ψ'` and
  `ψ'' = (d - t 1_[0,1]) ψ` are in `L²`;
* `integral_eq_Iic_add_interval_add_Ioi`: `∫_ℝ = ∫_{x ≤ 0} + ∫_0^1 + ∫_{x > 1}`;
* `integral_second_smul_add_eq_zero`: `∫ (u'' • f + u' • f') = 0` when `u'` is differentiable off
  `{0, 1}` and continuous on the three closed pieces;
* `unitWellState_weak_identity`: the weak eigen-identity;
* `integral_unitWellState_sq`: the mass `1 / 2 + 1 / √d`;
* `integral_unitWellState_mul_eq_zero`: `∫ ψ_n ψ_m = 0` for `n ≠ m`.
-/

open Real Set Filter Topology MeasureTheory

namespace LiebThirringSum

/-- A measurable `g` with `|g x| ≤ C e^{κ x}` on `x ≤ 0`, `|g x| ≤ C` on `(0, 1]` and
`|g x| ≤ C e^{-κ (x - 1)}` on `x > 1`, `κ > 0`, is square integrable. -/
theorem memLp_two_of_well_bounds {g : ℝ → ℝ} {C κ : ℝ} (hκ : 0 < κ)
    (hg : AEStronglyMeasurable g volume) (h0 : ∀ x, x ≤ 0 → |g x| ≤ C * exp (κ * x))
    (h1 : ∀ x ∈ Ioc (0 : ℝ) 1, |g x| ≤ C)
    (h2 : ∀ x, 1 < x → |g x| ≤ C * exp (-(κ * (x - 1)))) :
    MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq hg]
  have hm : AEStronglyMeasurable (fun x ↦ g x ^ 2) volume := hg.pow 2
  have sq_le : ∀ {a b : ℝ}, |a| ≤ b → ‖a ^ 2‖ ≤ b ^ 2 := fun {a b} h ↦ by
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg a) h 2
  have hL : IntegrableOn (fun x ↦ g x ^ 2) (Iic 0) := by
    have hi : IntegrableOn (fun x ↦ C ^ 2 * exp ((2 * κ) * x)) (Iic 0) :=
      (integrableOn_exp_mul_Iic (by linarith) 0).const_mul _
    refine hi.mono' hm.restrict (ae_restrict_of_forall_mem measurableSet_Iic fun x hx ↦ ?_)
    have e : (C * exp (κ * x)) ^ 2 = C ^ 2 * exp ((2 * κ) * x) := by
      rw [mul_pow, sq (exp _), ← exp_add]
      ring_nf
    exact e ▸ sq_le (h0 x hx)
  have hM : IntegrableOn (fun x ↦ g x ^ 2) (Ioc 0 1) := by
    have hi : IntegrableOn (fun _ : ℝ ↦ C ^ 2) (Ioc 0 1) := integrableOn_const measure_Ioc_lt_top.ne
    exact hi.mono' hm.restrict
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ sq_le (h1 x hx))
  have hT : IntegrableOn (fun x ↦ g x ^ 2) (Ioi 1) := by
    have hi : IntegrableOn (fun x ↦ C ^ 2 * exp (2 * κ) * exp ((-(2 * κ)) * x)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul _
    refine hi.mono' hm.restrict (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    have e : (C * exp (-(κ * (x - 1)))) ^ 2 =
        C ^ 2 * exp (2 * κ) * exp ((-(2 * κ)) * x) := by
      rw [mul_pow, mul_assoc, ← exp_add, sq (exp _), ← exp_add]
      ring_nf
    exact e ▸ sq_le (h2 x hx)
  have hR : IntegrableOn (fun x ↦ g x ^ 2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact hM.union hT
  have h := hL.union hR
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- `0 < √(d_n(t))`. -/
theorem sqrt_wellDepth_pos {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    0 < √(wellDepth t n) :=
  sqrt_pos.2 (wellDepth_pos ht hn hN)

/-- The bound state is continuous. -/
theorem continuous_unitWellState {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) : Continuous (unitWellState t n) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_unitWellState ht hn hN x).continuousAt

/-- The bound state is square integrable. -/
theorem memLp_unitWellState {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    MemLp (unitWellState t n) 2 volume := by
  refine memLp_two_of_well_bounds (C := 1) (sqrt_wellDepth_pos ht hn hN)
    (continuous_unitWellState ht hn hN).aestronglyMeasurable (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · rw [one_mul]
    exact abs_wellProfile_le_of_nonpos hx
  · rw [unitWellState, wellProfile, if_neg (not_le.2 hx.1), if_pos hx.2]
    exact abs_sin_le_one _
  · rw [one_mul]
    exact abs_wellProfile_le_of_one_le hx.le

/-- The derivative of the bound state is square integrable. -/
theorem memLp_unitWellStateDeriv {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) : MemLp (unitWellStateDeriv t n) 2 volume := by
  have hκ := sqrt_wellDepth_pos ht hn hN
  have hd : unitWellStateDeriv t n = deriv (unitWellState t n) :=
    funext fun x ↦ (hasDerivAt_unitWellState ht hn hN x).deriv.symm
  refine memLp_two_of_well_bounds (C := √(wellDepth t n) + |wellRoot t n|) hκ
    (hd ▸ (measurable_deriv _).aestronglyMeasurable) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_)
  · have h : |unitWellState t n x| ≤ exp (√(wellDepth t n) * x) :=
      abs_wellProfile_le_of_nonpos hx
    rw [unitWellStateDeriv_of_nonpos t n hx, abs_mul, abs_of_pos hκ]
    nlinarith [mul_le_mul_of_nonneg_left h hκ.le, abs_nonneg (wellRoot t n),
      exp_pos (√(wellDepth t n) * x), mul_nonneg (abs_nonneg (wellRoot t n))
        (exp_pos (√(wellDepth t n) * x)).le]
  · rw [unitWellStateDeriv, wellProfileDeriv, if_neg (not_le.2 hx.1), if_pos hx.2, abs_mul]
    nlinarith [abs_cos_le_one (wellRoot t n * x + wellAngle t n), abs_nonneg (wellRoot t n),
      mul_le_mul_of_nonneg_left (abs_cos_le_one (wellRoot t n * x + wellAngle t n))
        (abs_nonneg (wellRoot t n))]
  · have h : |unitWellState t n x| ≤ exp (-(√(wellDepth t n) * (x - 1))) :=
      abs_wellProfile_le_of_one_le hx.le
    rw [unitWellStateDeriv_of_one_le ht hn hN hx.le, abs_neg, abs_mul, abs_of_pos hκ]
    nlinarith [mul_le_mul_of_nonneg_left h hκ.le, abs_nonneg (wellRoot t n),
      mul_nonneg (abs_nonneg (wellRoot t n)) (exp_pos (-(√(wellDepth t n) * (x - 1)))).le]

/-- The second derivative of the bound state, `(d_n(t) - t 1_[0,1]) ψ`. -/
noncomputable def unitWellStateSecond (t : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (wellDepth t n - (Icc (0 : ℝ) 1).indicator (fun _ ↦ t) x) * unitWellState t n x

/-- The second derivative of the bound state is square integrable. -/
theorem memLp_unitWellStateSecond {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) : MemLp (unitWellStateSecond t n) 2 volume := by
  have hd := wellDepth_pos ht hn hN
  refine ((memLp_unitWellState ht hn hN).const_mul (wellDepth t n + t)).of_le ?_ ?_
  · exact ((measurable_const.sub (measurable_const.indicator measurableSet_Icc)).mul
      (continuous_unitWellState ht hn hN).measurable).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    rw [unitWellStateSecond, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by linarith : 0 < wellDepth t n + t)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · rw [indicator_of_mem hx, abs_le]
      constructor <;> linarith
    · rw [indicator_of_notMem hx, sub_zero, abs_of_pos hd]
      linarith

/-- Hölder: the product of two square-integrable functions is integrable. -/
theorem integrable_smul_of_memLp_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → ℝ} {f : ℝ → E} (hφ : MemLp φ 2 volume) (hf : MemLp f 2 volume) :
    Integrable (fun x ↦ φ x • f x) volume :=
  memLp_one_iff_integrable.1 (hf.smul (r := 1) hφ)

/-- `∫_ℝ g = ∫_{x ≤ 0} g + ∫_0^1 g + ∫_{x > 1} g`. -/
theorem integral_eq_Iic_add_interval_add_Ioi {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} (hg : Integrable g volume) :
    ∫ x, g x =
      (∫ x in Iic (0 : ℝ), g x) + (∫ x in (0 : ℝ)..1, g x) + ∫ x in Ioi (1 : ℝ), g x := by
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) hg.integrableOn hg.integrableOn,
    ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hg.integrableOn hg.integrableOn,
    intervalIntegral.integral_of_le (zero_le_one' ℝ), add_assoc]

/-- If `u'` is differentiable off `{0, 1}` with derivative `u''` and continuous on the three closed
pieces `x ≤ 0`, `[0, 1]`, `x ≥ 1`, `f` is differentiable on the line, and `u' • f` and
`u'' • f + u' • f'` are integrable, then `∫ (u'' • f + u' • f') = 0`. -/
theorem integral_second_smul_add_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {u' u'' : ℝ → ℝ} {f f' : ℝ → E}
    (hu : ∀ x, x ≠ 0 → x ≠ 1 → HasDerivAt u' (u'' x) x)
    (hc0 : ContinuousWithinAt u' (Iic 0) 0) (hc1 : ContinuousOn u' (Icc 0 1))
    (hc2 : ContinuousWithinAt u' (Ici 1) 1) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hF : Integrable (fun x ↦ u' x • f x) volume)
    (hF' : Integrable (fun x ↦ u'' x • f x + u' x • f' x) volume) :
    ∫ x, (u'' x • f x + u' x • f' x) = 0 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x ↦ (hf x).continuousAt
  have hd : ∀ x, x ≠ 0 → x ≠ 1 →
      HasDerivAt (fun y ↦ u' y • f y) (u'' x • f x + u' x • f' x) x := fun x h0 h1 ↦
    ((hu x h0 h1).smul (hf x)).congr_deriv (add_comm _ _)
  have hdL : ∀ x ∈ Iio (0 : ℝ),
      HasDerivAt (fun y ↦ u' y • f y) (u'' x • f x + u' x • f' x) x := fun x hx ↦
    hd x (mem_Iio.1 hx).ne ((mem_Iio.1 hx).trans zero_lt_one).ne
  have hdR : ∀ x ∈ Ioi (1 : ℝ),
      HasDerivAt (fun y ↦ u' y • f y) (u'' x • f x + u' x • f' x) x := fun x hx ↦
    hd x (zero_lt_one.trans (mem_Ioi.1 hx)).ne' (mem_Ioi.1 hx).ne'
  have hdM : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ u' y • f y) (u'' x • f x + u' x • f' x) x := fun x hx ↦
    hd x hx.1.ne' hx.2.ne
  have hlimL : Tendsto (fun y ↦ u' y • f y) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := -1)
      (fun x hx ↦ hdL x (mem_Iio.2 ((mem_Iic.1 hx).trans_lt (by norm_num))))
      hF'.integrableOn hF.integrableOn
  have hlimR : Tendsto (fun y ↦ u' y • f y) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hdR hF'.integrableOn hF.integrableOn
  have eL := integral_Iic_of_hasDerivAt_of_tendsto (hc0.smul hfc.continuousWithinAt) hdL
    hF'.integrableOn hlimL
  have eM := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (zero_le_one' ℝ)
    (hc1.smul hfc.continuousOn) hdM hF'.intervalIntegrable
  have eR := integral_Ioi_of_hasDerivAt_of_tendsto (hc2.smul hfc.continuousWithinAt) hdR
    hF'.integrableOn hlimR
  rw [integral_eq_Iic_add_interval_add_Ioi hF', eL, eM, eR]
  simp only [sub_zero, zero_sub]
  abel

/-- The weak eigen-identity of the bound state: for every real Banach space `E` and every
`f : ℝ → E` differentiable on the line with `f, f' ∈ L²`,
`∫ ψ' • f' - t • ∫_0^1 ψ • f = -(d_n(t) • ∫ ψ • f)`. -/
theorem unitWellState_weak_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t)
    {f f' : ℝ → E} (hf : ∀ x, HasDerivAt f (f' x) x) (hf2 : MemLp f 2 volume)
    (hf'2 : MemLp f' 2 volume) :
    (∫ x, unitWellStateDeriv t n x • f' x) -
        t • (∫ x in (0 : ℝ)..1, unitWellState t n x • f x) =
      -(wellDepth t n • ∫ x, unitWellState t n x • f x) := by
  have hψ := memLp_unitWellState ht hn hN
  have hψ' := memLp_unitWellStateDeriv ht hn hN
  have hψ'' := memLp_unitWellStateSecond ht hn hN
  have hI : Integrable (fun x ↦ unitWellState t n x • f x) volume :=
    integrable_smul_of_memLp_two hψ hf2
  have hA : Integrable (fun x ↦ unitWellStateSecond t n x • f x) volume :=
    integrable_smul_of_memLp_two hψ'' hf2
  have hB : Integrable (fun x ↦ unitWellStateDeriv t n x • f' x) volume :=
    integrable_smul_of_memLp_two hψ' hf'2
  have hF : Integrable (fun x ↦ unitWellStateDeriv t n x • f x) volume :=
    integrable_smul_of_memLp_two hψ' hf2
  have hψc := continuous_unitWellState ht hn hN
  have hl : ContinuousWithinAt (fun y ↦ √(wellDepth t n) * unitWellState t n y) (Iic 0) 0 :=
    (continuous_const.mul hψc).continuousWithinAt
  have hc0 : ContinuousWithinAt (unitWellStateDeriv t n) (Iic 0) 0 :=
    hl.congr (fun y hy ↦ unitWellStateDeriv_of_nonpos t n hy)
      (unitWellStateDeriv_of_nonpos t n le_rfl)
  have hr : ContinuousWithinAt (fun y ↦ -(√(wellDepth t n) * unitWellState t n y)) (Ici 1) 1 :=
    (continuous_const.mul hψc).neg.continuousWithinAt
  have hc2 : ContinuousWithinAt (unitWellStateDeriv t n) (Ici 1) 1 :=
    hr.congr (fun y hy ↦ unitWellStateDeriv_of_one_le ht hn hN hy)
      (unitWellStateDeriv_of_one_le ht hn hN le_rfl)
  have hcos : ContinuousOn
      (fun y : ℝ ↦ wellRoot t n * cos (wellRoot t n * y + wellAngle t n)) (Icc 0 1) := by
    fun_prop
  have hc1 : ContinuousOn (unitWellStateDeriv t n) (Icc 0 1) := by
    refine hcos.congr fun y hy ↦ ?_
    rcases eq_or_lt_of_le hy.1 with h | h
    · subst h
      change unitWellStateDeriv t n 0 = wellRoot t n * cos (wellRoot t n * 0 + wellAngle t n)
      rw [unitWellStateDeriv, wellProfileDeriv, if_pos le_rfl, mul_zero, exp_zero, mul_one,
        mul_zero, zero_add]
      exact (wellRoot_mul_cos_wellAngle ht hn hN).symm
    · rw [unitWellStateDeriv, wellProfileDeriv, if_neg (not_le.2 h), if_pos hy.2]
  have hzero := integral_second_smul_add_eq_zero (u' := unitWellStateDeriv t n)
    (u'' := unitWellStateSecond t n)
    (fun x h0 h1 ↦ hasDerivAt_unitWellStateDeriv ht hn hN h0 h1) hc0 hc1 hc2 hf hF (hA.add hB)
  rw [integral_add hA hB] at hzero
  have hsplit : (fun x ↦ unitWellStateSecond t n x • f x) = fun x ↦
      wellDepth t n • (unitWellState t n x • f x) -
        (Icc (0 : ℝ) 1).indicator (fun y ↦ t • (unitWellState t n y • f y)) x := by
    funext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp only [unitWellStateSecond, indicator_of_mem hx, mul_smul, sub_smul]
    · simp only [unitWellStateSecond, indicator_of_notMem hx, sub_zero, mul_smul]
  have hInd : Integrable
      ((Icc (0 : ℝ) 1).indicator (fun y ↦ t • (unitWellState t n y • f y))) volume :=
    (hI.smul t).indicator measurableSet_Icc
  have hDI : Integrable (fun x ↦ wellDepth t n • (unitWellState t n x • f x)) volume :=
    hI.smul _
  have hval : ∫ x, unitWellStateSecond t n x • f x =
      wellDepth t n • (∫ x, unitWellState t n x • f x) -
        t • ∫ x in (0 : ℝ)..1, unitWellState t n x • f x := by
    rw [hsplit, integral_sub hDI hInd, integral_smul, integral_indicator measurableSet_Icc,
      integral_smul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  rw [hval] at hzero
  rw [eq_neg_iff_add_eq_zero, ← hzero]
  abel

/-- The mass of the bound state: `∫ ψ ^ 2 = 1 / 2 + 1 / √(d_n(t))`. -/
theorem integral_unitWellState_sq {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) :
    ∫ x, unitWellState t n x ^ 2 = 1 / 2 + 1 / √(wellDepth t n) := by
  have hκ := sqrt_wellDepth_pos ht hn hN
  have hlev : wellRoot t n * 1 + 2 * wellAngle t n = n * π := by
    rw [mul_one]
    exact wellRoot_add_two_mul_wellAngle ht hn hN
  have ha : 0 < 2 * √(wellDepth t n) := by linarith
  have ha' : -(2 * √(wellDepth t n)) < 0 := by linarith
  have hL : ∫ x in Iic (0 : ℝ), unitWellState t n x ^ 2 =
      sin (wellAngle t n) ^ 2 / (2 * √(wellDepth t n)) := by
    have e : EqOn (fun x ↦ unitWellState t n x ^ 2)
        (fun x ↦ sin (wellAngle t n) ^ 2 * exp ((2 * √(wellDepth t n)) * x)) (Iic 0) := by
      intro x hx
      have hx' : x ≤ 0 := hx
      simp only [unitWellState, wellProfile, if_pos hx']
      rw [mul_pow, sq (exp _), ← exp_add]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Iic e, integral_const_mul,
      integral_exp_mul_Iic ha 0, mul_zero, exp_zero, mul_one_div]
  have hM : ∫ x in (0 : ℝ)..1, unitWellState t n x ^ 2 =
      1 / 2 + sin (wellAngle t n) * cos (wellAngle t n) / wellRoot t n := by
    have e : EqOn (fun x ↦ unitWellState t n x ^ 2)
        (fun x ↦ sin (wellRoot t n * x + wellAngle t n) ^ 2) (uIcc 0 1) := by
      intro x hx
      rw [uIcc_of_le (zero_le_one' ℝ)] at hx
      rcases eq_or_lt_of_le hx.1 with h | h
      · subst h
        simp [unitWellState, wellProfile]
      · simp only [unitWellState, wellProfile, if_neg (not_le.2 h), if_pos hx.2]
    rw [intervalIntegral.integral_congr e,
      integral_sin_sq_wellLevel (wellRoot_spec ht hn hN).2.1.ne' hlev]
  have hR : ∫ x in Ioi (1 : ℝ), unitWellState t n x ^ 2 =
      sin (wellAngle t n) ^ 2 / (2 * √(wellDepth t n)) := by
    have e : EqOn (fun x ↦ unitWellState t n x ^ 2)
        (fun x ↦ sin (wellRoot t n + wellAngle t n) ^ 2 * exp (2 * √(wellDepth t n)) *
          exp ((-(2 * √(wellDepth t n))) * x)) (Ioi 1) := by
      intro x hx
      have hx' : (1 : ℝ) < x := hx
      simp only [unitWellState, wellProfile, if_neg (not_le.2 (zero_lt_one.trans hx')),
        if_neg (not_le.2 hx')]
      rw [mul_pow, mul_assoc, ← exp_add, sq (exp _), ← exp_add]
      ring_nf
    have hedge : sin (wellRoot t n + wellAngle t n) ^ 2 = sin (wellAngle t n) ^ 2 := by
      have h := sin_sq_wellLevel_edge hlev
      rwa [mul_one] at h
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_exp_mul_Ioi ha' 1, hedge, neg_div_neg_eq, mul_one, mul_assoc, ← mul_div_assoc,
      ← exp_add, add_neg_cancel, exp_zero, mul_one_div]
  rw [integral_eq_Iic_add_interval_add_Ioi (memLp_unitWellState ht hn hN).integrable_sq, hL, hM,
    hR]
  obtain ⟨hα0, hα1⟩ := wellAngle_mem_Ioo ht hn hN
  have hs : 0 < sin (wellAngle t n) := sin_pos_of_pos_of_lt_pi hα0 (by linarith [pi_pos])
  have hc : 0 < cos (wellAngle t n) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hα1⟩
  have hv : 0 < √t := sqrt_pos.2 ht
  have hs' := hs.ne'
  have hc' := hc.ne'
  have hv' := hv.ne'
  rw [wellRoot_eq_sqrt_mul_sin ht hn hN, sqrt_wellDepth_eq_sqrt_mul_cos ht hn hN]
  have e1 : sin (wellAngle t n) * cos (wellAngle t n) / (√t * sin (wellAngle t n)) =
      cos (wellAngle t n) / √t := by
    rw [div_eq_div_iff (mul_pos hv hs).ne' hv']
    ring
  rw [e1, Real.sin_sq (wellAngle t n)]
  field_simp
  ring

/-- Bound states of distinct levels are orthogonal: `∫ ψ_n ψ_m = 0` for `n ≠ m`. -/
theorem integral_unitWellState_mul_eq_zero {t : ℝ} (ht : 0 < t) {n m : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) (hm : 1 ≤ m) (hM : m ≤ wellCount t) (hnm : n ≠ m) :
    ∫ x, unitWellState t n x * unitWellState t m x = 0 := by
  have h1 := unitWellState_weak_identity (E := ℝ) ht hn hN (hasDerivAt_unitWellState ht hm hM)
    (memLp_unitWellState ht hm hM) (memLp_unitWellStateDeriv ht hm hM)
  have h2 := unitWellState_weak_identity (E := ℝ) ht hm hM (hasDerivAt_unitWellState ht hn hN)
    (memLp_unitWellState ht hn hN) (memLp_unitWellStateDeriv ht hn hN)
  simp only [smul_eq_mul] at h1 h2
  have c1 : ∫ x, unitWellStateDeriv t m x * unitWellStateDeriv t n x =
      ∫ x, unitWellStateDeriv t n x * unitWellStateDeriv t m x :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have c2 : ∫ x in (0 : ℝ)..1, unitWellState t m x * unitWellState t n x =
      ∫ x in (0 : ℝ)..1, unitWellState t n x * unitWellState t m x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have c3 : ∫ x, unitWellState t m x * unitWellState t n x =
      ∫ x, unitWellState t n x * unitWellState t m x :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [c1, c2, c3] at h2
  have hd : wellDepth t n ≠ wellDepth t m := by
    intro h
    obtain ⟨hpn, hn0, -⟩ := wellRoot_spec ht hn hN
    obtain ⟨hpm, hm0, -⟩ := wellRoot_spec ht hm hM
    have hsq : wellRoot t n ^ 2 = wellRoot t m ^ 2 := by
      unfold wellDepth at h
      linarith
    have hk : wellRoot t n = wellRoot t m := (pow_left_inj₀ hn0.le hm0.le two_ne_zero).1 hsq
    have hp : (n : ℝ) * π = m * π := by rw [← hpn, ← hpm, hk]
    exact hnm (by exact_mod_cast mul_right_cancel₀ pi_ne_zero hp)
  have key : (wellDepth t n - wellDepth t m) *
      ∫ x, unitWellState t n x * unitWellState t m x = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.1 key with h | h
  · exact absurd (sub_eq_zero.1 h) hd
  · exact h

end LiebThirringSum
