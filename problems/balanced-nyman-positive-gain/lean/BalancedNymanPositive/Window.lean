import BalancedNymanPositive.KernelBound

/-!
# Window averages and the L-infinity gain

Data: a finite set `F` of indices, distinct positive frequencies `tau`, real weights `beta`
and orders `n`. The window profile on `[0,1]` at logarithmic length `T` is

    W_T(x) = sum_{j in F} beta_j K_{n_j}(x) cos(tau_j T x),     K_n = Endpoint.kernel n,

and the log-coordinate model is `w_T(y) = 1_(0,T](y) W_T(y/T)`.

* `cos_mode_limit`: `int_0^1 f(x) cos(omega T x) dx -> [omega = 0] int_0^1 f` (Riemann-Lebesgue);
* `windowA_tendsto`: `A_T = int_0^1 W_T^2 -> (1/2) sum beta_j^2 (n_j+1)^2`;
* `windowB_tendsto`: `B_T = int_0^1 W_T -> 0`;
* `abs_window_le`: `|W_T| <= sum |beta_j| (n_j+1)^2` on `[0,1]`;
* `pos_sq_le_gain`: for `|g| <= M` on `[0,1]`,
  `int g_+^2 <= A - max(0, (A/M - B)/2)^2`;
* `model_norm`, `model_pos_norm`: `||w_T||^2 = T A_T`, `||(w_T)_+||^2 = T int_0^1 (W_T)_+^2`.
-/

set_option autoImplicit false

namespace BalancedNymanPositive
open MeasureTheory Filter Set intervalIntegral
open scoped Topology FourierTransform RealInnerProductSpace
open ArithmeticHeight.Endpoint
noncomputable section

/-! ## Riemann-Lebesgue on the unit interval -/

private theorem freq_tendsto {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun T : ℝ => c * T) atTop (cocompact ℝ) := by
  rcases lt_or_gt_of_ne hc with h | h
  · exact (tendsto_id.const_mul_atTop_of_neg h).mono_right atBot_le_cocompact
  · exact (tendsto_id.const_mul_atTop h).mono_right atTop_le_cocompact

theorem cos_mode_zero (f : ℝ → ℝ) (hf : Continuous f) {ω : ℝ} (hω : ω ≠ 0) :
    Tendsto (fun T => ∫ x in (0:ℝ)..1, f x * Real.cos (ω * T * x)) atTop (𝓝 0) := by
  let g : ℝ → ℂ := (Icc (0:ℝ) 1).indicator (fun x => (f x : ℂ))
  have hRL := Real.tendsto_integral_exp_smul_cocompact g
  have hc : ω / (2 * Real.pi) ≠ 0 := div_ne_zero hω (by positivity)
  have h := (Complex.continuous_re.tendsto 0).comp (hRL.comp (freq_tendsto hc))
  simp only [Complex.zero_re] at h
  refine h.congr' (Eventually.of_forall fun T => ?_)
  simp only [Function.comp_apply]
  have hint : Integrable (fun v : ℝ => 𝐞 (-(v * (ω / (2 * Real.pi) * T))) • g v) := by
    have hg : Integrable g := by
      refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
      exact (Complex.continuous_ofReal.comp hf).continuousOn.integrableOn_Icc
    have hc : Continuous fun v : ℝ => 𝐞 (-(v * (ω / (2 * Real.pi) * T))) :=
      Real.continuous_fourierChar.comp (by fun_prop)
    refine hg.norm.mono' (hc.aestronglyMeasurable.smul hg.aestronglyMeasurable)
      (Eventually.of_forall fun v => le_of_eq ?_)
    rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
  rw [← RCLike.re_to_complex, ← integral_re hint]
  have e : ∀ v : ℝ, RCLike.re (𝐞 (-(v * (ω / (2 * Real.pi) * T))) • g v) =
      (Icc (0:ℝ) 1).indicator (fun x => f x * Real.cos (ω * T * x)) v := by
    intro v
    by_cases hv : v ∈ Icc (0:ℝ) 1
    · simp only [g, indicator_of_mem hv, Circle.smul_def, smul_eq_mul, RCLike.re_to_complex,
        Real.fourierChar_apply]
      rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
      rw [show 2 * Real.pi * -(v * (ω / (2 * Real.pi) * T)) = -(ω * T * v) by field_simp,
        Real.cos_neg, mul_comm]
    · simp [g, hv]
  simp_rw [e]
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

theorem cos_mode_limit (f : ℝ → ℝ) (hf : Continuous f) (ω : ℝ) :
    Tendsto (fun T => ∫ x in (0:ℝ)..1, f x * Real.cos (ω * T * x)) atTop
      (𝓝 (if ω = 0 then ∫ x in (0:ℝ)..1, f x else 0)) := by
  by_cases h : ω = 0
  · simp [h]
  · simpa [h] using cos_mode_zero f hf h

/-! ## The window profile -/

variable {ι : Type*} (F : Finset ι) (τ β : ι → ℝ) (n : ι → ℕ)

/-- `W_T(x) = sum_j beta_j K_{n_j}(x) cos(tau_j T x)`. -/
def windowW (T x : ℝ) : ℝ := ∑ j ∈ F, β j * kernel (n j) x * Real.cos (τ j * T * x)

/-- `A_T = int_0^1 W_T^2`. -/
def windowA (T : ℝ) : ℝ := ∫ x in (0:ℝ)..1, (windowW F τ β n T x) ^ 2

/-- `B_T = int_0^1 W_T`. -/
def windowB (T : ℝ) : ℝ := ∫ x in (0:ℝ)..1, windowW F τ β n T x

/-- `Q_F = sum_j beta_j^2 (n_j+1)^2`. -/
def windowQ : ℝ := ∑ j ∈ F, β j ^ 2 * ((n j : ℝ) + 1) ^ 2

/-- `M_F = sum_j |beta_j| (n_j+1)^2`. -/
def windowM : ℝ := ∑ j ∈ F, |β j| * ((n j : ℝ) + 1) ^ 2

theorem windowW_continuous (T : ℝ) : Continuous (windowW F τ β n T) := by
  unfold windowW
  exact continuous_finsetSum _ fun j _ =>
    (continuous_const.mul (kernel_continuous _)).mul (by fun_prop)

theorem abs_window_le (T : ℝ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |windowW F τ β n T x| ≤ windowM F β n := by
  unfold windowW windowM
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul]
  have hk := abs_kernel_le (n j) hx0 hx1
  have hc := Real.abs_cos_le_one (τ j * T * x)
  calc |β j| * |kernel (n j) x| * |Real.cos (τ j * T * x)| ≤ |β j| * |kernel (n j) x| * 1 :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ |β j| * ((n j : ℝ) + 1) ^ 2 := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_left hk (abs_nonneg _)

private theorem kk_cont (i j : ι) : Continuous fun x => kernel (n i) x * kernel (n j) x :=
  (kernel_continuous _).mul (kernel_continuous _)

/-- The mean square. -/
theorem windowA_tendsto (hτ : ∀ j ∈ F, 0 < τ j) (hinj : Set.InjOn τ F) :
    Tendsto (windowA F τ β n) atTop (𝓝 (windowQ F β n / 2)) := by
  classical
  set I : ι → ι → ℝ → ℝ → ℝ := fun i j ω T =>
    ∫ x in (0:ℝ)..1, (kernel (n i) x * kernel (n j) x) * Real.cos (ω * T * x)
  have hexp : ∀ T, windowA F τ β n T = ∑ i ∈ F, ∑ j ∈ F,
      (β i * β j / 2) * (I i j (τ i - τ j) T + I i j (τ i + τ j) T) := by
    intro T
    have e : ∀ x, (windowW F τ β n T x) ^ 2 = ∑ i ∈ F, ∑ j ∈ F, (β i * β j / 2) *
        ((kernel (n i) x * kernel (n j) x) * Real.cos ((τ i - τ j) * T * x) +
          (kernel (n i) x * kernel (n j) x) * Real.cos ((τ i + τ j) * T * x)) := by
      intro x
      rw [windowW, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 : (τ i - τ j) * T * x = τ i * T * x - τ j * T * x := by ring
      have h2 : (τ i + τ j) * T * x = τ i * T * x + τ j * T * x := by ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    unfold windowA
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum (fun i _ => ?_)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum (fun j _ => ?_)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add]
        · exact ((kk_cont n i j).mul (by fun_prop)).intervalIntegrable _ _
        · exact ((kk_cont n i j).mul (by fun_prop)).intervalIntegrable _ _
      · exact (continuous_const.mul (((kk_cont n i j).mul (by fun_prop)).add
          ((kk_cont n i j).mul (by fun_prop)))).intervalIntegrable _ _
    · exact (continuous_finsetSum _ fun j _ => continuous_const.mul (((kk_cont n i j).mul
          (by fun_prop)).add ((kk_cont n i j).mul (by fun_prop)))).intervalIntegrable _ _
  have hlim : ∀ i ∈ F, ∀ j ∈ F, Tendsto (fun T => (β i * β j / 2) *
      (I i j (τ i - τ j) T + I i j (τ i + τ j) T)) atTop
      (𝓝 (if i = j then β i ^ 2 * ((n i : ℝ) + 1) ^ 2 / 2 else 0)) := by
    intro i hi j hj
    have h1 := cos_mode_limit _ (kk_cont n i j) (τ i - τ j)
    have h2 := cos_mode_limit _ (kk_cont n i j) (τ i + τ j)
    have hs : τ i + τ j ≠ 0 := by linarith [hτ i hi, hτ j hj]
    rw [if_neg hs] at h2
    have h := (h1.add h2).const_mul (β i * β j / 2)
    convert h using 2
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, if_true, add_zero]
      have hE := kernel_energy (n i)
      simp_rw [← sq]
      rw [hE]
      ring
    · have hd : τ i - τ j ≠ 0 := sub_ne_zero.mpr fun h => hij (hinj hi hj h)
      simp [hij, hd]
  have hsum := tendsto_finsetSum F fun i hi => tendsto_finsetSum F fun j hj => hlim i hi j hj
  simp_rw [← hexp] at hsum
  convert hsum using 2
  rw [windowQ, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_ite_eq F i]
  simp [hi]

/-- The mean. -/
theorem windowB_tendsto (hτ : ∀ j ∈ F, 0 < τ j) :
    Tendsto (windowB F τ β n) atTop (𝓝 0) := by
  have he : ∀ T, windowB F τ β n T =
      ∑ j ∈ F, β j * ∫ x in (0:ℝ)..1, kernel (n j) x * Real.cos (τ j * T * x) := by
    intro T
    unfold windowB windowW
    rw [intervalIntegral.integral_finsetSum (fun j _ => ?_)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x; ring
    · exact ((continuous_const.mul (kernel_continuous _)).mul (by fun_prop)).intervalIntegrable _ _
  have h : Tendsto (fun T => ∑ j ∈ F, β j *
      ∫ x in (0:ℝ)..1, kernel (n j) x * Real.cos (τ j * T * x)) atTop
      (𝓝 (∑ j ∈ F, β j * 0)) := tendsto_finsetSum F fun j hj =>
    (cos_mode_zero _ (kernel_continuous (n j)) (hτ j hj).ne').const_mul (β j)
  rw [show (∑ j ∈ F, β j * (0:ℝ)) = 0 by simp] at h
  exact h.congr fun T => (he T).symm

/-! ## The L-infinity gain for one profile -/

/-- The upper bound function `A - max(0, (A/M - B)/2)^2`. -/
def gainBound (M A B : ℝ) : ℝ := A - (max 0 ((A / M - B) / 2)) ^ 2

theorem gainBound_continuous (M : ℝ) : Continuous fun p : ℝ × ℝ => gainBound M p.1 p.2 := by
  unfold gainBound; fun_prop

/-- For one profile: `int g_+^2 <= A - max(0,(A/M - B)/2)^2` when `|g| <= M`. -/
theorem pos_sq_le_gain {g : ℝ → ℝ} (hg : Continuous g) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, 0 ≤ x → x ≤ 1 → |g x| ≤ M) :
    (∫ x in (0:ℝ)..1, (max (g x) 0) ^ 2) ≤
      gainBound M (∫ x in (0:ℝ)..1, (g x) ^ 2) (∫ x in (0:ℝ)..1, g x) := by
  set gp : ℝ → ℝ := fun x => max (g x) 0
  set gm : ℝ → ℝ := fun x => max (-g x) 0
  have hgp : Continuous gp := hg.max continuous_const
  have hgm : Continuous gm := hg.neg.max continuous_const
  have hii : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 1 :=
    fun hf => hf.intervalIntegrable _ _
  have e1 : ∀ x, g x = gp x - gm x := fun x => by
    simp only [gp, gm]; rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have e2 : ∀ x, (g x) ^ 2 = (gp x) ^ 2 + (gm x) ^ 2 := fun x => by
    simp only [gp, gm]; rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have e3 : ∀ x, |g x| = gp x + gm x := fun x => by
    simp only [gp, gm]; rcases le_total (g x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  set A := ∫ x in (0:ℝ)..1, (g x) ^ 2
  set B := ∫ x in (0:ℝ)..1, g x
  set P := ∫ x in (0:ℝ)..1, (gp x) ^ 2
  set Nn := ∫ x in (0:ℝ)..1, (gm x) ^ 2
  set m := ∫ x in (0:ℝ)..1, gm x
  set ab := ∫ x in (0:ℝ)..1, |g x|
  have hA : A = P + Nn := by
    simp only [A, P, Nn]; simp_rw [e2]
    exact intervalIntegral.integral_add (hii (hgp.pow 2)) (hii (hgm.pow 2))
  have hB : B = (∫ x in (0:ℝ)..1, gp x) - m := by
    simp only [B, m]; simp_rw [e1]
    exact intervalIntegral.integral_sub (hii hgp) (hii hgm)
  have hab : ab = (∫ x in (0:ℝ)..1, gp x) + m := by
    simp only [ab, m]; simp_rw [e3]
    exact intervalIntegral.integral_add (hii hgp) (hii hgm)
  -- `int |g| >= A/M` from `g^2 <= M |g|`
  have hab' : A / M ≤ ab := by
    rw [div_le_iff₀ hM]
    have : A ≤ ∫ x in (0:ℝ)..1, M * |g x| := by
      apply intervalIntegral.integral_mono_on (f := fun x => (g x) ^ 2)
        (g := fun x => M * |g x|) zero_le_one (hii (hg.pow 2))
        (hii (continuous_const.mul hg.abs))
      intro x hx
      have h := hb x hx.1 hx.2
      change (g x) ^ 2 ≤ M * |g x|
      rw [← sq_abs]
      nlinarith [abs_nonneg (g x)]
    rw [intervalIntegral.integral_const_mul] at this
    linarith
  have hm0 : 0 ≤ m := intervalIntegral.integral_nonneg zero_le_one (fun x _ => le_max_right _ _)
  have hmlow : (A / M - B) / 2 ≤ m := by linarith
  -- Cauchy-Schwarz on the probability space `[0,1]`: `m^2 <= int gm^2`
  have hcs : m ^ 2 ≤ Nn := by
    have h0 : 0 ≤ ∫ x in (0:ℝ)..1, (gm x - m) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
    have e : (fun x => (gm x - m) ^ 2) = fun x => ((gm x) ^ 2 - (2 * m) * gm x) + m ^ 2 := by
      funext x; ring
    rw [e, intervalIntegral.integral_add (f := fun x => (gm x) ^ 2 - (2 * m) * gm x)
      (g := fun _ => m ^ 2) (hii ((hgm.pow 2).sub (continuous_const.mul hgm)))
      (hii continuous_const), intervalIntegral.integral_sub (f := fun x => (gm x) ^ 2)
      (g := fun x => (2 * m) * gm x) (hii (hgm.pow 2))
      (hii (continuous_const.mul hgm)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const] at h0
    simp only [sub_zero, smul_eq_mul, one_mul] at h0
    nlinarith
  have hmax : (max 0 ((A / M - B) / 2)) ^ 2 ≤ m ^ 2 := by
    apply pow_le_pow_left₀ (le_max_left _ _) (max_le hm0 hmlow)
  change P ≤ A - (max 0 ((A / M - B) / 2)) ^ 2
  linarith

/-! ## The log-coordinate model vector -/

/-- `w_T(y) = 1_(0,T](y) sum_j beta_j K_{n_j}(y/T) cos(tau_j y)`. -/
def modelFn (T y : ℝ) : ℝ :=
  (Ioc 0 T).indicator (fun y => ∑ j ∈ F, β j * kernel (n j) (y / T) * Real.cos (τ j * y)) y

theorem modelFn_memLp (T : ℝ) : MemLp (modelFn F τ β n T) 2 volume := by
  have hc : Continuous fun y => ∑ j ∈ F, β j * kernel (n j) (y / T) * Real.cos (τ j * y) :=
    continuous_finsetSum _ fun j _ =>
      (continuous_const.mul ((kernel_continuous _).comp (continuous_id.div_const T))).mul
        (by fun_prop)
  refine (memLp_indicator_iff_restrict measurableSet_Ioc).mpr ?_
  refine MemLp.of_bound hc.aestronglyMeasurable (windowM F β n) ?_
  refine (ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_
  have hT : 0 < T := lt_of_lt_of_le hy.1 hy.2
  have hx0 : 0 ≤ y / T := div_nonneg hy.1.le hT.le
  have hx1 : y / T ≤ 1 := (div_le_one hT).mpr hy.2
  have h := abs_window_le F τ β n T hx0 hx1
  rw [Real.norm_eq_abs]
  convert h using 2
  unfold windowW
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  field_simp

/-- The model as a vector of `L^2(R)`. -/
def modelVec (T : ℝ) : Lp ℝ 2 (volume : Measure ℝ) := (modelFn_memLp F τ β n T).toLp _

private theorem indicator_integral {T : ℝ} (hT : 0 < T) (h : ℝ → ℝ) :
    (∫ y, (Ioc 0 T).indicator h y) = T * ∫ x in (0:ℝ)..1, h (T * x) := by
  rw [MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le hT.le]
  have hs := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) h hT.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hs
  rw [hs]
  field_simp

private theorem model_at {T : ℝ} (hT : 0 < T) (x : ℝ) :
    (∑ j ∈ F, β j * kernel (n j) (T * x / T) * Real.cos (τ j * (T * x))) =
      windowW F τ β n T x := by
  unfold windowW
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_cancel_left₀ x hT.ne', mul_assoc (τ j) T x]

theorem model_norm {T : ℝ} (hT : 0 < T) :
    ‖modelVec F τ β n T‖ ^ 2 = T * windowA F τ β n T := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have e : (fun y => inner ℝ (modelVec F τ β n T y) (modelVec F τ β n T y)) =ᵐ[volume]
      (Ioc 0 T).indicator (fun y =>
        (∑ j ∈ F, β j * kernel (n j) (y / T) * Real.cos (τ j * y)) ^ 2) := by
    filter_upwards [(modelFn_memLp F τ β n T).coeFn_toLp] with y hy
    rw [show modelVec F τ β n T y = modelFn F τ β n T y from hy, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs]
    by_cases h : y ∈ Ioc 0 T <;> simp [modelFn, h]
  rw [integral_congr_ae e, indicator_integral hT _]
  unfold windowA
  simp_rw [model_at F τ β n hT]

theorem model_pos_norm {T : ℝ} (hT : 0 < T) :
    ‖Lp.posPart (modelVec F τ β n T)‖ ^ 2 =
      T * ∫ x in (0:ℝ)..1, (max (windowW F τ β n T x) 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have e : (fun y => inner ℝ (Lp.posPart (modelVec F τ β n T) y)
      (Lp.posPart (modelVec F τ β n T) y)) =ᵐ[volume] (Ioc 0 T).indicator (fun y =>
        (max (∑ j ∈ F, β j * kernel (n j) (y / T) * Real.cos (τ j * y)) 0) ^ 2) := by
    filter_upwards [(modelFn_memLp F τ β n T).coeFn_toLp,
      Lp.coeFn_posPart (modelVec F τ β n T)] with y hy hp
    rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs,
      show modelVec F τ β n T y = modelFn F τ β n T y from hy]
    by_cases h : y ∈ Ioc 0 T <;> simp [modelFn, h]
  rw [integral_congr_ae e, indicator_integral hT _]
  simp_rw [model_at F τ β n hT]

end
end BalancedNymanPositive
