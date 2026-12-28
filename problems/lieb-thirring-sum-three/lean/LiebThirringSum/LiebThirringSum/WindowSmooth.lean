import Mathlib
import LiebThirringSum.KatoChain
import LiebThirringSum.WindowEnergy
import LiebThirringSum.GapDescent

set_option autoImplicit false

/-!
# Smoothed window parts

For `k : ℕ` let `η_k = (mollBump k).normed volume`, a nonnegative smooth bump of integral `1`
supported in the ball of radius `1/(k+1)`, and `mollify k f = η_k ⋆ f`. For a continuous `f`
vanishing off `[a, b]`, with a derivative `df` off a countable set, `df` integrable on `[a, b]`
and vanishing off `[a, b]`:

* `mollify_eq_zero`: `mollify k f` vanishes off `[a - 1, b + 1]`;
* `hasDerivAt_mollify`: `(mollify k f)' = mollify k df` at every point, by integration by parts
  of `t ↦ η_k (x - t) f t` on `[a - 1, b + 1]` (fundamental theorem off a countable set);
* `isDecaying_mollify`: `IsDecaying (mollify k f) (mollify k df)`;
* `integral_mollify_sq_le`: `∫ (mollify k g)² ≤ ∫ g²` for integrable `g` with `g²` integrable
  (Young's inequality for a normed bump).

The window parts `windowPart (periodWindow n) u p` of a torus state meet these hypotheses on
`[0, n]` with `df = windowPartDeriv n u u' p`: `isDecaying_mollify_windowPart`,
`integral_mollify_windowPart_sq_le`, `integral_mollify_windowPartDeriv_sq_le`, and the weighted
sums `sum_mollify_windowPartDeriv_sq_le`, `sum_integral_mollify_windowPart_sq_le`.
-/

open MeasureTheory Set ContinuousLinearMap
open scoped Convolution Interval

namespace LiebThirringSum

/-- The mollification `η_k ⋆ f` with the normed bump `η_k = (mollBump k).normed volume`. -/
noncomputable def mollify (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (mollBump (E := ℝ) k).normed volume ⋆[lsmul ℝ ℝ, volume] f

/-- The normed bump vanishes off the open unit ball. -/
theorem mollBump_normed_eq_zero (k : ℕ) {t : ℝ} (ht : 1 ≤ |t|) :
    (mollBump (E := ℝ) k).normed volume t = 0 := by
  have h : t ∉ Function.support ((mollBump (E := ℝ) k).normed volume) := by
    rw [ContDiffBump.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
    exact (mollBump_rOut_le_one (E := ℝ) k).trans ht
  simpa using h

/-- `mollify k f x = ∫ η_k (x - t) f t dt`. -/
theorem mollify_apply (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    mollify k f x = ∫ t, (mollBump (E := ℝ) k).normed volume (x - t) * f t := by
  rw [mollify, convolution_lsmul_swap]
  simp only [smul_eq_mul]

/-- `f = 0` off `[a, b]` gives `mollify k f = 0` off `[a - 1, b + 1]`. -/
theorem mollify_eq_zero {f : ℝ → ℝ} {a b : ℝ} (hf : ∀ x, x ∉ Icc a b → f x = 0) (k : ℕ)
    {x : ℝ} (hx : x ∉ Icc (a - 1) (b + 1)) : mollify k f x = 0 := by
  rw [mollify_apply]
  have e : (fun t ↦ (mollBump (E := ℝ) k).normed volume (x - t) * f t) = fun _ ↦ 0 := by
    funext t
    by_cases ht : 1 ≤ |x - t|
    · rw [mollBump_normed_eq_zero k ht, zero_mul]
    · rw [not_le, abs_lt] at ht
      rw [hf t fun h ↦ hx ⟨by linarith [h.1, h.2, ht.1, ht.2], by linarith [h.1, h.2, ht.1, ht.2]⟩,
        mul_zero]
  rw [e, integral_zero]

/-- A function vanishing off `[c, d]` has its integral over the line on `[c, d]`. -/
theorem integral_eq_intervalIntegral_of_eq_zero {F : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (h : ∀ x, x ∉ Icc c d → F x = 0) : ∫ x, F x = ∫ x in c..d, F x := by
  rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero h]

/-- A function integrable on `[c, d]` and vanishing off `[c, d]` is integrable on the line. -/
theorem integrable_of_intervalIntegrable_of_eq_zero {F : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hF : IntervalIntegrable F volume c d) (h : ∀ x, x ∉ Icc c d → F x = 0) : Integrable F :=
  (((intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).1 hF).congr_set_ae
    Ioc_ae_eq_Icc.symm).integrable_of_forall_notMem_eq_zero h

/-- The mollification of a locally integrable function is continuous. -/
theorem continuous_mollify {g : ℝ → ℝ} (hg : LocallyIntegrable g) (k : ℕ) :
    Continuous (mollify k g) :=
  (mollBump (E := ℝ) k).hasCompactSupport_normed.continuous_convolution_left (lsmul ℝ ℝ)
    (mollBump (E := ℝ) k).continuous_normed hg

/-- The derivative of the mollification is the mollification of the derivative: integration by
parts of `t ↦ η_k (x - t) f t` on `[a - 1, b + 1]`, where it vanishes at both ends. -/
theorem hasDerivAt_mollify {f df : ℝ → ℝ} {a b : ℝ} {S : Set ℝ} (hab : a ≤ b)
    (hS : S.Countable) (hf : Continuous f) (hf0 : ∀ x, x ∉ Icc a b → f x = 0)
    (hd : ∀ x, x ∉ S → HasDerivAt f (df x) x) (hdi : IntervalIntegrable df volume a b)
    (hdf0 : ∀ x, x ∉ Icc a b → df x = 0) (k : ℕ) (x : ℝ) :
    HasDerivAt (mollify k f) (mollify k df x) x := by
  set η := (mollBump (E := ℝ) k).normed volume
  have hηd : ContDiff ℝ 1 η := (mollBump (E := ℝ) k).contDiff_normed
  have hηs : HasCompactSupport η := (mollBump (E := ℝ) k).hasCompactSupport_normed
  have h1 := hηs.hasDerivAt_convolution_left (μ := (volume : Measure ℝ)) (lsmul ℝ ℝ) hηd
    hf.locallyIntegrable x
  refine h1.congr_deriv ?_
  have hdI : Integrable df := integrable_of_intervalIntegrable_of_eq_zero hab hdi hdf0
  have hηx : Continuous fun t ↦ η (x - t) :=
    hηd.continuous.comp (continuous_const.sub continuous_id)
  have hη'x : Continuous fun t ↦ deriv η (x - t) :=
    (hηd.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)
  rw [convolution_lsmul_swap, mollify_apply]
  simp only [smul_eq_mul]
  have hab' : a - 1 ≤ b + 1 := by linarith
  have hsub : ∀ t, t ∉ Icc (a - 1) (b + 1) → t ∉ Icc a b := fun t ht h ↦
    ht ⟨by linarith [h.1], by linarith [h.2]⟩
  have e1 : ∫ t, deriv η (x - t) * f t = ∫ t in (a - 1)..(b + 1), deriv η (x - t) * f t :=
    integral_eq_intervalIntegral_of_eq_zero hab' fun t ht ↦ by
      rw [hf0 t (hsub t ht), mul_zero]
  have e2 : ∫ t, η (x - t) * df t = ∫ t in (a - 1)..(b + 1), η (x - t) * df t :=
    integral_eq_intervalIntegral_of_eq_zero hab' fun t ht ↦ by
      rw [hdf0 t (hsub t ht), mul_zero]
  rw [e1, e2]
  have hG : ∀ t ∈ Ioo (a - 1) (b + 1) \ S, HasDerivAt (fun t ↦ η (x - t) * f t)
      (η (x - t) * df t - deriv η (x - t) * f t) t := by
    intro t ht
    have h2 : HasDerivAt (fun t ↦ η (x - t)) (-deriv η (x - t)) t :=
      HasDerivAt.comp_const_sub x t ((hηd.differentiable one_ne_zero).differentiableAt.hasDerivAt)
    exact (h2.mul (hd t ht.2)).congr_deriv (by ring)
  have hA : IntervalIntegrable (fun t ↦ deriv η (x - t) * f t) volume (a - 1) (b + 1) :=
    (hη'x.mul hf).intervalIntegrable _ _
  have hB : IntervalIntegrable (fun t ↦ η (x - t) * df t) volume (a - 1) (b + 1) :=
    hdI.intervalIntegrable.continuousOn_mul hηx.continuousOn
  have hFTC := integral_eq_of_hasDerivAt_off_countable_of_le (fun t ↦ η (x - t) * f t)
    (fun t ↦ η (x - t) * df t - deriv η (x - t) * f t) hab' hS (hηx.mul hf).continuousOn hG
    (hB.sub hA)
  rw [hf0 (b + 1) (fun h ↦ by linarith [h.2]), hf0 (a - 1) (fun h ↦ by linarith [h.1]),
    mul_zero, mul_zero, sub_zero, intervalIntegral.integral_sub hB hA] at hFTC
  linarith

/-- A continuous function vanishing off `[c, d]` is exponentially bounded. -/
theorem isExpBounded_of_eq_zero {g : ℝ → ℝ} {c d : ℝ} (hg : Continuous g)
    (h : ∀ x, x ∉ Icc c d → g x = 0) : IsExpBounded g := by
  refine isExpBounded_of_tails hg one_pos (R := |c| + |d| + 1) (A := 0) fun x hx ↦ ?_
  have hx' : x ∉ Icc c d := fun hm ↦ by
    have h1 : |x| ≤ |c| + |d| :=
      abs_le.2 ⟨by linarith [neg_abs_le c, hm.1, abs_nonneg d],
        by linarith [le_abs_self d, hm.2, abs_nonneg c]⟩
    linarith
  rw [h x hx', abs_zero, zero_mul]

/-- The mollification of a compactly supported function with a derivative off a countable set is
in the decaying class, with derivative the mollification of the derivative. -/
theorem isDecaying_mollify {f df : ℝ → ℝ} {a b : ℝ} {S : Set ℝ} (hab : a ≤ b)
    (hS : S.Countable) (hf : Continuous f) (hf0 : ∀ x, x ∉ Icc a b → f x = 0)
    (hd : ∀ x, x ∉ S → HasDerivAt f (df x) x) (hdi : IntervalIntegrable df volume a b)
    (hdf0 : ∀ x, x ∉ Icc a b → df x = 0) (k : ℕ) :
    IsDecaying (mollify k f) (mollify k df) := by
  have hdc : Continuous (mollify k df) :=
    continuous_mollify
      (integrable_of_intervalIntegrable_of_eq_zero hab hdi hdf0).locallyIntegrable k
  exact ⟨hasDerivAt_mollify hab hS hf hf0 hd hdi hdf0 k, hdc,
    isExpBounded_of_eq_zero (continuous_mollify hf.locallyIntegrable k)
      (fun x hx ↦ mollify_eq_zero hf0 k hx),
    isExpBounded_of_eq_zero hdc (fun x hx ↦ mollify_eq_zero hdf0 k hx)⟩

theorem ofReal_sq_eq_enorm_sq (r : ℝ) : ENNReal.ofReal (r ^ 2) = ‖r‖ₑ ^ 2 := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r), sq_abs]

/-- Young's inequality in `L²` for the normed bump: `∫ (η_k ⋆ g)² ≤ ∫ g²`. -/
theorem integral_mollify_sq_le {g : ℝ → ℝ} (hg : Integrable g)
    (hg2 : Integrable fun x ↦ g x ^ 2) (k : ℕ) :
    ∫ x, mollify k g x ^ 2 ≤ ∫ x, g x ^ 2 := by
  have hY := lintegral_enorm_convolution_sq_le (volume : Measure ℝ) (mollBump (E := ℝ) k)
    hg.aestronglyMeasurable
  have hc : Continuous (mollify k g) := continuous_mollify hg.locallyIntegrable k
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
      (hc.pow 2).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ sq_nonneg _)
      hg2.aestronglyMeasurable]
  simp only [ofReal_sq_eq_enorm_sq]
  have h := hg2.lintegral_lt_top
  simp only [ofReal_sq_eq_enorm_sq] at h
  exact ENNReal.toReal_mono h.ne hY

/-- The derivative of a window part is integrable on every interval. -/
theorem intervalIntegrable_windowPartDeriv {n a b : ℝ} {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j)) (hi : ∀ j, IntervalIntegrable (u' j) volume a b)
    (p : Fin m × Bool) : IntervalIntegrable (windowPartDeriv n u u' p) volume a b := by
  rcases p with ⟨j, t⟩
  have hbd : IntervalIntegrable (fun x ↦ ‖u j x‖ + ‖u' j x‖) volume a b :=
    ((hu j).norm.intervalIntegrable a b).add (hi j).norm
  have hm' : AEStronglyMeasurable (u' j) (volume.restrict (Ι a b)) :=
    (hi j).def'.aestronglyMeasurable
  have hs : AEStronglyMeasurable (periodWindowSlope n) (volume.restrict (Ι a b)) :=
    (measurable_periodWindowSlope n).aestronglyMeasurable
  have hc : AEStronglyMeasurable (periodWindow n) (volume.restrict (Ι a b)) :=
    (continuous_periodWindow n).aestronglyMeasurable
  refine hbd.mono_fun ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · change AEStronglyMeasurable (fun x ↦ windowPartDeriv n u u' (j, t) x) _
    cases t
    · simp only [windowPartDeriv, Bool.false_eq_true, if_false]
      exact (hs.mul (Complex.continuous_re.comp (hu j)).aestronglyMeasurable).add
        (hc.mul (Complex.continuous_re.comp_aestronglyMeasurable hm'))
    · simp only [windowPartDeriv, if_true]
      exact (hs.mul (Complex.continuous_im.comp (hu j)).aestronglyMeasurable).add
        (hc.mul (Complex.continuous_im.comp_aestronglyMeasurable hm'))
  · have hs1 : |periodWindowSlope n x| ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).1 (periodWindowSlope_sq_le_one n x)
    have hc1 : |periodWindow n x| ≤ 1 := by
      rw [abs_of_nonneg (periodWindow_nonneg n x)]
      exact periodWindow_le_one n x
    have key : ∀ r r' : ℝ, |r| ≤ ‖u j x‖ → |r'| ≤ ‖u' j x‖ →
        |periodWindowSlope n x * r + periodWindow n x * r'| ≤ ‖u j x‖ + ‖u' j x‖ := by
      intro r r' hr hr'
      calc |periodWindowSlope n x * r + periodWindow n x * r'|
          ≤ |periodWindowSlope n x * r| + |periodWindow n x * r'| := abs_add_le _ _
        _ = |periodWindowSlope n x| * |r| + |periodWindow n x| * |r'| := by
          rw [abs_mul, abs_mul]
        _ ≤ 1 * ‖u j x‖ + 1 * ‖u' j x‖ := by
          gcongr
        _ = ‖u j x‖ + ‖u' j x‖ := by ring
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (norm_nonneg (u j x)) (norm_nonneg (u' j x)))]
    cases t
    · simpa [windowPartDeriv] using
        key _ _ (Complex.abs_re_le_norm (u j x)) (Complex.abs_re_le_norm (u' j x))
    · simpa [windowPartDeriv] using
        key _ _ (Complex.abs_im_le_norm (u j x)) (Complex.abs_im_le_norm (u' j x))

/-- The smoothed window parts of a torus state are in the decaying class, with derivative the
smoothed `windowPartDeriv`. -/
theorem isDecaying_mollify_windowPart {n : ℝ} (hn : 2 ≤ n) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    {S : Set ℝ} (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n) (p : Fin m × Bool) (k : ℕ) :
    IsDecaying (mollify k (windowPart (periodWindow n) u p))
      (mollify k (windowPartDeriv n u u' p)) := by
  have hS' : (S ∪ {0, 1, n - 1, n}).Countable := hS.union (Set.toFinite _).countable
  exact isDecaying_mollify (by linarith) hS' (continuous_windowPart n u hu p)
    (fun x hx ↦ windowPart_eq_zero u p hx) (fun x hx ↦ hasDerivAt_windowPart hn u u' hd p hx)
    (intervalIntegrable_windowPartDeriv u u' hu hi p)
    (fun x hx ↦ windowPartDeriv_eq_zero hn u u' p hx) k

/-- Smoothing does not increase the `L²` norm of a window part. -/
theorem integral_mollify_windowPart_sq_le {n : ℝ} (hn : 0 ≤ n) {m : ℕ} (u : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j)) (p : Fin m × Bool) (k : ℕ) :
    ∫ x, mollify k (windowPart (periodWindow n) u p) x ^ 2
      ≤ ∫ x, windowPart (periodWindow n) u p x ^ 2 := by
  have hc := continuous_windowPart n u hu p
  exact integral_mollify_sq_le
    (integrable_of_intervalIntegrable_of_eq_zero hn (hc.intervalIntegrable 0 n)
      fun x hx ↦ windowPart_eq_zero u p hx)
    (integrable_of_intervalIntegrable_of_eq_zero hn ((hc.pow 2).intervalIntegrable 0 n)
      fun x hx ↦ by simp [windowPart_eq_zero u p hx]) k

/-- Smoothing does not increase the `L²` norm of the derivative of a window part. -/
theorem integral_mollify_windowPartDeriv_sq_le {n : ℝ} (hn : 2 ≤ n) {m : ℕ}
    (u u' : Fin m → ℝ → ℂ) (hu : ∀ j, Continuous (u j))
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume 0 n) (p : Fin m × Bool)
    (k : ℕ) :
    ∫ x, mollify k (windowPartDeriv n u u' p) x ^ 2 ≤ ∫ x, windowPartDeriv n u u' p x ^ 2 :=
  integral_mollify_sq_le
    (integrable_of_intervalIntegrable_of_eq_zero (by linarith)
      (intervalIntegrable_windowPartDeriv u u' hu hi p)
      fun x hx ↦ windowPartDeriv_eq_zero hn u u' p hx)
    (integrable_of_intervalIntegrable_of_eq_zero (by linarith)
      (intervalIntegrable_windowPartDeriv_sq u u' hu hi hi2 p)
      fun x hx ↦ by simp [windowPartDeriv_eq_zero hn u u' p hx]) k

/-- The window energy of the smoothed parts:
`∑_p ν_p ∫ (mollify k d_p)² ≤ (√T_n + √(2N))²`. -/
theorem sum_mollify_windowPartDeriv_sq_le {n : ℝ} (hn : 2 ≤ n) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j)) (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume 0 n)
    (ν : Fin m → ℝ) (hν0 : ∀ j, 0 ≤ ν j) {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) (k : ℕ) :
    ∑ p : Fin m × Bool, ν p.1 * ∫ x, mollify k (windowPartDeriv n u u' p) x ^ 2
      ≤ (√(∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
          + √(2 * ∫ x in (0 : ℝ)..1, φ x ^ 2)) ^ 2 :=
  (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
    (integral_mollify_windowPartDeriv_sq_le hn u u' hu hi hi2 p k) (hν0 p.1)).trans
    (sum_windowPartDeriv_sq_le hn u u' hu hi hi2 ν hν0 hper hρ)

/-- The mass of the smoothed parts: `∑_p ν_p ∫ (mollify k f_p)² ≤ n N`. -/
theorem sum_integral_mollify_windowPart_sq_le (n : ℕ) {m : ℕ} (u : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j)) (ν : Fin m → ℝ) (hν0 : ∀ j, 0 ≤ ν j) {φ : ℝ → ℝ}
    (hper : Function.Periodic φ 1) (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) (k : ℕ) :
    ∑ p : Fin m × Bool, ν p.1 * ∫ x, mollify k (windowPart (periodWindow n) u p) x ^ 2
      ≤ n * ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hint : ∀ p : Fin m × Bool,
      Integrable fun x ↦ ν p.1 * windowPart (periodWindow n) u p x ^ 2 := fun p ↦
    (integrable_of_intervalIntegrable_of_eq_zero hn
      (((continuous_windowPart n u hu p).pow 2).intervalIntegrable 0 n)
      fun x hx ↦ by simp [windowPart_eq_zero u p hx]).const_mul (ν p.1)
  have e : ∑ p : Fin m × Bool, ν p.1 * ∫ x, windowPart (periodWindow n) u p x ^ 2
      = ∫ x, ∑ p : Fin m × Bool, ν p.1 * windowPart (periodWindow n) u p x ^ 2 := by
    rw [integral_finsetSum _ fun p _ ↦ hint p]
    exact Finset.sum_congr rfl fun p _ ↦ (integral_const_mul _ _).symm
  calc ∑ p : Fin m × Bool, ν p.1 * ∫ x, mollify k (windowPart (periodWindow n) u p) x ^ 2
      ≤ ∑ p : Fin m × Bool, ν p.1 * ∫ x, windowPart (periodWindow n) u p x ^ 2 :=
        Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          (integral_mollify_windowPart_sq_le hn u hu p k) (hν0 p.1)
    _ = ∫ x, ∑ p : Fin m × Bool, ν p.1 * windowPart (periodWindow n) u p x ^ 2 := e
    _ ≤ n * ∫ x in (0 : ℝ)..1, φ x ^ 2 := integral_windowDensity_le n u hu ν hper hρ

end LiebThirringSum
