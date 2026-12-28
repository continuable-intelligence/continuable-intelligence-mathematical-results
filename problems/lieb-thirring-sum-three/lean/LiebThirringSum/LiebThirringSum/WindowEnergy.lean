import Mathlib
import LiebThirringSum.WindowBessel
import LiebThirringSum.TwistCopies

set_option autoImplicit false

/-!
# The energy of the trapezoid window of a torus state

For `2 ≤ n` let `c_n x = max 0 (min 1 (min x (n - x)))`, the trapezoid window of `n` periods,
with slope `c_n' = 1` on `(0, 1]`, `0` on `(1, n - 1]`, `-1` on `(n - 1, n]` and `0` off `(0, n]`.
For a torus state `u_j` (derivative `u_j'` off a countable set `S`) the window parts
`windowPart c_n u p` (real and imaginary parts of `c_n u_j`) have the derivative
`windowPartDeriv = c_n' Part(u_j) + c_n Part(u_j')` off `S ∪ {0, 1, n - 1, n}`, and
`∑_p ν_p ∫ windowPartDeriv_p² ≤ (√T_n + √(2N))²` with `T_n = ∑_j ν_j ∫₀ⁿ ‖u_j'‖²` and
`N = ∫₀¹ φ²`: Minkowski's inequality in the weighted `L²` sum (by a discriminant) and
`∫₀ⁿ c_n'² φ² = ∫₀¹ φ² + ∫_{n-1}^n φ² = 2N`. The density `ρ_w = ∑_p ν_p windowPart_p² = c_n² φ²`
satisfies `∫ ρ_w ≤ n N` and `(n - 2) Y ≤ ∫ ρ_w²` with `Y = ∫₀¹ (φ²)²`.

* `periodWindow`, `periodWindowSlope`, `hasDerivAt_periodWindow`;
* `windowPartDeriv`, `hasDerivAt_windowPart`, `intervalIntegrable_windowPartDeriv_sq`;
* `sum_integral_norm_add_sq_le`: Minkowski in the weighted `L²` sum on an interval;
* `integral_periodWindowSlope_sq_mul`: `∫₀ⁿ c_n'² g = ∫₀¹ g + ∫_{n-1}^n g`;
* `sum_windowPartDeriv_sq_le`: the window energy;
* `integral_windowDensity_le`, `integral_windowDensity_sq_ge`: the mass and the square of `ρ_w`.
-/

open MeasureTheory Set
open scoped Interval

namespace LiebThirringSum

/-- The trapezoid window of `n` periods. -/
noncomputable def periodWindow (n x : ℝ) : ℝ := max 0 (min 1 (min x (n - x)))

/-- The slope of the window: `1` on `(0, 1]`, `-1` on `(n - 1, n]`, `0` elsewhere. -/
noncomputable def periodWindowSlope (n x : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) x - (Ioc (n - 1) n).indicator (fun _ ↦ (1 : ℝ)) x

theorem continuous_periodWindow (n : ℝ) : Continuous (periodWindow n) :=
  continuous_const.max
    (continuous_const.min (continuous_id.min (continuous_const.sub continuous_id)))

theorem periodWindow_nonneg (n x : ℝ) : 0 ≤ periodWindow n x := le_max_left _ _

theorem periodWindow_le_one (n x : ℝ) : periodWindow n x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

theorem periodWindow_sq_le_one (n x : ℝ) : periodWindow n x ^ 2 ≤ 1 := by
  nlinarith [periodWindow_nonneg n x, periodWindow_le_one n x]

theorem periodWindow_eq_zero {n x : ℝ} (hx : x ∉ Icc 0 n) : periodWindow n x = 0 := by
  have h : min x (n - x) ≤ 0 := by
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h
    · exact (min_le_left _ _).trans h.le
    · exact (min_le_right _ _).trans (by linarith)
  exact max_eq_left ((min_le_right _ _).trans h)

theorem periodWindow_eq_one {n x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ n - 1) : periodWindow n x = 1 := by
  unfold periodWindow
  rw [min_eq_left (le_min h1 (by linarith)), max_eq_right zero_le_one]

theorem measurable_periodWindowSlope (n : ℝ) : Measurable (periodWindowSlope n) := by
  unfold periodWindowSlope
  exact (measurable_const.indicator measurableSet_Ioc).sub
    (measurable_const.indicator measurableSet_Ioc)

theorem periodWindowSlope_of_mem_left {n x : ℝ} (hn : 2 ≤ n) (hx : x ∈ Ioc (0 : ℝ) 1) :
    periodWindowSlope n x = 1 := by
  have h : x ∉ Ioc (n - 1) n := fun h ↦ by linarith [h.1, hx.2]
  simp only [periodWindowSlope, indicator_of_mem hx, indicator_of_notMem h, sub_zero]

theorem periodWindowSlope_of_mem_mid {n x : ℝ} (hx : x ∈ Ioc (1 : ℝ) (n - 1)) :
    periodWindowSlope n x = 0 := by
  have h1 : x ∉ Ioc (0 : ℝ) 1 := fun h ↦ by linarith [h.2, hx.1]
  have h2 : x ∉ Ioc (n - 1) n := fun h ↦ by linarith [h.1, hx.2]
  simp only [periodWindowSlope, indicator_of_notMem h1, indicator_of_notMem h2, sub_zero]

theorem periodWindowSlope_of_mem_right {n x : ℝ} (hn : 2 ≤ n) (hx : x ∈ Ioc (n - 1) n) :
    periodWindowSlope n x = -1 := by
  have h1 : x ∉ Ioc (0 : ℝ) 1 := fun h ↦ by linarith [h.2, hx.1]
  simp only [periodWindowSlope, indicator_of_notMem h1, indicator_of_mem hx, zero_sub]

theorem periodWindowSlope_eq_zero {n x : ℝ} (hn : 2 ≤ n) (hx : x ∉ Ioc 0 n) :
    periodWindowSlope n x = 0 := by
  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
  have h1 : x ∉ Ioc (0 : ℝ) 1 := fun h ↦ by rcases hx with hx | hx <;> linarith [h.1, h.2]
  have h2 : x ∉ Ioc (n - 1) n := fun h ↦ by rcases hx with hx | hx <;> linarith [h.1, h.2]
  simp only [periodWindowSlope, indicator_of_notMem h1, indicator_of_notMem h2, sub_zero]

theorem periodWindowSlope_sq_le_one (n x : ℝ) : periodWindowSlope n x ^ 2 ≤ 1 := by
  unfold periodWindowSlope
  by_cases h1 : x ∈ Ioc (0 : ℝ) 1 <;> by_cases h2 : x ∈ Ioc (n - 1) n <;>
    simp only [indicator_of_mem, indicator_of_notMem, h1, h2, not_false_eq_true] <;> norm_num

/-- The window is affine on the five open pieces cut by `0, 1, n - 1, n`. -/
theorem hasDerivAt_periodWindow {n x : ℝ} (hn : 2 ≤ n) (h0 : x ≠ 0) (h1 : x ≠ 1)
    (h2 : x ≠ n - 1) (h3 : x ≠ n) :
    HasDerivAt (periodWindow n) (periodWindowSlope n x) x := by
  rcases lt_or_gt_of_ne h0 with hx0 | hx0
  · rw [periodWindowSlope_eq_zero hn (fun h ↦ by linarith [h.1])]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx0] with y hy
    exact periodWindow_eq_zero fun h ↦ by linarith [h.1, mem_Iio.1 hy]
  rcases lt_or_gt_of_ne h1 with hx1 | hx1
  · rw [periodWindowSlope_of_mem_left hn ⟨hx0, hx1.le⟩]
    refine (hasDerivAt_id' x).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx0 hx1] with y hy
    unfold periodWindow
    rw [min_eq_left (by linarith [hy.1, hy.2] : y ≤ n - y), min_eq_right hy.2.le,
      max_eq_right hy.1.le]
  rcases lt_or_gt_of_ne h2 with hx2 | hx2
  · rw [periodWindowSlope_of_mem_mid ⟨hx1, hx2.le⟩]
    refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
    exact periodWindow_eq_one hy.1.le hy.2.le
  rcases lt_or_gt_of_ne h3 with hx3 | hx3
  · rw [periodWindowSlope_of_mem_right hn ⟨hx2, hx3.le⟩]
    refine ((hasDerivAt_id' x).const_sub n).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hx2 hx3] with y hy
    unfold periodWindow
    rw [min_eq_right (by linarith [hy.1, hy.2] : n - y ≤ y),
      min_eq_right (by linarith [hy.1] : n - y ≤ 1),
      max_eq_right (by linarith [hy.2] : (0 : ℝ) ≤ n - y)]
  · rw [periodWindowSlope_eq_zero hn (fun h ↦ by linarith [h.2])]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx3] with y hy
    exact periodWindow_eq_zero fun h ↦ by linarith [h.2, mem_Ioi.1 hy]

/-- The derivative of the window part `windowPart (periodWindow n) u p`:
`c_n' Part(u_j) + c_n Part(u_j')`, `Part` the real (`false`) or imaginary (`true`) part. -/
noncomputable def windowPartDeriv (n : ℝ) {m : ℕ} (u u' : Fin m → ℝ → ℂ) (p : Fin m × Bool)
    (x : ℝ) : ℝ :=
  periodWindowSlope n x * (if p.2 then (u p.1 x).im else (u p.1 x).re)
    + periodWindow n x * (if p.2 then (u' p.1 x).im else (u' p.1 x).re)

theorem continuous_windowPart (n : ℝ) {m : ℕ} (u : Fin m → ℝ → ℂ) (hu : ∀ j, Continuous (u j))
    (p : Fin m × Bool) : Continuous (windowPart (periodWindow n) u p) := by
  rcases p with ⟨j, b⟩
  cases b
  · exact (continuous_periodWindow n).mul (Complex.continuous_re.comp (hu j))
  · exact (continuous_periodWindow n).mul (Complex.continuous_im.comp (hu j))

theorem windowPart_eq_zero {n : ℝ} {m : ℕ} (u : Fin m → ℝ → ℂ) (p : Fin m × Bool) {x : ℝ}
    (hx : x ∉ Icc 0 n) : windowPart (periodWindow n) u p x = 0 := by
  simp only [windowPart, periodWindow_eq_zero hx, zero_mul]

theorem windowPartDeriv_eq_zero {n : ℝ} (hn : 2 ≤ n) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    (p : Fin m × Bool) {x : ℝ} (hx : x ∉ Icc 0 n) : windowPartDeriv n u u' p x = 0 := by
  have hx' : x ∉ Ioc 0 n := fun h ↦ hx (Ioc_subset_Icc_self h)
  simp only [windowPartDeriv, periodWindow_eq_zero hx, periodWindowSlope_eq_zero hn hx',
    zero_mul, add_zero]

/-- The window parts of a torus state are differentiable off `S ∪ {0, 1, n - 1, n}`. -/
theorem hasDerivAt_windowPart {n : ℝ} (hn : 2 ≤ n) {m : ℕ} (u u' : Fin m → ℝ → ℂ) {S : Set ℝ}
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x) (p : Fin m × Bool) {x : ℝ}
    (hx : x ∉ S ∪ {0, 1, n - 1, n}) :
    HasDerivAt (windowPart (periodWindow n) u p) (windowPartDeriv n u u' p x) x := by
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hx
  obtain ⟨hS, h0, h1, h2, h3⟩ := hx
  have hc := hasDerivAt_periodWindow hn h0 h1 h2 h3
  have hu := hd p.1 x hS
  rcases p with ⟨j, b⟩
  cases b
  · have hre : HasDerivAt (fun y ↦ (u j y).re) (u' j x).re x := by
      have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hu
      exact h
    have e : windowPart (periodWindow n) u (j, false) = fun y ↦ periodWindow n y * (u j y).re := by
      funext y
      simp [windowPart]
    have e2 : windowPartDeriv n u u' (j, false) x
        = periodWindowSlope n x * (u j x).re + periodWindow n x * (u' j x).re := by
      simp [windowPartDeriv]
    rw [e, e2]
    exact hc.mul hre
  · have him : HasDerivAt (fun y ↦ (u j y).im) (u' j x).im x := by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hu
      exact h
    have e : windowPart (periodWindow n) u (j, true) = fun y ↦ periodWindow n y * (u j y).im := by
      funext y
      simp [windowPart]
    have e2 : windowPartDeriv n u u' (j, true) x
        = periodWindowSlope n x * (u j x).im + periodWindow n x * (u' j x).im := by
      simp [windowPartDeriv]
    rw [e, e2]
    exact hc.mul him

/-- The real and imaginary parts of the derivative make up `‖c_n' u_j + c_n u_j'‖²`. -/
theorem windowPartDeriv_sq_add (n : ℝ) {m : ℕ} (u u' : Fin m → ℝ → ℂ) (j : Fin m) (x : ℝ) :
    windowPartDeriv n u u' (j, false) x ^ 2 + windowPartDeriv n u u' (j, true) x ^ 2
      = ‖(periodWindow n x : ℂ) * u' j x + (periodWindowSlope n x : ℂ) * u j x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [windowPartDeriv, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Bool.false_eq_true, if_false, if_true]
  ring

theorem intervalIntegrable_windowPartDeriv_sq {n a b : ℝ} {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j)) (hi : ∀ j, IntervalIntegrable (u' j) volume a b)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume a b) (p : Fin m × Bool) :
    IntervalIntegrable (fun x ↦ windowPartDeriv n u u' p x ^ 2) volume a b := by
  rcases p with ⟨j, t⟩
  have hbd : IntervalIntegrable (fun x ↦ 2 * ‖u j x‖ ^ 2 + 2 * ‖u' j x‖ ^ 2) volume a b :=
    ((((hu j).norm.pow 2).intervalIntegrable a b).const_mul 2).add ((hi2 j).const_mul 2)
  have hm' : AEStronglyMeasurable (u' j) (volume.restrict (Ι a b)) :=
    (hi j).def'.aestronglyMeasurable
  have hs : AEStronglyMeasurable (periodWindowSlope n) (volume.restrict (Ι a b)) :=
    (measurable_periodWindowSlope n).aestronglyMeasurable
  have hc : AEStronglyMeasurable (periodWindow n) (volume.restrict (Ι a b)) :=
    (continuous_periodWindow n).aestronglyMeasurable
  refine hbd.mono_fun ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
  · cases t
    · simp only [windowPartDeriv, Bool.false_eq_true, if_false]
      exact ((hs.mul (Complex.continuous_re.comp (hu j)).aestronglyMeasurable).add
        (hc.mul (Complex.continuous_re.comp_aestronglyMeasurable hm'))).pow 2
    · simp only [windowPartDeriv, if_true]
      exact ((hs.mul (Complex.continuous_im.comp (hu j)).aestronglyMeasurable).add
        (hc.mul (Complex.continuous_im.comp_aestronglyMeasurable hm'))).pow 2
  · have hs1 := periodWindowSlope_sq_le_one n x
    have hc1 := periodWindow_sq_le_one n x
    have key : ∀ r r' : ℝ, r ^ 2 ≤ ‖u j x‖ ^ 2 → r' ^ 2 ≤ ‖u' j x‖ ^ 2 →
        (periodWindowSlope n x * r + periodWindow n x * r') ^ 2
          ≤ 2 * ‖u j x‖ ^ 2 + 2 * ‖u' j x‖ ^ 2 := by
      intro r r' hr hr'
      have e1 : (periodWindowSlope n x * r) ^ 2 ≤ ‖u j x‖ ^ 2 := by
        rw [mul_pow]
        nlinarith [sq_nonneg r]
      have e2 : (periodWindow n x * r') ^ 2 ≤ ‖u' j x‖ ^ 2 := by
        rw [mul_pow]
        nlinarith [sq_nonneg r']
      nlinarith [sq_nonneg (periodWindowSlope n x * r - periodWindow n x * r')]
    have hre : ∀ z : ℂ, z.re ^ 2 ≤ ‖z‖ ^ 2 := fun z ↦ by
      rw [Complex.sq_norm, sq]; exact Complex.re_sq_le_normSq z
    have him : ∀ z : ℂ, z.im ^ 2 ≤ ‖z‖ ^ 2 := fun z ↦ by
      rw [Complex.sq_norm, sq]; exact Complex.im_sq_le_normSq z
    dsimp only
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (by positivity)]
    cases t
    · simpa [windowPartDeriv] using key _ _ (hre _) (hre _)
    · simpa [windowPartDeriv] using key _ _ (him _) (him _)

/-- Minkowski's inequality in the weighted `L²` sum on an interval, by the discriminant of
`s ↦ ∑_j ν_j ∫ ‖s A_j - B_j‖² ≥ 0`. -/
theorem sum_integral_norm_add_sq_le {a b : ℝ} (hab : a ≤ b) {m : ℕ} (A B : Fin m → ℝ → ℂ)
    (ν : Fin m → ℝ) (hν : ∀ j, 0 ≤ ν j)
    (hA : ∀ j, IntervalIntegrable (fun x ↦ ‖A j x‖ ^ 2) volume a b)
    (hB : ∀ j, IntervalIntegrable (fun x ↦ ‖B j x‖ ^ 2) volume a b)
    (hAB : ∀ j, IntervalIntegrable (fun x ↦ ‖A j x + B j x‖ ^ 2) volume a b) :
    ∑ j, ν j * ∫ x in a..b, ‖A j x + B j x‖ ^ 2
      ≤ (√(∑ j, ν j * ∫ x in a..b, ‖A j x‖ ^ 2) + √(∑ j, ν j * ∫ x in a..b, ‖B j x‖ ^ 2)) ^ 2 := by
  set P := ∑ j, ν j * ∫ x in a..b, ‖A j x‖ ^ 2 with hPdef
  set Q := ∑ j, ν j * ∫ x in a..b, ‖B j x‖ ^ 2 with hQdef
  set X := ∑ j, ν j * ∫ x in a..b, ‖A j x + B j x‖ ^ 2 with hXdef
  have hP : 0 ≤ P := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hν j) (intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _)
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (hν j) (intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _)
  have hpt : ∀ (s : ℝ) j x,
      0 ≤ (s ^ 2 + s) * ‖A j x‖ ^ 2 + (1 + s) * ‖B j x‖ ^ 2 - s * ‖A j x + B j x‖ ^ 2 := by
    intro s j x
    have e : (s ^ 2 + s) * ‖A j x‖ ^ 2 + (1 + s) * ‖B j x‖ ^ 2 - s * ‖A j x + B j x‖ ^ 2
        = ‖(s : ℂ) * A j x - B j x‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
      ring
    rw [e]
    positivity
  have hq : ∀ s : ℝ, 0 ≤ P * (s * s) + (P + Q - X) * s + Q := by
    intro s
    have hj : ∀ j, ν j * ((s ^ 2 + s) * (∫ x in a..b, ‖A j x‖ ^ 2)
        + (1 + s) * (∫ x in a..b, ‖B j x‖ ^ 2) - s * ∫ x in a..b, ‖A j x + B j x‖ ^ 2)
        = (s ^ 2 + s) * (ν j * ∫ x in a..b, ‖A j x‖ ^ 2)
          + (1 + s) * (ν j * ∫ x in a..b, ‖B j x‖ ^ 2)
          - s * (ν j * ∫ x in a..b, ‖A j x + B j x‖ ^ 2) := fun j ↦ by ring
    have h1 : ∀ j, 0 ≤ ν j * ((s ^ 2 + s) * (∫ x in a..b, ‖A j x‖ ^ 2)
        + (1 + s) * (∫ x in a..b, ‖B j x‖ ^ 2) - s * ∫ x in a..b, ‖A j x + B j x‖ ^ 2) := by
      intro j
      refine mul_nonneg (hν j) ?_
      have hint := intervalIntegral.integral_nonneg (μ := volume) hab fun x _ ↦ hpt s j x
      rwa [intervalIntegral.integral_sub (((hA j).const_mul _).add ((hB j).const_mul _))
          ((hAB j).const_mul _),
        intervalIntegral.integral_add ((hA j).const_mul _) ((hB j).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hint
    have h2 := Finset.sum_nonneg fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) ↦ h1 j
    rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  have hsP : √P ^ 2 = P := Real.sq_sqrt hP
  have hsQ : √Q ^ 2 = Q := Real.sq_sqrt hQ
  have ht : 0 ≤ 2 * (√P * √Q) := by positivity
  have hsq : (X - P - Q) ^ 2 ≤ (2 * (√P * √Q)) ^ 2 := by
    have : (2 * (√P * √Q)) ^ 2 = 4 * P * Q := by
      rw [mul_pow, mul_pow, hsP, hsQ]
      ring
    rw [this]
    nlinarith [hd]
  have hle : X - P - Q ≤ 2 * (√P * √Q) := abs_le_of_sq_le_sq' hsq ht |>.2
  nlinarith [hle, hsP, hsQ]

theorem intervalIntegrable_periodWindowSlope_sq_mul (n : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    (a b : ℝ) : IntervalIntegrable (fun x ↦ periodWindowSlope n x ^ 2 * g x) volume a b := by
  refine (hg.intervalIntegrable a b).mono_fun
    (((measurable_periodWindowSlope n).pow_const 2).aestronglyMeasurable.mul
      hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [norm_mul]
  have h1 : ‖periodWindowSlope n x ^ 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact periodWindowSlope_sq_le_one n x
  calc ‖periodWindowSlope n x ^ 2‖ * ‖g x‖ ≤ 1 * ‖g x‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖g x‖ := one_mul _

/-- The slope of the window sees the two end periods only: `∫₀ⁿ c_n'² g = ∫₀¹ g + ∫_{n-1}^n g`. -/
theorem integral_periodWindowSlope_sq_mul {n : ℝ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ x in (0 : ℝ)..n, periodWindowSlope n x ^ 2 * g x
      = (∫ x in (0 : ℝ)..1, g x) + ∫ x in (n - 1)..n, g x := by
  have hI := intervalIntegrable_periodWindowSlope_sq_mul n hg
  have h1 : ∫ x in (0 : ℝ)..1, periodWindowSlope n x ^ 2 * g x = ∫ x in (0 : ℝ)..1, g x := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le zero_le_one] at hx
    rw [periodWindowSlope_of_mem_left hn hx]
    ring
  have h2 : ∫ x in (1 : ℝ)..(n - 1), periodWindowSlope n x ^ 2 * g x
      = ∫ x in (1 : ℝ)..(n - 1), (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le (by linarith)] at hx
    rw [periodWindowSlope_of_mem_mid hx]
    ring
  have h3 : ∫ x in (n - 1)..n, periodWindowSlope n x ^ 2 * g x = ∫ x in (n - 1)..n, g x := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx ↦ ?_)
    rw [uIoc_of_le (by linarith)] at hx
    rw [periodWindowSlope_of_mem_right hn hx]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (n - 1)) (hI (n - 1) n),
    ← intervalIntegral.integral_add_adjacent_intervals (hI 0 1) (hI 1 (n - 1)), h1, h2, h3,
    intervalIntegral.integral_zero, add_zero]

/-- The window energy of a torus state: for `2 ≤ n`,
`∑_p ν_p ∫ windowPartDeriv_p² ≤ (√T_n + √(2N))²` with `T_n = ∑_j ν_j ∫₀ⁿ ‖u_j'‖²` and
`N = ∫₀¹ φ²`, by Minkowski in the weighted `L²` sum and `∫₀ⁿ c_n'² φ² = 2N`. -/
theorem sum_windowPartDeriv_sq_le {n : ℝ} (hn : 2 ≤ n) {m : ℕ} (u u' : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j)) (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun x ↦ ‖u' j x‖ ^ 2) volume 0 n)
    (ν : Fin m → ℝ) (hν0 : ∀ j, 0 ≤ ν j) {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) :
    ∑ p : Fin m × Bool, ν p.1 * ∫ x, windowPartDeriv n u u' p x ^ 2
      ≤ (√(∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2)
          + √(2 * ∫ x in (0 : ℝ)..1, φ x ^ 2)) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hdp := intervalIntegrable_windowPartDeriv_sq (n := n) u u' hu hi hi2
  have hline : ∀ p : Fin m × Bool, ∫ x, windowPartDeriv n u u' p x ^ 2
      = ∫ x in (0 : ℝ)..n, windowPartDeriv n u u' p x ^ 2 := fun p ↦
    integral_eq_intervalIntegral_of_compl hn0 fun x hx ↦ by
      rw [windowPartDeriv_eq_zero hn u u' p hx]
      ring
  have hA : ∀ j, IntervalIntegrable (fun x ↦ ‖(periodWindow n x : ℂ) * u' j x‖ ^ 2) volume 0 n := by
    intro j
    have e : (fun x ↦ ‖(periodWindow n x : ℂ) * u' j x‖ ^ 2)
        = fun x ↦ periodWindow n x ^ 2 * ‖u' j x‖ ^ 2 := funext fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [e]
    exact (hi2 j).continuousOn_mul ((continuous_periodWindow n).pow 2).continuousOn
  have hB : ∀ j, IntervalIntegrable (fun x ↦ ‖(periodWindowSlope n x : ℂ) * u j x‖ ^ 2)
      volume 0 n := by
    intro j
    have e : (fun x ↦ ‖(periodWindowSlope n x : ℂ) * u j x‖ ^ 2)
        = fun x ↦ periodWindowSlope n x ^ 2 * ‖u j x‖ ^ 2 := funext fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [e]
    exact intervalIntegrable_periodWindowSlope_sq_mul n ((hu j).norm.pow 2) 0 n
  have hAB : ∀ j, IntervalIntegrable
      (fun x ↦ ‖(periodWindow n x : ℂ) * u' j x + (periodWindowSlope n x : ℂ) * u j x‖ ^ 2)
      volume 0 n := by
    intro j
    have e : (fun x ↦ ‖(periodWindow n x : ℂ) * u' j x + (periodWindowSlope n x : ℂ) * u j x‖ ^ 2)
        = fun x ↦ windowPartDeriv n u u' (j, false) x ^ 2
          + windowPartDeriv n u u' (j, true) x ^ 2 :=
      funext fun x ↦ (windowPartDeriv_sq_add n u u' j x).symm
    rw [e]
    exact (hdp (j, false)).add (hdp (j, true))
  have hsum : ∑ p : Fin m × Bool, ν p.1 * ∫ x, windowPartDeriv n u u' p x ^ 2
      = ∑ j, ν j * ∫ x in (0 : ℝ)..n,
          ‖(periodWindow n x : ℂ) * u' j x + (periodWindowSlope n x : ℂ) * u j x‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_bool, hline, hline, ← mul_add,
      ← intervalIntegral.integral_add (hdp (j, true)) (hdp (j, false))]
    congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← windowPartDeriv_sq_add]
    ring
  have hPT : ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖(periodWindow n x : ℂ) * u' j x‖ ^ 2
      ≤ ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖u' j x‖ ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on hn0 (hA j) (hi2 j) fun x _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        nlinarith [periodWindow_sq_le_one n x, sq_nonneg ‖u' j x‖])
      (hν0 j)
  have hφc : Continuous fun x ↦ φ x ^ 2 := by
    have e : (fun x ↦ φ x ^ 2) = fun x ↦ ∑ j, ν j * ‖u j x‖ ^ 2 := funext fun x ↦ (hρ x).symm
    rw [e]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hu j).norm.pow 2)
  have hp2 : Function.Periodic (fun x ↦ φ x ^ 2) 1 := fun x ↦ by simp only [hper x]
  have hQ : ∑ j, ν j * ∫ x in (0 : ℝ)..n, ‖(periodWindowSlope n x : ℂ) * u j x‖ ^ 2
      = 2 * ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
    have e1 : ∀ j, ν j * ∫ x in (0 : ℝ)..n, ‖(periodWindowSlope n x : ℂ) * u j x‖ ^ 2
        = ∫ x in (0 : ℝ)..n, ν j * (periodWindowSlope n x ^ 2 * ‖u j x‖ ^ 2) := by
      intro j
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have e3 : ∫ x in (0 : ℝ)..n, ∑ j, ν j * (periodWindowSlope n x ^ 2 * ‖u j x‖ ^ 2)
        = ∑ j, ∫ x in (0 : ℝ)..n, ν j * (periodWindowSlope n x ^ 2 * ‖u j x‖ ^ 2) :=
      intervalIntegral.integral_finsetSum fun j _ ↦
        (intervalIntegrable_periodWindowSlope_sq_mul n ((hu j).norm.pow 2) 0 n).const_mul _
    have e2 : ∀ x, ∑ j, ν j * (periodWindowSlope n x ^ 2 * ‖u j x‖ ^ 2)
        = periodWindowSlope n x ^ 2 * φ x ^ 2 := by
      intro x
      rw [← hρ x, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [Finset.sum_congr rfl fun j _ ↦ e1 j, ← e3,
      intervalIntegral.integral_congr fun x _ ↦ e2 x,
      integral_periodWindowSlope_sq_mul hn hφc]
    have h3 := hp2.intervalIntegral_add_eq (n - 1) 0
    rw [sub_add_cancel, zero_add] at h3
    rw [h3]
    ring
  rw [hsum]
  refine (sum_integral_norm_add_sq_le hn0 (fun j x ↦ (periodWindow n x : ℂ) * u' j x)
    (fun j x ↦ (periodWindowSlope n x : ℂ) * u j x) ν hν0 hA hB hAB).trans ?_
  rw [hQ]
  exact pow_le_pow_left₀ (by positivity) (add_le_add (Real.sqrt_le_sqrt hPT) le_rfl) 2

/-- The mass of the window density: `∫ ρ_w ≤ n N` with `ρ_w = ∑_p ν_p windowPart_p² = c_n² φ²`. -/
theorem integral_windowDensity_le (n : ℕ) {m : ℕ} (u : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j)) (ν : Fin m → ℝ) {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) :
    ∫ x, ∑ p : Fin m × Bool, ν p.1 * windowPart (periodWindow n) u p x ^ 2
      ≤ n * ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
  have hφc : Continuous fun x ↦ φ x ^ 2 := by
    have e : (fun x ↦ φ x ^ 2) = fun x ↦ ∑ j, ν j * ‖u j x‖ ^ 2 := funext fun x ↦ (hρ x).symm
    rw [e]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hu j).norm.pow 2)
  have hp2 : Function.Periodic (fun x ↦ φ x ^ 2) 1 := fun x ↦ by simp only [hper x]
  have e : ∀ x, ∑ p : Fin m × Bool, ν p.1 * windowPart (periodWindow n) u p x ^ 2
      = periodWindow n x ^ 2 * φ x ^ 2 := fun x ↦ by rw [sum_windowPart_sq, hρ]
  simp_rw [e]
  rw [integral_eq_intervalIntegral_of_compl (Nat.cast_nonneg n) fun x hx ↦ by
    rw [periodWindow_eq_zero hx]
    ring]
  calc ∫ x in (0 : ℝ)..n, periodWindow n x ^ 2 * φ x ^ 2 ≤ ∫ x in (0 : ℝ)..n, φ x ^ 2 :=
        intervalIntegral.integral_mono_on (Nat.cast_nonneg n)
          ((((continuous_periodWindow _).pow 2).mul hφc).intervalIntegrable _ _)
          (hφc.intervalIntegrable _ _) fun x _ ↦ by
            nlinarith [periodWindow_sq_le_one (n : ℝ) x, sq_nonneg (φ x)]
    _ = n * ∫ x in (0 : ℝ)..1, φ x ^ 2 := by
        have h := integral_periods_real n hp2 fun a b ↦ hφc.intervalIntegrable a b
        rwa [mul_one] at h

/-- The square of the window density: `(n - 2) Y ≤ ∫ ρ_w²` with `Y = ∫₀¹ (φ²)²`, since
`c_n = 1` on `[1, n - 1]`. -/
theorem integral_windowDensity_sq_ge {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (u : Fin m → ℝ → ℂ)
    (hu : ∀ j, Continuous (u j)) (ν : Fin m → ℝ) {φ : ℝ → ℝ} (hper : Function.Periodic φ 1)
    (hρ : ∀ x, ∑ j, ν j * ‖u j x‖ ^ 2 = φ x ^ 2) :
    ((n : ℝ) - 2) * ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2
      ≤ ∫ x, (∑ p : Fin m × Bool, ν p.1 * windowPart (periodWindow n) u p x ^ 2) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hφc : Continuous fun x ↦ φ x ^ 2 := by
    have e : (fun x ↦ φ x ^ 2) = fun x ↦ ∑ j, ν j * ‖u j x‖ ^ 2 := funext fun x ↦ (hρ x).symm
    rw [e]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((hu j).norm.pow 2)
  have hp4 : Function.Periodic (fun x ↦ (φ x ^ 2) ^ 2) 1 := fun x ↦ by simp only [hper x]
  have e : ∀ x, (∑ p : Fin m × Bool, ν p.1 * windowPart (periodWindow n) u p x ^ 2) ^ 2
      = (periodWindow n x ^ 2 * φ x ^ 2) ^ 2 := fun x ↦ by rw [sum_windowPart_sq, hρ]
  simp_rw [e]
  rw [integral_eq_intervalIntegral_of_compl (by linarith) fun x hx ↦ by
    rw [periodWindow_eq_zero hx]
    ring]
  have hf : Continuous fun x ↦ (periodWindow n x ^ 2 * φ x ^ 2) ^ 2 :=
    (((continuous_periodWindow _).pow 2).mul hφc).pow 2
  have hmono : ∫ x in (1 : ℝ)..(n - 1), (periodWindow n x ^ 2 * φ x ^ 2) ^ 2
      ≤ ∫ x in (0 : ℝ)..n, (periodWindow n x ^ 2 * φ x ^ 2) ^ 2 :=
    intervalIntegral.integral_mono_interval zero_le_one (by linarith) (by linarith)
      (Filter.Eventually.of_forall fun x ↦ sq_nonneg _) (hf.intervalIntegrable _ _)
  have hone : ∫ x in (1 : ℝ)..(n - 1), (periodWindow n x ^ 2 * φ x ^ 2) ^ 2
      = ∫ x in (1 : ℝ)..(n - 1), (φ x ^ 2) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le (by linarith)] at hx
    simp only [periodWindow_eq_one hx.1 hx.2]
    ring
  have hA : ∫ x in (1 : ℝ)..(n - 1), (φ x ^ 2) ^ 2
      = ((n : ℝ) - 2) * ∫ x in (1 : ℝ)..(1 + 1), (φ x ^ 2) ^ 2 := by
    have h := hp4.intervalIntegral_add_zsmul_eq ((n : ℤ) - 2) 1
      fun a b ↦ (hφc.pow 2).intervalIntegrable a b
    have e1 : (1 : ℝ) + ((n : ℤ) - 2) • (1 : ℝ) = n - 1 := by
      rw [zsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [e1] at h
    rw [h, zsmul_eq_mul]
    push_cast
    ring
  have hB : ∫ x in (1 : ℝ)..(1 + 1), (φ x ^ 2) ^ 2 = ∫ x in (0 : ℝ)..1, (φ x ^ 2) ^ 2 := by
    have h2 := hp4.intervalIntegral_add_eq 1 0
    rwa [zero_add] at h2
  rw [← hB, ← hA, ← hone]
  exact hmono

end LiebThirringSum
