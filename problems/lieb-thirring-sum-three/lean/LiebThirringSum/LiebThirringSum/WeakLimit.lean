import LiebThirringSum.LocalCompactness
import LiebThirringSum.CubeFamily
import LiebThirringSum.Bridge

set_option autoImplicit false

/-!
# Weak derivatives under `L²` limits, and the constrained quadratic form

* `isWeakPartialDeriv_of_tendsto`: if `∂_i uₙ = gₙ` weakly for every `n`, `∫ |uₙ - u|² → 0` and
  `∫ |gₙ - g|² → 0`, then `∂_i u = g` weakly.
* `tendsto_integral_weight_sq`: `∫ w |fₙ|² → ∫ w |f|²` along `∫ |fₙ - f|² → 0` for a bounded
  measurable weight `0 ≤ w ≤ M`.
* `unitConstraintSet e`: the pairs `(u, G)` with `u ∈ H¹(ℝ³)` of weak gradient `G`, `∫ |u|² = 1`
  and `⟨e_j, u⟩ = 0` for every `j`; `formValue V (u, G) = Σ_i ∫ |G_i|² - ∫ V |u|²`.
* `neg_le_formValue`: `q ≥ -M` on the constraint set for `0 ≤ V ≤ M`.
* `exists_potential_formValue_neg`: a potential `0 ≤ V ≤ M` vanishing outside the unit ball, in
  `L^{5/2}(ℝ³)`, for which the infimum of `q` over the constraint set of the empty family is
  negative.
-/

open MeasureTheory Filter Set Function
open scoped Topology ENNReal ContDiff

namespace LiebThirringSum

/-- `dist² = ∫ |f - g|²` for the classes of `f, g ∈ L²(ℝ³)`. -/
theorem dist_toLp_sq {f g : E3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, ‖f x - g x‖ ^ 2 := by
  rw [dist_edist, Lp.edist_toLp_toLp, ← ENNReal.toReal_pow, eLpNorm_two_sq,
    lintegral_enorm_sq_eq_ofReal (hf.sub hg),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ sq_nonneg _)]
  rfl

/-- `‖f‖² = ∫ |f|²` for the class of `f ∈ L²(ℝ³)`. -/
theorem norm_toLp_sq {f : E3 → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [Lp.norm_toLp, ← ENNReal.toReal_pow, eLpNorm_two_sq, lintegral_enorm_sq_eq_ofReal hf,
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ sq_nonneg _)]

/-- The classes converge in `L²(ℝ³)` when `∫ |fₙ - g|² → 0`. -/
theorem tendsto_toLp_of_integral {f : ℕ → E3 → ℂ} {g : E3 → ℂ} (hf : ∀ n, MemLp (f n) 2)
    (hg : MemLp g 2) (h : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have e : (fun n ↦ dist ((hf n).toLp (f n)) (hg.toLp g)) =
      fun n ↦ Real.sqrt (∫ x, ‖f n x - g x‖ ^ 2) := by
    funext n
    rw [← dist_toLp_sq (hf n) hg, Real.sqrt_sq dist_nonneg]
  rw [e]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h
  rw [Real.sqrt_zero] at h2
  exact h2

/-- The pairing `⟨a, ·⟩` is continuous along `∫ |fₙ - g|² → 0`. -/
theorem tendsto_l2Inner_right {a : E3 → ℂ} (ha : MemLp a 2) {f : ℕ → E3 → ℂ} {g : E3 → ℂ}
    (hf : ∀ n, MemLp (f n) 2) (hg : MemLp g 2)
    (h : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ l2Inner a (f n)) atTop (𝓝 (l2Inner a g)) := by
  have e : ∀ {b : E3 → ℂ} (hb : MemLp b 2), l2Inner a b = inner ℂ (ha.toLp a) (hb.toLp b) := by
    intro b hb
    rw [inner_eq_l2Inner]
    unfold l2Inner
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have e' : (fun n ↦ l2Inner a (f n)) = fun n ↦ inner ℂ (ha.toLp a) ((hf n).toLp (f n)) :=
    funext fun n ↦ e (hf n)
  rw [e', e hg]
  exact tendsto_const_nhds.inner (tendsto_toLp_of_integral hf hg h)

/-- `∫ fₙ c → ∫ g c` for `c ∈ L²(ℝ³)` along `∫ |fₙ - g|² → 0`. -/
theorem tendsto_integral_mul_of_tendsto {c : E3 → ℂ} (hc : MemLp c 2) {f : ℕ → E3 → ℂ}
    {g : E3 → ℂ} (hf : ∀ n, MemLp (f n) 2) (hg : MemLp g 2)
    (h : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f n x * c x) atTop (𝓝 (∫ x, g x * c x)) := by
  have pair : ∀ b : E3 → ℂ, ∫ x, b x * c x = l2Inner (fun x ↦ starRingEnd ℂ (c x)) b := by
    intro b
    unfold l2Inner
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.conj_conj]
    ring
  rw [show (fun n ↦ ∫ x, f n x * c x) = fun n ↦ l2Inner (fun x ↦ starRingEnd ℂ (c x)) (f n) from
    funext fun n ↦ pair (f n), pair g]
  exact tendsto_l2Inner_right (memLp_conj hc) hf hg h

/-- **Weak derivatives are closed under `L²` limits.** If `∂_i uₙ = gₙ` weakly for every `n`,
`∫ |uₙ - u|² → 0` and `∫ |gₙ - g|² → 0`, all functions in `L²(ℝ³)`, then `∂_i u = g` weakly. -/
theorem isWeakPartialDeriv_of_tendsto {u g : ℕ → E3 → ℂ} {u₀ g₀ : E3 → ℂ} {i : Fin 3}
    (hu : ∀ n, MemLp (u n) 2) (hg : ∀ n, MemLp (g n) 2) (hu₀ : MemLp u₀ 2) (hg₀ : MemLp g₀ 2)
    (hd : ∀ n, IsWeakPartialDeriv (u n) (g n) i)
    (hul : Tendsto (fun n ↦ ∫ x, ‖u n x - u₀ x‖ ^ 2) atTop (𝓝 0))
    (hgl : Tendsto (fun n ↦ ∫ x, ‖g n x - g₀ x‖ ^ 2) atTop (𝓝 0)) :
    IsWeakPartialDeriv u₀ g₀ i := by
  intro φ hφ hφc
  have hχL : MemLp (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 :=
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _)
  have hφL : MemLp φ 2 := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hL := tendsto_integral_mul_of_tendsto hχL hu hu₀ hul
  have hR := tendsto_integral_mul_of_tendsto hφL hg hg₀ hgl
  exact tendsto_nhds_unique (hL.congr fun n ↦ hd n φ hφ hφc) hR.neg

/-- `∫ w |u|² ≤ M ∫ |u|²` for `0 ≤ w ≤ M` and `u ∈ L²(ℝ³)`. -/
theorem integral_potential_le {w : E3 → ℝ} {M : ℝ} (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M)
    {u : E3 → ℂ} (hu : MemLp u 2) :
    ∫ x, w x * ‖u x‖ ^ 2 ≤ M * ∫ x, ‖u x‖ ^ 2 := by
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x ↦ mul_nonneg (hw0 x) (sq_nonneg _))
    (((memLp_two_iff_integrable_sq_norm hu.1).1 hu).const_mul M)
    (Eventually.of_forall fun x ↦ ?_)
  exact mul_le_mul_of_nonneg_right (hwM x) (sq_nonneg _)

/-- `∫ w |fₙ|² → ∫ w |f|²` along `∫ |fₙ - f|² → 0` for a measurable weight `0 ≤ w ≤ M`. -/
theorem tendsto_integral_weight_sq {w : E3 → ℝ} {M : ℝ} (hwm : AEStronglyMeasurable w volume)
    (hw0 : ∀ x, 0 ≤ w x) (hwM : ∀ x, w x ≤ M) {f : ℕ → E3 → ℂ} {g : E3 → ℂ}
    (hf : ∀ n, MemLp (f n) 2) (hg : MemLp g 2)
    (h : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, w x * ‖f n x‖ ^ 2) atTop (𝓝 (∫ x, w x * ‖g x‖ ^ 2)) := by
  obtain ⟨s, hs⟩ : ∃ s : E3 → ℂ, s = fun x ↦ ((Real.sqrt (w x) : ℝ) : ℂ) := ⟨_, rfl⟩
  have hsx : ∀ x, s x = ((Real.sqrt (w x) : ℝ) : ℂ) := fun x ↦ by rw [hs]
  have hsm : AEStronglyMeasurable s volume := by
    rw [hs]
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Real.continuous_sqrt.comp_aestronglyMeasurable hwm)
  have hsb : ∀ x, ‖s x‖ ≤ Real.sqrt M := fun x ↦ by
    rw [hsx, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hwM x)
  have hmem : ∀ {a : E3 → ℂ}, MemLp a 2 → MemLp (fun x ↦ s x * a x) 2 := fun ha ↦
    ha.of_le_mul (hsm.mul ha.1) (Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hsb x) (norm_nonneg _))
  have hsq : ∀ (z : ℂ) (x : E3), ‖s x * z‖ ^ 2 = w x * ‖z‖ ^ 2 := fun z x ↦ by
    rw [norm_mul, mul_pow, hsx, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hw0 x)]
  have hnorm : ∀ {a : E3 → ℂ} (ha : MemLp a 2),
      ‖(hmem ha).toLp (fun x ↦ s x * a x)‖ ^ 2 = ∫ x, w x * ‖a x‖ ^ 2 := by
    intro a ha
    rw [norm_toLp_sq (hmem ha)]
    simp only [hsq]
  have hconv : Tendsto (fun n ↦ (hmem (hf n)).toLp (fun x ↦ s x * f n x)) atTop
      (𝓝 ((hmem hg).toLp (fun x ↦ s x * g x))) := by
    refine tendsto_toLp_of_integral (fun n ↦ hmem (hf n)) (hmem hg) ?_
    refine squeeze_zero (fun n ↦ integral_nonneg fun x ↦ sq_nonneg _) (fun n ↦ ?_)
      (by simpa using h.const_mul M)
    calc ∫ x, ‖s x * f n x - s x * g x‖ ^ 2 = ∫ x, w x * ‖f n x - g x‖ ^ 2 := by
          simp only [← mul_sub, hsq]
      _ ≤ M * ∫ x, ‖f n x - g x‖ ^ 2 := integral_potential_le hw0 hwM ((hf n).sub hg)
  have e1 : (fun n ↦ ∫ x, w x * ‖f n x‖ ^ 2) =
      fun n ↦ ‖(hmem (hf n)).toLp (fun x ↦ s x * f n x)‖ ^ 2 :=
    funext fun n ↦ (hnorm (hf n)).symm
  rw [e1, ← hnorm hg]
  exact (hconv.norm).pow 2

/-- The constraint set of the variational problem: `u ∈ H¹(ℝ³)` with weak gradient `G`,
`∫ |u|² = 1` and `⟨e_j, u⟩ = 0` for every `j`. -/
def unitConstraintSet {k : ℕ} (e : Fin k → E3 → ℂ) : Set ((E3 → ℂ) × (Fin 3 → E3 → ℂ)) :=
  {p | IsH1WithGradient p.1 p.2 ∧ ∫ x, ‖p.1 x‖ ^ 2 = 1 ∧ ∀ j, l2Inner (e j) p.1 = 0}

/-- The quadratic form `q(u, G) = Σ_i ∫ |G_i|² - ∫ V |u|²` of `-Δ - V`. -/
noncomputable def formValue (V : E3 → ℝ) (p : (E3 → ℂ) × (Fin 3 → E3 → ℂ)) : ℝ :=
  (∑ i : Fin 3, ∫ x, ‖p.2 i x‖ ^ 2) - ∫ x, V x * ‖p.1 x‖ ^ 2

/-- `q ≥ -M` on the constraint set for `0 ≤ V ≤ M`. -/
theorem neg_le_formValue {V : E3 → ℝ} {M : ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M)
    {k : ℕ} {e : Fin k → E3 → ℂ} {p : (E3 → ℂ) × (Fin 3 → E3 → ℂ)}
    (hp : p ∈ unitConstraintSet e) : -M ≤ formValue V p := by
  have h1 := integral_potential_le hV0 hVM hp.1.1
  rw [hp.2.1, mul_one] at h1
  have h2 : 0 ≤ ∑ i : Fin 3, ∫ x, ‖p.2 i x‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _
  unfold formValue
  linarith

/-- The values of `q` on the constraint set are bounded below. -/
theorem bddBelow_formValue {V : E3 → ℝ} {M : ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M)
    {k : ℕ} (e : Fin k → E3 → ℂ) : BddBelow (formValue V '' unitConstraintSet e) := by
  refine ⟨-M, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact neg_le_formValue hV0 hVM hp

/-- A unit function in `H¹(ℝ³)` vanishing outside the open unit ball. -/
theorem exists_unit_h1_supported_ball :
    ∃ (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ), IsH1WithGradient u G ∧ ∫ x, ‖u x‖ ^ 2 = 1 ∧
      ∀ x, x ∉ Metric.ball (0 : E3) 1 → u x = 0 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : E3 → ℂ,
      φ = fun x ↦ (((bumpOfRadius one_pos).normed volume x : ℝ) : ℂ) := ⟨_, rfl⟩
  have hc : ContDiff ℝ ∞ φ := by
    rw [hφ]
    exact Complex.ofRealCLM.contDiff.comp (bumpOfRadius one_pos).contDiff_normed
  have hs : HasCompactSupport φ := by
    rw [hφ]
    exact (bumpOfRadius one_pos).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hzero : ∀ x, x ∉ Metric.ball (0 : E3) 1 → φ x = 0 := by
    intro x hx
    have h1 : (bumpOfRadius one_pos).normed volume x = 0 := by
      rw [← Function.notMem_support, ContDiffBump.support_normed_eq]
      exact hx
    simp only [hφ, h1, Complex.ofReal_zero]
  have hH := isH1_of_contDiff hc hs
  have hpos : 0 < ∫ x, ‖φ x‖ ^ 2 := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ sq_nonneg _)
      ((memLp_two_iff_integrable_sq_norm hH.1.1).1 hH.1)]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E3) one_pos) (measure_mono ?_)
    intro x hx
    have h1 : (bumpOfRadius one_pos).normed volume x ≠ 0 := by
      rw [← Function.mem_support, ContDiffBump.support_normed_eq]
      exact hx
    have h2 : φ x ≠ 0 := by simpa [hφ] using h1
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 h2)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (Real.sqrt (∫ x, ‖φ x‖ ^ 2))⁻¹ := ⟨_, rfl⟩
  refine ⟨fun x ↦ (c : ℂ) * φ x, fun i x ↦ (c : ℂ) * fderiv ℝ φ x (EuclideanSpace.single i 1),
    isH1_const_mul (c : ℂ) hH, ?_, fun x hx ↦ by simp [hzero x hx]⟩
  have e : ∀ x, ‖(c : ℂ) * φ x‖ ^ 2 = c ^ 2 * ‖φ x‖ ^ 2 := fun x ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  change ∫ x, ‖(c : ℂ) * φ x‖ ^ 2 = 1
  simp only [e]
  rw [integral_const_mul, hcdef, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

/-- The hypotheses of the variational problem are met at one potential: `V = (T + 1) V₀` with
`T` the kinetic energy of a unit function supported in the unit ball, `0 ≤ V ≤ T + 1`, `V = 0`
outside the unit ball, `V ∈ L^{5/2}(ℝ³)`; the constraint set of the empty family is nonempty and
the infimum of `q` over it is at most `-1`. -/
theorem exists_potential_formValue_neg :
    ∃ (V : E3 → ℝ) (M : ℝ), AEStronglyMeasurable V volume ∧ (∀ x, 0 ≤ V x) ∧ (∀ x, V x ≤ M) ∧
      (∀ x, 1 < ‖x‖ → V x = 0) ∧ MemLp V (5 / 2) ∧
      (unitConstraintSet (fun _ : Fin 0 ↦ (0 : E3 → ℂ))).Nonempty ∧
      sInf (formValue V '' unitConstraintSet (fun _ : Fin 0 ↦ (0 : E3 → ℂ))) < 0 := by
  obtain ⟨u, G, hH, h1, h0⟩ := exists_unit_h1_supported_ball
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ sq_nonneg _
  have hV₀1 : ∀ x, V₀ x ≤ 1 := fun x ↦ by
    unfold V₀
    by_cases hx : x ∈ Metric.ball (0 : E3) 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      exact zero_le_one
  have hVm : AEStronglyMeasurable (fun x ↦ (T + 1) * V₀ x) volume := by
    unfold V₀
    exact ((stronglyMeasurable_const.indicator measurableSet_ball).aestronglyMeasurable).const_mul _
  have hV0 : ∀ x, 0 ≤ (T + 1) * V₀ x := fun x ↦ mul_nonneg (by linarith) (V₀_nonneg x)
  have hVM : ∀ x, (T + 1) * V₀ x ≤ T + 1 := fun x ↦ by
    have := mul_le_mul_of_nonneg_left (hV₀1 x) (show (0 : ℝ) ≤ T + 1 by linarith)
    linarith
  have hVR : ∀ x : E3, 1 < ‖x‖ → (T + 1) * V₀ x = 0 := fun x hx ↦ by
    have hx' : x ∉ Metric.ball (0 : E3) 1 := by
      rw [mem_ball_zero_iff]
      linarith
    unfold V₀
    rw [Set.indicator_of_notMem hx', mul_zero]
  have hmem : (u, G) ∈ unitConstraintSet (fun _ : Fin 0 ↦ (0 : E3 → ℂ)) :=
    ⟨hH, h1, fun j ↦ j.elim0⟩
  have hpt : ∀ x, (T + 1) * V₀ x * ‖u x‖ ^ 2 = (T + 1) * ‖u x‖ ^ 2 := fun x ↦ by
    by_cases hx : x ∈ Metric.ball (0 : E3) 1
    · unfold V₀
      rw [Set.indicator_of_mem hx, mul_one]
    · rw [h0 x hx, norm_zero]
      ring
  have hq : formValue (fun x ↦ (T + 1) * V₀ x) (u, G) = -1 := by
    simp only [formValue, hpt]
    rw [integral_const_mul, h1, ← hT]
    ring
  refine ⟨fun x ↦ (T + 1) * V₀ x, T + 1, hVm, hV0, hVM, hVR,
    memLp_of_le_of_eq_zero hVm hV0 hVM hVR, ⟨_, hmem⟩, ?_⟩
  calc sInf (formValue (fun x ↦ (T + 1) * V₀ x) '' unitConstraintSet (fun _ : Fin 0 ↦ (0 : E3 → ℂ)))
        ≤ formValue (fun x ↦ (T + 1) * V₀ x) (u, G) :=
        csInf_le (bddBelow_formValue hV0 hVM _) ⟨_, hmem, rfl⟩
    _ = -1 := hq
    _ < 0 := by norm_num

end LiebThirringSum
