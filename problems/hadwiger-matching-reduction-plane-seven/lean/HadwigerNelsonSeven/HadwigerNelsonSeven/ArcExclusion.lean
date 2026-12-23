import HadwigerNelsonSeven.PairDensityZero
import HadwigerNelsonSeven.ArcStrong

set_option autoImplicit false

/-!
# Assertion 3 of Lemma 5.2: palette transfer along an arc

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Lemma 5.2, assertion 3:

> Let z be any fixed center, possibly z = x. Suppose on an open angular arc, or locally on a union
> of such arcs, there is a smooth representation z + f = x + s(f) + t(f), s(f), t(f) ∈ S, with
> s(f), t(f) nonparallel and s a local diffeomorphism in the angular coordinate. Then almost
> everywhere on that domain, Pz(f) ∩ Px(s(f)) = ∅. (5.3)

and its proof: an inverse branch of the two-angle sum map applied to zn + rn f − x gives perturbed
representations zn + rn f = x + sn(f) + tn(f); (5.6) gives 1_{Di}(sn(f)) → 1_{Di}(s(f)) in L¹;
almost every f with sn(f) ∈ Di has sn(f) a density-one point of Di; assertion 2 makes the density of
Ai at zn + rn f zero; typicality of the sampling then gives ai(zn + rn f) 1_{Di}(sn(f)) = 0; weak-*
convergence and nonnegativity give bi(f) 1_{Di}(s(f)) = 0; a countable cover by smaller arcs proves
it on the stated domain.

Here the inverse branch is the open partial homeomorphism of mathlib's inverse function theorem
for the pair map (`exists_arc_branch`); its first coordinate has the derivative
`r sin (τ - f) / sin (τ - σ)` (`hasDerivAt_branch`, Cramer's rule). Under the representation the
source's "s a local diffeomorphism" is the condition `sin (t f - f) ≠ 0`, the form used in
`ae_palette_arc_exclusion`; `ae_arc_exclusion_of_branches` is the second half of the proof on given
branches, and `arc_exclusion_hyps_witness` is the satisfiability witness at Corollary 5.4's
representation.
-/

namespace HadwigerNelsonSeven

open MeasureTheory Filter Topology Real Metric Set
open scoped ENNReal RealInnerProductSpace

/-- A typical point is not a point of density zero of its own colour class. -/
theorem ne_of_isTypical_of_density_zero {k : ℕ} {c : Plane → Fin k} {p : Plane} {i : Fin k}
    (hp : IsTypical c p)
    (h0 : Tendsto (fun h => volume (c ⁻¹' {i} ∩ closedBall p h) / volume (closedBall p h))
      (𝓝[>] 0) (𝓝 0)) : c p ≠ i := by
  intro hci
  unfold IsTypical at hp
  rw [hci] at hp
  exact zero_ne_one (tendsto_nhds_unique h0 hp)

/-- An injective map of an arc with derivative at least `m > 0` in absolute value pulls null sets
back to null sets. -/
theorem ae_comp_notMem_of_deriv {a b m : ℝ} (hm : 0 < m) {s s' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt s (s' x) (Icc a b) x) (hinj : InjOn s (Icc a b))
    (hs' : ∀ x ∈ Icc a b, m ≤ |s' x|) {N : Set ℝ} (hN : volume N = 0) :
    ∀ᵐ x ∂(volume.restrict (Icc a b)), s x ∉ N := by
  obtain ⟨N', hNN', hN'm, hN'0⟩ := exists_measurable_superset_of_null hN
  have hcont : ContinuousOn s (Icc a b) := fun x hx => (hd x hx).continuousWithinAt
  have hle := lintegral_comp_le_of_deriv hm hd hinj hs' (N'.indicator (1 : ℝ → ℝ≥0∞))
  rw [lintegral_indicator_one hN'm, hN'0, mul_zero, nonpos_iff_eq_zero] at hle
  have hmeas : AEMeasurable (fun x => N'.indicator (1 : ℝ → ℝ≥0∞) (s x))
      (volume.restrict (Icc a b)) :=
    (measurable_one.indicator hN'm).comp_aemeasurable (hcont.aemeasurable measurableSet_Icc)
  filter_upwards [(lintegral_eq_zero_iff' hmeas).1 hle] with x hx hxN
  rw [Pi.zero_apply, indicator_of_mem (hNN' hxN), Pi.one_apply] at hx
  exact one_ne_zero hx

/-- Mean value theorem: a function on an arc with derivative at least `m > 0` in absolute value
is injective. -/
theorem injOn_Icc_of_hasDerivAt {a b m : ℝ} (hm : 0 < m) {g g' : ℝ → ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hg' : ∀ x ∈ Icc a b, m ≤ |g' x|) :
    InjOn g (Icc a b) := by
  have key : ∀ x1 ∈ Icc a b, ∀ x2 ∈ Icc a b, x1 < x2 → g x1 ≠ g x2 := by
    intro x1 hx1 x2 hx2 hlt heq
    have hsub : Icc x1 x2 ⊆ Icc a b := Icc_subset_Icc hx1.1 hx2.2
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (fun x hx => (hd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hd x (hsub (Ioo_subset_Icc_self hx)))
    rw [heq, sub_self, zero_div] at hc'
    have := hg' c (hsub (Ioo_subset_Icc_self hc))
    rw [hc', abs_zero] at this
    linarith
  intro x1 hx1 x2 hx2 heq
  rcases lt_trichotomy x1 x2 with h | h | h
  · exact absurd heq (key x1 hx1 x2 hx2 h)
  · exact h
  · exact absurd heq.symm (key x2 hx2 x1 hx1 h)

theorem ae_arc_exclusion_of_branches {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    {x : Plane} {P : ℝ → Finset (Fin k)} {i : Fin k} (hPm : MeasurableSet {s | i ∈ P s})
    (hPd : ∀ e v, Tendsto (fun h => volume ({s | i ∈ P s} ∩ closedBall e h) /
          volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume (c ⁻¹' {i} ∩ closedBall (x + unitVec e + unitVec v) h) /
          volume (closedBall (x + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0))
    {y : ℕ → Plane} {r : ℕ → ℝ} (htyp : ∀ n, IsTypicalCircleSampling c (y n) (r n))
    {bl : Lp (EuclideanSpace ℝ (Fin k)) 2 angleMeasure}
    (hweak : ∀ g, Tendsto (fun n => ⟪traceVec angleMeasure hc (y n) (r n), g⟫) atTop
      (𝓝 ⟪bl, g⟫))
    {a b m : ℝ} (hm : 0 < m) {σ σ' τ : ℕ → ℝ → ℝ} {sl sl' : ℝ → ℝ}
    (hrep : ∀ n, ∀ f ∈ Icc a b,
      y n + r n • unitVec f = x + unitVec (σ n f) + unitVec (τ n f))
    (hsin : ∀ n, ∀ f ∈ Icc a b, sin (τ n f - σ n f) ≠ 0)
    (hd : ∀ n, ∀ f ∈ Icc a b, HasDerivWithinAt (σ n) (σ' n f) (Icc a b) f)
    (hinj : ∀ n, InjOn (σ n) (Icc a b)) (hs' : ∀ n, ∀ f ∈ Icc a b, m ≤ |σ' n f|)
    (hdl : ∀ f ∈ Icc a b, HasDerivWithinAt sl (sl' f) (Icc a b) f)
    (hinjl : InjOn sl (Icc a b)) (hsl' : ∀ f ∈ Icc a b, m ≤ |sl' f|)
    (hu : TendstoUniformlyOn σ sl atTop (Icc a b)) :
    ∀ᵐ f ∂angleMeasure, f ∈ Icc a b → 0 < bl f i → i ∉ P (sl f) := by
  classical
  set D : Set ℝ := {s | i ∈ P s} with hD_def
  set ind : ℝ → ℝ := D.indicator (fun _ => (1 : ℝ)) with hind
  have hangle : angleMeasure ≤ volume := by
    rw [angleMeasure]
    exact Measure.restrict_le_self
  -- density points of `D`
  have hdens : ∀ᵐ e, e ∈ D → Tendsto (fun h => volume (D ∩ closedBall e h) /
      volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) :=
    (ae_restrict_iff' hPm).1 (Besicovitch.ae_tendsto_measure_inter_div volume D)
  -- step A: on the branch, a point of colour `i` has first angle outside `D`
  have hA : ∀ n, ∀ᵐ f ∂angleMeasure, f ∈ Icc a b → σ n f ∈ D →
      c (y n + r n • unitVec f) ≠ i := by
    intro n
    have h1 := ae_comp_notMem_of_deriv hm (hd n) (hinj n) (hs' n) (ae_iff.1 hdens)
    have h2 : ∀ᵐ f ∂angleMeasure, f ∈ Icc a b → σ n f ∉ {e | ¬(e ∈ D →
        Tendsto (fun h => volume (D ∩ closedBall e h) / volume (closedBall e h)) (𝓝[>] 0)
          (𝓝 1))} := by
      have h3 := (ae_restrict_iff' measurableSet_Icc).1 h1
      rw [angleMeasure]
      exact ae_restrict_of_ae h3
    filter_upwards [h2, htyp n] with f hf hty hfI hfD
    have hdf : Tendsto (fun h => volume (D ∩ closedBall (σ n f) h) /
        volume (closedBall (σ n f) h)) (𝓝[>] 0) (𝓝 1) := by
      have h4 := hf hfI
      simp only [not_not] at h4
      exact h4 hfD
    have h0 := hPd (σ n f) (τ n f) hdf (hsin n f hfI)
    rw [← hrep n f hfI] at h0
    exact ne_of_isTypical_of_density_zero hty h0
  -- the limit factor
  have hcl : ContinuousOn sl (Icc a b) := fun f hf => (hdl f hf).continuousWithinAt
  have hindm : Measurable ind := measurable_const.indicator hPm
  have hind01 : ∀ w, ind w ∈ Icc (0 : ℝ) 1 := fun w => by
    by_cases h : w ∈ D <;> simp [hind, h]
  set gl : ℝ → ℝ := (Icc a b).indicator (fun f => ind (sl f)) with hgl
  have hgl01 : ∀ f, gl f ∈ Icc (0 : ℝ) 1 := fun f => by
    by_cases h : f ∈ Icc a b
    · rw [hgl, indicator_of_mem h]
      exact hind01 _
    · rw [hgl, indicator_of_notMem h]
      exact ⟨le_rfl, zero_le_one⟩
  have hglm : AEStronglyMeasurable gl angleMeasure := by
    refine ((aemeasurable_indicator_iff measurableSet_Icc).2 ?_).aestronglyMeasurable
    refine hindm.comp_aemeasurable ?_
    exact (hcl.aemeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono subset_rfl hangle)
  have hglL : MemLp gl 2 angleMeasure :=
    MemLp.of_bound hglm 1 (ae_of_all _ fun f => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgl01 f).1]
      exact (hgl01 f).2)
  set Gl : Lp ℝ 2 angleMeasure := hglL.toLp gl with hGl_def
  have hGl : (Gl : ℝ → ℝ) =ᵐ[angleMeasure] gl := MemLp.coeFn_toLp hglL
  -- step B: the pairings tend to zero by (5.6)
  set I : ℕ → ℝ := fun n => ∫ f, traceVec angleMeasure hc (y n) (r n) f i * gl f ∂angleMeasure
    with hI
  have hbound : ∀ n, ‖I n‖ₑ ≤
      ∫⁻ f in Icc a b, edist (D.indicator (fun _ => (1 : ℝ)) (σ n f))
        (D.indicator (fun _ => (1 : ℝ)) (sl f)) := by
    intro n
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    calc ∫⁻ f, ‖traceVec angleMeasure hc (y n) (r n) f i * gl f‖ₑ ∂angleMeasure
        ≤ ∫⁻ f, (Icc a b).indicator (fun f => edist (D.indicator (fun _ => (1 : ℝ)) (σ n f))
            (D.indicator (fun _ => (1 : ℝ)) (sl f))) f ∂angleMeasure := by
          refine lintegral_mono_ae ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_traceFun angleMeasure hc (y n) (r n)),
            hA n] with f h1 h2
          simp only [traceVec]
          rw [h1]
          by_cases hf : f ∈ Icc a b
          · rw [indicator_of_mem hf, hgl, indicator_of_mem hf]
            by_cases hci : c (y n + r n • unitVec f) = i
            · have hσ : σ n f ∉ D := fun h => h2 hf h hci
              rw [indicator_of_notMem hσ]
              simp [traceFun, hci, hind, edist_dist, Real.dist_eq, Real.enorm_eq_ofReal_abs]
            · have hne : i ≠ c (y n + r n • unitVec f) := fun h => hci h.symm
              simp [traceFun, hne]
          · simp [hgl, hf]
      _ ≤ ∫⁻ f, (Icc a b).indicator (fun f => edist (D.indicator (fun _ => (1 : ℝ)) (σ n f))
            (D.indicator (fun _ => (1 : ℝ)) (sl f))) f := lintegral_mono' hangle le_rfl
      _ = _ := lintegral_indicator measurableSet_Icc _
  have h56 := tendsto_setLIntegral_indicator_comp hm hPm hd hinj hs' hdl hinjl hsl' hu
  have henorm : Tendsto (fun n => ‖I n‖ₑ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h56 (fun _ => zero_le) hbound
  have hlim0 : Tendsto I atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp henorm
    simpa [Function.comp_def, toReal_enorm] using h
  -- step C: the weak limit
  have hconv : Tendsto I atTop (𝓝 (∫ f, bl f i * Gl f ∂angleMeasure)) := by
    have h := hweak ((axisMap i).compLp Gl)
    simp_rw [inner_compLp_single] at h
    refine h.congr fun n => integral_congr_ae ?_
    filter_upwards [hGl] with f hf
    rw [hf]
  have hint0 : ∫ f, bl f i * Gl f ∂angleMeasure = 0 := tendsto_nhds_unique hconv hlim0
  -- step D: nonnegativity
  have hbl0 : ∀ᵐ f ∂angleMeasure, 0 ≤ bl f i :=
    (simplex_of_weak_limit (fun n => traceVec_simplex angleMeasure hc (y n) (r n)) hweak).mono
      fun f hf => hf.1 i
  have hGl0 : ∀ᵐ f ∂angleMeasure, 0 ≤ Gl f := hGl.mono fun f hf => by
    rw [hf]
    exact (hgl01 f).1
  have hprod := mul_ae_eq_zero_of_integral_eq_zero (f := fun f => bl f i) (g := fun f => Gl f)
    hbl0 hGl0 (integrable_coord_mul i bl Gl) hint0
  filter_upwards [hprod, hGl] with f hf hfg hfI hpos hiP
  simp only [Pi.mul_apply, Pi.zero_apply] at hf
  have hg0 : gl f = 0 := by
    have h := (mul_eq_zero.1 hf).resolve_left hpos.ne'
    rwa [hfg] at h
  have hsl : sl f ∈ D := hiP
  rw [hgl, indicator_of_mem hfI, hind, indicator_of_mem hsl] at hg0
  exact one_ne_zero hg0

/-- Coordinates of a point of a circle. -/
theorem ofLp_add_smul_unitVec (y : Plane) (r f : ℝ) :
    WithLp.ofLp (y + r • unitVec f) = ![y 0 + r * cos f, y 1 + r * sin f] := by
  ext j
  fin_cases j <;> simp [unitVec]

/-- The coordinates of a point of a circle move with the derivative of the angle. -/
theorem hasDerivAt_ofLp_circle (y : Plane) (r f : ℝ) :
    HasDerivAt (fun f => WithLp.ofLp (y + r • unitVec f)) ![-(r * sin f), r * cos f] f := by
  simp only [ofLp_add_smul_unitVec]
  refine hasDerivAt_pi.2 fun j => ?_
  fin_cases j
  · simpa using ((hasDerivAt_cos f).const_mul r).const_add (y 0)
  · simpa using ((hasDerivAt_sin f).const_mul r).const_add (y 1)

/-- On an open partial homeomorphism inverting the pair map, the first angle of the preimage of a
point of the circle `y + r • unitVec f` has the derivative `r sin (τ - f) / sin (τ - σ)` in `f`
(Cramer's rule on the derivative of the pair map), wherever the preimage `(σ, τ)` is nonparallel. -/
theorem hasDerivAt_branch {x : Plane} {Ψ : OpenPartialHomeomorph (Fin 2 → ℝ) (Fin 2 → ℝ)}
    (hΨ : (Ψ : (Fin 2 → ℝ) → Fin 2 → ℝ) = pairMap x 1) {y : Plane} {r f : ℝ}
    (hw : WithLp.ofLp (y + r • unitVec f) ∈ Ψ.target)
    (hsin : sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 -
      (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 0) ≠ 0) :
    HasDerivAt (fun f => (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 0)
      (r * sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 - f) /
        sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 -
          (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 0)) f := by
  set q := Ψ.symm (WithLp.ofLp (y + r • unitVec f)) with hq
  have hdet : (pairMapDeriv 1 q).det ≠ 0 := by
    rw [pairMapDeriv_det, one_mul]
    exact hsin
  set E := (pairMapDeriv 1 q).toContinuousLinearEquivOfDetNeZero hdet with hE
  have hF : HasFDerivAt Ψ (E : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ)
      (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) := by
    rw [hΨ, hE, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact hasFDerivAt_pairMap x 1 q
  have h := (Ψ.hasFDerivAt_symm hw hF).comp_hasDerivAt f (hasDerivAt_ofLp_circle y r f)
  have h0 := hasDerivAt_pi.1 h 0
  set u : Fin 2 → ℝ := E.symm ![-(r * sin f), r * cos f] with hu
  have hEu : pairMapDeriv 1 q u = ![-(r * sin f), r * cos f] := by
    have := E.apply_symm_apply ![-(r * sin f), r * cos f]
    rwa [hE, ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero_apply] at this
  have e0 : -(sin (q 0) * u 0) - sin (q 1) * u 1 = -(r * sin f) := by
    simpa [pairMapDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using
      congrFun hEu 0
  have e1 : cos (q 0) * u 0 + cos (q 1) * u 1 = r * cos f := by
    simpa [pairMapDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hEu 1
  have hkey : u 0 * sin (q 1 - q 0) = r * sin (q 1 - f) := by
    rw [sin_sub, sin_sub]
    linear_combination (sin (q 1)) * e1 + (cos (q 1)) * e0
  have hval : u 0 = r * sin (q 1 - f) / sin (q 1 - q 0) := by
    rw [eq_div_iff hsin]
    exact hkey
  rw [← hval]
  exact h0

/-- Coordinates do not increase distances in the plane. -/
theorem dist_ofLp_le (p q : Plane) : dist (WithLp.ofLp p) (WithLp.ofLp q) ≤ dist p q := by
  refine (dist_pi_le_iff dist_nonneg).2 fun j => ?_
  simpa using PiLp.dist_apply_le p q j

/-- The perturbed inverse branch of assertion 3 near an angle `f0`: for every centre `y` near `z`,
radius `r` near one and angle `f` near `f0`, the point `y + r • unitVec f` has the nonparallel
representation `x + unitVec (σ y r f) + unitVec (τ y r f)`; the first angle moves with derivative at
least `m > 0` in absolute value, equals `s` at `(z, 1)`, and depends uniformly continuously on
`(y, r)`. -/
theorem exists_arc_branch (x z : Plane) {a b f0 : ℝ} (hf0 : f0 ∈ Icc a b) {s t : ℝ → ℝ}
    (hs : ContinuousWithinAt s (Icc a b) f0) (ht : ContinuousWithinAt t (Icc a b) f0)
    (hrep : ∀ f ∈ Icc a b, z + unitVec f = x + unitVec (s f) + unitVec (t f))
    (hst : sin (t f0 - s f0) ≠ 0) (htf : sin (t f0 - f0) ≠ 0) :
    ∃ ε > 0, ∃ m > 0, ∃ σ τ σ' : Plane → ℝ → ℝ → ℝ,
      (∀ y r f, dist y z < ε → |r - 1| < ε → |f - f0| < ε →
        y + r • unitVec f = x + unitVec (σ y r f) + unitVec (τ y r f) ∧
        sin (τ y r f - σ y r f) ≠ 0 ∧ HasDerivAt (σ y r) (σ' y r f) f ∧ m ≤ |σ' y r f|) ∧
      (∀ f ∈ Icc a b, |f - f0| < ε → s f = σ z 1 f) ∧
      ∀ η > 0, ∃ ε' > 0, ∀ y r, dist y z < ε' → |r - 1| < ε' → ∀ f, |f - f0| < ε →
        |σ y r f - σ z 1 f| < η := by
  obtain ⟨a0, ha0⟩ : ∃ a0 : Fin 2 → ℝ, a0 = ![s f0, t f0] := ⟨_, rfl⟩
  have ha00 : a0 0 = s f0 := by rw [ha0]; rfl
  have ha01 : a0 1 = t f0 := by rw [ha0]; rfl
  have ha : sin (a0 1 - a0 0) ≠ 0 := by rw [ha00, ha01]; exact hst
  have hdet : (pairMapDeriv 1 a0).det ≠ 0 := by
    rw [pairMapDeriv_det, one_mul]
    exact ha
  have hS : HasStrictFDerivAt (pairMap x 1)
      ((pairMapDeriv 1 a0).toContinuousLinearEquivOfDetNeZero hdet :
        (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) a0 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (contDiff_pairMap x 1).contDiffAt.hasStrictFDerivAt' (hasFDerivAt_pairMap x 1 a0)
      one_ne_zero
  set Ψ := hS.toOpenPartialHomeomorph (pairMap x 1) with hΨdef
  have hΨ : (Ψ : (Fin 2 → ℝ) → Fin 2 → ℝ) = pairMap x 1 := hS.toOpenPartialHomeomorph_coe
  have hsrc : a0 ∈ Ψ.source := hS.mem_toOpenPartialHomeomorph_source
  have hpm : ∀ q : Fin 2 → ℝ, Ψ q = WithLp.ofLp (x + unitVec (q 0) + unitVec (q 1)) := by
    intro q
    rw [hΨ]
    simp [pairMap]
  have hWa : Ψ a0 = WithLp.ofLp (z + (1 : ℝ) • unitVec f0) := by
    rw [hpm, ha00, ha01, one_smul, hrep f0 hf0]
  have htgt : Ψ a0 ∈ Ψ.target := Ψ.map_source hsrc
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1 Ψ.open_target _ htgt
  have hK : closedBall (Ψ a0) (ρ / 2) ⊆ Ψ.target :=
    (closedBall_subset_ball (half_lt_self hρ)).trans hρt
  set Φ : (Plane × ℝ) × ℝ → (Fin 2 → ℝ) := fun p => WithLp.ofLp (p.1.1 + p.1.2 • unitVec p.2)
    with hΦ
  have hΦc : Continuous Φ :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_fst.fst.add
      (continuous_fst.snd.smul (continuous_unitVec.comp continuous_snd)))
  have hΦ0 : Φ ((z, 1), f0) = Ψ a0 := hWa.symm
  have hc1 : ContinuousAt (fun p => Ψ.symm (Φ p)) ((z, 1), f0) := by
    refine ContinuousAt.comp (f := Φ) (g := Ψ.symm) ?_ hΦc.continuousAt
    rw [hΦ0]
    exact Ψ.continuousAt_symm htgt
  have hq0 : Ψ.symm (Φ ((z, 1), f0)) = a0 := by
    rw [hΦ0]
    exact Ψ.left_inv hsrc
  have ev1 : ∀ᶠ p in 𝓝 ((z, (1 : ℝ)), f0), Φ p ∈ ball (Ψ a0) (ρ / 2) := by
    have h := hΦc.continuousAt (x := ((z, (1 : ℝ)), f0))
    rw [ContinuousAt, hΦ0] at h
    exact h (ball_mem_nhds _ (half_pos hρ))
  have ev2 : ∀ᶠ p in 𝓝 ((z, (1 : ℝ)), f0),
      sin ((Ψ.symm (Φ p)) 1 - (Ψ.symm (Φ p)) 0) ≠ 0 := by
    have hc : ContinuousAt (fun p => sin ((Ψ.symm (Φ p)) 1 - (Ψ.symm (Φ p)) 0))
        ((z, 1), f0) :=
      continuous_sin.continuousAt.comp (((continuous_apply 1).continuousAt.comp hc1).sub
        ((continuous_apply 0).continuousAt.comp hc1))
    refine hc.eventually_ne ?_
    simp only [hq0]
    exact ha
  have ev3 : ∀ᶠ p in 𝓝 ((z, (1 : ℝ)), f0),
      |sin (t f0 - f0)| / 2 < |sin ((Ψ.symm (Φ p)) 1 - p.2)| := by
    have hc : ContinuousAt (fun p : (Plane × ℝ) × ℝ => |sin ((Ψ.symm (Φ p)) 1 - p.2)|)
        ((z, 1), f0) :=
      continuous_abs.continuousAt.comp (continuous_sin.continuousAt.comp
        (((continuous_apply 1).continuousAt.comp hc1).sub continuous_snd.continuousAt))
    have hv : |sin (t f0 - f0)| / 2 < |sin ((Ψ.symm (Φ ((z, 1), f0))) 1 - f0)| := by
      rw [hq0, ha01]
      exact half_lt_self (abs_pos.2 htf)
    exact hc.eventually (lt_mem_nhds hv)
  have ev4 : ∀ᶠ p in 𝓝 ((z, (1 : ℝ)), f0), (1 : ℝ) / 2 < p.1.2 :=
    (continuous_fst.snd.tendsto ((z, (1 : ℝ)), f0)).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))
  obtain ⟨ε0, hε0, hall⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and (ev3.and ev4)))
  have hbox : ∀ y r f, dist y z < ε0 → |r - 1| < ε0 → |f - f0| < ε0 →
      dist ((y, r), f) ((z, (1 : ℝ)), f0) < ε0 := by
    intro y r f hy hr hf
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (max_lt hy hr) hf
  obtain ⟨κ, hκ, hκs⟩ := Metric.isOpen_iff.1 Ψ.open_source a0 hsrc
  obtain ⟨δs, hδs, hδs'⟩ := Metric.continuousWithinAt_iff.1 hs κ hκ
  obtain ⟨δt, hδt, hδt'⟩ := Metric.continuousWithinAt_iff.1 ht κ hκ
  refine ⟨min ε0 (min δs δt), lt_min hε0 (lt_min hδs hδt), |sin (t f0 - f0)| / 4,
    div_pos (abs_pos.2 htf) (by norm_num),
    fun y r f => (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 0,
    fun y r f => (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1,
    fun y r f => r * sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 - f) /
      sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 -
        (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 0), ?_, ?_, ?_⟩
  · intro y r f hy hr hf
    obtain ⟨h1, h2, h3, h4⟩ := hall (hbox y r f (hy.trans_le (min_le_left _ _))
      (hr.trans_le (min_le_left _ _)) (hf.trans_le (min_le_left _ _)))
    have hw : WithLp.ofLp (y + r • unitVec f) ∈ Ψ.target := hK (ball_subset_closedBall h1)
    have h2' : sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 -
        (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 0) ≠ 0 := h2
    have h3' : |sin (t f0 - f0)| / 2 < |sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 - f)| :=
      h3
    have h4' : (1 : ℝ) / 2 < r := h4
    refine ⟨?_, h2', hasDerivAt_branch hΨ hw h2', ?_⟩
    · have hr' := Ψ.right_inv hw
      rw [hpm] at hr'
      have h5 := congrArg (WithLp.toLp 2) hr'
      simpa using h5.symm
    · have hs0 : 0 < |sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 -
          (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 0)| := abs_pos.2 h2'
      rw [abs_div, abs_mul, le_div_iff₀ hs0]
      have hle1 := abs_sin_le_one ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 -
        (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 0)
      have hr0 : (1 : ℝ) / 2 < |r| := lt_of_lt_of_le h4' (le_abs_self r)
      have hA := abs_nonneg (sin (t f0 - f0))
      have hm1 : |sin (t f0 - f0)| / 4 *
          |sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 -
            (Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 0)| ≤ |sin (t f0 - f0)| / 4 :=
        mul_le_of_le_one_right (by positivity) hle1
      have hm2 : |sin (t f0 - f0)| / 4 ≤
          |r| * |sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 - f)| := by
        nlinarith [abs_nonneg (sin ((Ψ.symm (WithLp.ofLp (y + r • unitVec f))) 1 - f))]
      exact hm1.trans hm2
  · intro f hf hff
    have hfs : dist f f0 < δs := by
      rw [Real.dist_eq]
      exact hff.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hft : dist f f0 < δt := by
      rw [Real.dist_eq]
      exact hff.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hmem : ![s f, t f] ∈ Ψ.source := by
      refine hκs ?_
      rw [mem_ball, dist_pi_lt_iff hκ]
      intro j
      fin_cases j
      · simpa [ha00] using hδs' hf hfs
      · simpa [ha01] using hδt' hf hft
    have h1 : Ψ ![s f, t f] = WithLp.ofLp (z + (1 : ℝ) • unitVec f) := by
      rw [hpm, one_smul, hrep f hf]
      simp
    dsimp only
    rw [← h1, Ψ.left_inv hmem]
    simp
  · intro η hη
    have hKc : IsCompact (closedBall (Ψ a0) (ρ / 2)) := isCompact_closedBall _ _
    have huc := hKc.uniformContinuousOn_of_continuous (Ψ.continuousOn_symm.mono hK)
    obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
    refine ⟨min ε0 (δ1 / 2), lt_min hε0 (half_pos hδ1), fun y r hy hr f hf => ?_⟩
    have hfε : |f - f0| < ε0 := hf.trans_le (min_le_left _ _)
    have hA := (hall (hbox y r f (hy.trans_le (min_le_left _ _)) (hr.trans_le (min_le_left _ _))
      hfε)).1
    have hB := (hall (hbox z 1 f (by simpa using hε0) (by simpa using hε0) hfε)).1
    have hdist : dist (WithLp.ofLp (y + r • unitVec f))
        (WithLp.ofLp (z + (1 : ℝ) • unitVec f)) < δ1 := by
      refine (dist_ofLp_le _ _).trans_lt ?_
      rw [dist_eq_norm]
      have e : y + r • unitVec f - (z + (1 : ℝ) • unitVec f) = (y - z) + (r - 1) • unitVec f := by
        rw [sub_smul, one_smul]
        abel
      rw [e]
      calc ‖(y - z) + (r - 1) • unitVec f‖ ≤ ‖y - z‖ + ‖(r - 1) • unitVec f‖ := norm_add_le _ _
        _ = dist y z + |r - 1| := by
          rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, dist_eq_norm]
        _ < δ1 / 2 + δ1 / 2 :=
          add_lt_add (hy.trans_le (min_le_right _ _)) (hr.trans_le (min_le_right _ _))
        _ = δ1 := add_halves δ1
    have h := hδ1' _ (ball_subset_closedBall hA) _ (ball_subset_closedBall hB) hdist
    dsimp only
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ 0).trans_lt h

/-- Let `P` be a palette at the centre `x` with the density-zero property of assertion 2 for the
label `i`, and let the representation `z + unitVec f = x + unitVec (s f) + unitVec (t f)` hold on an
arc `Icc a b` with `s`, `t` continuous, `s f`, `t f` nonparallel and `sin (t f - f) ≠ 0` (the local
diffeomorphism condition). Then every trace at `z` has no label `i` at almost every angle `f` of the
arc with `i ∈ P (s f)`. -/
theorem ae_palette_arc_exclusion {k : ℕ} {c : Plane → Fin k} (hc : Measurable c)
    {x z : Plane} {P : ℝ → Finset (Fin k)} {i : Fin k} (hPm : MeasurableSet {s | i ∈ P s})
    (hPd : ∀ e v, Tendsto (fun h => volume ({s | i ∈ P s} ∩ closedBall e h) /
          volume (closedBall e h)) (𝓝[>] 0) (𝓝 1) → sin (v - e) ≠ 0 →
        Tendsto (fun h => volume (c ⁻¹' {i} ∩ closedBall (x + unitVec e + unitVec v) h) /
          volume (closedBall (x + unitVec e + unitVec v) h)) (𝓝[>] 0) (𝓝 0))
    {bl : Lp (EuclideanSpace ℝ (Fin k)) 2 angleMeasure} (hbl : bl ∈ traceSet angleMeasure hc z)
    {a b : ℝ} {s t : ℝ → ℝ} (hs : ContinuousOn s (Icc a b)) (ht : ContinuousOn t (Icc a b))
    (hrep : ∀ f ∈ Icc a b, z + unitVec f = x + unitVec (s f) + unitVec (t f))
    (hst : ∀ f ∈ Icc a b, sin (t f - s f) ≠ 0) (htf : ∀ f ∈ Icc a b, sin (t f - f) ≠ 0) :
    ∀ᵐ f ∂angleMeasure, f ∈ Icc a b → 0 < bl f i → i ∉ P (s f) := by
  obtain ⟨y, r, hy, hr, hpos, hweak⟩ := hbl
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun f0 hf0 => ?_
  have hf0' : f0 ∈ Icc a b := by
    by_contra h
    exact hf0 fun h' => absurd h' h
  obtain ⟨ε, hε, m, hm, σ, τ, σ', hbr, hseq, hunif⟩ :=
    exists_arc_branch x z hf0' (hs f0 hf0') (ht f0 hf0') hrep (hst f0 hf0') (htf f0 hf0')
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ≥ N, dist (y n) z < ε ∧ |r n - 1| < ε := by
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (((Metric.tendsto_nhds.1 hy) ε hε).and ((Metric.tendsto_nhds.1 hr) ε hε))
    exact ⟨N, fun n hn => ⟨(hN n hn).1, by simpa [Real.dist_eq] using (hN n hn).2⟩⟩
  have hJ : ∀ f ∈ Icc (max a (f0 - ε / 2)) (min b (f0 + ε / 2)),
      f ∈ Icc a b ∧ |f - f0| < ε := by
    intro f hf
    have h1 := le_trans (le_max_left a (f0 - ε / 2)) hf.1
    have h2 := le_trans hf.2 (min_le_left b (f0 + ε / 2))
    have h3 := le_trans (le_max_right a (f0 - ε / 2)) hf.1
    have h4 := le_trans hf.2 (min_le_right b (f0 + ε / 2))
    exact ⟨⟨h1, h2⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hbrJ := fun (n : ℕ) (f : ℝ) (hf : f ∈ Icc (max a (f0 - ε / 2)) (min b (f0 + ε / 2))) =>
    hbr (y (n + N)) (r (n + N)) f (hN _ (Nat.le_add_left N n)).1 (hN _ (Nat.le_add_left N n)).2
      (hJ f hf).2
  have hbrl := fun (f : ℝ) (hf : f ∈ Icc (max a (f0 - ε / 2)) (min b (f0 + ε / 2))) =>
    hbr z 1 f (by simpa using hε) (by simpa using hε) (hJ f hf).2
  have hu : TendstoUniformlyOn (fun n => σ (y (n + N)) (r (n + N))) (σ z 1) atTop
      (Icc (max a (f0 - ε / 2)) (min b (f0 + ε / 2))) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨ε', hε', hε'u⟩ := hunif η hη
    have h12 := ((Metric.tendsto_nhds.1 hy) ε' hε').and ((Metric.tendsto_nhds.1 hr) ε' hε')
    filter_upwards [(tendsto_add_atTop_nat N).eventually h12] with n hn f hf
    rw [Real.dist_eq, abs_sub_comm]
    exact hε'u _ _ hn.1 (by simpa [Real.dist_eq] using hn.2) f (hJ f hf).2
  have hloc := ae_arc_exclusion_of_branches hc hPm hPd (y := fun n => y (n + N))
    (r := fun n => r (n + N)) (fun n => (hpos (n + N)).2)
    (fun g => (hweak g).comp (tendsto_add_atTop_nat N)) hm
    (σ := fun n => σ (y (n + N)) (r (n + N))) (σ' := fun n => σ' (y (n + N)) (r (n + N)))
    (τ := fun n => τ (y (n + N)) (r (n + N))) (sl := σ z 1) (sl' := σ' z 1)
    (fun n f hf => (hbrJ n f hf).1) (fun n f hf => (hbrJ n f hf).2.1)
    (fun n f hf => (hbrJ n f hf).2.2.1.hasDerivWithinAt)
    (fun n => injOn_Icc_of_hasDerivAt hm (fun f hf => (hbrJ n f hf).2.2.1)
      (fun f hf => (hbrJ n f hf).2.2.2))
    (fun n f hf => (hbrJ n f hf).2.2.2)
    (fun f hf => (hbrl f hf).2.2.1.hasDerivWithinAt)
    (injOn_Icc_of_hasDerivAt hm (fun f hf => (hbrl f hf).2.2.1) (fun f hf => (hbrl f hf).2.2.2))
    (fun f hf => (hbrl f hf).2.2.2) hu
  refine ⟨{f | ¬(f ∈ Icc a b → 0 < bl f i → i ∉ P (s f))} ∩ Ioo (f0 - ε / 2) (f0 + ε / 2),
    inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
  rw [ae_iff] at hloc
  refine measure_mono_null (fun f hf => ?_) hloc
  obtain ⟨hbad, hfI⟩ := hf
  have hbad' : f ∈ Icc a b ∧ 0 < bl f i ∧ i ∈ P (s f) := by
    by_contra hcon
    exact hbad fun h1 h2 h3 => hcon ⟨h1, h2, h3⟩
  have hfJ : f ∈ Icc (max a (f0 - ε / 2)) (min b (f0 + ε / 2)) :=
    ⟨max_le hbad'.1.1 hfI.1.le, le_min hbad'.1.2 hfI.2.le⟩
  have hsf : s f = σ z 1 f := hseq f hbad'.1 (hJ f hfJ).2
  intro h
  exact h hfJ hbad'.2.1 (by rw [← hsf]; exact hbad'.2.2)

/-- **With the source's hypotheses only.** At every centre `x` of a weak measurable colouring there
is the palette of assertion 2 of Lemma 5.2 such that assertion 3 holds for every centre `z`, every
trace at `z`, every label and every representation on an arc. -/
theorem IsWeakMeasurableColouring.exists_palette_arc_exclusion {k : ℕ} {c : Plane → Fin k}
    (hw : IsWeakMeasurableColouring c) (hc : Measurable c) (x : Plane) :
    ∃ P : ℝ → Finset (Fin k), (∀ i, MeasurableSet {s | i ∈ P s}) ∧
      Function.Periodic P (2 * π) ∧
      (∀ bl ∈ traceSet angleMeasure hc x, ∀ᵐ s, ∀ i,
        0 < bl (toIocMod two_pi_pos 0 s) i → i ∈ P s) ∧
      (∀ᵐ s, (P s).Nonempty) ∧
      (∀ i, ∃ G : Set (Set ℝ), G.Countable ∧
        (∀ S ∈ G, ∃ bl ∈ traceSet angleMeasure hc x, S = {s | 0 < bl s i}) ∧
        ∀ s, i ∈ P s ↔ ∃ S ∈ G, toIocMod two_pi_pos 0 s ∈ S) ∧
      ∀ (z : Plane) (bl : Lp (EuclideanSpace ℝ (Fin k)) 2 angleMeasure),
        bl ∈ traceSet angleMeasure hc z → ∀ (i : Fin k) (a b : ℝ) (s t : ℝ → ℝ),
        ContinuousOn s (Icc a b) → ContinuousOn t (Icc a b) →
        (∀ f ∈ Icc a b, z + unitVec f = x + unitVec (s f) + unitVec (t f)) →
        (∀ f ∈ Icc a b, sin (t f - s f) ≠ 0) → (∀ f ∈ Icc a b, sin (t f - f) ≠ 0) →
        ∀ᵐ f ∂angleMeasure, f ∈ Icc a b → 0 < bl f i → i ∉ P (s f) := by
  obtain ⟨P, hm, hper, hcov, hne, hgen, -, hdz⟩ := hw.exists_palette_density_zero hc x
  exact ⟨P, hm, hper, hcov, hne, hgen, fun z bl hbl i a b s t hs ht hrep hst htf =>
    ae_palette_arc_exclusion hc (hm i) (hdz i) hbl hs ht hrep hst htf⟩

/-- Corollary 5.4's identity: `unitVec f = unitVec (f + π / 3) + unitVec (f - π / 3)`. -/
theorem unitVec_eq_add_sixty (f : ℝ) :
    unitVec f = unitVec (f + π / 3) + unitVec (f - π / 3) := by
  have h1 : cos (f + π / 3) + cos (f - π / 3) = cos f := by
    rw [cos_add, cos_sub, cos_pi_div_three]
    ring
  have h2 : sin (f + π / 3) + sin (f - π / 3) = sin f := by
    rw [sin_add, sin_sub, cos_pi_div_three]
    ring
  ext j
  fin_cases j <;> simp [unitVec, h1, h2]

/-- Satisfiability witness (regression guard, one fixed instance): Corollary 5.4's representation
`x + f = x + R f + R⁻¹ f` (`s f = f + π / 3`, `t f = f - π / 3`, `z = x`) satisfies the
hypotheses of `ae_palette_arc_exclusion` on every arc and of `exists_arc_branch` at every angle,
and its constant branches satisfy the branch hypotheses of `ae_arc_exclusion_of_branches`. -/
theorem arc_exclusion_hyps_witness (x : Plane) (a b : ℝ) :
    ContinuousOn (fun f : ℝ => f + π / 3) (Icc a b) ∧
      ContinuousOn (fun f : ℝ => f - π / 3) (Icc a b) ∧
      (∀ f ∈ Icc a b, x + unitVec f = x + unitVec (f + π / 3) + unitVec (f - π / 3)) ∧
      (∀ f ∈ Icc a b, sin ((f - π / 3) - (f + π / 3)) ≠ 0) ∧
      (∀ f ∈ Icc a b, sin ((f - π / 3) - f) ≠ 0) ∧
      (∀ f ∈ Icc a b, x + (1 : ℝ) • unitVec f = x + unitVec (f + π / 3) + unitVec (f - π / 3)) ∧
      (∀ f ∈ Icc a b, HasDerivWithinAt (fun f : ℝ => f + π / 3) 1 (Icc a b) f) ∧
      InjOn (fun f : ℝ => f + π / 3) (Icc a b) ∧ (∀ f ∈ Icc a b, (1 : ℝ) ≤ |(1 : ℝ)|) ∧
      TendstoUniformlyOn (fun (_ : ℕ) (f : ℝ) => f + π / 3) (fun f : ℝ => f + π / 3) atTop
        (Icc a b) := by
  have h3 : 0 < sin (π / 3) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have h23 : 0 < sin (2 * π / 3) :=
    sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  refine ⟨by fun_prop, by fun_prop, fun f _ => ?_, fun f _ => ?_, fun f _ => ?_, fun f _ => ?_,
    fun f _ => ((hasDerivAt_id' f).add_const (π / 3)).hasDerivWithinAt,
    fun u _ v _ huv => by simpa using huv, fun _ _ => by simp,
    Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ f _ => by
      simpa using hε⟩
  · rw [add_assoc, ← unitVec_eq_add_sixty]
  · have e : (f - π / 3) - (f + π / 3) = -(2 * π / 3) := by ring
    rw [e, sin_neg]
    exact neg_ne_zero.2 h23.ne'
  · have e : (f - π / 3) - f = -(π / 3) := by ring
    rw [e, sin_neg]
    exact neg_ne_zero.2 h3.ne'
  · rw [one_smul, add_assoc, ← unitVec_eq_add_sixty]

end HadwigerNelsonSeven
