import Mathlib

set_option autoImplicit false

/-!
# Integration of polynomials over the unit ball

The only analytic fact about the ball used in this development is `ballInt_pderiv_weight`:
the integral over the unit ball of a partial derivative of `(1 - |x|²) q` vanishes. Everything
else about the functional `ballInt` is algebra and positivity.
-/

namespace RidgeDepthSeparation

open MeasureTheory MvPolynomial

variable {d : ℕ}

/-- The polynomial `x₁² + ⋯ + x_d²`. -/
noncomputable def rsq (d : ℕ) : MvPolynomial (Fin d) ℝ := ∑ i, X i ^ 2

theorem eval_rsq (x : EuclideanSpace ℝ (Fin d)) : eval x.ofLp (rsq d) = ‖x‖ ^ 2 := by
  simp [rsq, EuclideanSpace.norm_sq_eq]

theorem continuous_evalLp (q : MvPolynomial (Fin d) ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin d) => eval x.ofLp q := by
  have h1 := MvPolynomial.continuous_eval q
  fun_prop

theorem contDiff_evalLp (q : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin d) => eval x.ofLp q := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    have h : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin d) => x.ofLp i := by fun_prop
    simpa using hp.mul h

theorem hasLineDerivAt_evalLp (q : MvPolynomial (Fin d) ℝ) (i : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasLineDerivAt ℝ (fun x : EuclideanSpace ℝ (Fin d) => eval x.ofLp q)
      (eval x.ofLp (pderiv i q)) x (EuclideanSpace.single i 1) := by
  unfold HasLineDerivAt
  induction q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p j hp =>
    have h : HasDerivAt (fun t : ℝ => (x + t • EuclideanSpace.single i (1 : ℝ)).ofLp j)
        (Pi.single (M := fun _ => ℝ) i 1 j) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (Pi.single (M := fun _ => ℝ) i 1 j)).const_add
        (x.ofLp j)
      rw [one_mul] at this
      exact this
    have h2 := hp.mul h
    simp only [map_mul, eval_X]
    refine h2.congr_deriv ?_
    rw [Derivation.leibniz, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [Ne.symm hij]; ring

theorem integrableOn_evalLp (q : MvPolynomial (Fin d) ℝ) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => eval x.ofLp q) (Metric.closedBall 0 1) :=
  (continuous_evalLp q).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)

/-- The integral of a polynomial over the closed unit ball of `ℝ^d`. -/
noncomputable def ballInt : MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun q := ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, eval x.ofLp q
  map_add' p q := by
    simp only [map_add]
    exact integral_add (integrableOn_evalLp p) (integrableOn_evalLp q)
  map_smul' c q := by
    simp only [smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul c _

theorem ballInt_apply (q : MvPolynomial (Fin d) ℝ) :
    ballInt q = ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, eval x.ofLp q := rfl

/-- Extension by zero of a function that vanishes on the unit sphere and is Lipschitz on the closed
unit ball. -/
theorem lipschitzWith_indicator_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {K : NNReal} (hf : LipschitzOnWith K f (Metric.closedBall 0 1))
    (h0 : ∀ x ∈ Metric.sphere (0 : E) 1, f x = 0) :
    LipschitzWith K ((Metric.closedBall (0 : E) 1).indicator f) := by
  have key : ∀ x ∈ Metric.closedBall (0 : E) 1, ∀ y ∉ Metric.closedBall (0 : E) 1,
      |f x| ≤ K * dist x y := by
    intro x hx y hy
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    have hy' : 1 ≤ ‖y‖ := by simpa using (not_le.1 (fun h => hy (by simpa using h))).le
    obtain ⟨z, hz, hzf⟩ := (convex_segment x y).isPreconnected.intermediate_value
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) (f := fun z => ‖z‖) (by fun_prop)
      ⟨hx', hy'⟩
    have hzs : z ∈ Metric.sphere (0 : E) 1 := by simpa using hzf
    have h1 := hf.dist_le_mul x hx z (Metric.sphere_subset_closedBall hzs)
    rw [h0 z hzs, Real.dist_0_eq_abs] at h1
    have h2 := dist_add_dist_of_mem_segment hz
    have h3 : dist x z ≤ dist x y := by linarith [dist_nonneg (x := z) (y := y)]
    exact h1.trans (mul_le_mul_of_nonneg_left h3 K.2)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  by_cases hx : x ∈ Metric.closedBall (0 : E) 1 <;> by_cases hy : y ∈ Metric.closedBall (0 : E) 1
  · simpa [Set.indicator_of_mem hx, Set.indicator_of_mem hy] using hf.dist_le_mul x hx y hy
  · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy, Real.dist_0_eq_abs]
    exact key x hx y hy
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hy, dist_comm, Real.dist_0_eq_abs,
      dist_comm x y]
    exact key y hy x hx
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, dist_self]
    positivity

/-- Integration by parts on the unit ball: `∫_B ∂_i ((1 - |x|²) q) = 0`. -/
theorem ballInt_pderiv_weight (i : Fin d) (q : MvPolynomial (Fin d) ℝ) :
    ballInt (pderiv i ((1 - rsq d) * q)) = 0 := by
  set P := (1 - rsq d) * q with hP
  set f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => eval x.ofLp P with hf
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 with hB
  obtain ⟨K, hK⟩ := (contDiff_evalLp P).contDiffOn.exists_lipschitzOnWith (s := B) one_ne_zero
    (convex_closedBall 0 1) (isCompact_closedBall 0 1)
  have h0 : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, f x = 0 := by
    intro x hx
    have : ‖x‖ = 1 := by simpa using hx
    simp [hf, hP, eval_rsq, this]
  have hL := lipschitzWith_indicator_closedBall hK h0
  have hcs : HasCompactSupport (B.indicator f) :=
    HasCompactSupport.intro (isCompact_closedBall 0 1) fun x hx => Set.indicator_of_notMem hx f
  have hI := (LipschitzWith.const (1 : ℝ)).integral_lineDeriv_mul_eq (μ := volume) hL hcs
    (-EuclideanSpace.single i (1 : ℝ))
  have hc : ∀ x v, lineDeriv ℝ (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)) x v = 0 := by
    intro x v; simp [lineDeriv]
  simp only [hc, zero_mul, integral_zero, neg_neg, mul_one] at hI
  rw [ballInt_apply]
  rw [← integral_indicator Metric.isClosed_closedBall.measurableSet, hI]
  refine integral_congr_ae ?_
  have hs : ∀ᵐ x : EuclideanSpace ℝ (Fin d),
      x ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    have := Measure.addHaar_sphere_of_ne_zero (volume : Measure (EuclideanSpace ℝ (Fin d))) 0
      (one_ne_zero (α := ℝ))
    exact measure_eq_zero_iff_ae_notMem.1 this
  filter_upwards [hs] with x hx
  by_cases hxB : x ∈ B
  · have hxb : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [← Metric.closedBall_sdiff_sphere]; exact ⟨hxB, hx⟩
    rw [Set.indicator_of_mem hxB]
    have he : B.indicator f =ᶠ[nhds x] f := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with y hy
      exact Set.indicator_of_mem (Metric.ball_subset_closedBall hy) f
    exact ((hasLineDerivAt_evalLp P i x).congr_of_eventuallyEq he).lineDeriv.symm
  · rw [Set.indicator_of_notMem hxB]
    have he : B.indicator f =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hxB] with y hy
      exact Set.indicator_of_notMem hy f
    rw [he.lineDeriv_eq]
    simp [lineDeriv]

theorem ballInt_le_ballInt {p q : MvPolynomial (Fin d) ℝ}
    (h : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, eval x.ofLp p ≤ eval x.ofLp q) :
    ballInt p ≤ ballInt q :=
  setIntegral_mono_on (integrableOn_evalLp p) (integrableOn_evalLp q)
    Metric.isClosed_closedBall.measurableSet h

theorem ballInt_nonneg {p : MvPolynomial (Fin d) ℝ}
    (h : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, 0 ≤ eval x.ofLp p) :
    0 ≤ ballInt p := by
  simpa using ballInt_le_ballInt (p := 0) (q := p) (by simpa using h)

theorem eq_zero_of_eval_ball {p : MvPolynomial (Fin d) ℝ}
    (h : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, eval x.ofLp p = 0) : p = 0 := by
  have hop : IsOpen ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      Metric.ball 0 1) := Metric.isOpen_ball.preimage (PiLp.continuous_toLp 2 _)
  have h0 : (0 : Fin d → ℝ) ∈ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      Metric.ball 0 1 := by simp
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hop 0 h0
  refine MvPolynomial.funext_set (fun _ => Metric.ball 0 ε) (fun _ => ?_) fun x hx => ?_
  · exact (Real.ball_eq_Ioo (0 : ℝ) ε) ▸ Set.Ioo_infinite (by linarith)
  · rw [ball_pi _ hε] at hsub
    simpa using h _ (hsub hx)

theorem ballInt_pos {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0)
    (h : ∀ x : EuclideanSpace ℝ (Fin d), 0 ≤ eval x.ofLp p) : 0 < ballInt p := by
  refine lt_of_le_of_ne (ballInt_nonneg fun x _ => h x) fun h0 => hp ?_
  have h1 : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, eval x.ofLp p = 0 := by
    refine le_antisymm ?_ (integral_nonneg h)
    rw [h0, ballInt_apply]
    exact setIntegral_mono_set (integrableOn_evalLp p) (Filter.Eventually.of_forall h)
      Metric.ball_subset_closedBall.eventuallyLE
  have h2 := (integral_eq_zero_iff_of_nonneg h
    ((integrableOn_evalLp p).mono_set Metric.ball_subset_closedBall)).1 h1
  have h3 := Measure.eqOn_open_of_ae_eq h2 Metric.isOpen_ball (continuous_evalLp p).continuousOn
    continuousOn_const
  exact eq_zero_of_eval_ball fun x hx => h3 hx

theorem ballInt_mul_self_nonneg (p : MvPolynomial (Fin d) ℝ) : 0 ≤ ballInt (p * p) :=
  ballInt_nonneg fun x _ => by rw [map_mul]; exact mul_self_nonneg _

theorem ballInt_mul_self_pos {p : MvPolynomial (Fin d) ℝ} (hp : p ≠ 0) : 0 < ballInt (p * p) :=
  ballInt_pos (mul_self_ne_zero.2 hp) fun x => by rw [map_mul]; exact mul_self_nonneg _

theorem ballInt_one_pos : 0 < ballInt (1 : MvPolynomial (Fin d) ℝ) :=
  ballInt_pos one_ne_zero fun x => by simp

/-- The Cauchy–Schwarz inequality for `ballInt`. -/
theorem ballInt_mul_sq_le (p q : MvPolynomial (Fin d) ℝ) :
    ballInt (p * q) ^ 2 ≤ ballInt (p * p) * ballInt (q * q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h1 := ballInt_mul_self_pos hq
    set c := ballInt (q * q)
    set b := ballInt (p * q)
    have h2 := ballInt_mul_self_nonneg (c • p - b • q)
    have h3 : (c • p - b • q) * (c • p - b • q) =
        (c * c) • (p * p) - (2 * c * b) • (p * q) + (b * b) • (q * q) := by
      simp only [smul_eq_C_mul, C_mul, map_ofNat]; ring
    rw [h3, map_add, map_sub, map_smul, map_smul, map_smul] at h2
    simp only [smul_eq_mul] at h2
    have h4 : 0 ≤ c * (ballInt (p * p) * c - b ^ 2) := by
      change 0 ≤ c * c * ballInt (p * p) - 2 * c * b * b + b * b * c at h2
      linarith
    linarith [nonneg_of_mul_nonneg_right h4 h1]

end RidgeDepthSeparation
