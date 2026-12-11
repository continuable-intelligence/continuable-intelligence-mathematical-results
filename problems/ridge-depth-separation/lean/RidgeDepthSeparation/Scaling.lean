import RidgeDepthSeparation.Statement

set_option autoImplicit false

/-!
# The uniform law on a ball and its behaviour under scaling
-/

namespace RidgeDepthSeparation

open MeasureTheory Metric

instance uniformBall_isFiniteMeasure (d : ℕ) (R : ℝ) : IsFiniteMeasure (uniformBall d R) := by
  unfold uniformBall
  infer_instance

theorem uniformBall_isProbabilityMeasure (d : ℕ) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (uniformBall d R) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (measure_closedBall_pos _ _ hR).ne' measure_closedBall_lt_top.ne

instance uniformBall_one_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (uniformBall d 1) :=
  uniformBall_isProbabilityMeasure d one_pos

theorem uniformBall_absolutelyContinuous (d : ℕ) (R : ℝ) :
    uniformBall d R ≪ (volume : Measure (Space d)) :=
  ProbabilityTheory.cond_absolutelyContinuous

theorem ae_mem_closedBall (d : ℕ) (R : ℝ) :
    ∀ᵐ x ∂uniformBall d R, x ∈ closedBall (0 : Space d) R := by
  unfold uniformBall ProbabilityTheory.cond
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_closedBall) _

/-- A continuous function is square integrable for the uniform law on a ball. -/
theorem memLp_of_continuous {d : ℕ} (R : ℝ) {F : Space d → ℝ} (hF : Continuous F) :
    MemLp F 2 (uniformBall d R) := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn
    hF.continuousOn
  exact MemLp.of_bound hF.aestronglyMeasurable K
    ((ae_mem_closedBall d R).mono fun x hx => hK x hx)

/-- The uniform law on the ball of radius `R` is the image of the uniform law on the unit ball
under `x ↦ R x`. -/
theorem uniformBall_eq_map (d : ℕ) {R : ℝ} (hR : 0 < R) :
    uniformBall d R = (uniformBall d 1).map fun x => R • x := by
  have hm : Measurable fun x : Space d => R • x := measurable_const_smul R
  have hpre : (fun x : Space d => R • x) ⁻¹' closedBall 0 R = closedBall 0 1 := by
    ext x
    simp only [Set.mem_preimage, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR]
    constructor
    · intro h; by_contra h'; nlinarith
    · intro h; nlinarith
  set k : ENNReal := ENNReal.ofReal |(R ^ Module.finrank ℝ (Space d))⁻¹| with hk
  have hk0 : k ≠ 0 := by
    rw [hk, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hkt : k ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmap : (volume : Measure (Space d)).map (fun x => R • x) = k • volume :=
    Measure.map_addHaar_smul volume hR.ne'
  have hres : ((volume : Measure (Space d)).restrict (closedBall 0 1)).map (fun x => R • x) =
      k • (volume : Measure (Space d)).restrict (closedBall 0 R) := by
    rw [← hpre, ← Measure.restrict_map hm measurableSet_closedBall, hmap,
      Measure.restrict_smul]
  have hvol : volume (closedBall (0 : Space d) 1) = k * volume (closedBall (0 : Space d) R) := by
    rw [← hpre, ← Measure.map_apply hm measurableSet_closedBall, hmap, Measure.smul_apply,
      smul_eq_mul]
  unfold uniformBall ProbabilityTheory.cond
  rw [Measure.map_smul, hres, hvol, smul_smul,
    ENNReal.mul_inv (Or.inl hk0) (Or.inl hkt), mul_right_comm, ENNReal.inv_mul_cancel hk0 hkt,
    one_mul]

theorem smul_measurableEmbedding (d : ℕ) {R : ℝ} (hR : 0 < R) :
    MeasurableEmbedding fun x : Space d => R • x :=
  (Homeomorph.smulOfNeZero R hR.ne').measurableEmbedding

theorem integral_uniformBall (d : ℕ) {R : ℝ} (hR : 0 < R) (F : Space d → ℝ) :
    ∫ x, F x ∂uniformBall d R = ∫ x, F (R • x) ∂uniformBall d 1 := by
  rw [uniformBall_eq_map d hR, (smul_measurableEmbedding d hR).integral_map]

theorem memLp_uniformBall_iff (d : ℕ) {R : ℝ} (hR : 0 < R) (F : Space d → ℝ) :
    MemLp F 2 (uniformBall d R) ↔ MemLp (fun x => F (R • x)) 2 (uniformBall d 1) := by
  rw [uniformBall_eq_map d hR, (smul_measurableEmbedding d hR).memLp_map_measure_iff]
  rfl

/-- A lower bound for all sums of `r` ridge functions on the unit ball passes to the ball of
radius `R`, the target being rescaled. -/
theorem ridge_bound_scale {d r : ℕ} {R : ℝ} (hR : 0 < R) {F : Space d → ℝ} {ε : ℝ}
    (h : ∀ (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d 1)) →
      ε ≤ ∫ x, (∑ j, g j (inner ℝ (w j) x) - F x) ^ 2 ∂uniformBall d 1)
    (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (hg : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d R)) :
    ε ≤ ∫ x, (∑ j, g j (inner ℝ (w j) x) - F (R⁻¹ • x)) ^ 2 ∂uniformBall d R := by
  rw [integral_uniformBall d hR]
  have key := h (fun j => R • w j) g fun j => by
    have := (memLp_uniformBall_iff d hR _).1 (hg j)
    simpa [real_inner_smul_left, real_inner_smul_right] using this
  simpa [real_inner_smul_left, real_inner_smul_right, smul_smul, hR.ne'] using key

/-- Rescaling the input of a Lipschitz function. -/
theorem lipschitz_scale {d : ℕ} {R : ℝ} (hR : 0 < R) {F : Space d → ℝ} {K : NNReal}
    (hF : LipschitzWith K F) (hK : (K : ℝ) ≤ R) : LipschitzWith 1 fun x => F (R⁻¹ • x) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have h1 := hF.dist_le_mul (R⁻¹ • x) (R⁻¹ • y)
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)] at h1
  refine h1.trans ?_
  rw [← mul_assoc, NNReal.coe_one]
  refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
  rw [← div_eq_mul_inv, div_le_one hR]
  exact hK

end RidgeDepthSeparation
