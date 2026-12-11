import RidgeDepthSeparation.Scaling

set_option autoImplicit false

/-!
# The profile of a ridge function

If `x ↦ g ⟨w, x⟩` is measurable up to null sets on the unit ball and `w ≠ 0`, then `g` is measurable
up to null sets for the law of `⟨w, x⟩`.
-/

namespace RidgeDepthSeparation

open MeasureTheory Metric Filter Topology

/-- The map `(t, y) ↦ (t w - ⟨w, y⟩ w) / ‖w‖² + y`; the point with `⟨w, ·⟩ = t` and the component of
`y` orthogonal to `w`. -/
noncomputable def slice {d : ℕ} (w : Space d) : ℝ × Space d →ₗ[ℝ] Space d :=
  (LinearMap.fst ℝ ℝ (Space d) - (innerₛₗ ℝ w).comp (LinearMap.snd ℝ ℝ (Space d))).smulRight
    ((‖w‖ ^ 2)⁻¹ • w) + LinearMap.snd ℝ ℝ (Space d)

theorem slice_apply {d : ℕ} (w : Space d) (t : ℝ) (y : Space d) :
    slice w (t, y) = (t - inner ℝ w y) • (‖w‖ ^ 2)⁻¹ • w + y := by
  simp [slice]

theorem inner_slice {d : ℕ} {w : Space d} (hw : w ≠ 0) (t : ℝ) (y : Space d) :
    inner ℝ w (slice w (t, y)) = t := by
  have : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  rw [slice_apply, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inv_mul_cancel₀ this]
  ring

theorem slice_surjective {d : ℕ} (w : Space d) : Function.Surjective (slice w) := fun x =>
  ⟨(inner ℝ w x, x), by simp [slice_apply]⟩

theorem norm_slice_le {d : ℕ} {w : Space d} (hw : w ≠ 0) (t : ℝ) (y : Space d) :
    ‖slice w (t, y)‖ ≤ |t| / ‖w‖ + 2 * ‖y‖ := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  rw [slice_apply, smul_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (pow_pos hw0 2))]
  have h1 : |t - inner ℝ w y| ≤ |t| + ‖w‖ * ‖y‖ :=
    (abs_sub _ _).trans (by gcongr; exact abs_real_inner_le_norm w y)
  have h2 : |t - inner ℝ w y| * (‖w‖ ^ 2)⁻¹ * ‖w‖ = |t - inner ℝ w y| / ‖w‖ := by
    field_simp
  rw [h2]
  have h3 : |t - inner ℝ w y| / ‖w‖ ≤ |t| / ‖w‖ + ‖y‖ := by
    rw [div_le_iff₀ hw0, add_mul, div_mul_cancel₀ _ hw0.ne']
    linarith
  linarith

/-- A surjective linear map sends Lebesgue measure to an absolutely continuous measure. -/
theorem quasiMeasurePreserving_linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (L : E →ₗ[ℝ] F)
    (hL : Function.Surjective L) (μ : Measure E) (ν : Measure F) [μ.IsAddHaarMeasure]
    [ν.IsAddHaarMeasure] : Measure.QuasiMeasurePreserving L μ ν := by
  refine ⟨(LinearMap.continuous_of_finiteDimensional L).measurable, ?_⟩
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar μ ν hL
  rw [hc]
  exact Measure.smul_absolutelyContinuous

theorem profile_aestronglyMeasurable {d : ℕ} {w : Space d} (hw : w ≠ 0) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable (fun x => g (inner ℝ w x)) (uniformBall d 1)) :
    AEStronglyMeasurable g ((uniformBall d 1).map fun x => inner ℝ w x) := by
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hB : MeasurableSet (closedBall (0 : Space d) 1) := measurableSet_closedBall
  -- on the ball, for Lebesgue measure
  have h1 : AEStronglyMeasurable (fun x => g (inner ℝ w x))
      ((volume : Measure (Space d)).restrict (closedBall 0 1)) := by
    refine hg.mono_ac ?_
    unfold uniformBall ProbabilityTheory.cond
    exact Measure.absolutelyContinuous_smul
      (ENNReal.inv_ne_zero.2 measure_closedBall_lt_top.ne)
  have h2 : AEStronglyMeasurable ((closedBall (0 : Space d) 1).indicator
      fun x => g (inner ℝ w x)) volume := (aestronglyMeasurable_indicator_iff hB).2 h1
  have hq : Measure.QuasiMeasurePreserving (slice w)
      ((volume : Measure ℝ).prod (volume : Measure (Space d))) volume :=
    quasiMeasurePreserving_linear (slice w) (slice_surjective w) _ _
  have h3 := (h2.comp_quasiMeasurePreserving hq).prod_swap.prodMk_left
  -- points arbitrarily close to the origin
  have h4 : ∀ n : ℕ, ∃ y : Space d, 2 * ‖y‖ < 1 / (n + 1) ∧
      AEStronglyMeasurable (fun t : ℝ => (closedBall (0 : Space d) 1).indicator
        (fun x => g (inner ℝ w x)) (slice w (t, y))) volume := by
    intro n
    have hdense := Measure.dense_of_ae h3
    obtain ⟨y, hy, hy'⟩ := hdense.exists_mem_open (isOpen_ball (x := (0 : Space d))
      (ε := 1 / (2 * (n + 1)))) ⟨0, mem_ball_self (by positivity)⟩
    refine ⟨y, ?_, hy⟩
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hy'
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h5 : ∀ n : ℕ, AEStronglyMeasurable g ((volume : Measure ℝ).restrict
      {t | |t| / ‖w‖ + 1 / (n + 1) ≤ 1}) := by
    intro n
    obtain ⟨y, hy, hm⟩ := h4 n
    have hs : MeasurableSet {t : ℝ | |t| / ‖w‖ + 1 / ((n : ℝ) + 1) ≤ 1} :=
      measurableSet_le (by fun_prop) measurable_const
    refine (hm.restrict (s := {t : ℝ | |t| / ‖w‖ + 1 / ((n : ℝ) + 1) ≤ 1})).congr ?_
    filter_upwards [ae_restrict_mem hs] with t ht
    have hmem : slice w (t, y) ∈ closedBall (0 : Space d) 1 := by
      rw [mem_closedBall_zero_iff]
      have := norm_slice_le hw t y
      have ht' : |t| / ‖w‖ + 1 / ((n : ℝ) + 1) ≤ 1 := ht
      linarith
    rw [Set.indicator_of_mem hmem, inner_slice hw]
  have h6 : AEStronglyMeasurable g ((volume : Measure ℝ).restrict
      (⋃ n : ℕ, {t | |t| / ‖w‖ + 1 / ((n : ℝ) + 1) ≤ 1})) :=
    aestronglyMeasurable_iUnion_iff.2 h5
  refine h6.mono_ac ?_
  -- the law of `⟨w, x⟩` is absolutely continuous and carried by the open interval
  have hinner : Measurable fun x : Space d => inner ℝ w x := by fun_prop
  have hsurj : Function.Surjective (innerₛₗ ℝ w) := by
    intro t
    refine ⟨slice w (t, 0), ?_⟩
    rw [innerₛₗ_apply_apply, inner_slice hw]
  have hac : (uniformBall d 1).map (fun x => inner ℝ w x) ≪ (volume : Measure ℝ) :=
    ((uniformBall_absolutelyContinuous d 1).map hinner).trans
      (quasiMeasurePreserving_linear (innerₛₗ ℝ w) hsurj _ _).absolutelyContinuous
  have hae : ∀ᵐ t ∂(uniformBall d 1).map (fun x => inner ℝ w x),
      t ∈ ⋃ n : ℕ, {t : ℝ | |t| / ‖w‖ + 1 / ((n : ℝ) + 1) ≤ 1} := by
    have hlt : ∀ᵐ t ∂(uniformBall d 1).map (fun x => inner ℝ w x), |t| ≤ ‖w‖ := by
      rw [ae_map_iff hinner.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
      filter_upwards [ae_mem_closedBall d 1] with x hx
      rw [mem_closedBall_zero_iff] at hx
      refine (abs_real_inner_le_norm w x).trans ?_
      nlinarith
    have hne : ∀ᵐ t ∂(uniformBall d 1).map (fun x => inner ℝ w x), t ∉ ({‖w‖, -‖w‖} : Set ℝ) :=
      hac.ae_le (measure_eq_zero_iff_ae_notMem.1 ((Set.toFinite _).measure_zero _))
    filter_upwards [hlt, hne] with t ht ht'
    have hstrict : |t| < ‖w‖ := by
      refine lt_of_le_of_ne ht fun h => ht' ?_
      rcases abs_choice t with e | e
      · left; linarith
      · right; simp; linarith
    have hpos : 0 < 1 - |t| / ‖w‖ := by
      rw [sub_pos, div_lt_one hw0]; exact hstrict
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact Set.mem_iUnion.2 ⟨n, by simp only [Set.mem_ofPred_eq]; linarith⟩
  intro s hs
  rw [Measure.restrict_apply' (MeasurableSet.iUnion fun n =>
    measurableSet_le (by fun_prop) measurable_const)] at hs
  have := hac hs
  refine measure_mono_null (fun t ht => ?_) (measure_union_null this (ae_iff.1 hae))
  by_cases hmem : t ∈ ⋃ n : ℕ, {t : ℝ | |t| / ‖w‖ + 1 / ((n : ℝ) + 1) ≤ 1}
  · exact Or.inl ⟨ht, hmem⟩
  · exact Or.inr hmem

/-- The profile of a square integrable ridge function with `w ≠ 0` is square integrable for the law
of `⟨w, x⟩`, and conversely. -/
theorem memLp_profile_iff {d : ℕ} {w : Space d} (hw : w ≠ 0) (g : ℝ → ℝ) :
    MemLp (fun x => g (inner ℝ w x)) 2 (uniformBall d 1) ↔
      MemLp g 2 ((uniformBall d 1).map fun x => inner ℝ w x) := by
  have hinner : AEMeasurable (fun x : Space d => inner ℝ w x) (uniformBall d 1) := by fun_prop
  constructor
  · intro h
    exact (memLp_map_measure_iff (profile_aestronglyMeasurable hw h.1) hinner).2 h
  · intro h
    exact (memLp_map_measure_iff h.1 hinner).1 h

end RidgeDepthSeparation
