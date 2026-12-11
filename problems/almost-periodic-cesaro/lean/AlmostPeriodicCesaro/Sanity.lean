import AlmostPeriodicCesaro.Main

set_option autoImplicit false

/-!
# Checks on the definitions
-/

namespace AlmostPeriodicCesaro

open Set Filter Topology MeasureTheory

/-- Continuous periodic functions are almost periodic. -/
theorem isBohrAlmostPeriodic_of_periodic {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) {P : ℝ} (hP : 0 < P) (hfP : Function.Periodic f P) :
    IsBohrAlmostPeriodic f := by
  refine ⟨hf, fun ε hε => ⟨P, hP, fun c => ⟨⌈c / P⌉ * P, ⟨?_, ?_⟩, fun t => ?_⟩⟩⟩
  · rw [← div_le_iff₀ hP]
    exact Int.le_ceil _
  · have h2 := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (c / P)) hP
    have e : (c / P + 1) * P = c + P := by field_simp
    linarith
  · rw [hfP.int_mul, sub_self, norm_zero]
    exact hε.le

/-- Uniform limits of almost periodic functions are almost periodic. -/
theorem isBohrAlmostPeriodic_of_uniform {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → E, IsBohrAlmostPeriodic g ∧ ∀ t, ‖f t - g t‖ ≤ ε) :
    IsBohrAlmostPeriodic f := by
  refine ⟨hf, fun ε hε => ?_⟩
  obtain ⟨g, hg, hfg⟩ := h (ε / 3) (by positivity)
  obtain ⟨L, hL, hp⟩ := hg.2 (ε / 3) (by positivity)
  refine ⟨L, hL, fun c => ?_⟩
  obtain ⟨p, hpc, hpp⟩ := hp c
  refine ⟨p, hpc, fun t => ?_⟩
  have e : f (t + p) - f t = (f (t + p) - g (t + p)) + (g (t + p) - g t) - (f t - g t) := by abel
  rw [e]
  have h1 := norm_sub_le ((f (t + p) - g (t + p)) + (g (t + p) - g t)) (f t - g t)
  have h2 := norm_add_le (f (t + p) - g (t + p)) (g (t + p) - g t)
  linarith [hfg (t + p), hfg t, hpp t]

/-- Almost periodic functions are bounded; in particular `t ↦ t` is not almost periodic. -/
theorem IsBohrAlmostPeriodic.bounded {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : IsBohrAlmostPeriodic f) : ∃ K : ℝ, ∀ t, ‖f t‖ ≤ K := by
  obtain ⟨L, hL, hp⟩ := hf.2 1 one_pos
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    hf.1.continuousOn
  refine ⟨K + 1, fun t => ?_⟩
  obtain ⟨p, hpc, hpp⟩ := hp (-t)
  have h1 := hK (t + p) ⟨by linarith [hpc.1], by linarith [hpc.2]⟩
  have h2 := hpp t
  have h3 := norm_sub_le (f (t + p)) (f (t + p) - f t)
  rw [sub_sub_cancel] at h3
  linarith

theorem not_isBohrAlmostPeriodic_id : ¬ IsBohrAlmostPeriodic fun t : ℝ => t := by
  intro h
  obtain ⟨K, hK⟩ := h.bounded
  have := hK (|K| + 1)
  rw [Real.norm_of_nonneg (by positivity)] at this
  linarith [le_abs_self K]

/-- The generator of `StatementAlmostPeriodic` is a uniform limit of trigonometric polynomials. -/
theorem genA_uniform_limit (ε : ℝ) (hε : 0 < ε) : ∃ (n : ℕ) (c ω : ℕ → ℝ), ∀ t : ℝ,
    |genA t - ∑ k ∈ Finset.range n, c k * Real.sin (ω k * t)| ≤ ε := by
  obtain ⟨n, hn⟩ := ((tendsto_tl.eventually (Iio_mem_nhds hε))).exists
  change tl n < ε at hn
  exact ⟨n, fun k => amp k * om k, om, fun t => (abs_genA_sub_le n t).trans hn.le⟩

/-- The spiral: up to `1 / 30` the mean over `[0, per n]` has modulus in `[1 / 2, 1]` and phase
`∑ k < n, 1 / (k + 2)`, which tends to infinity. -/
theorem spiral : Tendsto (fun n => ∑ k ∈ Finset.range n, amp k) atTop atTop ∧
    ∀ n : ℕ, ∃ R : ℝ, 1 / 2 ≤ R ∧ R ≤ 1 ∧
      ‖(per n : ℂ)⁻¹ * (∫ t in (0 : ℝ)..per n, phaseFamily genA t 0 1) -
        R * ph (∑ k ∈ Finset.range n, amp k)‖ ≤ 1 / 30 := by
  refine ⟨tendsto_phase, fun n => ?_⟩
  obtain ⟨R, h1, h2, h3⟩ := exists_mean n
  refine ⟨R, h1, h2, ?_⟩
  have e : ∀ t, phaseFamily genA t 0 1 = ph (bigA t) := by
    intro t
    rw [phaseFamily_apply, integral_genA, bigA_zero, sub_zero, mul_one]
  rw [intervalIntegral.integral_congr fun t _ => e t]
  simpa [mean] using h3

/-- Zero generator: the mean of the constant family converges to `x`. -/
theorem cesaro_zero (s : ℝ) (x : ℂ) :
    Tendsto (cesaro (phaseFamily fun _ => 0) s x) atTop (𝓝 x) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT
  simp [cesaro, phaseFamily_apply, ph_zero, hT.ne']

/-- Constant nonzero generator: the mean converges to zero. Convergence to zero is not a failure. -/
theorem cesaro_const_one (x : ℂ) :
    Tendsto (cesaro (phaseFamily fun _ => 1) 0 x) atTop (𝓝 0) := by
  have h3 : Tendsto (fun T : ℝ => T⁻¹ * (2 * ‖x‖)) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const (2 * ‖x‖)
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_gt_atTop 0] with T hT
  rw [cesaro, norm_smul, norm_inv, Real.norm_of_nonneg hT.le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le)
  have e : ∀ h : ℝ, phaseFamily (fun _ => 1) (0 + h) 0 x = Complex.exp (Complex.I * h) * x := by
    intro h
    rw [phaseFamily_apply, ph]
    simp
  rw [intervalIntegral.integral_congr fun h _ => e h, intervalIntegral.integral_mul_const,
    integral_exp_mul_complex Complex.I_ne_zero, norm_mul, norm_div, Complex.norm_I, div_one]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg x)
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_ph T
  have h2 := norm_ph 0
  rw [ph] at h1 h2
  rw [h1, h2]
  norm_num

/-- A Hilbert space is reflexive. -/
theorem isReflexive_hilbert (𝕜 H : Type*) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] : IsReflexive 𝕜 H := by
  intro Φ
  let g : StrongDual 𝕜 H := LinearMap.mkContinuous
    { toFun := fun y => starRingEnd 𝕜 (Φ (InnerProductSpace.toDual 𝕜 H y))
      map_add' := fun y z => by simp
      map_smul' := fun c y => by
        rw [map_smulₛₗ, map_smul]
        simp }
    ‖Φ‖ fun y => by
      have h := Φ.le_opNorm (InnerProductSpace.toDual 𝕜 H y)
      rw [LinearIsometryEquiv.norm_map] at h
      simpa using h
  refine ⟨(InnerProductSpace.toDual 𝕜 H).symm g, ?_⟩
  ext f
  rw [NormedSpace.dual_def]
  obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual 𝕜 H).surjective f
  rw [InnerProductSpace.toDual_apply_apply, ← inner_conj_symm,
    InnerProductSpace.toDual_symm_apply]
  change starRingEnd 𝕜 (starRingEnd 𝕜 (Φ (InnerProductSpace.toDual 𝕜 H y))) = _
  rw [RCLike.conj_conj]

/-- The fixed point in `Statement` is unique. -/
theorem fixed_unique {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {M : X →L[𝕜] X} {K : ℝ} (hK : ∀ n : ℕ, ‖M ^ n‖ ≤ K) {x z z' : X} (hz : M z = z)
    (hx : x - z ∈ closure (range fun y => M y - y)) (hz' : M z' = z')
    (hx' : x - z' ∈ closure (range fun y => M y - y)) : z = z' :=
  tendsto_nhds_unique (tendsto_powerMean hK hz hx) (tendsto_powerMean hK hz' hx')

theorem norm_phaseFamily_pow_le (a : ℝ → ℝ) (t s : ℝ) (n : ℕ) : ‖phaseFamily a t s ^ n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  rw [one_mul]
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact (ih _).trans (norm_phaseFamily a _ _ y).le

/-- For a continuous periodic generator every mean converges. -/
theorem periodic_generator {a : ℝ → ℝ} (ha : Continuous a) {τ : ℝ} (hτ : 0 < τ)
    (haτ : Function.Periodic a τ) : IsPeriodicFamily τ (phaseFamily a) ∧
      ∀ (s : ℝ) (x : ℂ), ∃ l : ℂ, Tendsto (cesaro (phaseFamily a) s x) atTop (𝓝 l) := by
  have hP : IsPeriodicFamily τ (phaseFamily a) := by
    intro s t _
    ext
    rw [phaseFamily_apply, phaseFamily_apply, ← intervalIntegral.integral_comp_add_right]
    simp only [haτ _]
  refine ⟨hP, fun s x => ?_⟩
  obtain ⟨z, _, _, h⟩ := main ℂ ℂ (isReflexive_hilbert ℂ ℂ) (phaseFamily a) τ hτ
    (isEvolutionFamily_phase ha) hP s ⟨1, norm_phaseFamily_pow_le a (s + τ) s⟩ x
  exact ⟨_, h⟩

/-- Model of the hypotheses of `Statement`: `x' = i cos(t) x` on `ℂ`, period `2 π`. -/
theorem statement_witness : ∃ (𝕜 : Type) (_ : RCLike 𝕜) (X : Type) (_ : NormedAddCommGroup X)
    (_ : NormedSpace 𝕜 X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X) (_ : IsReflexive 𝕜 X)
    (U : ℝ → ℝ → X →L[𝕜] X) (τ : ℝ) (_ : 0 < τ) (_ : IsEvolutionFamily U)
    (_ : IsPeriodicFamily τ U) (s : ℝ) (_ : ∃ K : ℝ, ∀ n : ℕ, ‖(U (s + τ) s) ^ n‖ ≤ K) (_ : X),
    True := by
  refine ⟨ℂ, inferInstance, ℂ, inferInstance, inferInstance, inferInstance, inferInstance,
    isReflexive_hilbert ℂ ℂ, phaseFamily Real.cos, 2 * Real.pi, Real.two_pi_pos,
    isEvolutionFamily_phase Real.continuous_cos,
    (periodic_generator Real.continuous_cos Real.two_pi_pos Real.cos_periodic).1, 0,
    ⟨1, norm_phaseFamily_pow_le _ _ _⟩, 0, trivial⟩

/-- `StatementAlmostPeriodic` is an existence statement without hypotheses. -/
theorem almost_periodic_witness : True := trivial

end AlmostPeriodicCesaro
