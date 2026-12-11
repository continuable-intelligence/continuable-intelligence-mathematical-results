import AlmostPeriodicCesaro.MeanErgodic

set_option autoImplicit false

/-!
# Periodic families
-/

namespace AlmostPeriodicCesaro

open Set Filter Topology MeasureTheory

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

theorem periodic_shift {U : ℝ → ℝ → X →L[𝕜] X} {τ : ℝ} (hP : IsPeriodicFamily τ U) (n : ℕ)
    {s t : ℝ} (hst : s ≤ t) : U (t + n * τ) (s + n * τ) = U t s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hP (s + n * τ) (t + n * τ) (by linarith)
    rw [← ih, ← h]
    congr 1 <;> · push_cast; ring

theorem monodromy_pow {U : ℝ → ℝ → X →L[𝕜] X} {τ : ℝ} (hτ : 0 < τ) (hU : IsEvolutionFamily U)
    (hP : IsPeriodicFamily τ U) (s : ℝ) (n : ℕ) : U (s + n * τ) s = U (s + τ) s ^ n := by
  induction n with
  | zero => simp [hU.1]
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) * τ := by positivity
    have h1 := hU.2.1 s (s + n * τ) (s + τ + n * τ) (by linarith) (by linarith)
    rw [periodic_shift hP n (by linarith : s ≤ s + τ), ih] at h1
    have e : s + ((n + 1 : ℕ) : ℝ) * τ = s + τ + n * τ := by push_cast; ring
    rw [e, ← h1, pow_succ']
    rfl

theorem orbit_shift {U : ℝ → ℝ → X →L[𝕜] X} {τ : ℝ} (hτ : 0 < τ) (hU : IsEvolutionFamily U)
    (hP : IsPeriodicFamily τ U) (s : ℝ) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (x : X) :
    U (s + (n * τ + r)) s x = U (s + r) s ((U (s + τ) s ^ n) x) := by
  have hn : 0 ≤ (n : ℝ) * τ := by positivity
  have h1 := hU.2.1 s (s + n * τ) (s + r + n * τ) (by linarith) (by linarith)
  rw [periodic_shift hP n (by linarith : s ≤ s + r), monodromy_pow hτ hU hP] at h1
  have e : s + ((n : ℝ) * τ + r) = s + r + n * τ := by ring
  rw [e, ← h1]
  rfl

theorem continuousOn_orbit {U : ℝ → ℝ → X →L[𝕜] X} (hU : IsEvolutionFamily U) (s : ℝ) (x : X) :
    ContinuousOn (fun h => U (s + h) s x) (Ici 0) := by
  refine (hU.2.2 s x).comp (by fun_prop) fun h hh => ?_
  rw [mem_Ici] at hh ⊢
  linarith

theorem intervalIntegrable_orbit [NormedSpace ℝ X] {U : ℝ → ℝ → X →L[𝕜] X}
    (hU : IsEvolutionFamily U) (s : ℝ) (x : X) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    IntervalIntegrable (fun h => U (s + h) s x) volume b c := by
  refine ((continuousOn_orbit hU s x).mono fun h hh => ?_).intervalIntegrable
  rw [mem_Ici]
  exact (le_min hb hc).trans hh.1

/-- The integral over one period, as an additive map. -/
noncomputable def periodIntegral [NormedSpace ℝ X] {U : ℝ → ℝ → X →L[𝕜] X}
    (hU : IsEvolutionFamily U) (s : ℝ) {τ : ℝ} (hτ : 0 < τ) : X →+ X where
  toFun y := ∫ r in (0 : ℝ)..τ, U (s + r) s y
  map_zero' := by simp
  map_add' y z := by
    simp only [map_add]
    exact intervalIntegral.integral_add (intervalIntegrable_orbit hU s y le_rfl hτ.le)
      (intervalIntegrable_orbit hU s z le_rfl hτ.le)

theorem exists_bound [CompleteSpace X] {U : ℝ → ℝ → X →L[𝕜] X}
    (hU : IsEvolutionFamily U) (s τ : ℝ) :
    ∃ K : ℝ, ∀ r ∈ Icc (0 : ℝ) τ, ‖U (s + r) s‖ ≤ K := by
  obtain ⟨K, hK⟩ := banach_steinhaus (g := fun r : Icc (0 : ℝ) τ => U (s + r) s) fun x => by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_orbit hU s x).mono (Icc_subset_Ici_self : Icc (0 : ℝ) τ ⊆ Ici 0))
    exact ⟨K, fun r => hK r r.2⟩
  exact ⟨K, fun r hr => hK ⟨r, hr⟩⟩

theorem continuous_periodIntegral [NormedSpace ℝ X] [CompleteSpace X] {U : ℝ → ℝ → X →L[𝕜] X}
    (hU : IsEvolutionFamily U) (s : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (periodIntegral hU s hτ) := by
  obtain ⟨K, hK⟩ := exists_bound hU s τ
  refine AddMonoidHomClass.continuous_of_bound (periodIntegral hU s hτ) (K * τ) fun y => ?_
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
    (f := fun r => U (s + r) s y) (C := K * ‖y‖) fun r hr => by
      rw [uIoc_of_le hτ.le] at hr
      exact (U (s + r) s).le_of_opNorm_le (hK r ⟨hr.1.le, hr.2⟩) y
  rw [sub_zero, abs_of_pos hτ] at h
  refine h.trans (le_of_eq ?_)
  ring

theorem integral_periods [NormedSpace ℝ X] {U : ℝ → ℝ → X →L[𝕜] X} {τ : ℝ} (hτ : 0 < τ)
    (hU : IsEvolutionFamily U) (hP : IsPeriodicFamily τ U) (s : ℝ) (x : X) (n : ℕ) :
    ∫ h in (0 : ℝ)..(n * τ), U (s + h) s x =
      periodIntegral hU s hτ (∑ j ∈ Finset.range n, (U (s + τ) s ^ j) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 ≤ (n : ℝ) * τ := by positivity
    have e : ((n + 1 : ℕ) : ℝ) * τ = n * τ + τ := by push_cast; ring
    rw [Finset.sum_range_succ, map_add, ← ih, e, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_orbit hU s x le_rfl hn)
      (intervalIntegrable_orbit hU s x hn (by linarith))]
    congr 1
    have h := intervalIntegral.integral_comp_add_left (a := 0) (b := τ)
      (fun h => U (s + h) s x) (n * τ)
    rw [add_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le hτ.le] at hr
    exact orbit_shift hτ hU hP s n hr.1 x

theorem tendsto_cesaro [NormedSpace ℝ X] [CompleteSpace X] {U : ℝ → ℝ → X →L[𝕜] X} {τ : ℝ}
    (hτ : 0 < τ) (hU : IsEvolutionFamily U) (hP : IsPeriodicFamily τ U) {s K : ℝ}
    (hK : ∀ n : ℕ, ‖U (s + τ) s ^ n‖ ≤ K) {x z : X}
    (hz : Tendsto (fun n : ℕ => powerMean (U (s + τ) s) n x) atTop (𝓝 z)) :
    Tendsto (cesaro U s x) atTop (𝓝 (cesaro U s z τ)) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  obtain ⟨K₁, hK₁⟩ := exists_bound hU s τ
  have hK₁0 : 0 ≤ K₁ := (norm_nonneg _).trans (hK₁ 0 ⟨le_rfl, hτ.le⟩)
  set L := periodIntegral hU s hτ with hL
  have hLc : Continuous L := continuous_periodIntegral hU s hτ
  set N : ℝ → ℕ := fun T => ⌊τ⁻¹ * T⌋₊ with hN
  have hNt : Tendsto N atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (inv_pos.2 hτ))
  have hfrac : Tendsto (fun T : ℝ => (N T : ℝ) / T) atTop (𝓝 τ⁻¹) :=
    tendsto_nat_floor_mul_div_atTop (inv_nonneg.2 hτ.le)
  have hmain : Tendsto (fun T : ℝ => ((N T : ℝ) / T) • L (powerMean (U (s + τ) s) (N T) x)) atTop
      (𝓝 (τ⁻¹ • L z)) :=
    hfrac.smul ((hLc.tendsto z).comp (hz.comp hNt))
  -- the last incomplete period
  have hbd : ∀ h : ℝ, 0 ≤ h → ‖U (s + h) s x‖ ≤ K₁ * (K * ‖x‖) := by
    intro h hh
    have h1 : (⌊τ⁻¹ * h⌋₊ : ℝ) ≤ τ⁻¹ * h := Nat.floor_le (by positivity)
    have h2 : τ⁻¹ * h < ⌊τ⁻¹ * h⌋₊ + 1 := Nat.lt_floor_add_one _
    have e : τ * (τ⁻¹ * h) = h := by field_simp
    have h3 : (⌊τ⁻¹ * h⌋₊ : ℝ) * τ ≤ h := by nlinarith
    have h4 : h - ⌊τ⁻¹ * h⌋₊ * τ ≤ τ := by nlinarith
    have h5 := orbit_shift hτ hU hP s ⌊τ⁻¹ * h⌋₊ (sub_nonneg.2 h3) x
    rw [add_sub_cancel] at h5
    rw [h5]
    refine ((U _ s).le_of_opNorm_le (hK₁ _ ⟨sub_nonneg.2 h3, h4⟩) _).trans ?_
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ (hK _) x) hK₁0
  have hrem : Tendsto (fun T : ℝ => T⁻¹ • ∫ h in (N T * τ)..T, U (s + h) s x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => T⁻¹ * (K₁ * (K * ‖x‖) * τ)) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.mul_const (K₁ * (K * ‖x‖) * τ)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_gt_atTop 0] with T hT
    have e : τ * (τ⁻¹ * T) = T := by field_simp
    have h2 : (N T : ℝ) ≤ τ⁻¹ * T := Nat.floor_le (by positivity)
    have h3 : τ⁻¹ * T < N T + 1 := Nat.lt_floor_add_one _
    have h4 : (N T : ℝ) * τ ≤ T := by nlinarith
    have h5 : T - N T * τ ≤ τ := by nlinarith
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hT.le]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hT.le)
    have h6 := intervalIntegral.norm_integral_le_of_norm_le_const (a := N T * τ) (b := T)
      (f := fun h => U (s + h) s x) (C := K₁ * (K * ‖x‖)) fun h hh => by
        rw [uIoc_of_le h4] at hh
        refine hbd h ?_
        have : 0 ≤ (N T : ℝ) * τ := by positivity
        linarith [hh.1]
    rw [abs_of_nonneg (by linarith)] at h6
    exact h6.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have hsum := hmain.add hrem
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hNt.eventually_gt_atTop 0] with T hT hNT
  have hNT' : (N T : ℝ) ≠ 0 := by exact_mod_cast hNT.ne'
  rw [cesaro, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_orbit hU s x le_rfl (by positivity : 0 ≤ (N T : ℝ) * τ))
    (intervalIntegrable_orbit hU s x (by positivity) hT.le), smul_add, integral_periods hτ hU hP,
    powerMean_apply, inv_natCast_smul_eq 𝕜 ℝ, map_real_smul L hLc, smul_smul]
  congr 2
  field_simp

end AlmostPeriodicCesaro
