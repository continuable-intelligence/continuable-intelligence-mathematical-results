import ResetSpeedLimit.Positivity
import ResetSpeedLimit.Sanity

/-!
# The main theorem
-/

set_option autoImplicit false
set_option linter.unusedDecidableInType false
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Topology

namespace ResetSpeedLimit

variable {n : Type} [Fintype n] [DecidableEq n]

theorem rate_integral_nonneg {κ : ℝ → ℝ} {T : ℝ} (h : IsRate κ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    0 ≤ ∫ s in (0 : ℝ)..t, κ s := by
  refine intervalIntegral.integral_nonneg_of_ae_restrict ht.1 ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [h.2] with s h1 hs
  exact h1 ⟨hs.1, hs.2.trans ht.2⟩

/-! ### Order -/

theorem smul_le_iff_quad {ρ σ : Matrix n n ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (c : ℝ) :
    c • ρ ≤ σ ↔ ∀ v, c * quad v ρ ≤ quad v σ := by
  constructor
  · intro h v
    have := quad_nonneg (Matrix.le_iff.1 h) v
    rw [map_sub, map_smul, smul_eq_mul] at this
    linarith
  · intro h
    refine Matrix.le_iff.2 (posSemidef_of_quad (hσ.sub (hρ.smul (star_trivial c))) fun v => ?_)
    rw [map_sub, map_smul, smul_eq_mul]
    linarith [h v]

theorem smul_le_mono {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {c c' : ℝ}
    (hc : c' ≤ c) (h : c • ρ ≤ σ) : c' • ρ ≤ σ := by
  rw [smul_le_iff_quad hρ.1.1 hσ.1.1] at h ⊢
  exact fun v => (mul_le_mul_of_nonneg_right hc (quad_nonneg hρ.1 v)).trans (h v)

/-- Comparable states are equal. -/
theorem eq_of_le_of_isState {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ)
    (h : ρ ≤ σ) : σ = ρ := by
  have p := Matrix.le_iff.1 h
  exact sub_eq_zero.1 (p.trace_eq_zero_iff.1 (by rw [Matrix.trace_sub, hρ.2, hσ.2, sub_self]))

/-- A comparison constant between states is at most one. -/
theorem nonneg_of_exp_smul_le {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {T : ℝ}
    (h : Real.exp (-T) • ρ ≤ σ) : 0 ≤ T := by
  have t : 0 ≤ (σ - Real.exp (-T) • ρ).trace := (Matrix.le_iff.1 h).trace_nonneg
  rw [Matrix.trace_sub, Matrix.trace_smul, hρ.2, hσ.2] at t
  have t' := (Complex.le_def.1 t).1
  rw [Complex.sub_re, Complex.real_smul] at t'
  have : Real.exp (-T) ≤ 1 := by simpa [-Complex.ofReal_exp] using t'
  have := Real.exp_le_one_iff.1 this
  linarith

/-- The infimum in the definition of `Dmax` is attained. -/
theorem Dmax_le_iff {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) (T : ℝ) :
    Dmax ρ σ ≤ T ↔ Real.exp (-T) • ρ ≤ σ := by
  constructor
  · intro h
    have key : ∀ ε : ℝ, 0 < ε → Real.exp (-(T + ε)) • ρ ≤ σ := fun ε hε => by
      have lt : Dmax ρ σ < ((T + ε : ℝ) : EReal) :=
        h.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
      obtain ⟨l, hl, hlt⟩ := by
        simpa only [Dmax, iInf_lt_iff, exists_prop] using lt
      refine smul_le_mono hρ hσ ?_ ((le_exp_smul_iff ρ σ l).1 hl)
      have := EReal.coe_lt_coe_iff.1 hlt
      exact Real.exp_le_exp.2 (by linarith)
    rw [smul_le_iff_quad hρ.1.1 hσ.1.1]
    intro v
    have l : Tendsto (fun ε : ℝ => Real.exp (-(T + ε)) * quad v ρ) (𝓝[>] 0)
        (𝓝 (Real.exp (-(T + 0)) * quad v ρ)) := by
      refine (Continuous.tendsto ?_ _).mono_left nhdsWithin_le_nhds
      fun_prop
    rw [add_zero] at l
    refine le_of_tendsto l ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (smul_le_iff_quad hρ.1.1 hσ.1.1 _).1 (key ε hε) v
  · intro h
    exact iInf₂_le T ((le_exp_smul_iff ρ σ T).2 h)

/-! ### Necessity -/

theorem necessity_source {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {T : ℝ}
    {κ : ℝ → ℝ} {S r : ℝ → Matrix n n ℂ} (hT : 0 ≤ T) (hκ : IsRate κ T)
    (hS : ∀ᵐ t, t ∈ Icc 0 T → (S t).PosSemidef) (hr : IsTrajectory κ S T ρ r) (h : r T = σ) :
    Real.exp (-∫ t in (0 : ℝ)..T, κ t) • ρ ≤ σ := by
  obtain ⟨p, r0⟩ := (isTrajectory_iff hT).1 hr
  rw [smul_le_iff_quad hρ.1.1 hσ.1.1]
  intro v
  have := quad_decay hT hκ p hS v T ⟨hT, le_rfl⟩
  rwa [r0, h] at this

theorem necessity_positive {ρ : Matrix n n ℂ} (hρ : IsState ρ) {T : ℝ}
    {κ : ℝ → ℝ} {Φ : ℝ → Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ} {r : ℝ → Matrix n n ℂ} (hT : 0 ≤ T)
    (hκ : IsRate κ T) (hΦ : ∀ᵐ t, t ∈ Icc 0 T → IsPositiveTP (Φ t))
    (hr : IsTrajectory κ (fun t => Φ t (r t)) T ρ r) :
    (∀ t ∈ Icc 0 T, IsState (r t)) ∧
      ∀ᵐ t, t ∈ Icc 0 T → (Φ t (r t)).PosSemidef := by
  obtain ⟨p, r0⟩ := (isTrajectory_iff hT).1 hr
  have st := isState_of_positiveTP hT hκ hΦ p (by rwa [r0])
  refine ⟨st, ?_⟩
  filter_upwards [hΦ] with t h ht
  exact (h ht).1 _ (st t ht).1

/-! ### Sufficiency -/

/-- Replacement by a constant state, at any rate. -/
theorem replacement_trajectory {ρ τ : Matrix n n ℂ} (hρ : IsState ρ) (hτ : IsState τ) {T : ℝ}
    (hT : 0 ≤ T) {κ : ℝ → ℝ} (hκ : IsRate κ T) :
    IsTrajectory κ
      (fun t => replacement τ (τ + Real.exp (-∫ s in (0 : ℝ)..t, κ s) • (ρ - τ))) T ρ
      fun t => τ + Real.exp (-∫ s in (0 : ℝ)..t, κ s) • (ρ - τ) := by
  refine (isTrajectory_iff hT).2 ⟨?_, by simp⟩
  have pK : IsPrimitive T (fun t => -κ t) fun t => -∫ s in (0 : ℝ)..t, κ s := by
    simpa using hκ.primitive.clm (-ContinuousLinearMap.id ℝ ℝ)
  have p := (IsPrimitive.const T τ).add
    ((pK.exp hT).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight (ρ - τ)))
  refine IsPrimitive.congr p hT (Eventually.of_forall fun t _ => ?_)
  have tr : (τ + Real.exp (-∫ s in (0 : ℝ)..t, κ s) • (ρ - τ)).trace = 1 := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, hρ.2, hτ.2]
    simp
  rw [replacement_apply, tr]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    zero_add, sub_add_cancel_left, smul_neg, smul_smul, mul_neg, neg_smul,
    mul_comm (κ t)]

theorem exists_replacement {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {K : ℝ}
    (hK : 0 ≤ K) (h : Real.exp (-K) • ρ ≤ σ) :
    ∃ τ, IsState τ ∧ τ + Real.exp (-K) • (ρ - τ) = σ := by
  rcases hK.eq_or_lt with rfl | hK
  · rw [neg_zero, Real.exp_zero, one_smul] at h
    exact ⟨ρ, hρ, by rw [eq_of_le_of_isState hρ hσ h]; simp⟩
  · have lt : Real.exp (-K) < 1 := Real.exp_zero ▸ Real.exp_lt_exp.2 (by linarith)
    set e := Real.exp (-K)
    have ne : (1 - e) ≠ 0 := by linarith
    refine ⟨(1 - e)⁻¹ • (σ - e • ρ), ⟨(Matrix.le_iff.1 h).smul
      (inv_nonneg.2 (by linarith)), ?_⟩, ?_⟩
    · rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hρ.2, hσ.2]
      have : (1 : ℂ) - e • (1 : ℂ) = (1 - e : ℝ) • (1 : ℂ) := by simp
      rw [this, smul_smul, inv_mul_cancel₀ ne, one_smul]
    · set τ := (1 - e)⁻¹ • (σ - e • ρ) with hτ
      have : (1 - e) • τ = σ - e • ρ := by rw [hτ, smul_smul, mul_inv_cancel₀ ne, one_smul]
      calc τ + e • (ρ - τ) = (1 - e) • τ + e • ρ := by
            rw [sub_smul, one_smul, smul_sub]; abel
        _ = σ := by rw [this, sub_add_cancel]

theorem sufficiency {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {T : ℝ} {κ : ℝ → ℝ}
    (hT : 0 ≤ T) (hκ : IsRate κ T) (h : Real.exp (-∫ t in (0 : ℝ)..T, κ t) • ρ ≤ σ) :
    ∃ (τ : Matrix n n ℂ) (r : ℝ → Matrix n n ℂ), IsState τ ∧ IsChannel (replacement τ) ∧
      IsTrajectory κ (fun t => replacement τ (r t)) T ρ r ∧ r T = σ := by
  obtain ⟨τ, hτ, e⟩ := exists_replacement hρ hσ (rate_integral_nonneg hκ ⟨hT, le_rfl⟩) h
  exact ⟨τ, _, hτ, isChannel_replacement hτ, replacement_trajectory hρ hτ hT hκ, e⟩

/-! ### The reachable set -/

theorem isRate_of_mem {κ : ℝ → ℝ} (hm : Measurable κ) (h : ∀ t, κ t ∈ Icc (0 : ℝ) 1) {T : ℝ}
    (hT : 0 ≤ T) : IsRate κ T ∧ ∫ t in (0 : ℝ)..T, κ t ≤ T := by
  have i : IntervalIntegrable κ volume 0 T := by
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine Eventually.of_forall fun t => ?_
    beta_reduce
    rw [Real.norm_of_nonneg (h t).1, norm_one]
    exact (h t).2
  refine ⟨⟨i, Eventually.of_forall fun t _ => (h t).1⟩, ?_⟩
  have := intervalIntegral.integral_mono_on hT i (intervalIntegrable_const (c := (1 : ℝ)))
    fun t _ => (h t).2
  simpa using this

theorem reachable_iff {ρ σ : Matrix n n ℂ} (hρ : IsState ρ) (hσ : IsState σ) {T : ℝ}
    (hT : 0 ≤ T) : Reachable T ρ σ ↔ Real.exp (-T) • ρ ≤ σ := by
  constructor
  · rintro ⟨κ, Φ, r, hm, hκ, hΦ, hr, h⟩
    obtain ⟨hR, hi⟩ := isRate_of_mem hm hκ hT
    have pos := necessity_positive hρ hT hR
      (Eventually.of_forall fun t _ => (hΦ.1 t).isPositiveTP) hr
    exact smul_le_mono hρ hσ (Real.exp_le_exp.2 (by linarith))
      (necessity_source hρ hσ hT hR pos.2 hr h)
  · intro h
    obtain ⟨hR, -⟩ := isRate_of_mem (κ := fun _ => 1) measurable_const (by simp) hT
    obtain ⟨τ, r, hτ, hc, hr, e⟩ := sufficiency hρ hσ hT hR (by simpa using h)
    exact ⟨fun _ => 1, fun _ => replacement τ, r, measurable_const, by simp,
      ⟨fun _ => hc, fun _ _ _ => measurable_const⟩, hr, e⟩

/-- The reachable set, the minimum time and its attainment. -/
theorem main : Statement := by
  intro n _ _ ρ σ hρ hσ
  have R : ∀ T : ℝ, 0 ≤ T → (Reachable T ρ σ ↔ Real.exp (-T) • ρ ≤ σ) := fun T hT =>
    reachable_iff hρ hσ hT
  have sets : {T : ℝ | 0 ≤ T ∧ Reachable T ρ σ} = {l : ℝ | ρ ≤ Real.exp l • σ} := by
    ext T
    rw [mem_ofPred_eq, mem_ofPred_eq, le_exp_smul_iff]
    exact ⟨fun h => (R T h.1).1 h.2, fun h =>
      have hT := nonneg_of_exp_smul_le hρ hσ h
      ⟨hT, (R T hT).2 h⟩⟩
  refine ⟨R, fun T hT => (R T hT).trans (Dmax_le_iff hρ hσ T).symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [minTime, sets, Dmax]
  · intro h
    have b : 0 ≤ Dmax ρ σ := le_iInf₂ fun l hl => by
      exact_mod_cast nonneg_of_exp_smul_le hρ hσ ((le_exp_smul_iff ρ σ l).1 hl)
    have nb : Dmax ρ σ ≠ ⊥ := fun e => by simp [e] at b
    have e := EReal.coe_toReal h nb
    have hl := (Dmax_le_iff hρ hσ _).1 e.ge
    have hT := nonneg_of_exp_smul_le hρ hσ hl
    exact ⟨_, hT, (R _ hT).2 hl, e⟩
  · intro T κ S r hT hκ hS hr h
    exact necessity_source hρ hσ hT hκ hS hr h
  · intro T κ Φ r hT hκ hΦ hr
    have p := necessity_positive hρ hT hκ hΦ hr
    exact ⟨p.1, fun h => necessity_source hρ hσ hT hκ p.2 hr h⟩
  · intro T κ hT hκ h
    exact sufficiency hρ hσ hT hκ h

/-- No time leads from one pure state to another. -/
theorem not_reachable_pure {v w : n → ℂ} (hv : dotProduct v (star v) = 1)
    (hw : dotProduct w (star w) = 1) (hne : pure v ≠ pure w) (T : ℝ) (hT : 0 ≤ T) :
    ¬ Reachable T (pure v) (pure w) := fun hr =>
  not_exp_smul_pure_le hv hw hne T ((reachable_iff (isState_pure hv) (isState_pure hw) hT).1 hr)

end ResetSpeedLimit
