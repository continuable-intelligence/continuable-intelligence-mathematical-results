import ResetSpeedLimit.Primitive

/-!
# The propagator of an integrable generator

The equation `U' = A U`, `U(0) = 1`, with an integrable `A` in a Banach algebra has a solution. The
proof is a contraction in a weighted uniform norm.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace ResetSpeedLimit

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- The linear equation with an integrable generator has a solution. -/
theorem exists_propagator {T : ℝ} (hT : 0 ≤ T) {A : ℝ → 𝔸}
    (hA : IntervalIntegrable A volume 0 T) :
    ∃ U : ℝ → 𝔸, U 0 = 1 ∧ IsPrimitive T (fun t => A t * U t) U := by
  set L : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ‖A s‖ with hL
  have pL : IsPrimitive T (fun t => 2 * ‖A t‖) fun t => 2 * L t := by
    have : IsPrimitive T (fun t => ‖A t‖) L := ⟨hA.norm, fun t _ => by simp [hL]⟩
    simpa using this.clm (ContinuousLinearMap.mul ℝ ℝ 2)
  have pE := pL.exp hT
  have cE : ContinuousOn (fun t => Real.exp (2 * L t)) (Icc 0 T) := pE.continuousOn hT
  have cE' : ContinuousOn (fun t => Real.exp (-(2 * L t))) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (pL.continuousOn hT).neg
  let ext : C(Icc 0 T, 𝔸) → ℝ → 𝔸 := fun V t => V (projIcc 0 T hT t)
  have cext : ∀ V, Continuous (ext V) := fun V => V.continuous.comp continuous_projIcc
  let f : C(Icc 0 T, 𝔸) → ℝ → 𝔸 := fun V t => A t * Real.exp (2 * L t) • ext V t
  have hf : ∀ V, IntervalIntegrable (f V) volume 0 T := fun V =>
    IsPrimitive.integrable_bilin hT (ContinuousLinearMap.mul ℝ 𝔸) hA
      (cE.smul (cext V).continuousOn)
  have pf : ∀ V, IsPrimitive T (f V) fun t => ∫ s in (0 : ℝ)..t, f V s := fun V =>
    ⟨hf V, fun t _ => by simp⟩
  let Γ : C(Icc 0 T, 𝔸) → C(Icc 0 T, 𝔸) := fun V =>
    ⟨fun t => Real.exp (-(2 * L t)) • (1 + ∫ s in (0 : ℝ)..t, f V s),
      (cE'.smul (continuousOn_const.add ((pf V).continuousOn hT))).domRestrict⟩
  have hΓ : ∀ V t, Γ V t = Real.exp (-(2 * L t)) • (1 + ∫ s in (0 : ℝ)..t, f V s) :=
    fun _ _ => rfl
  have contr : ContractingWith (1 / 2) Γ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun V W => ?_⟩
    refine (ContinuousMap.dist_le (by positivity)).2 fun t => ?_
    set d := dist V W with hd
    have ht := t.2
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have iV := (pf V).mono_int h0 ht
    have iW := (pf W).mono_int h0 ht
    have iE := pE.mono_int h0 ht
    have key : ‖∫ s in (0 : ℝ)..t, (f V s - f W s)‖ ≤
        ∫ s in (0 : ℝ)..t, (d / 2) * (Real.exp (2 * L s) * (2 * ‖A s‖)) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Eventually.of_forall fun s _ => ?_) (iE.const_mul _)
      have e : f V s - f W s = A s * Real.exp (2 * L s) • (ext V s - ext W s) := by
        rw [smul_sub, mul_sub]
      have b : ‖ext V s - ext W s‖ ≤ d := by
        rw [← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist _
      rw [e]
      calc _ ≤ ‖A s‖ * ‖Real.exp (2 * L s) • (ext V s - ext W s)‖ := norm_mul_le _ _
        _ = ‖A s‖ * (Real.exp (2 * L s) * ‖ext V s - ext W s‖) := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        _ ≤ ‖A s‖ * (Real.exp (2 * L s) * d) := by gcongr
        _ = _ := by ring
    have val : ∫ s in (0 : ℝ)..t, (Real.exp (2 * L s) * (2 * ‖A s‖)) =
        Real.exp (2 * L t) - 1 := by
      have := pE.2 t ht
      have l0 : L 0 = 0 := by simp [hL]
      beta_reduce at this
      rw [l0, mul_zero, Real.exp_zero] at this
      linarith
    rw [intervalIntegral.integral_const_mul, val] at key
    rw [dist_eq_norm, hΓ, hΓ, ← smul_sub, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub iV iW, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have d0 : 0 ≤ d := dist_nonneg
    calc _ ≤ Real.exp (-(2 * L t)) * (d / 2 * (Real.exp (2 * L t) - 1)) := by gcongr
      _ = d / 2 * (1 - Real.exp (-(2 * L t))) := by
          have : Real.exp (-(2 * L t)) * Real.exp (2 * L t) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          linear_combination (d / 2) * this
      _ ≤ d / 2 * 1 := by
          gcongr
          linarith [Real.exp_pos (-(2 * L t))]
      _ = _ := by simp; ring
  obtain ⟨V, hV⟩ : ∃ V, Γ V = V := ⟨_, contr.fixedPoint_isFixedPt⟩
  have eq : ∀ t ∈ Icc 0 T, Real.exp (2 * L t) • ext V t = 1 + ∫ s in (0 : ℝ)..t, f V s :=
    fun t ht => by
      have e : ext V t = Γ V ⟨t, ht⟩ := by
        rw [hV]
        simp only [ext, projIcc_of_mem hT ht]
      rw [e, hΓ, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have e0 : Real.exp (2 * L 0) • ext V 0 = 1 := by
    rw [eq 0 ⟨le_rfl, hT⟩, intervalIntegral.integral_same, add_zero]
  exact ⟨fun t => Real.exp (2 * L t) • ext V t, e0, hf V, fun t ht => by
    beta_reduce
    rw [e0]
    exact eq t ht⟩

end ResetSpeedLimit
