import QubitPPTExtension.Statement
import QubitPPTExtension.Padding

/-!
# The main theorem

`exists_ppt_not_bSymExtendible_of_six_le` of the module `Padding` gives, for every `n ≥ 6`, a
positive semidefinite `ρ` on `ℂ² ⊗ ℂⁿ` with positive partial transpose and no symmetric extension,
written with the working definitions `ptA`, `swapBB`, `trThird`, `BSymExtendible`. These have the
same bodies as the definitions of `Statement` (`partialTransposeA_eq_ptA`, `swapBB'_eq_swapBB`,
`traceB'_eq_trThird`, `hasSymmetricExtension_iff`). The remaining step is the normalisation to trace
one (`exists_state_of_not_extendible`): the trace of `ρ` is a nonnegative real, it is nonzero
because `0` has the symmetric extension `0`, and PSD, PPT and symmetric extendibility are invariant
under positive scaling.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace QubitPPTExtension

theorem partialTransposeA_eq_ptA {n : ℕ} (ρ : Op n) : partialTransposeA ρ = ptA ρ := rfl

theorem swapBB'_eq_swapBB {n : ℕ} (σ : Op3 n) : swapBB' σ = swapBB σ := rfl

theorem traceB'_eq_trThird {n : ℕ} (σ : Op3 n) : traceB' σ = trThird σ := rfl

theorem hasSymmetricExtension_iff {n : ℕ} (ρ : Op n) :
    HasSymmetricExtension ρ ↔ BSymExtendible ρ := Iff.rfl

/-- The zero operator has the symmetric extension `0`. -/
theorem hasSymmetricExtension_zero (n : ℕ) : HasSymmetricExtension (0 : Op n) :=
  ⟨0, PosSemidef.zero, by ext x y; rfl, by ext s t; simp [traceB']⟩

/-- **Normalisation.** A positive semidefinite PPT operator without a symmetric extension, divided
by its trace, is a PPT state without a symmetric extension. -/
theorem exists_state_of_not_extendible {n : ℕ} (ρ₀ : Op n) (h₀ : ρ₀.PosSemidef)
    (hp : (partialTransposeA ρ₀).PosSemidef) (hne : ¬ HasSymmetricExtension ρ₀) :
    ∃ ρ : Op n, IsState ρ ∧ (partialTransposeA ρ).PosSemidef ∧ ¬ HasSymmetricExtension ρ := by
  have htr : ρ₀.trace ≠ 0 := fun h =>
    hne ((h₀.trace_eq_zero_iff.1 h) ▸ hasSymmetricExtension_zero n)
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 h₀.trace_nonneg
  set r : ℝ := ρ₀.trace.re with hr_def
  have hr : (r : ℂ) = ρ₀.trace := Complex.ext (by simp [r]) (by simp [him])
  have hrpos : 0 < r := lt_of_le_of_ne hre fun h => htr (by rw [← hr, ← h, Complex.ofReal_zero])
  have hc : (0 : ℝ) ≤ r⁻¹ := inv_nonneg.2 hrpos.le
  refine ⟨(r⁻¹ : ℝ) • ρ₀, ⟨h₀.smul hc, ?_⟩, ?_, ?_⟩
  · rw [trace_smul, ← hr, Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hrpos.ne',
      Complex.ofReal_one]
  · have e : partialTransposeA ((r⁻¹ : ℝ) • ρ₀) = (r⁻¹ : ℝ) • partialTransposeA ρ₀ := by
      ext s t
      simp [partialTransposeA]
    rw [e]
    exact hp.smul hc
  · rintro ⟨σ, hσ, hsw, htrσ⟩
    refine hne ⟨r • σ, hσ.smul hrpos.le, ?_, ?_⟩
    · ext x y
      have := congrFun (congrFun hsw x) y
      simp only [swapBB', of_apply, Matrix.smul_apply] at this ⊢
      rw [this]
    · have e : traceB' (r • σ) = r • traceB' σ := by
        ext s t
        simp [traceB', Finset.smul_sum]
      rw [e, htrσ, smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul]

/-- **Main theorem.** For every `n ≥ 6` there is a state on `ℂ² ⊗ ℂⁿ` with positive partial
transpose that has no symmetric extension on `ℂⁿ`. -/
theorem main : Statement := by
  intro n hn
  obtain ⟨ρ₀, h₀, hp, hne⟩ := exists_ppt_not_bSymExtendible_of_six_le n hn
  exact exists_state_of_not_extendible ρ₀ h₀ hp hne

end QubitPPTExtension

end
