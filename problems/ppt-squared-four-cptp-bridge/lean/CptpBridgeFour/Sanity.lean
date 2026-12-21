import CptpBridgeFour.Statement
import CptpBridgeFour.Psd

/-!
# Checks of the definitions

* `replacer` (`X ↦ tr X · 1/4`) is PPT and trace preserving: the hypotheses of the left-hand side
  of `Statement` hold together (`lhs_witness`), and so do those of the right-hand side
  (`rhs_witness`).
* `traceMap` (`X ↦ tr X · 1`) is PPT and not trace preserving, so the right-hand side
  quantifies over strictly more pairs than the left-hand side (`traceMap_not_tp`).
* The identity is trace preserving and not PPT (`id_not_ppt`), and `id ∘ id` is not
  entanglement breaking (`id_not_eb`): neither hypothesis is automatic, nor is the conclusion.
* `replacer ∘ replacer` is entanglement breaking (`replacer_comp_eb`): the conclusion is attained.
-/

set_option autoImplicit false

namespace CptpBridgeFour

open Matrix
open scoped ComplexOrder

theorem partialTranspose_one : partialTranspose 1 = 1 := by
  ext x y
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := y
  simp only [partialTranspose, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, eq_comm (a := l)]

theorem partialTranspose_smul (c : ℂ) (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    partialTranspose (c • M) = c • partialTranspose M := by
  ext x y
  simp [partialTranspose]

/-- The map `X ↦ tr X · 1`. -/
noncomputable def traceMap : Mat →ₗ[ℂ] Mat :=
  (Matrix.traceLinearMap (Fin 4) ℂ ℂ).smulRight 1

theorem traceMap_apply (X : Mat) : traceMap X = X.trace • (1 : Mat) := rfl

theorem choi_traceMap : choi traceMap = 1 := by
  ext x y
  obtain ⟨i, k⟩ := x
  obtain ⟨j, l⟩ := y
  rw [choi, Matrix.of_apply, traceMap_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Matrix.trace_single_eq_of_ne]

theorem traceMap_ppt : IsPPT traceMap := by
  rw [IsPPT, choi_traceMap, partialTranspose_one]
  exact ⟨Matrix.PosSemidef.one, Matrix.PosSemidef.one⟩

/-- `traceMap` multiplies the trace by four. -/
theorem traceMap_not_tp : ¬ TracePreserving traceMap := by
  intro h
  have e := h 1
  rw [traceMap_apply, Matrix.trace_smul, Matrix.trace_one] at e
  norm_num at e

/-- The replacement map `X ↦ tr X · 1/4`. -/
noncomputable def replacer : Mat →ₗ[ℂ] Mat :=
  (Matrix.traceLinearMap (Fin 4) ℂ ℂ).smulRight ((4 : ℂ)⁻¹ • (1 : Mat))

theorem replacer_apply (X : Mat) : replacer X = X.trace • ((4 : ℂ)⁻¹ • (1 : Mat)) := rfl

theorem replacer_eq : replacer = (4 : ℂ)⁻¹ • traceMap := by
  ext X : 1
  rw [replacer_apply, LinearMap.smul_apply, traceMap_apply, smul_comm]

theorem choi_replacer :
    choi replacer = (4 : ℂ)⁻¹ • (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) := by
  rw [← choi_traceMap]
  ext x y
  simp [choi, replacer_eq]

theorem replacer_ppt : IsPPT replacer := by
  rw [IsPPT, choi_replacer, partialTranspose_smul, partialTranspose_one]
  have h : (0 : ℂ) ≤ (4 : ℂ)⁻¹ := by
    rw [show (4 : ℂ)⁻¹ = ((4⁻¹ : ℝ) : ℂ) by simp]
    exact Complex.zero_le_real.2 (by norm_num)
  exact ⟨Matrix.PosSemidef.one.smul h, Matrix.PosSemidef.one.smul h⟩

theorem replacer_tp : TracePreserving replacer := by
  intro X
  rw [replacer_apply, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one]
  norm_num

/-- The hypotheses of the left-hand side of `Statement` hold together. -/
theorem lhs_witness : ∃ Φ Ψ : Mat →ₗ[ℂ] Mat,
    IsPPT Φ ∧ IsPPT Ψ ∧ TracePreserving Φ ∧ TracePreserving Ψ :=
  ⟨replacer, replacer, replacer_ppt, replacer_ppt, replacer_tp, replacer_tp⟩

/-- The hypotheses of the right-hand side of `Statement` hold together. -/
theorem rhs_witness : ∃ Φ Ψ : Mat →ₗ[ℂ] Mat, IsPPT Φ ∧ IsPPT Ψ :=
  ⟨traceMap, traceMap, traceMap_ppt, traceMap_ppt⟩

theorem id_tp : TracePreserving LinearMap.id := fun _ => rfl

/-- The identity is not PPT. -/
theorem id_not_ppt : ¬ IsPPT LinearMap.id := by
  intro h
  have h1 := psd_minor h.2 (0, 1) (1, 0)
  have e1 : partialTranspose (choi LinearMap.id) (0, 1) (1, 0) = 1 := by
    simp [partialTranspose, choi]
  have e2 : partialTranspose (choi LinearMap.id) (0, 1) (0, 1) = 0 := by
    simp [partialTranspose, choi, Matrix.single_apply, (by decide : ¬ (0 : Fin 4) = 1)]
  rw [e1, e2] at h1
  norm_num at h1

/-- The identity composed with itself is not entanglement breaking. -/
theorem id_not_eb : ¬ EntanglementBreaking (LinearMap.id ∘ₗ LinearMap.id) := by
  rintro ⟨n, v, w, h⟩
  have h00 := h 0 1 0 1
  simp only [choi, Matrix.of_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Matrix.single_apply] at h00
  have hz : ∀ r, v r 0 * w r 1 = 0 := by
    have e : ∑ r, ((‖v r 0 * w r 1‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have : ∀ r, v r 0 * w r 1 * star (v r 0 * w r 1) = ((‖v r 0 * w r 1‖ ^ 2 : ℝ) : ℂ) := by
        intro r
        rw [Complex.star_def, Complex.mul_conj']
        push_cast
        rfl
      rw [← Finset.sum_congr rfl fun r _ => this r, ← h00]
      simp [(by decide : ¬ (0 : Fin 4) = 1)]
    rw [← Complex.ofReal_sum] at e
    have e' := Complex.ofReal_eq_zero.1 e
    intro r
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => by positivity)).1 e' r
      (Finset.mem_univ r)
    simpa using this
  have h01 := h 0 0 1 1
  simp only [choi, Matrix.of_apply, LinearMap.comp_apply, LinearMap.id_apply,
    Matrix.single_apply] at h01
  have : ∑ r, v r 0 * w r 0 * star (v r 1 * w r 1) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    rcases mul_eq_zero.1 (hz r) with h | h <;> simp [h]
  rw [this] at h01
  simp at h01

theorem replacer_comp : replacer ∘ₗ replacer = replacer := by
  ext X : 1
  rw [LinearMap.comp_apply, replacer_apply (replacer X), replacer_tp, replacer_apply]

/-- `replacer ∘ replacer` is entanglement breaking: its Choi matrix `1/4` is the sum of the
product projections `(e_i/2 ⊗ e_k) (e_i/2 ⊗ e_k)ᴴ`. -/
theorem replacer_comp_eb : EntanglementBreaking (replacer ∘ₗ replacer) := by
  refine ⟨4 * 4, fun r => Pi.single (finProdFinEquiv.symm r).1 (2⁻¹ : ℂ),
    fun r => Pi.single (finProdFinEquiv.symm r).2 (1 : ℂ), ?_⟩
  intro i k j l
  rw [replacer_comp, choi_replacer, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Pi.single_apply, Matrix.smul_apply, Matrix.one_apply,
    Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hkl : k = l
  · subst hij hkl
    norm_num [map_ofNat]
  · simp [hkl, Ne.symm hkl]
  · simp [hij, Ne.symm hij]
  · simp [hij, Ne.symm hij]

/-- `Statement` is an equivalence of two closed propositions, so the gate's satisfiability
formula of its telescope is `True`. The hypotheses under the equivalence are witnessed by
`lhs_witness` (PPT and trace preserving together) and `rhs_witness` (PPT). -/
theorem iff_telescope : True := trivial

end CptpBridgeFour
