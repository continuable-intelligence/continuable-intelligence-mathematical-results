import Mathlib
import HadwigerAndPlane.MixerRows

set_option autoImplicit false

/-!
# The codimension of the forward and reverse read-off of one matrix

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: for a fixed matrix `L`, specifying `Z_eᵀ L` and `L Z_f` imposes at most
`r_e r_f` compatibility bits, so the list of forward and reverse forms on the free `Z` directions is
uniform on a subspace of codimension at most `r_e r_f`, even when the restrictions overlap (Section
5). Definitions and proofs are ours, from mathlib alone; the Lean code of the claim is not used.

* `exists_leftInv_of_rank_eq`: a matrix of rank equal to its width has a left inverse (Section 5).
* `readPair A C V`: `L ↦ (Aᵀ L V, Vᵀ L C)`, the forward forms `Z_eᵀ L v` and the reverse forms
  `vᵀ L Z_f` on the free directions `v` (the columns of `V`).
* `readSection`: `(X, Y) ↦ A'ᵀ X V' + (1 - A'ᵀ Aᵀ) V'ᵀ Y C'` from left inverses, with
  `readPair_readSection_fst` and `readPair_readSection_snd`.
* `codim_readoff_le`: `r n + n r' ≤ r r' + finrank (range (readPair A C V))` when `A`, `C`, `V` have
  independent columns; no condition on how their column spaces meet.
* `codim_readoff_le_hyps_witness`: the hypotheses hold at `A = C = V = 1` (regression guard, not
  evidence).
-/

namespace HadwigerAndPlane

open Matrix

section MixerCodim

variable {K : Type*} [Field K]

/-- A matrix of rank equal to its width has a left inverse (Section 5). -/
theorem exists_leftInv_of_rank_eq {d r : ℕ} (B : Matrix (Fin d) (Fin r) K) (hB : B.rank = r) :
    ∃ B' : Matrix (Fin r) (Fin d) K, B' * B = 1 := by
  have hker : LinearMap.ker B.mulVecLin = ⊥ := by
    have h := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_fin_fun] at h
    have h' : Module.finrank K (LinearMap.range B.mulVecLin) = r := hB
    exact Submodule.finrank_eq_zero.1 (by omega)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective B.mulVecLin hker
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' B, ← LinearMap.toMatrix'_comp, Matrix.toLin'_apply', hg,
    LinearMap.toMatrix'_id]

/-- The forward and reverse read-off of one matrix `L` on the free directions (the columns of `V`):
`L ↦ (Aᵀ L V, Vᵀ L C)` (Section 5). -/
def readPair {d r r' n : ℕ} (A : Matrix (Fin d) (Fin r) K) (C : Matrix (Fin d) (Fin r') K)
    (V : Matrix (Fin d) (Fin n) K) :
    Matrix (Fin d) (Fin d) K →ₗ[K] Matrix (Fin r) (Fin n) K × Matrix (Fin n) (Fin r') K where
  toFun L := (Aᵀ * L * V, Vᵀ * L * C)
  map_add' L M := by
    simp only [Matrix.mul_add, Matrix.add_mul, Prod.mk_add_mk]
  map_smul' t L := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Prod.smul_mk, RingHom.id_apply]

theorem readPair_apply {d r r' n : ℕ} (A : Matrix (Fin d) (Fin r) K)
    (C : Matrix (Fin d) (Fin r') K) (V : Matrix (Fin d) (Fin n) K)
    (L : Matrix (Fin d) (Fin d) K) :
    readPair A C V L = (Aᵀ * L * V, Vᵀ * L * C) := rfl

/-- A section of the read-off built from left inverses `A'`, `C'`, `V'`. -/
def readSection {d r r' n : ℕ} (A : Matrix (Fin d) (Fin r) K) (A' : Matrix (Fin r) (Fin d) K)
    (C' : Matrix (Fin r') (Fin d) K) (V' : Matrix (Fin n) (Fin d) K) :
    Matrix (Fin r) (Fin n) K × Matrix (Fin n) (Fin r') K →ₗ[K] Matrix (Fin d) (Fin d) K where
  toFun p := A'ᵀ * p.1 * V' + (1 - A'ᵀ * Aᵀ) * V'ᵀ * p.2 * C'
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' t p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      RingHom.id_apply]

theorem readSection_apply {d r r' n : ℕ} (A : Matrix (Fin d) (Fin r) K)
    (A' : Matrix (Fin r) (Fin d) K) (C' : Matrix (Fin r') (Fin d) K)
    (V' : Matrix (Fin n) (Fin d) K) (p : Matrix (Fin r) (Fin n) K × Matrix (Fin n) (Fin r') K) :
    readSection A A' C' V' p = A'ᵀ * p.1 * V' + (1 - A'ᵀ * Aᵀ) * V'ᵀ * p.2 * C' := rfl

theorem readPair_readSection_fst {d r r' n : ℕ} (A : Matrix (Fin d) (Fin r) K)
    (A' : Matrix (Fin r) (Fin d) K) (hA : A' * A = 1) (C' : Matrix (Fin r') (Fin d) K)
    (V : Matrix (Fin d) (Fin n) K) (V' : Matrix (Fin n) (Fin d) K) (hV : V' * V = 1)
    (p : Matrix (Fin r) (Fin n) K × Matrix (Fin n) (Fin r') K) :
    Aᵀ * readSection A A' C' V' p * V = p.1 := by
  have hAT : Aᵀ * A'ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hA, Matrix.transpose_one]
  have hAQ : Aᵀ * (1 - A'ᵀ * Aᵀ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hAT, Matrix.one_mul, sub_self]
  rw [readSection_apply, Matrix.mul_add, Matrix.add_mul]
  have e1 : Aᵀ * (A'ᵀ * p.1 * V') * V = p.1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hV, Matrix.mul_one,
      ← Matrix.mul_assoc, hAT, Matrix.one_mul]
  have e2 : Aᵀ * ((1 - A'ᵀ * Aᵀ) * V'ᵀ * p.2 * C') * V = 0 := by
    rw [Matrix.mul_assoc (1 - A'ᵀ * Aᵀ) V'ᵀ, Matrix.mul_assoc (1 - A'ᵀ * Aᵀ),
      ← Matrix.mul_assoc Aᵀ, hAQ, Matrix.zero_mul, Matrix.zero_mul]
  rw [e1, e2, add_zero]

theorem readPair_readSection_snd {d r r' n : ℕ} (A : Matrix (Fin d) (Fin r) K)
    (A' : Matrix (Fin r) (Fin d) K) (C : Matrix (Fin d) (Fin r') K)
    (C' : Matrix (Fin r') (Fin d) K) (hC : C' * C = 1) (V : Matrix (Fin d) (Fin n) K)
    (V' : Matrix (Fin n) (Fin d) K) (hV : V' * V = 1)
    (p : Matrix (Fin r) (Fin n) K × Matrix (Fin n) (Fin r') K) :
    Vᵀ * readSection A A' C' V' p * C =
      Vᵀ * A'ᵀ * p.1 * V' * C + (p.2 - Vᵀ * A'ᵀ * (Aᵀ * V'ᵀ * p.2)) := by
  have hVT : Vᵀ * V'ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hV, Matrix.transpose_one]
  rw [readSection_apply, Matrix.mul_add, Matrix.add_mul]
  congr 1
  · simp only [Matrix.mul_assoc]
  · have e : Vᵀ * ((1 - A'ᵀ * Aᵀ) * V'ᵀ * p.2 * C') * C =
        Vᵀ * ((1 - A'ᵀ * Aᵀ) * V'ᵀ * p.2) := by
      rw [Matrix.mul_assoc Vᵀ, Matrix.mul_assoc _ C' C, hC, Matrix.mul_one]
    rw [e, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_sub,
      ← Matrix.mul_assoc Vᵀ V'ᵀ, hVT, Matrix.one_mul]
    simp only [Matrix.mul_assoc]

/-- (Section 5): when `A`, `C`, `V` have independent columns, the forward and reverse read-off
`L ↦ (Aᵀ L V, Vᵀ L C)` has range of codimension at most `r r'` in the space of all lists,
`Matrix (Fin r) (Fin n) K × Matrix (Fin n) (Fin r') K`. -/
theorem codim_readoff_le {d r r' n : ℕ} (A : Matrix (Fin d) (Fin r) K)
    (C : Matrix (Fin d) (Fin r') K) (V : Matrix (Fin d) (Fin n) K) (hA : A.rank = r)
    (hC : C.rank = r') (hV : V.rank = n) :
    r * n + n * r' ≤ r * r' + Module.finrank K (LinearMap.range (readPair A C V)) := by
  obtain ⟨A', hA'⟩ := exists_leftInv_of_rank_eq A hA
  obtain ⟨C', hC'⟩ := exists_leftInv_of_rank_eq C hC
  obtain ⟨V', hV'⟩ := exists_leftInv_of_rank_eq V hV
  let h : Matrix (Fin r) (Fin r') K →ₗ[K] Matrix (Fin r) (Fin n) K × Matrix (Fin n) (Fin r') K :=
    { toFun := fun Y => (0, Vᵀ * A'ᵀ * Y)
      map_add' := fun Y Z => by
        simp only [Matrix.mul_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun t Y => by
        simp only [Matrix.mul_smul, Prod.smul_mk, smul_zero, RingHom.id_apply] }
  have hle : LinearMap.ker (readPair A C V ∘ₗ readSection A A' C' V') ≤ LinearMap.range h := by
    intro p hp
    rw [LinearMap.mem_ker, LinearMap.comp_apply, readPair_apply] at hp
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    rw [readPair_readSection_fst A A' hA' C' V V' hV'] at h1
    rw [readPair_readSection_snd A A' C C' hC' V V' hV', h1, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, sub_eq_zero] at h2
    refine ⟨Aᵀ * V'ᵀ * p.2, ?_⟩
    change ((0 : Matrix (Fin r) (Fin n) K), Vᵀ * A'ᵀ * (Aᵀ * V'ᵀ * p.2)) = p
    exact Prod.ext h1.symm h2.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (readPair A C V ∘ₗ readSection A A' C' V')
  simp only [Module.finrank_prod, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one] at hrn
  have hker : Module.finrank K (LinearMap.ker (readPair A C V ∘ₗ readSection A A' C' V')) ≤
      r * r' := by
    refine (Submodule.finrank_mono hle).trans ((LinearMap.finrank_range_le h).trans ?_)
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, le_refl]
  have hran : Module.finrank K (LinearMap.range (readPair A C V ∘ₗ readSection A A' C' V')) ≤
      Module.finrank K (LinearMap.range (readPair A C V)) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  omega

/-- Satisfiability of the hypotheses of `codim_readoff_le` at one fixed instance (regression
guard, not evidence): `d = r = r' = n = 1`, `A = C = V = 1`. -/
theorem codim_readoff_le_hyps_witness : (1 : Matrix (Fin 1) (Fin 1) K).rank = 1 := by
  rw [Matrix.rank_one, Fintype.card_fin]

end MixerCodim

end HadwigerAndPlane
