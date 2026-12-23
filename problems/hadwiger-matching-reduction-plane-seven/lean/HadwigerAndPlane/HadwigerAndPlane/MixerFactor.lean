import Mathlib
import HadwigerAndPlane.MixerAbstract
import HadwigerAndPlane.CutProfile

set_option autoImplicit false

/-!
# Factorization of the components of a cut profile

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: "Fix a nonzero profile and write `x_e = Z_e H_e Z_eᵀ`, with
`r_e = rank x_e`" (Section 5). Definitions and proofs are ours, from mathlib alone; the Lean code of
the claim is not used.

* `exists_cut_factor`: `sym_rank_factor` on any finite index type (reindexed through
  `Fintype.equivFin`): a symmetric `M` is `Z H Zᵀ` with `Z` of `rank M` independent columns and
  `H` a nonsingular symmetric `rank M × rank M` matrix.
* `exists_profile_factor`: every component `x_e` of a cut profile is symmetric, so all of them
  factor at once with `r_e = rank x_e`.
* `exists_profile_factor_witness`: the hypothesis of `exists_cut_factor` holds at the zero
  matrix on `Coord g n b j` (regression guard, not evidence).

No `decide`, `fin_cases` or `omega` in this module.
-/

namespace HadwigerAndPlane

open Matrix

section MixerFactor

variable {K : Type*} [Field K]

/-- On any finite index type (Section 5): a symmetric matrix `M` is `Z H Zᵀ` with `Z` of rank
`rank M` (independent columns) and `H` nonsingular symmetric of side `rank M`. -/
theorem exists_cut_factor {α : Type*} [Fintype α] (M : Matrix α α K)
    (hM : Mᵀ = M) :
    ∃ (Z : Matrix α (Fin M.rank) K) (H : Matrix (Fin M.rank) (Fin M.rank) K),
      Z.rank = M.rank ∧ Hᵀ = H ∧ IsUnit H.det ∧ M = Z * H * Zᵀ := by
  set e := Fintype.equivFin α
  have hr : (M.submatrix e.symm e.symm).rank = M.rank := rank_submatrix M e.symm e.symm
  have hs : (M.submatrix e.symm e.symm)ᵀ = M.submatrix e.symm e.symm := by
    rw [transpose_submatrix, hM]
  obtain ⟨Z, H, hZ, hH, hdet, hfac⟩ := sym_rank_factor _ hs hr
  refine ⟨Z.submatrix e (Equiv.refl _), H, ?_, hH, hdet, ?_⟩
  · rw [rank_submatrix]
    exact hZ
  · ext i k
    have h := congrFun (congrFun hfac (e i)) (e k)
    simp only [submatrix_apply, Equiv.symm_apply_apply] at h
    rw [h]
    simp [Matrix.mul_apply]

/-- Every component of a cut profile factors (Section 5): `x_e = Z_e H_e Z_eᵀ` with
`r_e = rank x_e`, `Z_e` of rank `r_e` and `H_e` nonsingular symmetric. -/
theorem exists_profile_factor {g n b j : ℕ} [NeZero g] (x : cutProfileSpace g n b j) :
    ∃ (Z : (e : Component g) → Matrix (Coord g n b j) (Fin (x.1 e).rank) (ZMod 2))
      (H : (e : Component g) → Matrix (Fin (x.1 e).rank) (Fin (x.1 e).rank) (ZMod 2)),
      ∀ e, (Z e).rank = (x.1 e).rank ∧ (H e)ᵀ = H e ∧ IsUnit (H e).det ∧
        x.1 e = Z e * H e * (Z e)ᵀ := by
  have h := fun e : Component g =>
    exists_cut_factor (x.1 e)
      (transpose_eq_of_mem_momentSpace (mem_momentSpace_of_mem_cutProfileSpace x.2 e))
  choose Z H hZH using h
  exact ⟨Z, H, hZH⟩

/-- Satisfiability of the hypothesis of `exists_cut_factor` on `Coord g n b j` (regression guard,
not evidence): the zero matrix is symmetric. -/
theorem exists_profile_factor_witness {g n b j : ℕ} :
    (0 : Matrix (Coord g n b j) (Coord g n b j) (ZMod 2))ᵀ = 0 :=
  transpose_zero

end MixerFactor

end HadwigerAndPlane
