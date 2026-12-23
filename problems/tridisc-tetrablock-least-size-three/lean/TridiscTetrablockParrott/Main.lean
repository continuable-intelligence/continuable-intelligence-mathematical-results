import TridiscTetrablockParrott.Tridisc.YesMain
import TridiscTetrablockParrott.Tetra.YesMain

/-!
# `main`: the explicit `4 × 4` triple for `Γ₃` and the size `3` for `Ē`

* (`tridiscMatrices_eq_witnessA`): the explicit matrices of `Statement` are the witness
  `A = (5/6) witnessCore` of the proof modules in `Tridisc`, entry by entry, with
  `cA = √6/3`, `cB = √3/3`: `(5/6) · 3cA = 5√6/6`, `(5/6) · (3/2)cB = 5√3/12`, `(5/6) cA = 5√6/18`.
* (`isFailureWitness_tridiscMatrices`): the five clauses for the Parrott triple of the
  explicit matrices, by `tridiscMatrices_eq_witnessA` from the theorems of the proof modules in `Tridisc`.
* (`three_mem_tetrablockFailureSizes`): `3 ∈ S₀`, witnessed on `ℂ¹ ⊕ ℂ²` by
  `M_j = [[0, a_j], [0, 0]]` with the rows `a = Tetra.witnessRow`; `matrixTriple M` is the row
  Parrott triple `Tetra.rowParrottTriple a` by definition, and the three clauses of `S₀` are the
  theorems of the proof modules in `Tetra`.
* (`not_isLeast_four_of_three_mem`, `Sanity.lean`): `4` is not the least element of `S₀`.
-/

set_option autoImplicit false

open Set

namespace TridiscTetrablockParrott

universe v w

/-- The explicit matrices of `Statement` are the witness of the proof modules. -/
theorem tridiscMatrices_eq_witnessA : tridiscMatrices = Tridisc.witnessA := by
  funext j
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [tridiscMatrices, Tridisc.witnessA, Tridisc.witnessCore, Tridisc.cA, Tridisc.cB] <;>
    ring

/-- The Parrott triple of the explicit matrices commutes, has `Γ₃` as a spectral set
and not as a complete spectral set, has no normal `bΓ₃`-dilation and no dilation to the
restriction of a commuting normal triple with joint spectrum in `Γ₃`. -/
theorem isFailureWitness_tridiscMatrices :
    IsFailureWitness.{0, v, w} closedSymmetrizedTridisc (distinguishedBoundary symmetrizedTridisc)
      (parrottTriple tridiscMatrices) := by
  rw [tridiscMatrices_eq_witnessA]
  exact ⟨parrottTriple_commute Tridisc.witnessA, Tridisc.isRationalSpectralSet_witness,
    Tridisc.not_isCompleteRationalSpectralSet_witness, Tridisc.not_hasNormalDilation_witness,
    Tridisc.not_hasDilationIn_witness⟩

/-- A commuting triple of `3 × 3` matrices has the closed tetrablock as a spectral set
and not as a complete spectral set. -/
theorem three_mem_tetrablockFailureSizes : 3 ∈ tetrablockFailureSizes := by
  rw [tetrablockFailureSizes, Set.mem_ofPred_eq]
  exact ⟨Fin 1 ⊕ Fin 2, inferInstance, inferInstance, card_rowShape,
    fun j => Matrix.fromBlocks 0 (Tetra.witnessRow j) 0 0,
    Tetra.rowParrottTriple_commute Tetra.witnessRow, Tetra.isRationalSpectralSet_witness,
    Tetra.not_isCompleteRationalSpectralSet_witness⟩

/-- **Rational dilation fails on `Γ₃` for an explicit triple of `4 × 4` matrices, and `4` is not
the least matrix size of a failure on `Ē`.** -/
theorem main : Statement.{v, w} :=
  ⟨isFailureWitness_tridiscMatrices, three_mem_tetrablockFailureSizes,
    not_isLeast_four_of_three_mem three_mem_tetrablockFailureSizes⟩

/-- The satisfiability telescope of `main`: the telescope of the hypotheses of `Statement` runs through the
first clauses of `IsFailureWitness` (the indices of the commuting clause, then a rational function `p / q` of the
spectral clause with its two Prop hypotheses) and stops at the negations and at the existential of
`tetrablockFailureSizes`; `p = 0`, `q = 1`, `C = 0` satisfy the hypotheses
(`denominator_one_tridisc`, `bound_zero_tridisc`). The hypotheses under the existential of `tetrablockFailureSizes`
are satisfiable by `denominator_one_tetrablock` and `bound_zero_tetrablock` (`Sanity.lean`). -/
theorem main_telescope :
    (∃ _ _ : Fin 3, True) ∧
      ∃ (p q : MvPolynomial (Fin 3) ℂ)
        (_ : ∀ z ∈ closedSymmetrizedTridisc, MvPolynomial.eval z q ≠ 0) (C : ℝ)
        (_ : ∀ z ∈ closedSymmetrizedTridisc,
          ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ ≤ C), True :=
  ⟨⟨0, 0, trivial⟩, 0, 1, denominator_one_tridisc, 0, bound_zero_tridisc, trivial⟩

end TridiscTetrablockParrott
