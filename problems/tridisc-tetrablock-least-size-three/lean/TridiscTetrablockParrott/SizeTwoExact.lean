import TridiscTetrablockParrott.Main
import TridiscTetrablockParrott.Sanity
import TridiscTetrablockParrott.SizeTwoAssembly

/-!
# `main_exact`: the least matrix size of a failure of rational dilation on `Ē` is `3`

`3 ∈ S₀` is proved in `Main` (`three_mem_tetrablockFailureSizes`); no `m ≤ 2` lies in `S₀`, because a
commuting triple of `m × m` matrices with `m ≤ 2` that has `Ē` as a spectral set has `Ē` as a
complete spectral set (`SizeTwo.isComplete_matrixTriple`). So `d₀(Ē) = 3`. `Statement` is
unchanged; this theorem stands beside `main`.

For the closed symmetrized tridisc `Γ₃` the same two facts give a bracket: every matrix size of a
failure on `Γ₃` is at least `3` (`SizeTwo.isCompleteRationalSpectralSet_of_finrank_le_two` at
`X = Γ₃ ∋ 0`), and `4` is such a size (the `4 × 4` triple of `Statement`). The least size for `Γ₃` is `3`
(`RowThree.isLeast_tridiscFailureSizes`).
-/

set_option autoImplicit false

namespace TridiscTetrablockParrott

/-- **`d₀(Ē) = 3`.** The least matrix size of a commuting triple that has the closed tetrablock as
a spectral set and not as a complete spectral set is `3`. -/
theorem main_exact : IsLeast tetrablockFailureSizes 3 := by
  refine ⟨three_mem_tetrablockFailureSizes, fun m hm => ?_⟩
  obtain ⟨ι, _, _, hcard, M, hc, hspec, hnot⟩ := hm
  by_contra hlt
  exact hnot (SizeTwo.isComplete_matrixTriple (by omega) M hc hspec)

/-- The matrix sizes `m` at which rational dilation fails on the closed symmetrized tridisc `Γ₃`:
there is a commuting triple `M` of `m × m` complex matrices (indexed by a finite type of
cardinality `m`, acting on `ℂ^m` with its Euclidean norm) for which `Γ₃` is a spectral set and not
a complete spectral set. It is `tetrablockFailureSizes` with `Γ₃` in place of `Ē`. -/
def tridiscFailureSizes : Set ℕ :=
  {m | ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι), Fintype.card ι = m ∧
    ∃ M : Fin 3 → Matrix ι ι ℂ,
      (∀ i j, Commute (matrixTriple M i) (matrixTriple M j)) ∧
        IsRationalSpectralSet closedSymmetrizedTridisc (matrixTriple M) ∧
        ¬ IsCompleteRationalSpectralSet closedSymmetrizedTridisc (matrixTriple M)}

/-- Every matrix size of a failure on `Γ₃` is at least `3`: in dimension at most two a nonempty
spectral set is a complete spectral set, and `0 ∈ Γ₃`. -/
theorem three_le_of_mem_tridiscFailureSizes : ∀ m ∈ tridiscFailureSizes, 3 ≤ m := by
  intro m hm
  obtain ⟨ι, _, _, hcard, M, hc, hspec, hnot⟩ := hm
  by_contra hlt
  exact hnot (SizeTwo.isCompleteRationalSpectralSet_of_finrank_le_two
    (by rw [finrank_euclideanSpace]; omega) (matrixTriple M) hc
    ⟨0, zero_mem_closedSymmetrizedTridisc⟩ hspec)

/-- `4` is a matrix size of a failure on `Γ₃`: the triple `[[0, A_j], [0, 0]]` of `Statement`, written as
`4 × 4` block matrices indexed by `Fin 2 ⊕ Fin 2`. -/
theorem four_mem_tridiscFailureSizes : 4 ∈ tridiscFailureSizes := by
  obtain ⟨hc, hs, hn, -, -⟩ := isFailureWitness_tridiscMatrices.{0, 0}
  exact ⟨Fin 2 ⊕ Fin 2, inferInstance, inferInstance, by simp,
    fun j => Matrix.fromBlocks 0 (tridiscMatrices j) 0 0, hc, hs, hn⟩

/-- **The least matrix size of a failure on `Γ₃` is `3` or `4`**, in the form of a bracket: every
element of `tridiscFailureSizes` is at least `3`, and `4` is an element. -/
theorem tridiscFailureSizes_bracket :
    (∀ m ∈ tridiscFailureSizes, 3 ≤ m) ∧ 4 ∈ tridiscFailureSizes :=
  ⟨three_le_of_mem_tridiscFailureSizes, four_mem_tridiscFailureSizes⟩

end TridiscTetrablockParrott
