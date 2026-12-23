import TridiscTetrablockParrott.RowThree.Complete
import TridiscTetrablockParrott.SizeTwoExact

/-!
# The least matrix size of a failure of rational dilation on `Γ₃` is `3`

Membership: the row Parrott triple of `rowA`, written as `3 × 3` block matrices indexed by
`Fin 1 ⊕ Fin 2`, commutes, has `Γ₃` as a spectral set (`spec3`) and not as a complete spectral
set (`ncomp3`), so `3 ∈ tridiscFailureSizes`. Least element: with the lower bound
`three_le_of_mem_tridiscFailureSizes` (dimension at most two gives complete spectrality), `3` is
the least element.
-/

set_option autoImplicit false

namespace TridiscTetrablockParrott.RowThree

/-- **Size three**: a commuting triple of `3 × 3` matrices has `Γ₃` as a spectral set and not as a
complete spectral set. -/
theorem three_mem_tridiscFailureSizes : 3 ∈ tridiscFailureSizes :=
  ⟨Fin 1 ⊕ Fin 2, inferInstance, inferInstance, card_rowShape,
    fun j => Matrix.fromBlocks 0 (rowA j) 0 0, Tetra.rowParrottTriple_commute rowA, spec3,
    ncomp3⟩

/-- **Least size**: the least matrix size of a failure of rational dilation on `Γ₃` is `3`. -/
theorem isLeast_tridiscFailureSizes : IsLeast tridiscFailureSizes 3 :=
  ⟨three_mem_tridiscFailureSizes, fun m hm => three_le_of_mem_tridiscFailureSizes m hm⟩

end TridiscTetrablockParrott.RowThree
