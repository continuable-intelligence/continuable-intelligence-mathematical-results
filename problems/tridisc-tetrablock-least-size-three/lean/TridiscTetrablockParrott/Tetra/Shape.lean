import TridiscTetrablockParrott.Sanity

/-!
# The row Parrott triple of the tetrablock

The definition `rowParrottTriple` (`[MR]` (3.5) at `ω = 0` with row blocks) and its shape lemmas
(all products of two members vanish, so the triple commutes for every `a`). The proof modules
for the tetrablock are beside this module, in the same namespace.
-/

set_option autoImplicit false

open Set
open scoped InnerProductSpace

namespace TridiscTetrablockParrott.Tetra

/-! ## The row Parrott triple -/

/-- The Parrott triple of `[MR]` (3.5) at `ω = 0` with row blocks: `T_j = [[0, a_j], [0, 0]]`
acting on `ℂ¹ ⊕ ℂ²`, where `a_j ∈ ℂ^{1×2}` maps the second summand to the first. -/
noncomputable def rowParrottTriple (a : Fin 3 → Matrix (Fin 1) (Fin 2) ℂ) :
    Fin 3 → (EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 1 ⊕ Fin 2)) :=
  fun j => Matrix.toEuclideanCLM (n := Fin 1 ⊕ Fin 2) (𝕜 := ℂ) (Matrix.fromBlocks 0 (a j) 0 0)

/-! ## The shape of the row Parrott triple -/

/-- All products of two members of the row Parrott triple vanish. -/
theorem rowParrottTriple_mul (a : Fin 3 → Matrix (Fin 1) (Fin 2) ℂ) (i j : Fin 3) :
    rowParrottTriple a i * rowParrottTriple a j = 0 := by
  simp only [rowParrottTriple, ← map_mul, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, Matrix.fromBlocks_zero, map_zero]

/-- The row Parrott triple commutes, for every `a`. -/
theorem rowParrottTriple_commute (a : Fin 3 → Matrix (Fin 1) (Fin 2) ℂ) (i j : Fin 3) :
    Commute (rowParrottTriple a i) (rowParrottTriple a j) := by
  rw [Commute, SemiconjBy, rowParrottTriple_mul, rowParrottTriple_mul]

theorem rowParrottTriple_zero : rowParrottTriple 0 = 0 := by
  funext j
  simp [rowParrottTriple, Matrix.fromBlocks_zero]

end TridiscTetrablockParrott.Tetra
