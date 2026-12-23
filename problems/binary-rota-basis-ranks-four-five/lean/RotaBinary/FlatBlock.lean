import RotaBinary.ColumnCoord

/-!
# The block law of the flat recursion, in every dimension

A placement whose column hyperplanes `H c` for the columns `c` with `¬ p c` all contain the flat
`P` spanned by the coordinate vectors `e j` with `p j` has a block-triangular normal matrix: the
normals of those columns vanish on `P`. Its determinant is the product of the block `Y` (the
normals of the columns with `p c`, restricted to `P`) and the block `X` (the normals of the
columns with `¬ p c` on the complementary coordinates).

* **`det_columnNormal_flat_general`**: `det H = det H[p, p] * det H[¬p, ¬p]`, every `n`, every
  predicate `p` (`Matrix.twoBlockTriangular_det`).
* `linearIndependent_columnNormal_of_flat`: both blocks invertible give independent normals.
* `flat_coord_good`: the same through the coordinate criterion
  `linearIndependent_columnNormal_iff_coord`, for any invertible matrix `g` whose rows vanish on
  the entries of their columns.

The block law holds over every field (here `ZMod 2`, where this project lives); it is a tool and
never the law that separates `𝔽₂` from `𝔽₄`.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

variable {n : ℕ}

/-- **The block law of the flat recursion.** If the normals of the columns `c` with `¬ p c`
vanish on the coordinates `j` with `p j`, the normal determinant is the product of the two
diagonal blocks. -/
theorem det_columnNormal_flat_general (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1) → Prop) [DecidablePred p]
    (h : ∀ c, ¬ p c → ∀ j, p j → columnNormal A σ c j = 0) :
    (Matrix.of (columnNormal A σ)).det =
      (toSquareBlockProp (Matrix.of (columnNormal A σ)) p).det *
        (toSquareBlockProp (Matrix.of (columnNormal A σ)) fun i => ¬ p i).det :=
  twoBlockTriangular_det _ p h

/-- Both blocks of the flat recursion invertible: independent column normals. -/
theorem linearIndependent_columnNormal_of_flat (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1) → Prop) [DecidablePred p]
    (h : ∀ c, ¬ p c → ∀ j, p j → columnNormal A σ c j = 0)
    (hY : (toSquareBlockProp (Matrix.of (columnNormal A σ)) p).det ≠ 0)
    (hX : (toSquareBlockProp (Matrix.of (columnNormal A σ)) fun i => ¬ p i).det ≠ 0) :
    LinearIndependent (ZMod 2) (columnNormal A σ) := by
  refine (linearIndependent_iff_det_ne_zero (Matrix.of (columnNormal A σ))).2 ?_
  rw [det_columnNormal_flat_general A σ p h]
  exact mul_ne_zero hY hX

/-- **The flat recursion through the coordinate criterion.** Independent columns and an invertible
`g` whose row `c` vanishes on the entries of column `c`, block triangular for `p` with both
diagonal blocks invertible, give independent column normals. -/
theorem flat_coord_good (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (σ : Fin n → Equiv.Perm (Fin (n + 1))) (p : Fin (n + 1) → Prop) [DecidablePred p]
    (g : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2))
    (hcol : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c))
    (hg : ∀ c, ¬ p c → ∀ j, p j → g c j = 0)
    (hY : (toSquareBlockProp g p).det ≠ 0) (hX : (toSquareBlockProp g fun i => ¬ p i).det ≠ 0)
    (hz : ∀ i c, (g *ᵥ A i (σ i c)) c = 0) :
    LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [linearIndependent_columnNormal_iff_coord]
  refine ⟨hcol, g, ?_, hz⟩
  rw [twoBlockTriangular_det g p hg]
  exact mul_ne_zero hY hX

/-- The `3 × 3` determinant with zero diagonal over `ZMod 2`: the sum of the two cyclic products. -/
theorem det_hollow_three (a b c d e f : ZMod 2) :
    (Matrix.of ![![0, a, b], ![c, 0, d], ![e, f, 0]]).det = a * d * e + b * c * f := by
  rw [Matrix.det_fin_three]
  simp

end RotaBinary
