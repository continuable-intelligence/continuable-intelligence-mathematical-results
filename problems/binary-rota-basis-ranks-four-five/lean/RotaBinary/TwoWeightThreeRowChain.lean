import RotaBinary.DoubleZeroGraph
import RotaBinary.AllOnesPairPlaced

/-!
# Two vectors of weight three in a row beside `(e, e, J - I)`: a chain

Let `R*` be the row `uJ_0` with `J` replaced by `e_0 + e_2 + e_3` and `e_1` replaced by
`e_1 + e_2 + e_3`, the basis `{e_0 + e_2 + e_3, e_1 + e_2 + e_3, e_2, e_3, e_4, e_5}`
(`twoWeightThreeRow`, `twoWeightThreeRow_eq`). It has two vectors outside the coordinate vectors
and `J`. The rows `(e, e, J - I, R*)` form a chain at row `4`, whatever basis row `4` is
(`twoWindow_complementBasis_twoWeightThreeRow`, `codimTwoChain_twoWindowFrame_twoWeightThree`):
the forms are the rows `{1, 2}, {0, 1, 3}, {0, 3}, {0, 4}, {4, 5}, {1, 5}` of
`twoWeightThreeForm`; the coordinate vectors are matched by `(4, 2, 5, 1, 0, 3)` and
`(5, 4, 1, 2, 3, 0)`, the complement basis by `(3, 1, 5, 2, 0, 4)` and `R*` by
`(1, 5, 2, 3, 0, 4)`, with `e_1 + e_2 + e_3` in window `0` and `e_0 + e_2 + e_3` in window `4`
(`twoWeightThreeMatching`). The columns of the forms at the coordinates `2, 3, 4, 5` are
`ε_0, ε_1 + ε_2, ε_3 + ε_4, ε_4 + ε_5`, so each of `e_2, ..., e_5` lies in three windows, and the
columns at `0, 1` are the arcs `ε_1 + ε_2 + ε_3` and `ε_5 + ε_0 + ε_1`, with two windows each.

Hence every frame `(e, e, J - I, R*, W)` and `(e, e, J - I, W, R*)` with `W` a basis is placed
(`twoWeightThreeFrame_placed`).

## decide sites

`twoWeightThreeRow_apply` (the fixed row against two updates of `uJ_0`, entry by entry),
`twoWeightThreeForm_mul_inv_apply` (one product of two fixed matrices),
`twoWeightThreeMatching_ne`, `twoWeightThreeMatching_kernel` and
`twoWeightThreeLeftInverse_spec` (the fixed companions against the fixed forms and the six fixed
left inverses).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The basis `{e_0 + e_2 + e_3, e_1 + e_2 + e_3, e_2, e_3, e_4, e_5}`. -/
def twoWeightThreeRow (k : Fin 6) : Fin 6 → ZMod 2 :=
  (![![1, 0, 1, 1, 0, 0], ![0, 1, 1, 1, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]] : Fin 6 → Fin 6 → ZMod 2) k

/-- The row is `uJ_0` with `J` replaced by `e_0 + e_2 + e_3` and `e_1` by `e_1 + e_2 + e_3`,
entry by entry (decide site). -/
theorem twoWeightThreeRow_apply : ∀ k d : Fin 6,
    Function.update (Function.update (allOnesRowAt 0) 0
        (Pi.single 0 1 + Pi.single 2 1 + Pi.single 3 1 : Fin 6 → ZMod 2))
      1 (Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1 : Fin 6 → ZMod 2) k d =
      twoWeightThreeRow k d := by
  decide

theorem twoWeightThreeRow_eq :
    Function.update (Function.update (allOnesRowAt 0) 0
        (Pi.single 0 1 + Pi.single 2 1 + Pi.single 3 1 : Fin 6 → ZMod 2))
      1 (Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1 : Fin 6 → ZMod 2) = twoWeightThreeRow :=
  funext fun k => funext (twoWeightThreeRow_apply k)

/-- The forms of the chain: rows `{1, 2}, {0, 1, 3}, {0, 3}, {0, 4}, {4, 5}, {1, 5}`. -/
def twoWeightThreeForm : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 0, 0, 0], ![1, 1, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0],
    ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 1], ![0, 1, 0, 0, 0, 1]]

/-- The inverse of the forms. -/
def twoWeightThreeFormInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 1, 1, 1, 1, 1], ![0, 1, 1, 0, 0, 0], ![1, 1, 1, 0, 0, 0],
    ![0, 1, 0, 1, 1, 1], ![0, 1, 1, 0, 1, 1], ![0, 1, 1, 0, 0, 1]]

/-- The forms times their inverse is the identity, entry by entry (decide site). -/
theorem twoWeightThreeForm_mul_inv_apply : ∀ i j : Fin 6,
    (twoWeightThreeForm * twoWeightThreeFormInv) i j = if i = j then 1 else 0 := by
  decide

theorem twoWeightThreeForm_mul_inv : twoWeightThreeForm * twoWeightThreeFormInv = 1 :=
  Matrix.ext fun i j => by
    rw [Matrix.one_apply]
    exact twoWeightThreeForm_mul_inv_apply i j

theorem twoWeightThreeForm_det : twoWeightThreeForm.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse twoWeightThreeForm_mul_inv

/-- The four matchings: `0, 1` the 2-factor of the coordinate vectors, `2` the complement basis,
`3` the row `R*`; the matching `j` puts the vector `twoWeightThreeMatching j c` into the window
`c`. -/
def twoWeightThreeMatching (j : Fin 4) : Equiv.Perm (Fin 6) where
  toFun c := (![![4, 2, 5, 1, 0, 3], ![5, 4, 1, 2, 3, 0], ![3, 1, 5, 2, 0, 4],
    ![1, 5, 2, 3, 0, 4]] : Fin 4 → Fin 6 → Fin 6) j c
  invFun t := (![![4, 3, 1, 5, 0, 2], ![5, 2, 3, 4, 1, 0], ![4, 1, 3, 0, 5, 2],
    ![4, 0, 2, 3, 5, 1]] : Fin 4 → Fin 6 → Fin 6) j t
  left_inv c := by fin_cases j <;> fin_cases c <;> rfl
  right_inv t := by fin_cases j <;> fin_cases t <;> rfl

/-- The 2-factor: the two coordinate matchings differ in every window (decide site). -/
theorem twoWeightThreeMatching_ne :
    ∀ c, twoWeightThreeMatching 0 c ≠ twoWeightThreeMatching 1 c := by
  decide

/-- Every matched vector lies in the double-zero graph of the forms (decide site). -/
theorem twoWeightThreeMatching_kernel : ∀ c : Fin 6,
    doubleZero twoWeightThreeForm (fun t => Pi.single t 1) (twoWeightThreeMatching 0 c) c ∧
      doubleZero twoWeightThreeForm (fun t => Pi.single t 1) (twoWeightThreeMatching 1 c) c ∧
      doubleZero twoWeightThreeForm complementBasis (twoWeightThreeMatching 2 c) c ∧
      doubleZero twoWeightThreeForm twoWeightThreeRow (twoWeightThreeMatching 3 c) c := by
  unfold doubleZero
  decide

/-- The four companions of the window `c`. -/
def twoWeightThreeColumn (c : Fin 6) : Fin 4 → Fin 6 → ZMod 2 :=
  ![(Pi.single (twoWeightThreeMatching 0 c) 1 : Fin 6 → ZMod 2),
    Pi.single (twoWeightThreeMatching 1 c) 1, complementBasis (twoWeightThreeMatching 2 c),
    twoWeightThreeRow (twoWeightThreeMatching 3 c)]

/-- A left inverse of the companions of the window `c`. -/
def twoWeightThreeLeftInverse (c : Fin 6) : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 0, 1, 1, 1, 0], ![0, 0, 1, 1, 0, 1], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 0, 0]],
    ![![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 1]],
    ![![0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 1, 0]],
    ![![0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1]],
    ![![1, 0, 1, 0, 0, 1], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 1]],
    ![![0, 0, 0, 1, 0, 1], ![1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]]] :
    Fin 6 → Fin 4 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off the companions of the window `c` (decide site). -/
theorem twoWeightThreeLeftInverse_spec : ∀ (c : Fin 6) (j i : Fin 4),
    (twoWeightThreeLeftInverse c *ᵥ twoWeightThreeColumn c j) i = if j = i then 1 else 0 := by
  decide

theorem twoWeightThreeColumn_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) (twoWeightThreeColumn c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (twoWeightThreeLeftInverse c)) ?_
  convert hstd using 1
  funext j i
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact twoWeightThreeLeftInverse_spec c j i

/-- **Window form holds for the complement basis and the row `R*`.** -/
theorem twoWindow_complementBasis_twoWeightThreeRow :
    TwoWindow complementBasis twoWeightThreeRow :=
  ⟨twoWeightThreeForm, twoWeightThreeMatching 0, twoWeightThreeMatching 1,
    twoWeightThreeMatching 2, twoWeightThreeMatching 3, twoWeightThreeForm_det,
    twoWeightThreeMatching_ne,
    fun c => ⟨(twoWeightThreeMatching_kernel c).1, (twoWeightThreeMatching_kernel c).2.1⟩,
    fun c => (twoWeightThreeMatching_kernel c).2.2.1,
    fun c => (twoWeightThreeMatching_kernel c).2.2.2, twoWeightThreeColumn_indep⟩

/-- **The row `uJ_0` with `J` and `e_1` replaced by `e_0 + e_2 + e_3` and `e_1 + e_2 + e_3`
forms a chain** at row `4` beside `(e, e, J - I)`, for every row `4`. -/
theorem codimTwoChain_twoWindowFrame_twoWeightThree (B : Fin 6 → Fin 6 → ZMod 2) :
    CodimTwoChain (twoWindowFrame complementBasis
      (Function.update (Function.update (allOnesRowAt 0) 0
          (Pi.single 0 1 + Pi.single 2 1 + Pi.single 3 1 : Fin 6 → ZMod 2))
        1 (Pi.single 1 1 + Pi.single 2 1 + Pi.single 3 1 : Fin 6 → ZMod 2)) B) 4 := by
  rw [twoWeightThreeRow_eq]
  exact (codimTwoChain_twoWindowFrame_iff _ _ B).2 twoWindow_complementBasis_twoWeightThreeRow

/-- The rows `0, 1, 2` of the frame do not depend on the rows `3` and `4`. -/
theorem twoWindowFrame_eq_of_lt_three (U V V' B B' : Fin 6 → Fin 6 → ZMod 2) {i : Fin 5}
    (hi : (i : ℕ) < 3) : twoWindowFrame U V B i = twoWindowFrame U V' B' i := by
  by_cases h2 : (i : ℕ) < 2
  · simp [twoWindowFrame, h2]
  · have e : (i : ℕ) = 2 := by omega
    simp [twoWindowFrame, e]

/-- **The frames `(e, e, J - I, R*, W)` and `(e, e, J - I, W, R*)` are placed** for every basis
`W`: by the chain at the row holding `W`. -/
theorem twoWeightThreeFrame_placed (W : Fin 6 → Fin 6 → ZMod 2)
    (hW : LinearIndependent (ZMod 2) W) :
    (∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (twoWindowFrame complementBasis twoWeightThreeRow W) σ)) ∧
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
      (columnNormal (twoWindowFrame complementBasis W twoWeightThreeRow) σ) := by
  refine ⟨exists_columnNormal_of_codimTwoChain _ 4
    ((codimTwoChain_twoWindowFrame_iff _ _ W).2 twoWindow_complementBasis_twoWeightThreeRow)
    (by rw [twoWindowFrame_four]; exact hW), ?_⟩
  have hrow : ∀ i : Fin 5, i ≠ 4 → ∀ k : Fin 6,
      (1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) *ᵥ
          twoWindowFrame complementBasis W twoWeightThreeRow (Equiv.swap 3 4 i)
            ((1 : Equiv.Perm (Fin 6)) k) =
        twoWindowFrame complementBasis twoWeightThreeRow 0 i k := by
    intro i hi k
    rw [Matrix.one_mulVec, Equiv.Perm.one_apply]
    by_cases hi3 : i = 3
    · rw [hi3, Equiv.swap_apply_left, twoWindowFrame_four, twoWindowFrame_three]
    · have hlt : (i : ℕ) < 3 := by
        have hlt5 := i.isLt
        have h3 : (i : ℕ) ≠ 3 := fun h => hi3 (Fin.ext h)
        have h4 : (i : ℕ) ≠ 4 := fun h => hi (Fin.ext h)
        omega
      rw [Equiv.swap_apply_of_ne_of_ne hi3 hi]
      exact congrFun (twoWindowFrame_eq_of_lt_three _ _ _ _ _ hlt) k
  have e := codimTwoChain_iff_twoWindow (twoWindowFrame complementBasis W twoWeightThreeRow)
    (Equiv.swap 3 4) 1 (by rw [Matrix.det_one]; exact one_ne_zero) (fun _ => 1) complementBasis
    twoWeightThreeRow hrow
  rw [Equiv.swap_apply_right] at e
  exact exists_columnNormal_of_codimTwoChain _ 3 (e.2 twoWindow_complementBasis_twoWeightThreeRow)
    (by rw [twoWindowFrame_three]; exact hW)

end RotaBinary
