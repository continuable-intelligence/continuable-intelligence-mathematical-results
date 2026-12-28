import RotaBinary.TwoReplacedUnitFree

set_option autoImplicit false

/-!
# Double replacements with a label among the places

A frame `twoReplacedFrame b s s' v v'` with injective labels `b` containing `none`, places
`s ≠ s'` of which one is a label, the basis condition `v_s v'_s' + v_s' v'_s = 1` and `v, v'` no
coordinate vectors is placed (`twoPlaced_of_label_among_places`). Together with the class of
places off the labels every such frame is placed (`twoPlaced_of_injective_labels`), and `R2' 5`
reduces to the frames of the remainder outside both classes
(`r2'_five_iff_not_labelsOff_not_labelPlace`).

The law is the double exchange in the rows of three parent frames, `(J - I, uJ_0, uJ_0, e, uJ_1)`,
`(J - I, e, uJ_0, uJ_1, uJ_2)` and `(e, e, J - I, uJ_0, uJ_1)`, with one three-column replacement
of a row of the third parent and four fixed frames. Each leaf states its conditions in the
coordinates of its parent and is carried to any coordinates by a permutation extending the roles
(`Equiv.Perm.exists_extending_pair`). A label among the places is moved to the normal forms with
labels `(none, 0, 1)` and places `0, 2` or `0, 1`; the six patterns of the basis condition fold
by the exchange of `v, v'` and the mirror `0 ↔ 1`, and the trees branch on single coordinates
over `𝔽₂`, folded by the transpositions of the free coordinates.

## Decide sites

* the rows of the left inverses of the three parents (`*_row_*`);
* the replaced rows of the parents (edge orthogonality and left-inverse readings per column);
* the fixed frames: the placement `labelPairPlacement` with its left inverses and edge
  orthogonality, and the orders of the replaced rows;
* injectivity of the role vectors of the leaves and the values of transpositions on fixed points;
* the labels, places and vectors of `twoReplacedFixedFrame`.
-/

namespace RotaBinary

open Matrix Finset

/-- The unit row with two coordinate vectors replaced. -/
theorem replaceTwoAt_eq_update_units {a b : Fin 6} (hab : a ≠ b) (w w' : Fin 6 → ZMod 2) :
    Function.update (Function.update (fun t : Fin 6 => (Pi.single t 1 : Fin 6 → ZMod 2)) a w) b
      w' = replaceTwoAt a b w w' := by
  funext k
  by_cases hkb : k = b
  · rw [hkb, Function.update_self]
    simp [replaceTwoAt, Ne.symm hab]
  · rw [Function.update_of_ne hkb]
    by_cases hka : k = a
    · rw [hka, Function.update_self]
      simp [replaceTwoAt]
    · rw [Function.update_of_ne hka]
      simp [replaceTwoAt, hka, hkb]

/-- Row `2` of the left inverse of column `1` (decide site). -/
theorem doubleOnesUnitLeftInverse_row_one_two : ∀ x, doubleOnesUnitLeftInverse 1 2 x =
    (Pi.single 5 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `2` of the left inverse of column `3` (decide site). -/
theorem doubleOnesUnitLeftInverse_row_three_two : ∀ x, doubleOnesUnitLeftInverse 3 2 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `2` of the left inverse of column `5` (decide site). -/
theorem doubleOnesUnitLeftInverse_row_five_two : ∀ x, doubleOnesUnitLeftInverse 5 2 x =
    (Pi.single 3 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `1` of the left inverse of column `3` (decide site). -/
theorem doubleOnesUnitLeftInverse_row_three_one : ∀ x, doubleOnesUnitLeftInverse 3 1 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `4` of the left inverse of column `5` (decide site). -/
theorem complementUnitLeftInverse_row_five_four : ∀ x, complementUnitLeftInverse 5 4 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `3` of the left inverse of column `3` (decide site). -/
theorem complementUnitLeftInverse_row_three_three : ∀ x, complementUnitLeftInverse 3 3 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `3` of the left inverse of column `1` (decide site). -/
theorem complementUnitLeftInverse_row_one_three : ∀ x, complementUnitLeftInverse 1 3 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 3 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `2` of the left inverse of column `1` (decide site). -/
theorem complementUnitLeftInverse_row_one_two : ∀ x, complementUnitLeftInverse 1 2 x =
    (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `0` of the left inverse of column `0` (decide site). -/
theorem allOnesPairLeftInverse_row_zero_zero : ∀ x, allOnesPairLeftInverse 0 0 x =
    (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 4 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `0` of the left inverse of column `1` (decide site). -/
theorem allOnesPairLeftInverse_row_one_zero : ∀ x, allOnesPairLeftInverse 1 0 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `0` of the left inverse of column `2` (decide site). -/
theorem allOnesPairLeftInverse_row_two_zero : ∀ x, allOnesPairLeftInverse 2 0 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 3 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `0` of the left inverse of column `3` (decide site). -/
theorem allOnesPairLeftInverse_row_three_zero : ∀ x, allOnesPairLeftInverse 3 0 x =
    (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 4 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `0` of the left inverse of column `4` (decide site). -/
theorem allOnesPairLeftInverse_row_four_zero : ∀ x, allOnesPairLeftInverse 4 0 x =
    (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 5 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `0` of the left inverse of column `5` (decide site). -/
theorem allOnesPairLeftInverse_row_five_zero : ∀ x, allOnesPairLeftInverse 5 0 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `1` of the left inverse of column `2` (decide site). -/
theorem allOnesPairLeftInverse_row_two_one : ∀ x, allOnesPairLeftInverse 2 1 x =
    (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `1` of the left inverse of column `3` (decide site). -/
theorem allOnesPairLeftInverse_row_three_one : ∀ x, allOnesPairLeftInverse 3 1 x =
    (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 2 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- Row `1` of the left inverse of column `4` (decide site). -/
theorem allOnesPairLeftInverse_row_four_one : ∀ x, allOnesPairLeftInverse 4 1 x =
    (Pi.single 0 (1 : ZMod 2) : Fin 6 → ZMod 2) x +
      (Pi.single 1 (1 : ZMod 2) : Fin 6 → ZMod 2) x := by
  decide

/-- **Row `2` of `(J - I, uJ_0, uJ_0, e, uJ_1)`**: `J` leaves column `1` (edge `{1, 0}`, row `e_5`
of its left inverse) and `e_k` leaves column `c`. -/
theorem twoPlaced_doubleOnesUnit_rowTwo {k : Fin 6} (hk : k ≠ 0) (c : Fin 6)
    (hc : doubleOnesUnitPlacement 2 c = k) {w w' : Fin 6 → ZMod 2} (h1 : w 1 = w 0)
    (h2 : w 5 = 1) (hwo' : ∑ x, edgeVec (some c) (doubleStarParent c) x * w' x = 0)
    (hwl' : (doubleOnesUnitLeftInverse c *ᵥ w') 2 = 1) :
    TwoPlaced ![none, some 0, some 1] 0 k w w' := by
  have hwo : ∑ x, edgeVec (some 1) (doubleStarParent 1) x * w x = 0 := by
    rw [show doubleStarParent 1 = some 0 from rfl, sum_edgeVec_some_mul, h1]
    exact CharTwo.add_self_eq_zero _
  have hwl : (doubleOnesUnitLeftInverse 1 *ᵥ w) 2 = 1 := by
    rw [mulVec_apply_of_row_eq_single _ 2 5 doubleOnesUnitLeftInverse_row_one_two, h2]
  have hR : Function.update (Function.update (doubleOnesUnitFrame 2)
      (doubleOnesUnitPlacement 2 1) w) (doubleOnesUnitPlacement 2 c) w' =
      replaceTwoAt 0 k w w' := by
    rw [show doubleOnesUnitPlacement 2 1 = 0 from rfl, hc]
    exact replaceTwoAt_eq_update hk w w'
  unfold TwoPlaced
  refine exists_columnNormal_of_perm_rows _
    (Equiv.swap (2 : Fin 5) 1 * Equiv.swap 4 2 * Equiv.swap 4 3) ?_
  have e : (fun i => twoReplacedFrame ![none, some 0, some 1] 0 k w w'
      ((Equiv.swap (2 : Fin 5) 1 * Equiv.swap 4 2 * Equiv.swap 4 3 : Equiv.Perm (Fin 5)) i)) =
      Function.update doubleOnesUnitFrame 2 (Function.update (Function.update
        (doubleOnesUnitFrame 2) (doubleOnesUnitPlacement 2 1) w) (doubleOnesUnitPlacement 2 c)
        w') := by
    rw [hR]
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact ⟨doubleOnesUnitPlacement, linearIndependent_columnNormal_of_forest_exchange_two _ _
    doubleStarParent doubleStarDepth doubleStarParent_depth 1
    doubleOnesUnitLeftInverse doubleOnesUnitLeftInverse_spec
    (fun i c' => doubleOnesUnit_orth i c') 2 1 c w w' hwo hwl hwo' hwl'⟩

/-- **Row `0` of `(e, e, J - I, uJ_0, uJ_1)`**: `e_a` leaves column `c0` and `e_b` leaves column
`c1`. -/
theorem twoPlaced_allOnesPair_rowZero {a b : Fin 6} (hab : a ≠ b) (c0 c1 : Fin 6)
    (h0 : allOnesPairPlacement 0 c0 = a) (h1 : allOnesPairPlacement 0 c1 = b)
    {w w' : Fin 6 → ZMod 2}
    (hwo : ∑ x, edgeVec (some c0) (allOnesPairParent c0) x * w x = 0)
    (hwl : (allOnesPairLeftInverse c0 *ᵥ w) 0 = 1)
    (hwo' : ∑ x, edgeVec (some c1) (allOnesPairParent c1) x * w' x = 0)
    (hwl' : (allOnesPairLeftInverse c1 *ᵥ w') 0 = 1) :
    TwoPlaced ![none, some 0, some 1] a b w w' := by
  have hR : Function.update (Function.update
      (twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1) 0)
      (allOnesPairPlacement 0 c0) w) (allOnesPairPlacement 0 c1) w' = replaceTwoAt a b w w' := by
    rw [h0, h1]
    exact replaceTwoAt_eq_update_units hab w w'
  unfold TwoPlaced
  refine exists_columnNormal_of_perm_rows _
    (Equiv.swap (4 : Fin 5) 0 * Equiv.swap 4 2 * Equiv.swap 4 3) ?_
  have e : (fun i => twoReplacedFrame ![none, some 0, some 1] a b w w'
      ((Equiv.swap (4 : Fin 5) 0 * Equiv.swap 4 2 * Equiv.swap 4 3 : Equiv.Perm (Fin 5)) i)) =
      Function.update (twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1)) 0
        (Function.update (Function.update
          (twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1) 0)
          (allOnesPairPlacement 0 c0) w) (allOnesPairPlacement 0 c1) w') := by
    rw [hR]
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact ⟨allOnesPairPlacement, linearIndependent_columnNormal_of_forest_exchange_two _ _
    allOnesPairParent allOnesPairDepth allOnesPairParent_depth 1
    allOnesPairLeftInverse allOnesPairLeftInverse_spec
    (fun i c => allOnesPair_orth i c) 0 c0 c1 w w' hwo hwl hwo' hwl'⟩

/-- **Row `1` of `(e, e, J - I, uJ_0, uJ_1)`**: `e_a` leaves column `c0` and `e_b` leaves column
`c1`. -/
theorem twoPlaced_allOnesPair_rowOne {a b : Fin 6} (hab : a ≠ b) (c0 c1 : Fin 6)
    (h0 : allOnesPairPlacement 1 c0 = a) (h1 : allOnesPairPlacement 1 c1 = b)
    {w w' : Fin 6 → ZMod 2}
    (hwo : ∑ x, edgeVec (some c0) (allOnesPairParent c0) x * w x = 0)
    (hwl : (allOnesPairLeftInverse c0 *ᵥ w) 1 = 1)
    (hwo' : ∑ x, edgeVec (some c1) (allOnesPairParent c1) x * w' x = 0)
    (hwl' : (allOnesPairLeftInverse c1 *ᵥ w') 1 = 1) :
    TwoPlaced ![none, some 0, some 1] a b w w' := by
  have hR : Function.update (Function.update
      (twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1) 1)
      (allOnesPairPlacement 1 c0) w) (allOnesPairPlacement 1 c1) w' = replaceTwoAt a b w w' := by
    rw [h0, h1]
    exact replaceTwoAt_eq_update_units hab w w'
  unfold TwoPlaced
  refine exists_columnNormal_of_perm_rows _
    (Equiv.swap (1 : Fin 5) 0 * Equiv.swap 4 1 * Equiv.swap 4 2 * Equiv.swap 4 3) ?_
  have e : (fun i => twoReplacedFrame ![none, some 0, some 1] a b w w'
      ((Equiv.swap (1 : Fin 5) 0 * Equiv.swap 4 1 * Equiv.swap 4 2 * Equiv.swap 4 3 :
        Equiv.Perm (Fin 5)) i)) =
      Function.update (twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1)) 1
        (Function.update (Function.update
          (twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1) 1)
          (allOnesPairPlacement 1 c0) w) (allOnesPairPlacement 1 c1) w') := by
    rw [hR]
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact ⟨allOnesPairPlacement, linearIndependent_columnNormal_of_forest_exchange_two _ _
    allOnesPairParent allOnesPairDepth allOnesPairParent_depth 1
    allOnesPairLeftInverse allOnesPairLeftInverse_spec
    (fun i c => allOnesPair_orth i c) 1 c0 c1 w w' hwo hwl hwo' hwl'⟩

/-- Row `uJ_2`, `e_0` in column `5` (edge `{5, 2}`, row `e_0 + e_2`). -/
theorem twoPlaced_complementUnit_two_zero {w w' : Fin 6 → ZMod 2} (h1 : w 2 = w 1)
    (h2 : w 0 = 1)
    (h3 : w' 5 = w' 2) (h4 : w' 0 ≠ w' 2) :
    TwoPlaced ![none, some 0, some 1] 2 0 w w' :=
  twoPlaced_complementUnit_rowTwo (by decide) 5 rfl h1 h2
    (by
      rw [show complementUnitParent 5 = some 2 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 4 0 2 complementUnitLeftInverse_row_five_four]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `uJ_1`, `e_2` in the root column `3` (row `e_0 + e_2`). -/
theorem twoPlaced_complementUnit_one_two {w w' : Fin 6 → ZMod 2} (h1 : w 0 = w 1)
    (h2 : w 5 = 1)
    (h3 : w' 3 = 0) (h4 : w' 0 ≠ w' 2) :
    TwoPlaced ![none, some 0, some 2] 1 2 w w' :=
  twoPlaced_complementUnit_rowOne (by decide) 3 rfl h1 h2
    (by
      rw [show complementUnitParent 3 = none from rfl, sum_edgeVec_none_mul]
      exact h3)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 3 0 2 complementUnitLeftInverse_row_three_three]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `uJ_1`, `e_0` in column `1` (edge `{1, 3}`, row `e_0 + e_3`). -/
theorem twoPlaced_complementUnit_one_zero {w w' : Fin 6 → ZMod 2} (h1 : w 0 = w 1)
    (h2 : w 5 = 1)
    (h3 : w' 1 = w' 3) (h4 : w' 0 ≠ w' 3) :
    TwoPlaced ![none, some 0, some 2] 1 0 w w' :=
  twoPlaced_complementUnit_rowOne (by decide) 1 rfl h1 h2
    (by
      rw [show complementUnitParent 1 = some 3 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 3 0 3 complementUnitLeftInverse_row_one_three]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `uJ_0`, `e_2` in column `1` (edge `{1, 3}`, row `e_2`). -/
theorem twoPlaced_complementUnit_zero_two {w w' : Fin 6 → ZMod 2} (h1 : w 5 = w 2)
    (h2 : w 4 = 1)
    (h3 : w' 1 = w' 3) (h4 : w' 2 = 1) :
    TwoPlaced ![none, some 1, some 2] 0 2 w w' :=
  twoPlaced_complementUnit_rowZero (by decide) 1 rfl h1 h2
    (by
      rw [show complementUnitParent 1 = some 3 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single _ 2 2 complementUnitLeftInverse_row_one_two, h4])

/-- Row `2` of `(J - I, uJ_0, uJ_0, e, uJ_1)`, `e_2` in column `3` (edge `{3, 0}`, row `e_0 + e_2`).
-/
theorem twoPlaced_doubleOnesUnit_two_two {w w' : Fin 6 → ZMod 2} (h1 : w 1 = w 0) (h2 : w 5 = 1)
    (h3 : w' 3 = w' 0) (h4 : w' 0 ≠ w' 2) :
    TwoPlaced ![none, some 0, some 1] 0 2 w w' :=
  twoPlaced_doubleOnesUnit_rowTwo (by decide) 3 rfl h1 h2
    (by
      rw [show doubleStarParent 3 = some 0 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 2 0 2 doubleOnesUnitLeftInverse_row_three_two]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `2` of `(J - I, uJ_0, uJ_0, e, uJ_1)`, `e_3` in column `5` (edge `{5, 1}`, row `e_3`). -/
theorem twoPlaced_doubleOnesUnit_two_three {w w' : Fin 6 → ZMod 2} (h1 : w 1 = w 0) (h2 : w 5 = 1)
    (h3 : w' 5 = w' 1) (h4 : w' 3 = 1) :
    TwoPlaced ![none, some 0, some 1] 0 3 w w' :=
  twoPlaced_doubleOnesUnit_rowTwo (by decide) 5 rfl h1 h2
    (by
      rw [show doubleStarParent 5 = some 1 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single _ 2 3 doubleOnesUnitLeftInverse_row_five_two, h4])

/-- Row `1` of `(J - I, uJ_0, uJ_0, e, uJ_1)`, `e_1` in column `3` (edge `{3, 0}`, row `e_0 + e_1`).
-/
theorem twoPlaced_doubleOnesUnit_one_one {w w' : Fin 6 → ZMod 2} (h1 : w 1 = w 4) (h2 : w 0 = 1)
    (h3 : w' 3 = w' 0) (h4 : w' 0 ≠ w' 1) :
    TwoPlaced ![none, some 0, some 1] 0 1 w w' :=
  twoPlaced_of_rows (Equiv.swap 1 2) (fun i => by fin_cases i <;> rfl)
    (twoReplacedFrame_placed_of_doubleOnesUnit (by decide) h2 h1
      (by
        rw [show (doubleOnesUnitPlacement 1).symm 1 = 3 from rfl,
          show doubleStarParent 3 = some 0 from rfl, sum_edgeVec_some_mul, h3]
        exact CharTwo.add_self_eq_zero _)
      (by
        rw [show (doubleOnesUnitPlacement 1).symm 1 = 3 from rfl,
          mulVec_apply_of_row_eq_single_add _ 1 0 1 doubleOnesUnitLeftInverse_row_three_one]
        exact zmodTwo_add_eq_one _ _ h4))

/-- Row `0` of `(e, e, J - I, uJ_0, uJ_1)`: `e_1` in the root column `0`, `e_4` in column `3`. -/
theorem twoPlaced_allOnesPair_zero_one_four {w w' : Fin 6 → ZMod 2} (h1 : w 0 = 0) (h2 : w 1 ≠ w 4)
    (h3 : w' 3 = w' 1) (h4 : w' 1 ≠ w' 4) :
    TwoPlaced ![none, some 0, some 1] 1 4 w w' :=
  twoPlaced_allOnesPair_rowZero (by decide) 0 3 rfl rfl
    (by
      rw [show allOnesPairParent 0 = none from rfl, sum_edgeVec_none_mul]
      exact h1)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 1 4 allOnesPairLeftInverse_row_zero_zero]
      exact zmodTwo_add_eq_one _ _ h2)
    (by
      rw [show allOnesPairParent 3 = some 1 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 1 4 allOnesPairLeftInverse_row_three_zero]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `0`: `e_0` in column `5`, `e_2` in column `1`. -/
theorem twoPlaced_allOnesPair_zero_zero_two {w w' : Fin 6 → ZMod 2} (h1 : w 5 = w 2)
    (h2 : w 0 ≠ w 2)
    (h3 : w' 1 = w' 0) (h4 : w' 0 ≠ w' 2) :
    TwoPlaced ![none, some 0, some 1] 0 2 w w' :=
  twoPlaced_allOnesPair_rowZero (by decide) 5 1 rfl rfl
    (by
      rw [show allOnesPairParent 5 = some 2 from rfl, sum_edgeVec_some_mul, h1]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 0 2 allOnesPairLeftInverse_row_five_zero]
      exact zmodTwo_add_eq_one _ _ h2)
    (by
      rw [show allOnesPairParent 1 = some 0 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 0 2 allOnesPairLeftInverse_row_one_zero]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `0`: `e_0` in column `5`, `e_3` in column `2`. -/
theorem twoPlaced_allOnesPair_zero_zero_three {w w' : Fin 6 → ZMod 2} (h1 : w 5 = w 2)
    (h2 : w 0 ≠ w 2)
    (h3 : w' 2 = w' 0) (h4 : w' 0 ≠ w' 3) :
    TwoPlaced ![none, some 0, some 1] 0 3 w w' :=
  twoPlaced_allOnesPair_rowZero (by decide) 5 2 rfl rfl
    (by
      rw [show allOnesPairParent 5 = some 2 from rfl, sum_edgeVec_some_mul, h1]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 0 2 allOnesPairLeftInverse_row_five_zero]
      exact zmodTwo_add_eq_one _ _ h2)
    (by
      rw [show allOnesPairParent 2 = some 0 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 0 3 allOnesPairLeftInverse_row_two_zero]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `0`: `e_1` in the root column `0`, `e_5` in column `4`. -/
theorem twoPlaced_allOnesPair_zero_one_five {w w' : Fin 6 → ZMod 2} (h1 : w 0 = 0) (h2 : w 1 ≠ w 4)
    (h3 : w' 4 = w' 1) (h4 : w' 1 ≠ w' 5) :
    TwoPlaced ![none, some 0, some 1] 1 5 w w' :=
  twoPlaced_allOnesPair_rowZero (by decide) 0 4 rfl rfl
    (by
      rw [show allOnesPairParent 0 = none from rfl, sum_edgeVec_none_mul]
      exact h1)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 1 4 allOnesPairLeftInverse_row_zero_zero]
      exact zmodTwo_add_eq_one _ _ h2)
    (by
      rw [show allOnesPairParent 4 = some 1 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 1 5 allOnesPairLeftInverse_row_four_zero]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `0`: `e_1` in the root column `0`, `e_2` in column `1`. -/
theorem twoPlaced_allOnesPair_zero_one_two {w w' : Fin 6 → ZMod 2} (h1 : w 0 = 0) (h2 : w 1 ≠ w 4)
    (h3 : w' 1 = w' 0) (h4 : w' 0 ≠ w' 2) :
    TwoPlaced ![none, some 0, some 1] 1 2 w w' :=
  twoPlaced_allOnesPair_rowZero (by decide) 0 1 rfl rfl
    (by
      rw [show allOnesPairParent 0 = none from rfl, sum_edgeVec_none_mul]
      exact h1)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 1 4 allOnesPairLeftInverse_row_zero_zero]
      exact zmodTwo_add_eq_one _ _ h2)
    (by
      rw [show allOnesPairParent 1 = some 0 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 0 2 allOnesPairLeftInverse_row_one_zero]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `1`: `e_1` in column `2`, `e_2` in column `3`. -/
theorem twoPlaced_allOnesPair_one_one_two {w w' : Fin 6 → ZMod 2} (h1 : w 2 = w 0) (h2 : w 1 = 1)
    (h3 : w' 3 = w' 1) (h4 : w' 1 ≠ w' 2) :
    TwoPlaced ![none, some 0, some 1] 1 2 w w' :=
  twoPlaced_allOnesPair_rowOne (by decide) 2 3 rfl rfl
    (by
      rw [show allOnesPairParent 2 = some 0 from rfl, sum_edgeVec_some_mul, h1]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single _ 1 1 allOnesPairLeftInverse_row_two_one, h2])
    (by
      rw [show allOnesPairParent 3 = some 1 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 1 1 2 allOnesPairLeftInverse_row_three_one]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `0`: `e_0` in column `5`, `e_1` in the root column `0`. -/
theorem twoPlaced_allOnesPair_zero_zero_one {w w' : Fin 6 → ZMod 2} (h1 : w 5 = w 2)
    (h2 : w 0 ≠ w 2)
    (h3 : w' 0 = 0) (h4 : w' 1 ≠ w' 4) :
    TwoPlaced ![none, some 0, some 1] 0 1 w w' :=
  twoPlaced_allOnesPair_rowZero (by decide) 5 0 rfl rfl
    (by
      rw [show allOnesPairParent 5 = some 2 from rfl, sum_edgeVec_some_mul, h1]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 0 2 allOnesPairLeftInverse_row_five_zero]
      exact zmodTwo_add_eq_one _ _ h2)
    (by
      rw [show allOnesPairParent 0 = none from rfl, sum_edgeVec_none_mul]
      exact h3)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 0 1 4 allOnesPairLeftInverse_row_zero_zero]
      exact zmodTwo_add_eq_one _ _ h4)

/-- Row `1`: `e_0` in column `4`, `e_1` in column `2`. -/
theorem twoPlaced_allOnesPair_one_zero_one {w w' : Fin 6 → ZMod 2} (h1 : w 4 = w 1) (h2 : w 0 ≠ w 1)
    (h3 : w' 2 = w' 0) (h4 : w' 1 = 1) :
    TwoPlaced ![none, some 0, some 1] 0 1 w w' :=
  twoPlaced_allOnesPair_rowOne (by decide) 4 2 rfl rfl
    (by
      rw [show allOnesPairParent 4 = some 1 from rfl, sum_edgeVec_some_mul, h1]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single_add _ 1 0 1 allOnesPairLeftInverse_row_four_one]
      exact zmodTwo_add_eq_one _ _ h2)
    (by
      rw [show allOnesPairParent 2 = some 0 from rfl, sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _)
    (by
      rw [mulVec_apply_of_row_eq_single _ 1 1 allOnesPairLeftInverse_row_two_one, h4])


/-- The order of the row `0` of `(e, e, J - I, uJ_0, uJ_1)` after the three-column replacement:
column `c` takes the vector `σ c` of `replaceTwoAt 0 1 w w'`. -/
def allOnesPairCycleOrder : Equiv.Perm (Fin 6) where
  toFun c := (![4, 2, 3, 1, 5, 0] : Fin 6 → Fin 6) c
  invFun t := (![5, 3, 1, 2, 0, 4] : Fin 6 → Fin 6) t
  left_inv c := by fin_cases c <;> rfl
  right_inv t := by fin_cases t <;> rfl

/-- **Three-column replacement** of the row `0` of `(e, e, J - I, uJ_0, uJ_1)`: `w` into the column
of `e_0` (edge `{5, 2}`, row `e_0 + e_2`), `w'` into the column of `e_4` (edge `{3, 1}`, row
`e_1 + e_4`), and `e_4` into the root column of `e_1` (row `e_1 + e_4`). -/
theorem twoPlaced_allOnesPair_cycle {w w' : Fin 6 → ZMod 2} (h1 : w 5 = w 2) (h2 : w 0 ≠ w 2)
    (h3 : w' 3 = w' 1) (h4 : w' 1 ≠ w' 4) : TwoPlaced ![none, some 0, some 1] 0 1 w w' := by
  unfold TwoPlaced
  refine exists_columnNormal_of_perm_rows _
    (Equiv.swap (4 : Fin 5) 0 * Equiv.swap 4 2 * Equiv.swap 4 3) ?_
  have e : (fun i => twoReplacedFrame ![none, some 0, some 1] 0 1 w w'
      ((Equiv.swap (4 : Fin 5) 0 * Equiv.swap 4 2 * Equiv.swap 4 3 : Equiv.Perm (Fin 5)) i)) =
      Function.update (twoWindowFrame complementBasis (allOnesRowAt 0) (allOnesRowAt 1)) 0
        (replaceTwoAt 0 1 w w') := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  refine ⟨_, linearIndependent_columnNormal_of_forest_replace _ allOnesPairPlacement
    allOnesPairParent allOnesPairDepth allOnesPairParent_depth 1 allOnesPairLeftInverse
    allOnesPairLeftInverse_spec (fun i c => allOnesPair_orth i c) 0 (replaceTwoAt 0 1 w w')
    allOnesPairCycleOrder (fun c => ?_) (fun c => ?_)⟩
  · fin_cases c
    · change ∑ x, edgeVec (some 0) none x * (Pi.single 4 1 : Fin 6 → ZMod 2) x = 0
      decide
    · change ∑ x, edgeVec (some 1) (some 0) x * (Pi.single 2 1 : Fin 6 → ZMod 2) x = 0
      decide
    · change ∑ x, edgeVec (some 2) (some 0) x * (Pi.single 3 1 : Fin 6 → ZMod 2) x = 0
      decide
    · change ∑ x, edgeVec (some 3) (some 1) x * w' x = 0
      rw [sum_edgeVec_some_mul, h3]
      exact CharTwo.add_self_eq_zero _
    · change ∑ x, edgeVec (some 4) (some 1) x * (Pi.single 5 1 : Fin 6 → ZMod 2) x = 0
      decide
    · change ∑ x, edgeVec (some 5) (some 2) x * w x = 0
      rw [sum_edgeVec_some_mul, h1]
      exact CharTwo.add_self_eq_zero _
  · fin_cases c
    · change (allOnesPairLeftInverse 0 *ᵥ (Pi.single 4 1 : Fin 6 → ZMod 2)) 0 = 1
      decide
    · change (allOnesPairLeftInverse 1 *ᵥ (Pi.single 2 1 : Fin 6 → ZMod 2)) 0 = 1
      decide
    · change (allOnesPairLeftInverse 2 *ᵥ (Pi.single 3 1 : Fin 6 → ZMod 2)) 0 = 1
      decide
    · change (allOnesPairLeftInverse 3 *ᵥ w') 0 = 1
      rw [mulVec_apply_of_row_eq_single_add _ 0 1 4 allOnesPairLeftInverse_row_three_zero]
      exact zmodTwo_add_eq_one _ _ h4
    · change (allOnesPairLeftInverse 4 *ᵥ (Pi.single 5 1 : Fin 6 → ZMod 2)) 0 = 1
      decide
    · change (allOnesPairLeftInverse 5 *ᵥ w) 0 = 1
      rw [mulVec_apply_of_row_eq_single_add _ 0 0 2 allOnesPairLeftInverse_row_five_zero]
      exact zmodTwo_add_eq_one _ _ h2

/-- **Leaf of the row `uJ_2` with `e_0`.** -/
theorem twoPlaced_leaf_two_zero (X Y Z N : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N]) {w w' : Fin 6 → ZMod 2}
    (h1 : w Z = w Y) (h2 : w X = 1) (h3 : w' N = w' Z) (h4 : w' X ≠ w' Z) :
    TwoPlaced ![none, some X, some Y] Z X w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 1, 2, 5] : Fin 4 → Fin 6) ![X, Y, Z, N] (by decide) hd
  have e0 : π 0 = X := hπ 0
  have e1 : π 1 = Y := hπ 1
  have e2 : π 2 = Z := hπ 2
  have e5 : π 5 = N := hπ 3
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e2 e0
    (twoPlaced_complementUnit_two_zero (by simp only [e2, e1, h1])
      (by simp only [e0, h2])
      (by simp only [e5, e2, h3])
      (by simp only [e0, e2]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `uJ_1` with `e_2`.** -/
theorem twoPlaced_leaf_one_two (X Y Z N N' : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w Y = w Z) (h2 : w N = 1) (h3 : w' N' = 0) (h4 : w' Y ≠ w' X) :
    TwoPlaced ![none, some Y, some X] Z X w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![2, 0, 1, 5, 3] : Fin 5 → Fin 6) ![X, Y, Z, N, N'] (by decide) hd
  have e2 : π 2 = X := hπ 0
  have e0 : π 0 = Y := hπ 1
  have e1 : π 1 = Z := hπ 2
  have e5 : π 5 = N := hπ 3
  have e3 : π 3 = N' := hπ 4
  refine twoPlaced_map π (b := ![none, some 0, some 2]) (fun m => ?_)
    e1 e2
    (twoPlaced_complementUnit_one_two (by simp only [e0, e1, h1])
      (by simp only [e5, h2])
      (by simp only [e3, h3])
      (by simp only [e0, e2]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e2]

/-- **Leaf of the row `uJ_1` with `e_0`.** -/
theorem twoPlaced_leaf_one_zero (X Y Z N N' : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w X = w Z) (h2 : w N = 1) (h3 : w' Z = w' N') (h4 : w' X ≠ w' N') :
    TwoPlaced ![none, some X, some Y] Z X w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 2, 1, 5, 3] : Fin 5 → Fin 6) ![X, Y, Z, N, N'] (by decide) hd
  have e0 : π 0 = X := hπ 0
  have e2 : π 2 = Y := hπ 1
  have e1 : π 1 = Z := hπ 2
  have e5 : π 5 = N := hπ 3
  have e3 : π 3 = N' := hπ 4
  refine twoPlaced_map π (b := ![none, some 0, some 2]) (fun m => ?_)
    e1 e0
    (twoPlaced_complementUnit_one_zero (by simp only [e0, e1, h1])
      (by simp only [e5, h2])
      (by simp only [e1, e3, h3])
      (by simp only [e0, e3]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e2]

/-- **Leaf of the row `uJ_0` with `e_2`.** -/
theorem twoPlaced_leaf_zero_two (X Y Z N N' M : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N, N', M]) {w w' : Fin 6 → ZMod 2}
    (h1 : w N = w X) (h2 : w N' = 1) (h3 : w' Y = w' M) (h4 : w' X = 1) :
    TwoPlaced ![none, some Y, some X] Z X w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![2, 1, 0, 5, 4, 3] : Fin 6 → Fin 6) ![X, Y, Z, N, N', M] (by decide) hd
  have e2 : π 2 = X := hπ 0
  have e1 : π 1 = Y := hπ 1
  have e0 : π 0 = Z := hπ 2
  have e5 : π 5 = N := hπ 3
  have e4 : π 4 = N' := hπ 4
  have e3 : π 3 = M := hπ 5
  refine twoPlaced_map π (b := ![none, some 1, some 2]) (fun m => ?_)
    e0 e2
    (twoPlaced_complementUnit_zero_two (by simp only [e5, e2, h1])
      (by simp only [e4, h2])
      (by simp only [e1, e3, h3])
      (by simp only [e2, h4]))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e1, e2]

/-- **Leaf of the row `2` of `(J - I, uJ_0, uJ_0, e, uJ_1)` with `e_2`.** -/
theorem twoPlaced_leaf_doubleOnes_two_two (X Y Z N N' : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w Y = w X) (h2 : w N = 1) (h3 : w' N' = w' X) (h4 : w' X ≠ w' Z) :
    TwoPlaced ![none, some X, some Y] X Z w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 1, 2, 5, 3] : Fin 5 → Fin 6) ![X, Y, Z, N, N'] (by decide) hd
  have e0 : π 0 = X := hπ 0
  have e1 : π 1 = Y := hπ 1
  have e2 : π 2 = Z := hπ 2
  have e5 : π 5 = N := hπ 3
  have e3 : π 3 = N' := hπ 4
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e0 e2
    (twoPlaced_doubleOnesUnit_two_two (by simp only [e1, e0, h1])
      (by simp only [e5, h2])
      (by simp only [e3, e0, h3])
      (by simp only [e0, e2]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `2` of `(J - I, uJ_0, uJ_0, e, uJ_1)` with `e_3`.** -/
theorem twoPlaced_leaf_doubleOnes_two_three (X Y Z N : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N]) {w w' : Fin 6 → ZMod 2}
    (h1 : w Y = w X) (h2 : w N = 1) (h3 : w' N = w' Y) (h4 : w' Z = 1) :
    TwoPlaced ![none, some X, some Y] X Z w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 1, 3, 5] : Fin 4 → Fin 6) ![X, Y, Z, N] (by decide) hd
  have e0 : π 0 = X := hπ 0
  have e1 : π 1 = Y := hπ 1
  have e3 : π 3 = Z := hπ 2
  have e5 : π 5 = N := hπ 3
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e0 e3
    (twoPlaced_doubleOnesUnit_two_three (by simp only [e1, e0, h1])
      (by simp only [e5, h2])
      (by simp only [e5, e1, h3])
      (by simp only [e3, h4]))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `1` of `(J - I, uJ_0, uJ_0, e, uJ_1)` with `e_1`.** -/
theorem twoPlaced_leaf_doubleOnes_one_one (X Y N N' : Fin 6)
    (hd : Function.Injective ![X, Y, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w Y = w N) (h2 : w X = 1) (h3 : w' N' = w' X) (h4 : w' X ≠ w' Y) :
    TwoPlaced ![none, some X, some Y] X Y w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 1, 4, 3] : Fin 4 → Fin 6) ![X, Y, N, N'] (by decide) hd
  have e0 : π 0 = X := hπ 0
  have e1 : π 1 = Y := hπ 1
  have e4 : π 4 = N := hπ 2
  have e3 : π 3 = N' := hπ 3
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e0 e1
    (twoPlaced_doubleOnesUnit_one_one (by simp only [e1, e4, h1])
      (by simp only [e0, h2])
      (by simp only [e3, e0, h3])
      (by simp only [e0, e1]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `0` of `(e, e, J - I, uJ_0, uJ_1)` with `e_1, e_4`.** -/
theorem twoPlaced_leaf_allOnesPair_zero_one_four (X Y Z N : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N]) {w w' : Fin 6 → ZMod 2}
    (h1 : w Y = 0) (h2 : w X ≠ w Z) (h3 : w' N = w' X) (h4 : w' X ≠ w' Z) :
    TwoPlaced ![none, some Y, some X] X Z w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![1, 0, 4, 3] : Fin 4 → Fin 6) ![X, Y, Z, N] (by decide) hd
  have e1 : π 1 = X := hπ 0
  have e0 : π 0 = Y := hπ 1
  have e4 : π 4 = Z := hπ 2
  have e3 : π 3 = N := hπ 3
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e1 e4
    (twoPlaced_allOnesPair_zero_one_four (by simp only [e0, h1])
      (by simp only [e1, e4]; exact h2)
      (by simp only [e3, e1, h3])
      (by simp only [e1, e4]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `0` of `(e, e, J - I, uJ_0, uJ_1)` with `e_0, e_2`.** -/
theorem twoPlaced_leaf_allOnesPair_zero_zero_two (X Y Z N : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N]) {w w' : Fin 6 → ZMod 2}
    (h1 : w N = w Z) (h2 : w X ≠ w Z) (h3 : w' Y = w' X) (h4 : w' X ≠ w' Z) :
    TwoPlaced ![none, some X, some Y] X Z w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 1, 2, 5] : Fin 4 → Fin 6) ![X, Y, Z, N] (by decide) hd
  have e0 : π 0 = X := hπ 0
  have e1 : π 1 = Y := hπ 1
  have e2 : π 2 = Z := hπ 2
  have e5 : π 5 = N := hπ 3
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e0 e2
    (twoPlaced_allOnesPair_zero_zero_two (by simp only [e5, e2, h1])
      (by simp only [e0, e2]; exact h2)
      (by simp only [e1, e0, h3])
      (by simp only [e0, e2]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `0` of `(e, e, J - I, uJ_0, uJ_1)` with `e_0, e_3`.** -/
theorem twoPlaced_leaf_allOnesPair_zero_zero_three (X Y Z N N' : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w N' = w N) (h2 : w X ≠ w N) (h3 : w' N = w' X) (h4 : w' X ≠ w' Z) :
    TwoPlaced ![none, some X, some Y] X Z w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 1, 3, 2, 5] : Fin 5 → Fin 6) ![X, Y, Z, N, N'] (by decide) hd
  have e0 : π 0 = X := hπ 0
  have e1 : π 1 = Y := hπ 1
  have e3 : π 3 = Z := hπ 2
  have e2 : π 2 = N := hπ 3
  have e5 : π 5 = N' := hπ 4
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e0 e3
    (twoPlaced_allOnesPair_zero_zero_three (by simp only [e5, e2, h1])
      (by simp only [e0, e2]; exact h2)
      (by simp only [e2, e0, h3])
      (by simp only [e0, e3]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `0` of `(e, e, J - I, uJ_0, uJ_1)` with `e_1, e_5`.** -/
theorem twoPlaced_leaf_allOnesPair_zero_one_five (X Y Z N : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N]) {w w' : Fin 6 → ZMod 2}
    (h1 : w Y = 0) (h2 : w X ≠ w N) (h3 : w' N = w' X) (h4 : w' X ≠ w' Z) :
    TwoPlaced ![none, some Y, some X] X Z w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![1, 0, 5, 4] : Fin 4 → Fin 6) ![X, Y, Z, N] (by decide) hd
  have e1 : π 1 = X := hπ 0
  have e0 : π 0 = Y := hπ 1
  have e5 : π 5 = Z := hπ 2
  have e4 : π 4 = N := hπ 3
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e1 e5
    (twoPlaced_allOnesPair_zero_one_five (by simp only [e0, h1])
      (by simp only [e1, e4]; exact h2)
      (by simp only [e4, e1, h3])
      (by simp only [e1, e5]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `0` of `(e, e, J - I, uJ_0, uJ_1)` with `e_1, e_2`.** -/
theorem twoPlaced_leaf_allOnesPair_zero_one_two (X Y Z N : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N]) {w w' : Fin 6 → ZMod 2}
    (h1 : w Y = 0) (h2 : w X ≠ w N) (h3 : w' X = w' Y) (h4 : w' Y ≠ w' Z) :
    TwoPlaced ![none, some Y, some X] X Z w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![1, 0, 2, 4] : Fin 4 → Fin 6) ![X, Y, Z, N] (by decide) hd
  have e1 : π 1 = X := hπ 0
  have e0 : π 0 = Y := hπ 1
  have e2 : π 2 = Z := hπ 2
  have e4 : π 4 = N := hπ 3
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e1 e2
    (twoPlaced_allOnesPair_zero_one_two (by simp only [e0, h1])
      (by simp only [e1, e4]; exact h2)
      (by simp only [e1, e0, h3])
      (by simp only [e0, e2]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `1` of `(e, e, J - I, uJ_0, uJ_1)` with `e_1, e_2`.** -/
theorem twoPlaced_leaf_allOnesPair_one_one_two (X Y Z N : Fin 6)
    (hd : Function.Injective ![X, Y, Z, N]) {w w' : Fin 6 → ZMod 2}
    (h1 : w Z = w Y) (h2 : w X = 1) (h3 : w' N = w' X) (h4 : w' X ≠ w' Z) :
    TwoPlaced ![none, some Y, some X] X Z w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![1, 0, 2, 3] : Fin 4 → Fin 6) ![X, Y, Z, N] (by decide) hd
  have e1 : π 1 = X := hπ 0
  have e0 : π 0 = Y := hπ 1
  have e2 : π 2 = Z := hπ 2
  have e3 : π 3 = N := hπ 3
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e1 e2
    (twoPlaced_allOnesPair_one_one_two (by simp only [e2, e0, h1])
      (by simp only [e1, h2])
      (by simp only [e3, e1, h3])
      (by simp only [e1, e2]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `0` of `(e, e, J - I, uJ_0, uJ_1)` with `e_0, e_1`.** -/
theorem twoPlaced_leaf_allOnesPair_zero_zero_one (X Y N N' M : Fin 6)
    (hd : Function.Injective ![X, Y, N, N', M]) {w w' : Fin 6 → ZMod 2}
    (h1 : w N' = w N) (h2 : w X ≠ w N) (h3 : w' X = 0) (h4 : w' Y ≠ w' M) :
    TwoPlaced ![none, some X, some Y] X Y w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 1, 2, 5, 4] : Fin 5 → Fin 6) ![X, Y, N, N', M] (by decide) hd
  have e0 : π 0 = X := hπ 0
  have e1 : π 1 = Y := hπ 1
  have e2 : π 2 = N := hπ 2
  have e5 : π 5 = N' := hπ 3
  have e4 : π 4 = M := hπ 4
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e0 e1
    (twoPlaced_allOnesPair_zero_zero_one (by simp only [e5, e2, h1])
      (by simp only [e0, e2]; exact h2)
      (by simp only [e0, h3])
      (by simp only [e1, e4]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the row `1` of `(e, e, J - I, uJ_0, uJ_1)` with `e_0, e_1`.** -/
theorem twoPlaced_leaf_allOnesPair_one_zero_one (X Y N N' : Fin 6)
    (hd : Function.Injective ![X, Y, N, N']) {w w' : Fin 6 → ZMod 2}
    (h1 : w N = w Y) (h2 : w X ≠ w Y) (h3 : w' N' = w' X) (h4 : w' Y = 1) :
    TwoPlaced ![none, some X, some Y] X Y w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![0, 1, 4, 2] : Fin 4 → Fin 6) ![X, Y, N, N'] (by decide) hd
  have e0 : π 0 = X := hπ 0
  have e1 : π 1 = Y := hπ 1
  have e4 : π 4 = N := hπ 2
  have e2 : π 2 = N' := hπ 3
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e0 e1
    (twoPlaced_allOnesPair_one_zero_one (by simp only [e4, e1, h1])
      (by simp only [e0, e1]; exact h2)
      (by simp only [e2, e0, h3])
      (by simp only [e1, h4]))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- **Leaf of the three-column replacement of the row `0` of `(e, e, J - I, uJ_0, uJ_1)`.** -/
theorem twoPlaced_leaf_allOnesPair_cycle (X Y N N' M M' : Fin 6)
    (hd : Function.Injective ![X, Y, N, N', M, M']) {w w' : Fin 6 → ZMod 2}
    (h1 : w N' = w N) (h2 : w Y ≠ w N) (h3 : w' M = w' X) (h4 : w' X ≠ w' M') :
    TwoPlaced ![none, some Y, some X] Y X w w' := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair
    (![1, 0, 2, 5, 3, 4] : Fin 6 → Fin 6) ![X, Y, N, N', M, M'] (by decide) hd
  have e1 : π 1 = X := hπ 0
  have e0 : π 0 = Y := hπ 1
  have e2 : π 2 = N := hπ 2
  have e5 : π 5 = N' := hπ 3
  have e3 : π 3 = M := hπ 4
  have e4 : π 4 = M' := hπ 5
  refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_)
    e0 e1
    (twoPlaced_allOnesPair_cycle (by simp only [e5, e2, h1])
      (by simp only [e0, e2]; exact h2)
      (by simp only [e3, e1, h3])
      (by simp only [e1, e4]; exact h4))
  rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]

/-- A leaf with labels `{x, y}` in either order, places `{s, s'}` in either order and vectors
`{A, B}` in either order places `(x, y, s, s', A, B)`. -/
theorem twoPlaced_of_pair {x y s s' X Y P Q : Fin 6} {w w' A B : Fin 6 → ZMod 2} (hss : s ≠ s')
    (hXY : X = x ∧ Y = y ∨ X = y ∧ Y = x) (hPQ : P = s ∧ Q = s' ∨ P = s' ∧ Q = s)
    (hw : w = A ∧ w' = B ∨ w = B ∧ w' = A) (h : TwoPlaced ![none, some X, some Y] P Q w w') :
    TwoPlaced ![none, some x, some y] s s' A B := by
  have hL : TwoPlaced ![none, some x, some y] P Q w w' := by
    rcases hXY with ⟨hX, hY⟩ | ⟨hX, hY⟩
    · rw [hX, hY] at h
      exact h
    · rw [hX, hY] at h
      exact twoPlaced_swap_labels x y h
  rcases hPQ with ⟨hP, hQ⟩ | ⟨hP, hQ⟩ <;> rcases hw with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
    rw [hP, hQ, hA, hB] at hL
  · exact hL
  · exact twoPlaced_comm hss (twoPlaced_swap (Ne.symm hss) hL)
  · exact twoPlaced_swap hss hL
  · exact twoPlaced_comm hss hL

/-- The symmetries of the normal form with places `0, 2`: permutations fixing `0, 1, 2`. -/
theorem twoPlaced_offNormal_of_perm (π : Equiv.Perm (Fin 6)) (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h2 : π 2 = 2) {v v' : Fin 6 → ZMod 2}
    (h : TwoPlaced ![none, some 0, some 1] 0 2 (fun x => v (π x)) (fun x => v' (π x))) :
    TwoPlaced ![none, some 0, some 1] 0 2 v v' :=
  twoPlaced_map π (fun m => by rcases fin_three_cases m with rfl | rfl | rfl <;> simp [h0, h1])
    h0 h2 h

/-- The symmetries of the normal form with places `0, 1`: permutations fixing `0, 1`. -/
theorem twoPlaced_bothNormal_of_perm (π : Equiv.Perm (Fin 6)) (h0 : π 0 = 0) (h1 : π 1 = 1)
    {v v' : Fin 6 → ZMod 2}
    (h : TwoPlaced ![none, some 0, some 1] 0 1 (fun x => v (π x)) (fun x => v' (π x))) :
    TwoPlaced ![none, some 0, some 1] 0 1 v v' :=
  twoPlaced_map π (fun m => by rcases fin_three_cases m with rfl | rfl | rfl <;> simp [h0, h1])
    h0 h1 h

/-- The mirror `0 ↔ 1` of the normal form with places `0, 1`. -/
theorem twoPlaced_bothNormal_mirror {v v' : Fin 6 → ZMod 2}
    (h : TwoPlaced ![none, some 0, some 1] 0 1 (fun x => v (Equiv.swap 0 1 x))
      (fun x => v' (Equiv.swap 0 1 x))) :
    TwoPlaced ![none, some 0, some 1] 0 1 v v' :=
  twoPlaced_swap (by decide) (twoPlaced_swap_labels 0 1 (twoPlaced_map (Equiv.swap 0 1)
    (b := ![none, some 0, some 1])
    (fun m => by rcases fin_three_cases m with rfl | rfl | rfl <;> decide) (by decide) (by decide)
    h))


/-! ### Coordinates along a transposition -/

/-- A vector along the transposition `(a b)` reads at `a` its entry at `b`. -/
theorem apply_swap_left (v : Fin 6 → ZMod 2) (a b : Fin 6) {c : ZMod 2} (h : v b = c) :
    v (Equiv.swap a b a) = c := by
  rw [Equiv.swap_apply_left]
  exact h

/-- A vector along the transposition `(a b)` reads at `b` its entry at `a`. -/
theorem apply_swap_right (v : Fin 6 → ZMod 2) (a b : Fin 6) {c : ZMod 2} (h : v a = c) :
    v (Equiv.swap a b b) = c := by
  rw [Equiv.swap_apply_right]
  exact h

/-- A vector along the transposition `(a b)` keeps its entries off `a, b`. -/
theorem apply_swap_of_ne (v : Fin 6 → ZMod 2) (a b k : Fin 6) {c : ZMod 2} (ha : k ≠ a)
    (hb : k ≠ b) (h : v k = c) : v (Equiv.swap a b k) = c := by
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  exact h

/-! ### Four fixed frames -/

/-- The order of the replaced row of `(J - I, e, uJ_0, uJ_1, uJ_2)` in the first fixed frame. -/
def complementUnitGapOneOrder : Equiv.Perm (Fin 6) where
  toFun c := (![2, 1, 4, 0, 5, 3] : Fin 6 → Fin 6) c
  invFun t := (![3, 1, 0, 5, 2, 4] : Fin 6 → Fin 6) t
  left_inv c := by fin_cases c <;> rfl
  right_inv t := by fin_cases t <;> rfl

/-- **First fixed frame** in the coordinates of `(J - I, e, uJ_0, uJ_1, uJ_2)`: the row `uJ_1`
replaced by `replaceTwoAt 2 1 (e_2 + e_3 + e_4 + e_5) (J - e_0)` (decide sites: the six
columns of the replaced row). -/
theorem twoPlaced_complementUnit_gapOne :
    TwoPlaced ![none, some 0, some 2] 2 1 ![0, 0, 1, 1, 1, 1] ![0, 1, 1, 1, 1, 1] := by
  unfold TwoPlaced
  refine exists_columnNormal_of_perm_rows _ (Equiv.swap (3 : Fin 5) 4) ?_
  have e : (fun i => twoReplacedFrame ![none, some 0, some 2] 2 1 ![0, 0, 1, 1, 1, 1]
      ![0, 1, 1, 1, 1, 1] (Equiv.swap (3 : Fin 5) 4 i)) = Function.update complementUnitFrame 3
      (replaceTwoAt 2 1 ![0, 0, 1, 1, 1, 1] ![0, 1, 1, 1, 1, 1]) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact ⟨_, linearIndependent_columnNormal_of_forest_replace _ complementUnitPlacement
    complementUnitParent complementUnitDepth complementUnitParent_depth 1
    complementUnitLeftInverse complementUnitLeftInverse_spec (fun i c => complementUnit_orth i c) 3
    (replaceTwoAt 2 1 ![0, 0, 1, 1, 1, 1] ![0, 1, 1, 1, 1, 1]) complementUnitGapOneOrder
    (by decide) (by decide)⟩

/-- **First fixed frame** in the normal form with places `0, 2` (decide sites: the
transported labels and vectors). -/
theorem twoPlaced_offNormal_gapOne :
    TwoPlaced ![none, some 0, some 1] 0 2 ![1, 0, 0, 1, 1, 1] ![1, 0, 1, 1, 1, 1] := by
  refine twoPlaced_swap_labels 0 1 (twoPlaced_map (Equiv.swap 0 2 * Equiv.swap 0 1)
    (b := ![none, some 0, some 2]) (s := 2) (s' := 1) (fun m => ?_) (by decide) (by decide) ?_)
  · rcases fin_three_cases m with rfl | rfl | rfl <;> decide
  · convert twoPlaced_complementUnit_gapOne using 1 <;> decide

/-- The order of the replaced row of `(J - I, e, uJ_0, uJ_1, uJ_2)` in the second fixed frame. -/
def complementUnitGapTwoOrder : Equiv.Perm (Fin 6) where
  toFun c := (![4, 5, 0, 1, 3, 2] : Fin 6 → Fin 6) c
  invFun t := (![2, 3, 5, 4, 0, 1] : Fin 6 → Fin 6) t
  left_inv c := by fin_cases c <;> rfl
  right_inv t := by fin_cases t <;> rfl

/-- **Second fixed frame** in the coordinates of `(J - I, e, uJ_0, uJ_1, uJ_2)`: the row `uJ_2`
replaced by `replaceTwoAt 1 2 (e_0 + e_2) (J - e_0)` (decide sites: the six columns of the
replaced row). -/
theorem twoPlaced_complementUnit_gapTwo :
    TwoPlaced ![none, some 0, some 1] 1 2 ![1, 0, 1, 0, 0, 0] ![0, 1, 1, 1, 1, 1] := by
  unfold TwoPlaced
  have e : twoReplacedFrame ![none, some 0, some 1] 1 2 ![1, 0, 1, 0, 0, 0] ![0, 1, 1, 1, 1, 1] =
      Function.update complementUnitFrame 4
        (replaceTwoAt 1 2 ![1, 0, 1, 0, 0, 0] ![0, 1, 1, 1, 1, 1]) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact ⟨_, linearIndependent_columnNormal_of_forest_replace _ complementUnitPlacement
    complementUnitParent complementUnitDepth complementUnitParent_depth 1
    complementUnitLeftInverse complementUnitLeftInverse_spec (fun i c => complementUnit_orth i c) 4
    (replaceTwoAt 1 2 ![1, 0, 1, 0, 0, 0] ![0, 1, 1, 1, 1, 1]) complementUnitGapTwoOrder
    (by decide) (by decide)⟩

/-- **Second fixed frame** in the normal form with places `0, 2` (decide sites: the
transported labels and vectors). -/
theorem twoPlaced_offNormal_gapTwo :
    TwoPlaced ![none, some 0, some 1] 0 2 ![0, 1, 1, 0, 0, 0] ![1, 0, 1, 1, 1, 1] := by
  refine twoPlaced_swap_labels 0 1 (twoPlaced_map (Equiv.swap 0 1)
    (b := ![none, some 0, some 1]) (s := 1) (s' := 2) (fun m => ?_) (by decide) (by decide) ?_)
  · rcases fin_three_cases m with rfl | rfl | rfl <;> decide
  · convert twoPlaced_complementUnit_gapTwo using 1 <;> decide

/-- The placement of `(J - I, e, uJ_0, uJ_1, replaceTwoAt 0 1 (J - e_1) (J - e_0))`: row `i` puts
its vector `σ i c` into column `c`. -/
def labelPairPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![0, 3, 4, 5, 2, 1], ![1, 4, 5, 0, 2, 3], ![2, 0, 1, 5, 3, 4], ![4, 5, 3, 2, 0, 1],
    ![3, 2, 0, 4, 5, 1]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![0, 5, 4, 1, 2, 3], ![3, 0, 4, 5, 1, 2], ![1, 2, 0, 4, 5, 3], ![4, 5, 3, 2, 0, 1],
    ![2, 5, 1, 0, 3, 4]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- A left inverse of column `c` of `labelPairPlacement`. -/
def labelPairLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 1],
      ![0, 0, 0, 0, 1, 1], ![0, 0, 0, 1, 0, 1]],
    ![![0, 1, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0],
      ![0, 1, 0, 0, 0, 1], ![0, 1, 1, 0, 0, 0]],
    ![![0, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 1], ![0, 1, 1, 0, 1, 0],
      ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 0, 1, 0]],
    ![![0, 0, 0, 1, 0, 0], ![1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1],
      ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0]],
    ![![0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 0],
      ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 1]],
    ![![0, 1, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 1],
      ![1, 1, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 1]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem labelPairLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (labelPairLeftInverse c *ᵥ twoReplacedFrame ![none, some 0, some 1] 0 1 ![1, 0, 1, 1, 1, 1]
      ![0, 1, 1, 1, 1, 1] i (labelPairPlacement i c)) j = if i = j then 1 else 0 := by
  decide

/-- Every entry of column `c` is killed by the edge vector of the vertex `c` of
`allOnesPairParent` (decide site). -/
theorem labelPair_orth : ∀ (i : Fin 5) (c : Fin 6),
    ∑ j, edgeVec (some c) (allOnesPairParent c) j * twoReplacedFrame ![none, some 0, some 1] 0 1
      ![1, 0, 1, 1, 1, 1] ![0, 1, 1, 1, 1, 1] i (labelPairPlacement i c) j = 0 := by
  decide

/-- **Third fixed frame**: labels `0, 1` at both places, `v = J - e_1`, `v' = J - e_0`, placed on
the tree of `(e, e, J - I, uJ_0, uJ_1)`. -/
theorem twoPlaced_labelPair :
    TwoPlaced ![none, some 0, some 1] 0 1 ![1, 0, 1, 1, 1, 1] ![0, 1, 1, 1, 1, 1] :=
  ⟨labelPairPlacement, linearIndependent_columnNormal_of_forest _ labelPairPlacement
    allOnesPairParent allOnesPairDepth allOnesPairParent_depth 1
    (fun c => linearIndependent_of_leftInverse _ (labelPairLeftInverse c)
      (labelPairLeftInverse_spec c))
    (fun i c => labelPair_orth i c)⟩

/-- **Fourth fixed frame**: the third with `v' = e_0 + e_1`, by the row replacement law on its
placement (decide sites: the six columns of the replaced row). -/
theorem twoPlaced_labelPair_exchange :
    TwoPlaced ![none, some 0, some 1] 0 1 ![1, 0, 1, 1, 1, 1] ![1, 1, 0, 0, 0, 0] := by
  unfold TwoPlaced
  have e : twoReplacedFrame ![none, some 0, some 1] 0 1 ![1, 0, 1, 1, 1, 1] ![1, 1, 0, 0, 0, 0] =
      Function.update
          (twoReplacedFrame ![none, some 0, some 1] 0 1 ![1, 0, 1, 1, 1, 1] ![0, 1, 1, 1, 1, 1]) 4
        (replaceTwoAt 0 1 ![1, 0, 1, 1, 1, 1] ![1, 1, 0, 0, 0, 0]) := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  exact ⟨_, linearIndependent_columnNormal_of_forest_replace _ labelPairPlacement
    allOnesPairParent allOnesPairDepth allOnesPairParent_depth 1 labelPairLeftInverse
    labelPairLeftInverse_spec (fun i c => labelPair_orth i c) 4
    (replaceTwoAt 0 1 ![1, 0, 1, 1, 1, 1] ![1, 1, 0, 0, 0, 0]) (labelPairPlacement 4)
    (by decide) (by decide)⟩

/-! ### The trees of the normal forms -/

/-- **One label among the places, first pattern**: `v_0 = 1, v_2 = 0, v'_0 = 0, v'_2 = 1`. -/
theorem twoPlaced_offNormal_typeOne {p q : Fin 6 → ZMod 2} (hp0 : p 0 = 1) (hp2 : p 2 = 0)
    (hq0 : q 0 = 0) (hq2 : q 2 = 1) : TwoPlaced ![none, some 0, some 1] 0 2 p q := by
  rcases zmodTwo_eq_zero_or_one (p 1) with hp1 | hp1
  · rcases zmodTwo_eq_zero_or_one (q 3) with hq3 | hq3
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
        (twoPlaced_leaf_allOnesPair_zero_one_four 0 1 2 3 (by decide)
          (by rw [hp1]) (by rw [hp0, hp2]; decide)
          (by rw [hq3, hq0]) (by rw [hq0, hq2]; decide))
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
        (twoPlaced_leaf_two_zero 0 1 2 3 (by decide)
          (by rw [hp2, hp1]) (by rw [hp0])
          (by rw [hq3, hq2]) (by rw [hq0, hq2]; decide))
  · rcases zmodTwo_eq_zero_or_one (q 3) with hq3 | hq3
    · rcases zmodTwo_eq_zero_or_one (q 4) with hq4 | hq4
      · rcases zmodTwo_eq_zero_or_one (q 5) with hq5 | hq5
        · rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
          · rcases zmodTwo_eq_zero_or_one (p 4) with hp4 | hp4
            · rcases zmodTwo_eq_zero_or_one (p 5) with hp5 | hp5
              · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                  (twoPlaced_leaf_allOnesPair_zero_zero_three 0 1 2 3 4 (by decide)
                    (by rw [hp4, hp3]) (by rw [hp0, hp3]; decide)
                    (by rw [hq3, hq0]) (by rw [hq0, hq2]; decide))
              · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                  (twoPlaced_leaf_doubleOnes_two_two 0 1 2 5 3 (by decide)
                    (by rw [hp1, hp0]) (by rw [hp5])
                    (by rw [hq3, hq0]) (by rw [hq0, hq2]; decide))
            · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                (twoPlaced_leaf_doubleOnes_two_two 0 1 2 4 3 (by decide)
                  (by rw [hp1, hp0]) (by rw [hp4])
                  (by rw [hq3, hq0]) (by rw [hq0, hq2]; decide))
          · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
              (twoPlaced_leaf_doubleOnes_two_two 0 1 2 3 4 (by decide)
                (by rw [hp1, hp0]) (by rw [hp3])
                (by rw [hq4, hq0]) (by rw [hq0, hq2]; decide))
        · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
            (twoPlaced_leaf_allOnesPair_zero_zero_two 0 1 2 5 (by decide)
              (by rw [hq5, hq2]) (by rw [hq0, hq2]; decide)
              (by rw [hp1, hp0]) (by rw [hp0, hp2]; decide))
      · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
          (twoPlaced_leaf_allOnesPair_zero_zero_two 0 1 2 4 (by decide)
            (by rw [hq4, hq2]) (by rw [hq0, hq2]; decide)
            (by rw [hp1, hp0]) (by rw [hp0, hp2]; decide))
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
        (twoPlaced_leaf_allOnesPair_zero_zero_two 0 1 2 3 (by decide)
          (by rw [hq3, hq2]) (by rw [hq0, hq2]; decide)
          (by rw [hp1, hp0]) (by rw [hp0, hp2]; decide))

/-- The second pattern with `v'_1 = v'_3 = 0`. -/
theorem twoPlaced_offNormal_typeTwo_aux {p q : Fin 6 → ZMod 2} (hp0 : p 0 = 1) (hp2 : p 2 = 0)
    (hq0 : q 0 = 1) (hq1 : q 1 = 0) (hq3 : q 3 = 0) (hp : ∀ t, p ≠ Pi.single t 1) :
    TwoPlaced ![none, some 0, some 1] 0 2 p q := by
  rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
  · rcases zmodTwo_eq_zero_or_one (p 1) with hp1 | hp1
    · rcases zmodTwo_eq_zero_or_one (p 4) with hp4 | hp4
      · rcases zmodTwo_eq_zero_or_one (p 5) with hp5 | hp5
        · refine absurd (funext fun t => ?_) (hp 0)
          fin_cases t <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
        · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
            (twoPlaced_leaf_one_two 0 1 2 5 3 (by decide)
              (by rw [hp1, hp2]) (by rw [hp5])
              (by rw [hq3]) (by rw [hq1, hq0]; decide))
      · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
          (twoPlaced_leaf_one_two 0 1 2 4 3 (by decide)
            (by rw [hp1, hp2]) (by rw [hp4])
            (by rw [hq3]) (by rw [hq1, hq0]; decide))
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
        (twoPlaced_leaf_allOnesPair_zero_one_two 0 1 2 3 (by decide)
          (by rw [hq1]) (by rw [hq0, hq3]; decide)
          (by rw [hp0, hp1]) (by rw [hp1, hp2]; decide))
  · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
      (twoPlaced_leaf_allOnesPair_zero_one_five 0 1 2 3 (by decide)
        (by rw [hq1]) (by rw [hq0, hq3]; decide)
        (by rw [hp3, hp0]) (by rw [hp0, hp2]; decide))

/-- **One label among the places, second pattern**: `v_0 = 1, v_2 = 0, v'_0 = v'_2 = 1`. -/
theorem twoPlaced_offNormal_typeTwo {p q : Fin 6 → ZMod 2} (hp0 : p 0 = 1) (hp2 : p 2 = 0)
    (hq0 : q 0 = 1) (hq2 : q 2 = 1) (hp : ∀ t, p ≠ Pi.single t 1) :
    TwoPlaced ![none, some 0, some 1] 0 2 p q := by
  rcases zmodTwo_eq_zero_or_one (q 1) with hq1 | hq1
  · rcases zmodTwo_eq_zero_or_one (q 3) with hq3 | hq3
    · exact twoPlaced_offNormal_typeTwo_aux hp0 hp2 hq0 hq1 hq3 hp
    · rcases zmodTwo_eq_zero_or_one (q 4) with hq4 | hq4
      · exact twoPlaced_offNormal_of_perm (Equiv.swap 3 4) (by decide) (by decide) (by decide)
          (twoPlaced_offNormal_typeTwo_aux
            (apply_swap_of_ne p 3 4 0 (by decide) (by decide) hp0)
            (apply_swap_of_ne p 3 4 2 (by decide) (by decide) hp2)
            (apply_swap_of_ne q 3 4 0 (by decide) (by decide) hq0)
            (apply_swap_of_ne q 3 4 1 (by decide) (by decide) hq1)
            (apply_swap_left q 3 4 hq4)
            (perm_comp_ne_single (Equiv.swap 3 4) hp))
      · rcases zmodTwo_eq_zero_or_one (q 5) with hq5 | hq5
        · exact twoPlaced_offNormal_of_perm (Equiv.swap 3 5) (by decide) (by decide) (by decide)
            (twoPlaced_offNormal_typeTwo_aux
              (apply_swap_of_ne p 3 5 0 (by decide) (by decide) hp0)
              (apply_swap_of_ne p 3 5 2 (by decide) (by decide) hp2)
              (apply_swap_of_ne q 3 5 0 (by decide) (by decide) hq0)
              (apply_swap_of_ne q 3 5 1 (by decide) (by decide) hq1)
              (apply_swap_left q 3 5 hq5)
              (perm_comp_ne_single (Equiv.swap 3 5) hp))
        · rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
          · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
              (twoPlaced_leaf_one_zero 0 1 2 4 3 (by decide)
                (by rw [hq0, hq2]) (by rw [hq4])
                (by rw [hp2, hp3]) (by rw [hp0, hp3]; decide))
          · rcases zmodTwo_eq_zero_or_one (p 4) with hp4 | hp4
            · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
                (twoPlaced_leaf_one_zero 0 1 2 3 4 (by decide)
                  (by rw [hq0, hq2]) (by rw [hq3])
                  (by rw [hp2, hp4]) (by rw [hp0, hp4]; decide))
            · rcases zmodTwo_eq_zero_or_one (p 5) with hp5 | hp5
              · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
                  (twoPlaced_leaf_one_zero 0 1 2 3 5 (by decide)
                    (by rw [hq0, hq2]) (by rw [hq3])
                    (by rw [hp2, hp5]) (by rw [hp0, hp5]; decide))
              · rcases zmodTwo_eq_zero_or_one (p 1) with hp1 | hp1
                · have ep : p = ![1, 0, 0, 1, 1, 1] := by
                    funext t
                    fin_cases t <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
                  have eq : q = ![1, 0, 1, 1, 1, 1] := by
                    funext t
                    fin_cases t <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
                  rw [ep, eq]
                  exact twoPlaced_offNormal_gapOne
                · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
                    (twoPlaced_leaf_zero_two 0 1 2 3 4 5 (by decide)
                      (by rw [hq3, hq0]) (by rw [hq4])
                      (by rw [hp1, hp5]) (by rw [hp0]))
  · rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
        (twoPlaced_leaf_two_zero 0 1 2 3 (by decide)
          (by rw [hq2, hq1]) (by rw [hq0])
          (by rw [hp3, hp2]) (by rw [hp0, hp2]; decide))
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
        (twoPlaced_leaf_allOnesPair_one_one_two 0 1 2 3 (by decide)
          (by rw [hq2, hq1]) (by rw [hq0])
          (by rw [hp3, hp0]) (by rw [hp0, hp2]; decide))

/-- The third pattern with `v'_1 = v'_3 = 0`. -/
theorem twoPlaced_offNormal_typeThree_aux {p q : Fin 6 → ZMod 2} (hp0 : p 0 = 0) (hp2 : p 2 = 1)
    (hq0 : q 0 = 1) (hq2 : q 2 = 1) (hq1 : q 1 = 0) (hq3 : q 3 = 0) :
    TwoPlaced ![none, some 0, some 1] 0 2 p q := by
  rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
  · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
      (twoPlaced_leaf_allOnesPair_zero_one_five 0 1 2 3 (by decide)
        (by rw [hq1]) (by rw [hq0, hq3]; decide)
        (by rw [hp3, hp0]) (by rw [hp0, hp2]; decide))
  · rcases zmodTwo_eq_zero_or_one (p 1) with hp1 | hp1
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
        (twoPlaced_leaf_doubleOnes_two_three 0 1 2 3 (by decide)
          (by rw [hp1, hp0]) (by rw [hp3])
          (by rw [hq3, hq1]) (by rw [hq2]))
    · rcases zmodTwo_eq_zero_or_one (q 4) with hq4 | hq4
      · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
          (twoPlaced_leaf_one_two 0 1 2 3 4 (by decide)
            (by rw [hp1, hp2]) (by rw [hp3])
            (by rw [hq4]) (by rw [hq1, hq0]; decide))
      · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
          (twoPlaced_leaf_one_zero 0 1 2 4 3 (by decide)
            (by rw [hq0, hq2]) (by rw [hq4])
            (by rw [hp2, hp3]) (by rw [hp0, hp3]; decide))

/-- **One label among the places, third pattern**: `v_0 = 0, v_2 = 1, v'_0 = v'_2 = 1`. -/
theorem twoPlaced_offNormal_typeThree {p q : Fin 6 → ZMod 2} (hp0 : p 0 = 0) (hp2 : p 2 = 1)
    (hq0 : q 0 = 1) (hq2 : q 2 = 1) (hp : ∀ t, p ≠ Pi.single t 1) :
    TwoPlaced ![none, some 0, some 1] 0 2 p q := by
  rcases zmodTwo_eq_zero_or_one (q 1) with hq1 | hq1
  · rcases zmodTwo_eq_zero_or_one (q 3) with hq3 | hq3
    · exact twoPlaced_offNormal_typeThree_aux hp0 hp2 hq0 hq2 hq1 hq3
    · rcases zmodTwo_eq_zero_or_one (q 4) with hq4 | hq4
      · exact twoPlaced_offNormal_of_perm (Equiv.swap 3 4) (by decide) (by decide) (by decide)
          (twoPlaced_offNormal_typeThree_aux
            (apply_swap_of_ne p 3 4 0 (by decide) (by decide) hp0)
            (apply_swap_of_ne p 3 4 2 (by decide) (by decide) hp2)
            (apply_swap_of_ne q 3 4 0 (by decide) (by decide) hq0)
            (apply_swap_of_ne q 3 4 2 (by decide) (by decide) hq2)
            (apply_swap_of_ne q 3 4 1 (by decide) (by decide) hq1)
            (apply_swap_left q 3 4 hq4))
      · rcases zmodTwo_eq_zero_or_one (q 5) with hq5 | hq5
        · exact twoPlaced_offNormal_of_perm (Equiv.swap 3 5) (by decide) (by decide) (by decide)
            (twoPlaced_offNormal_typeThree_aux
              (apply_swap_of_ne p 3 5 0 (by decide) (by decide) hp0)
              (apply_swap_of_ne p 3 5 2 (by decide) (by decide) hp2)
              (apply_swap_of_ne q 3 5 0 (by decide) (by decide) hq0)
              (apply_swap_of_ne q 3 5 2 (by decide) (by decide) hq2)
              (apply_swap_of_ne q 3 5 1 (by decide) (by decide) hq1)
              (apply_swap_left q 3 5 hq5))
        · rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
          · rcases zmodTwo_eq_zero_or_one (p 4) with hp4 | hp4
            · rcases zmodTwo_eq_zero_or_one (p 5) with hp5 | hp5
              · rcases zmodTwo_eq_zero_or_one (p 1) with hp1 | hp1
                · refine absurd (funext fun t => ?_) (hp 2)
                  fin_cases t <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
                · have ep : p = ![0, 1, 1, 0, 0, 0] := by
                    funext t
                    fin_cases t <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
                  have eq : q = ![1, 0, 1, 1, 1, 1] := by
                    funext t
                    fin_cases t <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
                  rw [ep, eq]
                  exact twoPlaced_offNormal_gapTwo
              · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
                  (twoPlaced_leaf_one_zero 0 1 2 3 5 (by decide)
                    (by rw [hq0, hq2]) (by rw [hq3])
                    (by rw [hp2, hp5]) (by rw [hp0, hp5]; decide))
            · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
                (twoPlaced_leaf_one_zero 0 1 2 3 4 (by decide)
                  (by rw [hq0, hq2]) (by rw [hq3])
                  (by rw [hp2, hp4]) (by rw [hp0, hp4]; decide))
          · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
              (twoPlaced_leaf_one_zero 0 1 2 4 3 (by decide)
                (by rw [hq0, hq2]) (by rw [hq4])
                (by rw [hp2, hp3]) (by rw [hp0, hp3]; decide))
  · rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
        (twoPlaced_leaf_allOnesPair_one_one_two 0 1 2 3 (by decide)
          (by rw [hq2, hq1]) (by rw [hq0])
          (by rw [hp3, hp0]) (by rw [hp0, hp2]; decide))
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
        (twoPlaced_leaf_two_zero 0 1 2 3 (by decide)
          (by rw [hq2, hq1]) (by rw [hq0])
          (by rw [hp3, hp2]) (by rw [hp0, hp2]; decide))

/-- The first pattern of two labels at the places with `v_2 = 0`. -/
theorem twoPlaced_bothNormal_typeOne_aux {p q : Fin 6 → ZMod 2} (hp0 : p 0 = 1) (hp1 : p 1 = 0)
    (hq0 : q 0 = 0) (hq1 : q 1 = 1) (hp2 : p 2 = 0) (hp : ∀ t, p ≠ Pi.single t 1) :
    TwoPlaced ![none, some 0, some 1] 0 1 p q := by
  rcases zmodTwo_eq_zero_or_one (q 3) with hq3 | hq3
  · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
      (twoPlaced_leaf_doubleOnes_one_one 0 1 2 3 (by decide)
        (by rw [hp1, hp2]) (by rw [hp0])
        (by rw [hq3, hq0]) (by rw [hq0, hq1]; decide))
  · rcases zmodTwo_eq_zero_or_one (q 4) with hq4 | hq4
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
        (twoPlaced_leaf_doubleOnes_one_one 0 1 2 4 (by decide)
          (by rw [hp1, hp2]) (by rw [hp0])
          (by rw [hq4, hq0]) (by rw [hq0, hq1]; decide))
    · rcases zmodTwo_eq_zero_or_one (q 5) with hq5 | hq5
      · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
          (twoPlaced_leaf_doubleOnes_one_one 0 1 2 5 (by decide)
            (by rw [hp1, hp2]) (by rw [hp0])
            (by rw [hq5, hq0]) (by rw [hq0, hq1]; decide))
      · rcases zmodTwo_eq_zero_or_one (q 2) with hq2 | hq2
        · rcases zmodTwo_eq_zero_or_one (p 4) with hp4 | hp4
          · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
              (twoPlaced_leaf_doubleOnes_one_one 0 1 4 2 (by decide)
                (by rw [hp1, hp4]) (by rw [hp0])
                (by rw [hq2, hq0]) (by rw [hq0, hq1]; decide))
          · rcases zmodTwo_eq_zero_or_one (p 5) with hp5 | hp5
            · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                (twoPlaced_leaf_doubleOnes_one_one 0 1 5 2 (by decide)
                  (by rw [hp1, hp5]) (by rw [hp0])
                  (by rw [hq2, hq0]) (by rw [hq0, hq1]; decide))
            · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                (twoPlaced_leaf_allOnesPair_cycle 0 1 4 5 2 3 (by decide)
                  (by rw [hp5, hp4]) (by rw [hp1, hp4]; decide)
                  (by rw [hq2, hq0]) (by rw [hq0, hq3]; decide))
        · rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
          · rcases zmodTwo_eq_zero_or_one (p 4) with hp4 | hp4
            · rcases zmodTwo_eq_zero_or_one (p 5) with hp5 | hp5
              · refine absurd (funext fun t => ?_) (hp 0)
                fin_cases t <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
              · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
                  (twoPlaced_leaf_allOnesPair_cycle 1 0 3 4 2 5 (by decide)
                    (by rw [hq4, hq3]) (by rw [hq0, hq3]; decide)
                    (by rw [hp2, hp1]) (by rw [hp1, hp5]; decide))
            · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
                (twoPlaced_leaf_allOnesPair_cycle 1 0 3 5 2 4 (by decide)
                  (by rw [hq5, hq3]) (by rw [hq0, hq3]; decide)
                  (by rw [hp2, hp1]) (by rw [hp1, hp4]; decide))
          · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
              (twoPlaced_leaf_allOnesPair_cycle 1 0 4 5 2 3 (by decide)
                (by rw [hq5, hq4]) (by rw [hq0, hq4]; decide)
                (by rw [hp2, hp1]) (by rw [hp1, hp3]; decide))

/-- **Two labels at the places, first pattern**: `v_0 = 1, v_1 = 0, v'_0 = 0, v'_1 = 1`. -/
theorem twoPlaced_bothNormal_typeOne {p q : Fin 6 → ZMod 2} (hp0 : p 0 = 1) (hp1 : p 1 = 0)
    (hq0 : q 0 = 0) (hq1 : q 1 = 1) (hp : ∀ t, p ≠ Pi.single t 1)
    (hq : ∀ t, q ≠ Pi.single t 1) : TwoPlaced ![none, some 0, some 1] 0 1 p q := by
  rcases zmodTwo_eq_zero_or_one (p 2) with hp2 | hp2
  · exact twoPlaced_bothNormal_typeOne_aux hp0 hp1 hq0 hq1 hp2 hp
  · rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
    · exact twoPlaced_bothNormal_of_perm (Equiv.swap 2 3) (by decide) (by decide)
        (twoPlaced_bothNormal_typeOne_aux
          (apply_swap_of_ne p 2 3 0 (by decide) (by decide) hp0)
          (apply_swap_of_ne p 2 3 1 (by decide) (by decide) hp1)
          (apply_swap_of_ne q 2 3 0 (by decide) (by decide) hq0)
          (apply_swap_of_ne q 2 3 1 (by decide) (by decide) hq1)
          (apply_swap_left p 2 3 hp3)
          (perm_comp_ne_single (Equiv.swap 2 3) hp))
    · rcases zmodTwo_eq_zero_or_one (p 4) with hp4 | hp4
      · exact twoPlaced_bothNormal_of_perm (Equiv.swap 2 4) (by decide) (by decide)
          (twoPlaced_bothNormal_typeOne_aux
            (apply_swap_of_ne p 2 4 0 (by decide) (by decide) hp0)
            (apply_swap_of_ne p 2 4 1 (by decide) (by decide) hp1)
            (apply_swap_of_ne q 2 4 0 (by decide) (by decide) hq0)
            (apply_swap_of_ne q 2 4 1 (by decide) (by decide) hq1)
            (apply_swap_left p 2 4 hp4)
            (perm_comp_ne_single (Equiv.swap 2 4) hp))
      · rcases zmodTwo_eq_zero_or_one (p 5) with hp5 | hp5
        · exact twoPlaced_bothNormal_of_perm (Equiv.swap 2 5) (by decide) (by decide)
            (twoPlaced_bothNormal_typeOne_aux
              (apply_swap_of_ne p 2 5 0 (by decide) (by decide) hp0)
              (apply_swap_of_ne p 2 5 1 (by decide) (by decide) hp1)
              (apply_swap_of_ne q 2 5 0 (by decide) (by decide) hq0)
              (apply_swap_of_ne q 2 5 1 (by decide) (by decide) hq1)
              (apply_swap_left p 2 5 hp5)
              (perm_comp_ne_single (Equiv.swap 2 5) hp))
        · rcases zmodTwo_eq_zero_or_one (q 2) with hq2 | hq2
          · rcases zmodTwo_eq_zero_or_one (q 3) with hq3 | hq3
            · rcases zmodTwo_eq_zero_or_one (q 4) with hq4 | hq4
              · rcases zmodTwo_eq_zero_or_one (q 5) with hq5 | hq5
                · refine absurd (funext fun t => ?_) (hq 1)
                  fin_cases t <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
                · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                    (twoPlaced_leaf_allOnesPair_cycle 0 1 3 4 2 5 (by decide)
                      (by rw [hp4, hp3]) (by rw [hp1, hp3]; decide)
                      (by rw [hq2, hq0]) (by rw [hq0, hq5]; decide))
              · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                  (twoPlaced_leaf_allOnesPair_cycle 0 1 3 5 2 4 (by decide)
                    (by rw [hp5, hp3]) (by rw [hp1, hp3]; decide)
                    (by rw [hq2, hq0]) (by rw [hq0, hq4]; decide))
            · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                (twoPlaced_leaf_allOnesPair_cycle 0 1 4 5 2 3 (by decide)
                  (by rw [hp5, hp4]) (by rw [hp1, hp4]; decide)
                  (by rw [hq2, hq0]) (by rw [hq0, hq3]; decide))
          · rcases zmodTwo_eq_zero_or_one (q 3) with hq3 | hq3
            · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                (twoPlaced_leaf_allOnesPair_cycle 0 1 4 5 3 2 (by decide)
                  (by rw [hp5, hp4]) (by rw [hp1, hp4]; decide)
                  (by rw [hq3, hq0]) (by rw [hq0, hq2]; decide))
            · rcases zmodTwo_eq_zero_or_one (q 4) with hq4 | hq4
              · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                  (twoPlaced_leaf_allOnesPair_cycle 0 1 3 5 4 2 (by decide)
                    (by rw [hp5, hp3]) (by rw [hp1, hp3]; decide)
                    (by rw [hq4, hq0]) (by rw [hq0, hq2]; decide))
              · rcases zmodTwo_eq_zero_or_one (q 5) with hq5 | hq5
                · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
                    (twoPlaced_leaf_allOnesPair_cycle 0 1 3 4 5 2 (by decide)
                      (by rw [hp4, hp3]) (by rw [hp1, hp3]; decide)
                      (by rw [hq5, hq0]) (by rw [hq0, hq2]; decide))
                · have ep : p = ![1, 0, 1, 1, 1, 1] := by
                    funext t
                    fin_cases t <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
                  have eq : q = ![0, 1, 1, 1, 1, 1] := by
                    funext t
                    fin_cases t <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
                  rw [ep, eq]
                  exact twoPlaced_labelPair

/-- **Two labels at the places, second pattern**: `v_0 = 1, v_1 = 0, v'_0 = v'_1 = 1`. -/
theorem twoPlaced_bothNormal_typeTwo {p q : Fin 6 → ZMod 2} (hp0 : p 0 = 1) (hp1 : p 1 = 0)
    (hq0 : q 0 = 1) (hq1 : q 1 = 1) : TwoPlaced ![none, some 0, some 1] 0 1 p q := by
  rcases zmodTwo_eq_zero_or_one (q 2) with hq2 | hq2
  · rcases zmodTwo_eq_zero_or_one (q 3) with hq3 | hq3
    · rcases zmodTwo_eq_zero_or_one (q 4) with hq4 | hq4
      · rcases zmodTwo_eq_zero_or_one (q 5) with hq5 | hq5
        · rcases zmodTwo_eq_zero_or_one (p 2) with hp2 | hp2
          · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
              (twoPlaced_leaf_allOnesPair_zero_zero_one 1 0 3 4 2 (by decide)
                (by rw [hq4, hq3]) (by rw [hq1, hq3]; decide)
                (by rw [hp1]) (by rw [hp0, hp2]; decide))
          · rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
            · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
                (twoPlaced_leaf_allOnesPair_zero_zero_one 1 0 2 4 3 (by decide)
                  (by rw [hq4, hq2]) (by rw [hq1, hq2]; decide)
                  (by rw [hp1]) (by rw [hp0, hp3]; decide))
            · rcases zmodTwo_eq_zero_or_one (p 4) with hp4 | hp4
              · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
                  (twoPlaced_leaf_allOnesPair_zero_zero_one 1 0 2 3 4 (by decide)
                    (by rw [hq3, hq2]) (by rw [hq1, hq2]; decide)
                    (by rw [hp1]) (by rw [hp0, hp4]; decide))
              · rcases zmodTwo_eq_zero_or_one (p 5) with hp5 | hp5
                · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
                    (twoPlaced_leaf_allOnesPair_zero_zero_one 1 0 2 3 5 (by decide)
                      (by rw [hq3, hq2]) (by rw [hq1, hq2]; decide)
                      (by rw [hp1]) (by rw [hp0, hp5]; decide))
                · have ep : p = ![1, 0, 1, 1, 1, 1] := by
                    funext t
                    fin_cases t <;> simp [hp0, hp1, hp2, hp3, hp4, hp5]
                  have eq : q = ![1, 1, 0, 0, 0, 0] := by
                    funext t
                    fin_cases t <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
                  rw [ep, eq]
                  exact twoPlaced_labelPair_exchange
        · rcases zmodTwo_eq_zero_or_one (p 2) with hp2 | hp2
          · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
              (twoPlaced_leaf_allOnesPair_one_zero_one 0 1 2 5 (by decide)
                (by rw [hp2, hp1]) (by rw [hp0, hp1]; decide)
                (by rw [hq5, hq0]) (by rw [hq1]))
          · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
              (twoPlaced_leaf_doubleOnes_one_one 0 1 5 2 (by decide)
                (by rw [hq1, hq5]) (by rw [hq0])
                (by rw [hp2, hp0]) (by rw [hp0, hp1]; decide))
      · rcases zmodTwo_eq_zero_or_one (p 2) with hp2 | hp2
        · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
            (twoPlaced_leaf_allOnesPair_one_zero_one 0 1 2 4 (by decide)
              (by rw [hp2, hp1]) (by rw [hp0, hp1]; decide)
              (by rw [hq4, hq0]) (by rw [hq1]))
        · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
            (twoPlaced_leaf_doubleOnes_one_one 0 1 4 2 (by decide)
              (by rw [hq1, hq4]) (by rw [hq0])
              (by rw [hp2, hp0]) (by rw [hp0, hp1]; decide))
    · rcases zmodTwo_eq_zero_or_one (p 2) with hp2 | hp2
      · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
          (twoPlaced_leaf_allOnesPair_one_zero_one 0 1 2 3 (by decide)
            (by rw [hp2, hp1]) (by rw [hp0, hp1]; decide)
            (by rw [hq3, hq0]) (by rw [hq1]))
      · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
          (twoPlaced_leaf_doubleOnes_one_one 0 1 3 2 (by decide)
            (by rw [hq1, hq3]) (by rw [hq0])
            (by rw [hp2, hp0]) (by rw [hp0, hp1]; decide))
  · rcases zmodTwo_eq_zero_or_one (p 3) with hp3 | hp3
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inl ⟨rfl, rfl⟩)
        (twoPlaced_leaf_allOnesPair_one_zero_one 0 1 3 2 (by decide)
          (by rw [hp3, hp1]) (by rw [hp0, hp1]; decide)
          (by rw [hq2, hq0]) (by rw [hq1]))
    · exact twoPlaced_of_pair (by decide) (by decide) (by decide) (.inr ⟨rfl, rfl⟩)
        (twoPlaced_leaf_doubleOnes_one_one 0 1 2 3 (by decide)
          (by rw [hq1, hq2]) (by rw [hq0])
          (by rw [hp3, hp0]) (by rw [hp0, hp1]; decide))

/-! ### The normal forms -/

/-- **One label among the places, normal form**: labels `(none, 0, 1)`, places `0, 2`, the basis
condition and `v, v'` no coordinate vectors; the six patterns of the basis condition fold to three
by the exchange of `v, v'` (decide site: the six patterns). -/
theorem twoPlaced_offNormal {p q : Fin 6 → ZMod 2} (hdet : p 0 * q 2 + p 2 * q 0 = 1)
    (hp : ∀ t, p ≠ Pi.single t 1) (hq : ∀ t, q ≠ Pi.single t 1) :
    TwoPlaced ![none, some 0, some 1] 0 2 p q := by
  have flip : TwoPlaced ![none, some 0, some 1] 0 2 q p → TwoPlaced ![none, some 0, some 1] 0 2 p q
      := fun h =>
    twoPlaced_comm (by decide) (twoPlaced_swap (by decide) h)
  rcases zmodTwo_det_cases _ _ _ _ hdet with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact twoPlaced_offNormal_typeOne h1 h2 h3 h4
  · exact flip (twoPlaced_offNormal_typeOne h3 h4 h1 h2)
  · exact twoPlaced_offNormal_typeTwo h1 h2 h3 h4 hp
  · exact flip (twoPlaced_offNormal_typeThree h3 h4 h1 h2 hq)
  · exact flip (twoPlaced_offNormal_typeTwo h3 h4 h1 h2 hq)
  · exact twoPlaced_offNormal_typeThree h1 h2 h3 h4 hp

/-- **Two labels at the places, normal form**: labels `(none, 0, 1)`, places `0, 1`, the basis
condition and `v, v'` no coordinate vectors; the six patterns fold to two by the exchange of
`v, v'` and the mirror `0 ↔ 1` (decide site: the six patterns). -/
theorem twoPlaced_bothNormal {p q : Fin 6 → ZMod 2} (hdet : p 0 * q 1 + p 1 * q 0 = 1)
    (hp : ∀ t, p ≠ Pi.single t 1) (hq : ∀ t, q ≠ Pi.single t 1) :
    TwoPlaced ![none, some 0, some 1] 0 1 p q := by
  have flip : TwoPlaced ![none, some 0, some 1] 0 1 q p → TwoPlaced ![none, some 0, some 1] 0 1 p q
      := fun h =>
    twoPlaced_comm (by decide) (twoPlaced_swap (by decide) h)
  rcases zmodTwo_det_cases _ _ _ _ hdet with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact twoPlaced_bothNormal_typeOne h1 h2 h3 h4 hp hq
  · exact flip (twoPlaced_bothNormal_typeOne h3 h4 h1 h2 hq hp)
  · exact twoPlaced_bothNormal_typeTwo h1 h2 h3 h4
  · exact flip (twoPlaced_bothNormal_mirror (twoPlaced_bothNormal_typeTwo
      (apply_swap_left q 0 1 h4) (apply_swap_right q 0 1 h3) (apply_swap_left p 0 1 h2)
      (apply_swap_right p 0 1 h1)))
  · exact flip (twoPlaced_bothNormal_typeTwo h3 h4 h1 h2)
  · exact twoPlaced_bothNormal_mirror (twoPlaced_bothNormal_typeTwo
      (apply_swap_left p 0 1 h2) (apply_swap_right p 0 1 h1) (apply_swap_left q 0 1 h4)
      (apply_swap_right q 0 1 h3))

/-! ### The class -/

/-- **A label at the first place**: labels `(none, s, y)`, places `s ≠ s'`, the basis condition
and `v, v'` no coordinate vectors. -/
theorem twoPlaced_label_first {s y s' : Fin 6} (hsy : s ≠ y) (hs : s ≠ s')
    {v v' : Fin 6 → ZMod 2} (hdet : v s * v' s' + v s' * v' s = 1)
    (hv : ∀ t, v ≠ Pi.single t 1) (hv' : ∀ t, v' ≠ Pi.single t 1) :
    TwoPlaced ![none, some s, some y] s s' v v' := by
  by_cases hy : s' = y
  · subst hy
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (![0, 1] : Fin 2 → Fin 6) ![s, s']
      (by decide) (vecTwo_injective hs)
    have e0 : π 0 = s := hπ 0
    have e1 : π 1 = s' := hπ 1
    refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_) e0 e1
      (twoPlaced_bothNormal ?_ (perm_comp_ne_single π hv) (perm_comp_ne_single π hv'))
    · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]
    · simp only [e0, e1]
      exact hdet
  · obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair (![0, 1, 2] : Fin 3 → Fin 6)
      ![s, y, s'] (by decide) (vecThree_injective hsy hs (Ne.symm hy))
    have e0 : π 0 = s := hπ 0
    have e1 : π 1 = y := hπ 1
    have e2 : π 2 = s' := hπ 2
    refine twoPlaced_map π (b := ![none, some 0, some 1]) (fun m => ?_) e0 e2
      (twoPlaced_offNormal ?_ (perm_comp_ne_single π hv) (perm_comp_ne_single π hv'))
    · rcases fin_three_cases m with rfl | rfl | rfl <;> simp [e0, e1]
    · simp only [e0, e2]
      exact hdet

/-- **Every double replacement with a label at the first place is placed**: injective labels with
`none` among them, `s` a label, places `s ≠ s'`, the basis condition `v_s v'_s' + v_s' v'_s = 1`
and `v, v'` no coordinate vectors. -/
theorem twoPlaced_of_label_place (b : Fin 3 → Option (Fin 6)) (hb : Function.Injective b)
    (hN : ∃ m, b m = none) {s s' : Fin 6} (hs : s ≠ s') (hsb : ∃ m, b m = some s)
    {v v' : Fin 6 → ZMod 2} (hdet : v s * v' s' + v s' * v' s = 1)
    (hv : ∀ t, v ≠ Pi.single t 1) (hv' : ∀ t, v' ≠ Pi.single t 1) : TwoPlaced b s s' v v' := by
  have hP : ∀ x y : Fin 6, x ≠ y → (x = s ∨ y = s) →
      TwoPlaced ![none, some x, some y] s s' v v' := by
    intro x y hxy hxs
    rcases hxs with hx | hy
    · rw [hx] at hxy ⊢
      exact twoPlaced_label_first hxy hs hdet hv hv'
    · rw [hy] at hxy ⊢
      exact twoPlaced_swap_labels x s (twoPlaced_label_first (Ne.symm hxy) hs hdet hv hv')
  obtain ⟨m, hm⟩ := hN
  obtain ⟨m1, hm1⟩ := hsb
  have hQ : ∀ m2 m3 : Fin 3, ∀ x y : Fin 6, b m2 = some x → b m3 = some y → m2 ≠ m3 →
      (m1 = m2 ∨ m1 = m3) → TwoPlaced ![none, some x, some y] s s' v v' := by
    intro m2 m3 x y hx hy h23 h1
    refine hP x y (fun e => h23 (hb (by rw [hx, hy, e]))) ?_
    rcases h1 with rfl | rfl
    · exact Or.inl (Option.some_injective _ (hx.symm.trans hm1))
    · exact Or.inr (Option.some_injective _ (hy.symm.trans hm1))
  have hne : ∀ m', m' ≠ m → ∃ x, b m' = some x := fun m' hm' =>
    Option.ne_none_iff_exists'.1 fun e => hm' (hb (e.trans hm.symm))
  rcases fin_three_cases m with rfl | rfl | rfl
  · obtain ⟨x, hx⟩ := hne 1 (by decide)
    obtain ⟨y, hy⟩ := hne 2 (by decide)
    have hb' : b = ![none, some x, some y] := by
      funext m'
      rcases fin_three_cases m' with rfl | rfl | rfl <;> simp [hm, hx, hy]
    have h1 : m1 = 1 ∨ m1 = 2 := by
      rcases fin_three_cases m1 with rfl | rfl | rfl
      · simp [hm] at hm1
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [hb']
    exact hQ 1 2 x y hx hy (by decide) h1
  · obtain ⟨x, hx⟩ := hne 0 (by decide)
    obtain ⟨y, hy⟩ := hne 2 (by decide)
    have hb' : b = ![some x, none, some y] := by
      funext m'
      rcases fin_three_cases m' with rfl | rfl | rfl <;> simp [hm, hx, hy]
    have h1 : m1 = 0 ∨ m1 = 2 := by
      rcases fin_three_cases m1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · simp [hm] at hm1
      · exact Or.inr rfl
    rw [hb']
    exact twoPlaced_of_rows (Equiv.swap 1 2) (fun i => by fin_cases i <;> rfl)
      (hQ 0 2 x y hx hy (by decide) h1)
  · obtain ⟨x, hx⟩ := hne 0 (by decide)
    obtain ⟨y, hy⟩ := hne 1 (by decide)
    have hb' : b = ![some x, some y, none] := by
      funext m'
      rcases fin_three_cases m' with rfl | rfl | rfl <;> simp [hm, hx, hy]
    have h1 : m1 = 0 ∨ m1 = 1 := by
      rcases fin_three_cases m1 with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [hm] at hm1
    rw [hb']
    exact twoPlaced_of_rows (Equiv.swap 1 2 * Equiv.swap 1 3) (fun i => by fin_cases i <;> rfl)
      (hQ 0 1 x y hx hy (by decide) h1)

/-- **Every double replacement with a label among the places is placed**. -/
theorem twoPlaced_of_label_among_places (b : Fin 3 → Option (Fin 6))
    (hb : Function.Injective b) (hN : ∃ m, b m = none) {s s' : Fin 6} (hs : s ≠ s')
    (hsb : ∃ m, b m = some s ∨ b m = some s') {v v' : Fin 6 → ZMod 2}
    (hdet : v s * v' s' + v s' * v' s = 1) (hv : ∀ t, v ≠ Pi.single t 1)
    (hv' : ∀ t, v' ≠ Pi.single t 1) : TwoPlaced b s s' v v' := by
  obtain ⟨m, hm | hm⟩ := hsb
  · exact twoPlaced_of_label_place b hb hN hs ⟨m, hm⟩ hdet hv hv'
  · refine twoPlaced_comm hs (twoPlaced_of_label_place b hb hN (Ne.symm hs) ⟨m, hm⟩ ?_ hv' hv)
    rw [mul_comm (v' s'), mul_comm (v' s)]
    exact hdet

/-- **Every double replacement beside `e` is placed**: injective labels with `none` among them,
places `s ≠ s'`, the basis condition and `v, v'` no coordinate vectors; the places meet the labels
or avoid them. -/
theorem twoPlaced_of_injective_labels (b : Fin 3 → Option (Fin 6)) (hb : Function.Injective b)
    (hN : ∃ m, b m = none) {s s' : Fin 6} (hs : s ≠ s') {v v' : Fin 6 → ZMod 2}
    (hdet : v s * v' s' + v s' * v' s = 1) (hv : ∀ t, v ≠ Pi.single t 1)
    (hv' : ∀ t, v' ≠ Pi.single t 1) : TwoPlaced b s s' v v' := by
  by_cases h : ∃ m, b m = some s ∨ b m = some s'
  · exact twoPlaced_of_label_among_places b hb hN hs h hdet hv hv'
  · simp only [not_exists, not_or] at h
    exact twoPlaced_of_labels_off b hb hN hs (fun m => (h m).1) (fun m => (h m).2) hdet hv hv'

/-- The frames of the class: `twoReplacedFrame b s s' v v'` with injective labels containing
`none`, places `s ≠ s'` of which one is a label, the basis condition and `v, v'` no coordinate
vectors. -/
def LabelPlaceFrame (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2) : Prop :=
  ∃ (b : Fin 3 → Option (Fin 6)) (s s' : Fin 6) (v v' : Fin 6 → ZMod 2),
    Function.Injective b ∧ (∃ m, b m = none) ∧ s ≠ s' ∧ (∃ m, b m = some s ∨ b m = some s') ∧
      v s * v' s' + v s' * v' s = 1 ∧ (∀ t, v ≠ Pi.single t 1) ∧ (∀ t, v' ≠ Pi.single t 1) ∧
        A = twoReplacedFrame b s s' v v'

theorem exists_columnNormal_of_labelPlaceFrame {A : Fin 5 → Fin 6 → Fin 6 → ZMod 2}
    (hA : LabelPlaceFrame A) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨b, s, s', v, v', hb, hN, hs, hsb, hdet, hv, hv', rfl⟩ := hA
  exact twoPlaced_of_label_among_places b hb hN hs hsb hdet hv hv'

/-- **`R2' 5` outside both classes**: it holds exactly when every frame of the
remainder after the chain law that is a frame of neither class is placed. -/
theorem r2'_five_iff_not_labelsOff_not_labelPlace :
    R2' 5 ↔ ∀ A : Fin 5 → Fin 6 → Fin 6 → ZMod 2, ChainRemainderSix A → ¬ LabelsOffFrame A →
      ¬ LabelPlaceFrame A →
        ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  rw [r2'_five_iff_not_labelsOffFrame]
  constructor
  · intro h A hA hB _
    exact h A hA hB
  · intro h A hA hB
    by_cases hc : LabelPlaceFrame A
    · exact exists_columnNormal_of_labelPlaceFrame hc
    · exact h A hA hB hc

/-- The fixed member `twoReplacedFrame (some 0, none, some 1) 0 3 (e_0 + e_2) (e_3 + e_5)` of the
remainder is a frame of the class (decide sites: its labels, places and vectors). -/
theorem labelPlaceFrame_twoReplacedFixedFrame : LabelPlaceFrame twoReplacedFixedFrame :=
  ⟨![some 0, none, some 1], 0, 3, Pi.single 0 1 + Pi.single 2 1, Pi.single 3 1 + Pi.single 5 1,
    by decide, ⟨1, rfl⟩, by decide, ⟨0, Or.inl rfl⟩, by decide, by decide, by decide, rfl⟩

end RotaBinary
