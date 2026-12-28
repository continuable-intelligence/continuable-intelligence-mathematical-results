import RotaBinary.DoubleZeroGraph

/-!
# One changed coordinate vector: a chain for `(e, e, J - I, T)`

Let rows `0, 1` of a frame of five bases of `𝔽₂⁶` be the coordinate basis, row `2` the
complement basis `J + e_t` and row `3` the coordinate basis with `e_0` replaced by
`e_0 + e_1` (`transvectionRow`). Then the four rows form a chain at row `4`, whatever basis
row `4` is (`twoWindow_complementBasis_transvectionRow`,
`codimTwoChain_twoWindowFrame_transvection`): the forms are the rows
`{2, 5}, {0, 1, 2}, {0, 1}, {0, 3}, {3, 4}, {4, 5}` of `transvectionForm`; the 2-factor of the
coordinate vectors is `(3, 5, 4, 1, 2, 0)`, `(4, 3, 2, 5, 0, 1)`, the complement basis is matched
by `(0, 2, 4, 5, 1, 3)` and the changed basis by `(0, 4, 5, 2, 1, 3)`, with `e_0 + e_1` in
window `0` (`transvectionMatching`). Off window `0` each window holds three coordinate vectors
and one complement vector of weight five.

So the frame `(e, e, J - I, T, T)`, a member of the remainder of `R2' 5`, lies
outside the remainder after the chain law and is placed
(`transvectionWindowFrame_mem_remainder_placed`), and so does every frame whose rows other than
one are, after one change of coordinates, orders and a renumbering of the rows, a basis `b`
twice, the basis `(∑ b) + b_t` and `b` with one vector `b_s` replaced by `b_s + b_r`
(`not_chainRemainderSix_of_transvection_rows`).

## decide sites

`transvectionForm_mul_inv_apply` (one product of two fixed matrices), `transvectionMatching_ne`,
`transvectionMatching_kernel` and `transvectionLeftInverse_spec` (the fixed companions against
the fixed forms and the six fixed left inverses).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The forms of the chain: rows `{2, 5}, {0, 1, 2}, {0, 1}, {0, 3}, {3, 4}, {4, 5}`. -/
def transvectionForm : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 0, 1, 0, 0, 1], ![1, 1, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 0],
    ![1, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 0, 1, 1]]

/-- The inverse of the forms. -/
def transvectionFormInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 1, 1, 1, 1], ![1, 1, 0, 1, 1, 1], ![0, 1, 1, 0, 0, 0],
    ![1, 1, 1, 0, 1, 1], ![1, 1, 1, 0, 0, 1], ![1, 1, 1, 0, 0, 0]]

/-- The forms times their inverse is the identity, entry by entry (decide site). -/
theorem transvectionForm_mul_inv_apply : ∀ i j : Fin 6,
    (transvectionForm * transvectionFormInv) i j = if i = j then 1 else 0 := by
  decide

theorem transvectionForm_mul_inv : transvectionForm * transvectionFormInv = 1 :=
  Matrix.ext fun i j => by
    rw [Matrix.one_apply]
    exact transvectionForm_mul_inv_apply i j

theorem transvectionForm_det : transvectionForm.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse transvectionForm_mul_inv

/-- The four matchings: `0, 1` the 2-factor of the coordinate vectors, `2` the complement basis,
`3` the transvection row; the matching `j` puts the vector `transvectionMatching j c` into the
window `c`. -/
def transvectionMatching (j : Fin 4) : Equiv.Perm (Fin 6) where
  toFun c := (![![3, 5, 4, 1, 2, 0], ![4, 3, 2, 5, 0, 1], ![0, 2, 4, 5, 1, 3],
    ![0, 4, 5, 2, 1, 3]] : Fin 4 → Fin 6 → Fin 6) j c
  invFun t := (![![5, 3, 4, 0, 2, 1], ![4, 5, 2, 1, 0, 3], ![0, 4, 1, 5, 2, 3],
    ![0, 4, 3, 5, 1, 2]] : Fin 4 → Fin 6 → Fin 6) j t
  left_inv c := by fin_cases j <;> fin_cases c <;> rfl
  right_inv t := by fin_cases j <;> fin_cases t <;> rfl

/-- The 2-factor: the two coordinate matchings differ in every window (decide site). -/
theorem transvectionMatching_ne : ∀ c, transvectionMatching 0 c ≠ transvectionMatching 1 c := by
  decide

/-- Every matched vector lies in the double-zero graph of the forms (decide site). -/
theorem transvectionMatching_kernel : ∀ c : Fin 6,
    doubleZero transvectionForm (fun t => Pi.single t 1) (transvectionMatching 0 c) c ∧
      doubleZero transvectionForm (fun t => Pi.single t 1) (transvectionMatching 1 c) c ∧
      doubleZero transvectionForm complementBasis (transvectionMatching 2 c) c ∧
      doubleZero transvectionForm transvectionRow (transvectionMatching 3 c) c := by
  unfold doubleZero
  decide

/-- The four companions of the window `c`. -/
def transvectionColumn (c : Fin 6) : Fin 4 → Fin 6 → ZMod 2 :=
  ![(Pi.single (transvectionMatching 0 c) 1 : Fin 6 → ZMod 2),
    Pi.single (transvectionMatching 1 c) 1, complementBasis (transvectionMatching 2 c),
    transvectionRow (transvectionMatching 3 c)]

/-- A left inverse of the companions of the window `c`. -/
def transvectionLeftInverse (c : Fin 6) : Matrix (Fin 4) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 0, 1, 1, 0, 0], ![0, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, 1], ![0, 1, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0]],
    ![![0, 0, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1]],
    ![![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0], ![0, 0, 1, 1, 0, 0]],
    ![![0, 0, 1, 1, 0, 0], ![1, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0]],
    ![![1, 0, 1, 0, 0, 0], ![0, 1, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0]]] :
    Fin 6 → Fin 4 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off the companions of the window `c` (decide site). -/
theorem transvectionLeftInverse_spec : ∀ (c : Fin 6) (j i : Fin 4),
    (transvectionLeftInverse c *ᵥ transvectionColumn c j) i = if j = i then 1 else 0 := by
  decide

theorem transvectionColumn_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) (transvectionColumn c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 4) (Fin 4) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (transvectionLeftInverse c)) ?_
  convert hstd using 1
  funext j i
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact transvectionLeftInverse_spec c j i

/-- **Window form holds for the complement basis and the transvection row.** -/
theorem twoWindow_complementBasis_transvectionRow : TwoWindow complementBasis transvectionRow :=
  ⟨transvectionForm, transvectionMatching 0, transvectionMatching 1, transvectionMatching 2,
    transvectionMatching 3, transvectionForm_det, transvectionMatching_ne,
    fun c => ⟨(transvectionMatching_kernel c).1, (transvectionMatching_kernel c).2.1⟩,
    fun c => (transvectionMatching_kernel c).2.2.1, fun c => (transvectionMatching_kernel c).2.2.2,
    transvectionColumn_indep⟩

/-- **Two coordinate rows, the complement row and the transvection row form a chain** at row `4`,
for every row `4`. -/
theorem codimTwoChain_twoWindowFrame_transvection (B : Fin 6 → Fin 6 → ZMod 2) :
    CodimTwoChain (twoWindowFrame complementBasis transvectionRow B) 4 :=
  (codimTwoChain_twoWindowFrame_iff _ _ B).2 twoWindow_complementBasis_transvectionRow

/-- **The member `(e, e, J - I, T, T)` of the remainder is placed and lies outside the remainder
after the chain law.** -/
theorem transvectionWindowFrame_mem_remainder_placed :
    RemainderSix (twoWindowFrame complementBasis transvectionRow transvectionRow) ∧
      ¬ ChainRemainderSix (twoWindowFrame complementBasis transvectionRow transvectionRow) ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
        (columnNormal (twoWindowFrame complementBasis transvectionRow transvectionRow) σ) :=
  ⟨remainderSix_twoWindowFrame_transvection,
    fun h => h.2 4 (codimTwoChain_twoWindowFrame_transvection _),
    exists_columnNormal_of_codimTwoChain _ 4 (codimTwoChain_twoWindowFrame_transvection _)
      (remainderSix_twoWindowFrame_transvection.1 4)⟩

/-- **The class `(b, b, b^c, b with one vector changed)`**: if after one change of coordinates,
orders and a renumbering of the rows the rows other than `τ 4` are the coordinate basis twice,
the complement basis and the transvection row, then the frame has a chain at row `τ 4`. -/
theorem codimTwoChain_of_transvection_rows (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (τ : Equiv.Perm (Fin 5)) (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin 5 → Equiv.Perm (Fin 6))
    (h : ∀ i, i ≠ 4 → ∀ k,
      P *ᵥ A (τ i) (π i k) = twoWindowFrame complementBasis transvectionRow 0 i k) :
    CodimTwoChain A (τ 4) :=
  (codimTwoChain_iff_twoWindow A τ P hP π _ _ h).2 twoWindow_complementBasis_transvectionRow

theorem not_chainRemainderSix_of_transvection_rows (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (τ : Equiv.Perm (Fin 5)) (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin 5 → Equiv.Perm (Fin 6))
    (h : ∀ i, i ≠ 4 → ∀ k,
      P *ᵥ A (τ i) (π i k) = twoWindowFrame complementBasis transvectionRow 0 i k) :
    ¬ ChainRemainderSix A :=
  fun hA => hA.2 (τ 4) (codimTwoChain_of_transvection_rows A τ P hP π h)

end RotaBinary
