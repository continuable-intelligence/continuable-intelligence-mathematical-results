import RotaBinary.ChainRemainder
import RotaBinary.ComplementPairSupport
import RotaBinary.ComplementPairRemainder

/-!
# Two coordinate rows and two complement rows form a chain

Let rows `0, 1` of a frame of five bases of `𝔽₂⁶` be the coordinate basis and rows `2, 3` the
complement basis `J + e_t`. Then the four rows form a cyclic chain of codimension two at row `4`,
whatever basis row `4` is (`codimTwoChain_doubleComplementFrame`): the forms are the rows
`{0, 2, 4}, {0, 5}, {0, 3}, {1, 3, 5}, {1, 4}, {1, 2}` of `doubleComplementForm`, and the
placement is `doubleComplementPlacement`. With `s = Φ J` the form `φ c` has weight `2 + s c`;
the coordinate vectors of column `c` are the two columns of `Φ` vanishing on the rows `c, c + 1`,
the complement vectors the two columns equal to `s` there.

So every frame whose rows `0, 1` are one basis `b` and rows `2, 3` the basis
`(∑ b) + b_t`, in any orders and after any change of coordinates, has a chain at row `4`
(`codimTwoChain_of_doubleComplement`) and is placed. The frame with row `4` the coordinate basis
with `e_0` replaced by `e_0 + e_1` lies in the remainder of `R2' 5`
(`remainderSix_doubleComplementFrame_transvection`), and so outside the remainder after the chain
law.

## decide sites

`doubleComplementForm_mul_inv_apply` (one product of two fixed matrices),
`doubleComplementPlacement_kernel` and `doubleComplementLeftInverse_spec` (the fixed companions
against the fixed forms and the six fixed left inverses), `transvectionFrame_inverse_spec` (the
five fixed rows are involutions), `transvectionFrame_distinct` and `exists_two_classes_outside`
(the classes `{0, 1}, {2, 3}, {4}` of equal rows of the fixed frame).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- Rows `0, 1` the coordinate basis, rows `2, 3` the complement basis `J + e_t`, row `4` the
basis `B`. -/
def doubleComplementFrame (B : Fin 6 → Fin 6 → ZMod 2) (i : Fin 5) (t : Fin 6) :
    Fin 6 → ZMod 2 := fun s =>
  if (i : ℕ) < 2 then (if s = t then 1 else 0)
  else if (i : ℕ) < 4 then (if s = t then 0 else 1) else B t s

theorem doubleComplementFrame_of_ne (B B' : Fin 6 → Fin 6 → ZMod 2) {i : Fin 5} (hi : i ≠ 4) :
    doubleComplementFrame B i = doubleComplementFrame B' i := by
  have h4 : (i : ℕ) < 4 := by
    have hlt := i.isLt
    have hne : (i : ℕ) ≠ 4 := fun h => hi (Fin.ext h)
    omega
  funext t s
  simp only [doubleComplementFrame]
  split_ifs <;> rfl

theorem doubleComplementFrame_four (B : Fin 6 → Fin 6 → ZMod 2) :
    doubleComplementFrame B 4 = B := by
  funext t s
  rfl

theorem doubleComplementFrame_zero (B : Fin 6 → Fin 6 → ZMod 2) :
    doubleComplementFrame B 0 = fun t => Pi.single t 1 := by
  funext t s
  simp [doubleComplementFrame, Pi.single_apply]

theorem doubleComplementFrame_two (B : Fin 6 → Fin 6 → ZMod 2) :
    doubleComplementFrame B 2 = complementBasis := by
  funext t s
  simp [doubleComplementFrame, complementBasis]

/-- The forms of the chain: rows `{0, 2, 4}, {0, 5}, {0, 3}, {1, 3, 5}, {1, 4}, {1, 2}`. -/
def doubleComplementForm : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 1, 0, 1, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0],
    ![0, 1, 0, 1, 0, 1], ![0, 1, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0]]

/-- The inverse of the forms. -/
def doubleComplementFormInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 0, 0, 0, 1, 1], ![0, 1, 1, 1, 0, 0], ![0, 1, 1, 1, 0, 1],
    ![1, 0, 1, 0, 1, 1], ![0, 1, 1, 1, 1, 0], ![1, 1, 0, 0, 1, 1]]

/-- The forms times their inverse is the identity, entry by entry (decide site). -/
theorem doubleComplementForm_mul_inv_apply : ∀ i j : Fin 6,
    (doubleComplementForm * doubleComplementFormInv) i j = if i = j then 1 else 0 := by
  decide

theorem doubleComplementForm_mul_inv : doubleComplementForm * doubleComplementFormInv = 1 :=
  Matrix.ext fun i j => by
    rw [Matrix.one_apply]
    exact doubleComplementForm_mul_inv_apply i j

theorem doubleComplementForm_det : doubleComplementForm.det ≠ 0 :=
  Matrix.det_ne_zero_of_right_inverse doubleComplementForm_mul_inv

/-- The placement of the chain: row `i` puts its vector `σ i c` into column `c`. -/
def doubleComplementPlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![1, 4, 2, 0, 5, 3], ![3, 1, 4, 2, 0, 5], ![2, 1, 5, 3, 0, 4],
    ![4, 2, 1, 5, 3, 0], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![3, 0, 2, 5, 1, 4], ![4, 1, 3, 0, 2, 5], ![4, 1, 0, 3, 5, 2],
    ![5, 2, 1, 4, 0, 3], ![0, 1, 2, 3, 4, 5]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- Every companion vector of column `c` lies in the kernels of the forms `c` and `c + 1`
(decide site). -/
theorem doubleComplementPlacement_kernel : ∀ (c : Fin 6) (i : Fin 5), i ≠ 4 →
    (doubleComplementForm *ᵥ doubleComplementFrame 0 i (doubleComplementPlacement i c)) c = 0 ∧
    (doubleComplementForm *ᵥ doubleComplementFrame 0 i (doubleComplementPlacement i c)) (c + 1) =
      0 := by
  decide

/-- A left inverse of the companions of column `c`: row `i` reads the coefficient of the vector of
row `i`. -/
def doubleComplementLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![0, 1, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 1],
      ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 1], ![0, 1, 1, 0, 0, 1], ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 1],
      ![0, 0, 0, 0, 0, 0]],
    ![![1, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 1],
      ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 1], ![1, 0, 0, 1, 1, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 1, 0],
      ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 1, 1, 0, 0], ![0, 0, 1, 0, 0, 1], ![0, 0, 1, 0, 1, 0], ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 0]]] : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off the companions of column `c` (decide site). -/
theorem doubleComplementLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5), i ≠ 4 →
    (doubleComplementLeftInverse c *ᵥ doubleComplementFrame 0 i (doubleComplementPlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

theorem doubleComplementPlacement_column_indep (B : Fin 6 → Fin 6 → ZMod 2) (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i : {i : Fin 5 // i ≠ 4} =>
      doubleComplementFrame B i.1 (doubleComplementPlacement i.1 c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (doubleComplementLeftInverse c)) ?_
  have e : (⇑(Matrix.mulVecLin (doubleComplementLeftInverse c)) ∘
      fun i : {i : Fin 5 // i ≠ 4} =>
        doubleComplementFrame B i.1 (doubleComplementPlacement i.1 c)) =
      fun i : {i : Fin 5 // i ≠ 4} => (1 : Matrix (Fin 5) (Fin 5) (ZMod 2)) i.1 := by
    funext i j
    simp only [Function.comp_apply, Matrix.mulVecLin_apply]
    rw [doubleComplementFrame_of_ne B 0 i.2, Matrix.one_apply]
    exact doubleComplementLeftInverse_spec c i.1 j i.2
  rw [e]
  exact hstd.comp Subtype.val Subtype.val_injective

/-- **Two coordinate rows and two complement rows form a chain** at row `4`, for every row `4`. -/
theorem codimTwoChain_doubleComplementFrame (B : Fin 6 → Fin 6 → ZMod 2) :
    CodimTwoChain (doubleComplementFrame B) 4 :=
  ⟨doubleComplementForm, doubleComplementPlacement, doubleComplementForm_det,
    fun c i hi => by
      rw [doubleComplementFrame_of_ne B 0 hi]
      exact doubleComplementPlacement_kernel c i hi,
    doubleComplementPlacement_column_indep B⟩

/-- Reordering the vectors inside the rows keeps a chain. -/
theorem codimTwoChain_of_reindex {n : ℕ} (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (i0 : Fin n) (π : Fin n → Equiv.Perm (Fin (n + 1)))
    (h : CodimTwoChain (fun i k => A i (π i k)) i0) : CodimTwoChain A i0 := by
  obtain ⟨Φ, σ0, hΦ, hker, hind⟩ := h
  exact ⟨Φ, fun i => (σ0 i).trans (π i), hΦ, fun c i hi => hker c i hi, fun c => hind c⟩

/-- **Two pairs of rows `b, b, b^c, b^c` form a chain.** If after one invertible change of
coordinates and reorderings the rows `0, 1` are the coordinate basis and the rows `2, 3` the
complement basis, then the frame has a chain at row `4`. -/
theorem codimTwoChain_of_doubleComplement (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (P : Matrix (Fin 6) (Fin 6) (ZMod 2)) (hP : P.det ≠ 0) (π : Fin 5 → Equiv.Perm (Fin 6))
    (h : ∀ i, i ≠ 4 → ∀ k, P *ᵥ A i (π i k) = doubleComplementFrame 0 i k) :
    CodimTwoChain A 4 := by
  refine codimTwoChain_of_mulVec A 4 P hP
    (codimTwoChain_of_reindex (fun i k => P *ᵥ A i k) 4 π ?_)
  have e : (fun i k => (fun i k => P *ᵥ A i k) i (π i k)) =
      doubleComplementFrame fun k => P *ᵥ A 4 (π 4 k) := by
    funext i k
    by_cases hi : i = 4
    · subst hi
      rw [doubleComplementFrame_four]
    · rw [doubleComplementFrame_of_ne _ 0 hi, ← h i hi k]
  rw [e]
  exact codimTwoChain_doubleComplementFrame _

/-- Every frame with two coordinate rows, two complement rows and a basis in row `4` is
placed. -/
theorem exists_columnNormal_doubleComplementFrame (B : Fin 6 → Fin 6 → ZMod 2)
    (hB : LinearIndependent (ZMod 2) B) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
      LinearIndependent (ZMod 2) (columnNormal (doubleComplementFrame B) σ) :=
  exists_columnNormal_of_codimTwoChain _ 4 (codimTwoChain_doubleComplementFrame B)
    (by rw [doubleComplementFrame_four]; exact hB)

theorem not_chainRemainderSix_doubleComplementFrame (B : Fin 6 → Fin 6 → ZMod 2) :
    ¬ ChainRemainderSix (doubleComplementFrame B) :=
  fun h => h.2 4 (codimTwoChain_doubleComplementFrame B)

/-- The coordinate basis with `e_0` replaced by `e_0 + e_1`. -/
def transvectionRow (t : Fin 6) : Fin 6 → ZMod 2 := fun s =>
  if s = t then 1 else if t = 0 ∧ s = 1 then 1 else 0

/-- Every row of the frame with the transvection row is an involution: the matrix of its vectors
inverts it (decide site). -/
theorem transvectionFrame_inverse_spec : ∀ (i : Fin 5) (t s : Fin 6),
    (Matrix.of (fun s u => doubleComplementFrame transvectionRow i u s) *ᵥ
      doubleComplementFrame transvectionRow i t) s = if t = s then 1 else 0 := by
  decide

theorem transvectionFrame_indep (i : Fin 5) :
    LinearIndependent (ZMod 2) (doubleComplementFrame transvectionRow i) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 6) (Fin 6) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp
    (Matrix.mulVecLin (Matrix.of fun s u => doubleComplementFrame transvectionRow i u s)) ?_
  convert hstd using 1
  funext t s
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact transvectionFrame_inverse_spec i t s

/-- Rows of different classes `{0, 1}, {2, 3}, {4}` are different as sets (decide site). -/
theorem transvectionFrame_distinct : ∀ i j : Fin 5, (i : ℕ) / 2 ≠ (j : ℕ) / 2 →
    ∃ k, ∀ k', doubleComplementFrame transvectionRow i k ≠
      doubleComplementFrame transvectionRow j k' := by
  decide

/-- Outside two rows there are two rows of different classes (decide site). -/
theorem exists_two_classes_outside : ∀ a b : Fin 5, ∃ j1 j2 : Fin 5,
    a ≠ j1 ∧ b ≠ j1 ∧ a ≠ j2 ∧ b ≠ j2 ∧ (j1 : ℕ) / 2 ≠ (j2 : ℕ) / 2 := by
  decide

/-- **The frame with the transvection row lies in the remainder** of `R2' 5`:
independent rows, the complement pair at rows `0, 2` excludes a common three-space and a flag, and
no three rows are one basis. -/
theorem remainderSix_doubleComplementFrame_transvection :
    RemainderSix (doubleComplementFrame transvectionRow) := by
  refine ⟨transvectionFrame_indep,
    fun P hP π => not_blockTriangular_of_complementPair _ 0 2 (doubleComplementFrame_zero _)
      (doubleComplementFrame_two _) P hP π,
    fun e P hP π => not_graded_of_complementPair _ 0 2 (doubleComplementFrame_zero _)
      (doubleComplementFrame_two _) e P hP π, fun e b π h => ?_⟩
  obtain ⟨j1, j2, h1a, h1b, h2a, h2b, hc⟩ := exists_two_classes_outside (e 0) (e 1)
  exact false_of_rows_eq_of_ne_range _ (transvectionFrame_distinct j1 j2 hc) b π
    (h j1 (Fin.forall_fin_two.2 ⟨h1a, h1b⟩)) (h j2 (Fin.forall_fin_two.2 ⟨h2a, h2b⟩))

/-- **The member of the remainder with two pairs of rows is placed and lies outside the remainder
after the chain law.** -/
theorem transvectionFrame_mem_remainder_placed :
    RemainderSix (doubleComplementFrame transvectionRow) ∧
      ¬ ChainRemainderSix (doubleComplementFrame transvectionRow) ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6),
        LinearIndependent (ZMod 2) (columnNormal (doubleComplementFrame transvectionRow) σ) :=
  ⟨remainderSix_doubleComplementFrame_transvection,
    not_chainRemainderSix_doubleComplementFrame _,
    exists_columnNormal_doubleComplementFrame _ (transvectionFrame_indep 4)⟩

end RotaBinary
