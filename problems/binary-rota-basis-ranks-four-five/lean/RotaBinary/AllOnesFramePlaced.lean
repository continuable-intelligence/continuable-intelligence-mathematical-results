import RotaBinary.AllOnesFrameNoChain

/-!
# The frame `(e, e, J - I, allOnesRow, allOnesRow)` is placed

The frame lies in the remainder after the chain law (`chainRemainderSix_allOnesFrame`), so
`R2' 5` asks for a placement of it by another law
(`r2'_five_iff_chainRemainderSix`). The normals `e_0 + e_1, e_0 + e_2, e_2 + e_3, e_0 + e_4,
e_4 + e_5, e_0` are the edges of a spanning tree of the coordinates with centre `0` and the marked
vertex `0`, so the normal matrix is invertible (`allOnesFrameNormal_det`). A normal of weight at
most two has at least four zeros, and a column of the frame needs four distinct coordinates there:
`e_a, e_b` from the coordinate rows and the coordinates of the two rows `allOnesRow`. The
coordinate `0` is needed twice and every other coordinate four times, so the zeros left over
number `2 + 1`: the leaves `1, 3, 5` of the tree. Two of them are the coordinates `r` of
`J - e_r` in the two columns holding `J` (edges, where `J` and `J - e_r` meet the normal
evenly), the third is the unused zero of the column with normal `e_0`, whose row `J - e_0`
meets it evenly as well (`allOnesFrame_placed`).

## decide sites

`allOnesFramePlacement` (inverse laws of five fixed permutations),
`allOnesFrameNormalInv_spec` (a fixed inverse), `allOnesFrameNormal_spec` (the thirty entries
against the fixed normals), `allOnesFrameLeftInverse_spec` (fixed left inverses of the six
columns).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The placement of the frame: row `i` puts its vector `σ i c` into column `c`. -/
def allOnesFramePlacement (i : Fin 5) : Equiv.Perm (Fin 6) where
  toFun c := (![![2, 5, 0, 1, 3, 4], ![3, 4, 1, 5, 0, 2], ![5, 4, 1, 3, 2, 0], ![0, 3, 4, 2, 1, 5],
    ![4, 1, 5, 0, 2, 3]] : Fin 5 → Fin 6 → Fin 6) i c
  invFun t := (![![2, 3, 0, 4, 5, 1], ![4, 2, 5, 0, 1, 3], ![5, 2, 4, 3, 1, 0], ![0, 4, 3, 1, 2, 5],
    ![3, 1, 4, 5, 0, 2]] : Fin 5 → Fin 6 → Fin 6) i t
  left_inv c := by fin_cases i <;> fin_cases c <;> rfl
  right_inv t := by fin_cases i <;> fin_cases t <;> rfl

/-- The normals of the placement: `e_0 + e_1, e_0 + e_2, e_2 + e_3, e_0 + e_4, e_4 + e_5, e_0`. -/
def allOnesFrameNormal : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![1, 1, 0, 0, 0, 0], ![1, 0, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![1, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 1, 1], ![1, 0, 0, 0, 0, 0]]

/-- The inverse of the normals, read off the tree from the marked vertex `0`. -/
def allOnesFrameNormalInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  Matrix.of ![![0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 1], ![0, 1, 1, 0, 0, 1],
    ![0, 0, 0, 1, 0, 1], ![0, 0, 0, 1, 1, 1]]

/-- The inverse reads the identity (decide site). -/
theorem allOnesFrameNormalInv_spec : ∀ i j : Fin 6,
    (allOnesFrameNormalInv * allOnesFrameNormal) i j = if i = j then 1 else 0 := by
  decide

theorem allOnesFrameNormal_det : allOnesFrameNormal.det ≠ 0 := by
  have h : allOnesFrameNormalInv * allOnesFrameNormal = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact allOnesFrameNormalInv_spec i j
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  intro h0
  rw [h0, mul_zero] at hd
  exact zero_ne_one hd

/-- Every entry of column `c` is orthogonal to the normal `c` (decide site). -/
theorem allOnesFrameNormal_spec : ∀ (i : Fin 5) (c : Fin 6),
    (allOnesFrameNormal *ᵥ
      twoWindowFrame complementBasis allOnesRow allOnesRow i (allOnesFramePlacement i c)) c =
      0 := by
  decide

/-- A left inverse of column `c` of the placement: row `i` reads the coefficient of the entry of
row `i`. -/
def allOnesFrameLeftInverse (c : Fin 6) : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  Matrix.of ((![
    ![![1, 0, 1, 0, 0, 0], ![1, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1],
      ![1, 0, 0, 0, 1, 0]],
    ![![1, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 0, 0],
      ![1, 1, 0, 0, 0, 0]],
    ![![1, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 1, 0],
      ![0, 0, 1, 0, 0, 1]],
    ![![1, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 1], ![1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0],
      ![0, 0, 0, 1, 0, 0]],
    ![![0, 0, 0, 1, 1, 0], ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 1, 0],
      ![0, 0, 1, 0, 0, 0]],
    ![![0, 1, 0, 0, 1, 0], ![0, 1, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 1],
      ![0, 1, 0, 1, 0, 0]]]
    : Fin 6 → Fin 5 → Fin 6 → ZMod 2) c)

/-- The left inverse reads the identity off column `c` (decide site). -/
theorem allOnesFrameLeftInverse_spec : ∀ (c : Fin 6) (i j : Fin 5),
    (allOnesFrameLeftInverse c *ᵥ
      twoWindowFrame complementBasis allOnesRow allOnesRow i (allOnesFramePlacement i c)) j =
      if i = j then 1 else 0 := by
  decide

theorem allOnesFramePlacement_column_indep (c : Fin 6) :
    LinearIndependent (ZMod 2) fun i =>
      twoWindowFrame complementBasis allOnesRow allOnesRow i (allOnesFramePlacement i c) := by
  have hstd := (linearIndependent_iff_det_ne_zero (1 : Matrix (Fin 5) (Fin 5) (ZMod 2))).2
    (by rw [Matrix.det_one]; exact one_ne_zero)
  refine LinearIndependent.of_comp (Matrix.mulVecLin (allOnesFrameLeftInverse c)) ?_
  convert hstd using 1
  funext i j
  simp only [Function.comp_apply, Matrix.mulVecLin_apply]
  rw [Matrix.one_apply]
  exact allOnesFrameLeftInverse_spec c i j

/-- **The frame `(e, e, J - I, allOnesRow, allOnesRow)` is placed**: independent column normals
for the placement `allOnesFramePlacement`. -/
theorem allOnesFrame_placed :
    LinearIndependent (ZMod 2)
      (columnNormal (twoWindowFrame complementBasis allOnesRow allOnesRow) allOnesFramePlacement) :=
  (linearIndependent_columnNormal_iff_coord _ _).2
    ⟨allOnesFramePlacement_column_indep, allOnesFrameNormal, allOnesFrameNormal_det,
      allOnesFrameNormal_spec⟩

/-- **A member of the remainder after the chain law, placed**: `R2' 5` holds at the
frame `(e, e, J - I, allOnesRow, allOnesRow)` although no row of it has a chain. -/
theorem chainRemainderSix_allOnesFrame_placed :
    ChainRemainderSix (twoWindowFrame complementBasis allOnesRow allOnesRow) ∧
      ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2)
        (columnNormal (twoWindowFrame complementBasis allOnesRow allOnesRow) σ) :=
  ⟨chainRemainderSix_allOnesFrame, allOnesFramePlacement, allOnesFrame_placed⟩

end RotaBinary
