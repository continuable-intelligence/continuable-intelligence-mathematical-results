import DepolarizingThreshold.DecomposableEdgeDualSecondFactor

/-! The groups 6 of the first family of the six-site dual pair at the transposed substituted point
`gammaTransposePoint x`.

Group `k` collects the monomials of total degree `k` in `y 0` and `y 4`; each lemma is one
polynomial identity closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- Group 6 of the first family: the part of degree 6 in `y 0`, `y 4`. -/
noncomputable def edgeDualFirstGroup6 (y : Fin 5 → ℝ) : ℝ :=
  siteMonomial y 6 0 0 0 0 * (410424010471808402279355659482176936960000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 5 0 0 0 1 * (3240195712836321873772523520000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 4 0 0 0 2 * (160759622809360404525422845440000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 3 0 0 0 3 * (101036765492251887924756311040000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 2 0 0 0 4 * (15161065588412906040464222292480000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 1 0 0 0 5 * (52512326740865819903025204195840000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 0 0 0 0 6 * (260958880880869286428859948405760000 * siteMonomial y 0 0 0 0 0)

/-- Group 6 of the first family at the transposed point. -/
noncomputable def edgeDualFirstImage6 (x : Fin 5 → ℝ) : ℝ :=
  57177839121046123606336088875751162125855640232960000 * siteMonomial x 0 0 0 0 6
  - 14294459780212470654007943654113176289693937256960000 * siteMonomial x 1 0 0 0 5
  + 1489006227113317363780876947391668805330815129600000 * siteMonomial x 2 0 0 0 4
  - 82722568172036690582909055353944208728592455680000 * siteMonomial x 3 0 0 0 3
  + 2585080255512793767591459603374714816421281280000 * siteMonomial x 4 0 0 0 2
  - 43084670922993603518330664394247350014466560000 * siteMonomial x 5 0 0 0 1
  + 299199103883325985436686422423733430361600000 * siteMonomial x 6 0 0 0 0

/-- Group 6 of the first family at the transposed substituted point. -/
theorem edgeDualFirst_image_6 (x : Fin 5 → ℝ) :
    edgeDualFirstGroup6 (gammaTransposePoint x) = edgeDualFirstImage6 x := by
  simp only [edgeDualFirstGroup6, edgeDualFirstImage6, siteMonomial, gammaTransposePoint,
    gammaNine, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val, Matrix.cons_val_one]
  push_cast
  ring

end DepolarizingThreshold
