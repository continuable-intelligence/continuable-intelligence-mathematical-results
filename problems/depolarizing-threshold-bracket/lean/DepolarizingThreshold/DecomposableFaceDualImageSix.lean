import DepolarizingThreshold.DecomposableFaceDualSecondFactor

/-! The groups 6 of the first family of the six-site dual pair at the transposed substituted point
`gammaTransposePoint x`.

Group `k` collects the monomials of total degree `k` in `y 0` and `y 4`; each lemma is one
polynomial identity closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- Group 6 of the first family: the part of degree 6 in `y 0`, `y 4`. -/
noncomputable def faceDualFirstGroup6 (y : Fin 5 → ℝ) : ℝ :=
  siteMonomial y 6 0 0 0 0 * (95234246987599336716597611520000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 5 0 0 0 1 * (32999954829773462369280000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 4 0 0 0 2 * (1604886922079571984744960000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 3 0 0 0 3 * (1400727881326051902504960000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 2 0 0 0 4 * (150343580430435352917841920000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 1 0 0 0 5 * (548721828187354003350159360000 * siteMonomial y 0 0 0 0 0)
  + siteMonomial y 0 0 0 0 6 * (2734225790589278985108165120000 * siteMonomial y 0 0 0 0 0)

/-- Group 6 of the first family at the transposed point. -/
noncomputable def faceDualFirstImage6 (x : Fin 5 → ℝ) : ℝ :=
  13267471172553268620778898458793397895680000 * siteMonomial x 0 0 0 0 6
  - 3316867297119410011399373914393897466880000 * siteMonomial x 1 0 0 0 5
  + 345507089959932497474047168823894361600000 * siteMonomial x 2 0 0 0 4
  - 19194828847219611520609480376693483520000 * siteMonomial x 3 0 0 0 3
  + 599839795747443705106138216561336320000 * siteMonomial x 4 0 0 0 2
  - 9997303370302515825812247855252480000 * siteMonomial x 5 0 0 0 1
  + 69428291363688686608529018035200000 * siteMonomial x 6 0 0 0 0

/-- Group 6 of the first family at the transposed substituted point. -/
theorem faceDualFirst_image_6 (x : Fin 5 → ℝ) :
    faceDualFirstGroup6 (gammaTransposePoint x) = faceDualFirstImage6 x := by
  simp only [faceDualFirstGroup6, faceDualFirstImage6, siteMonomial, gammaTransposePoint,
    gammaNine, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val, Matrix.cons_val_one]
  push_cast
  ring

end DepolarizingThreshold
