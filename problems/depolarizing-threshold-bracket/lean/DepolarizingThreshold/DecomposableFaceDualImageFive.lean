import DepolarizingThreshold.DecomposableFaceDualImageSix

/-! The groups 5 of the first family of the six-site dual pair at the transposed substituted point
`gammaTransposePoint x`.

Group `k` collects the monomials of total degree `k` in `y 0` and `y 4`; each lemma is one
polynomial identity closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- Group 5 of the first family: the part of degree 5 in `y 0`, `y 4`. -/
noncomputable def faceDualFirstGroup5 (y : Fin 5 → ℝ) : ℝ :=
  siteMonomial y 5 0 0 0 0 * (2285622882809635398587784944640000 * siteMonomial y 0 0 0 1 0
  + 1142811038998240651733507159040000 * siteMonomial y 0 0 1 0 0
  + 1142811038998240651733507159040000 * siteMonomial y 0 1 0 0 0)
  + siteMonomial y 4 0 0 0 1 * (545044194681895299571200000 * siteMonomial y 0 0 0 1 0
  + 103193475413092751462400000 * siteMonomial y 0 0 1 0 0 + 103193475413092751462400000 *
  siteMonomial y 0 1 0 0 0)
  + siteMonomial y 3 0 0 0 2 * (41608251953417077795584000000 * siteMonomial y 0 0 0 1 0
  + 14527658637548240214343680000 * siteMonomial y 0 0 1 0 0 + 14527658637548240214343680000 *
  siteMonomial y 0 1 0 0 0)
  + siteMonomial y 2 0 0 0 3 * (40650706151960412093811200000 * siteMonomial y 0 0 0 1 0
  + 12148867583305303509457920000 * siteMonomial y 0 0 1 0 0 + 12148867583305303509457920000 *
  siteMonomial y 0 1 0 0 0)
  + siteMonomial y 1 0 0 0 4 * (702762560904370726885386240000 * siteMonomial y 0 0 0 1 0
  + 95131762662109702493076480000 * siteMonomial y 0 0 1 0 0 + 95131762662109702493076480000 *
  siteMonomial y 0 1 0 0 0)
  + siteMonomial y 0 0 0 0 5 * (3596967060852475444964567040000 * siteMonomial y 0 0 0 1 0
  + 236187665343461299384834560000 * siteMonomial y 0 0 1 0 0 + 236187665343461299384834560000 *
  siteMonomial y 0 1 0 0 0)

/-- Group 5 of the first family at the transposed point. -/
noncomputable def faceDualFirstImage5 (x : Fin 5 → ℝ) : ℝ :=
  -79604801008496073492555936098294583459840000 * siteMonomial x 0 0 0 0 6
  + 39802429893847450971696362119365402654720000 * siteMonomial x 0 0 0 1 5
  + 19901207599523871929493582542128173596160000 * siteMonomial x 0 0 1 0 5
  + 19901207599523871929493582542128173596160000 * siteMonomial x 0 1 0 0 5
  + 29851799751763682920250158143490802872320000 * siteMonomial x 1 0 0 0 5
  - 8292171675097853104393664620372541214720000 * siteMonomial x 1 0 0 1 4
  - 4146084533401255443368103920981681840640000 * siteMonomial x 1 0 1 0 4
  - 4146084533401255443368103920981681840640000 * siteMonomial x 1 1 0 0 4
  - 4146083280961608200246906309495777848320000 * siteMonomial x 2 0 0 0 4
  + 691014445324542600592276652940572106240000 * siteMonomial x 2 0 0 1 3
  + 345507085680204647300651157607357501440000 * siteMonomial x 2 0 1 0 3
  + 345507085680204647300651157607357501440000 * siteMonomial x 2 1 0 0 3
  + 287922475929972780675895933600708723200000 * siteMonomial x 3 0 0 0 3
  - 28792269748685316104605650542596692480000 * siteMonomial x 3 0 0 1 2
  - 14396131203573093751874738607035351040000 * siteMonomial x 3 0 1 0 2
  - 14396131203573093751874738607035351040000 * siteMonomial x 3 1 0 0 2
  - 10797094821234241437696624210063137280000 * siteMonomial x 4 0 0 0 2
  + 599840084595386490117375118150978560000 * siteMonomial x 4 0 0 1 1
  + 299919579402832681287534143897940480000 * siteMonomial x 4 0 1 0 1
  + 299919579402832681287534143897940480000 * siteMonomial x 4 1 0 0 1
  + 209943422386019153587790236079815680000 * siteMonomial x 5 0 0 0 1
  - 4998650267351077810896958239052800000 * siteMonomial x 5 0 0 1 0
  - 2499330656092487191499625009707520000 * siteMonomial x 5 0 1 0 0
  - 2499330656092487191499625009707520000 * siteMonomial x 5 1 0 0 0
  - 1666224119006290318367180599925760000 * siteMonomial x 6 0 0 0 0

/-- Group 5 of the first family at the transposed substituted point. -/
theorem faceDualFirst_image_5 (x : Fin 5 → ℝ) :
    faceDualFirstGroup5 (gammaTransposePoint x) = faceDualFirstImage5 x := by
  simp only [faceDualFirstGroup5, faceDualFirstImage5, siteMonomial, gammaTransposePoint,
    gammaNine, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val, Matrix.cons_val_one]
  push_cast
  ring

end DepolarizingThreshold
