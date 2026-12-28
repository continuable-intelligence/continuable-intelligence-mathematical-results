import DepolarizingThreshold.DecomposableFaceDualSecondTermsFour

/-! Monomial expansion of the block terms 4, 10 of the second family of the six-site dual pair in
`x`.

Each lemma is one polynomial identity of degree six closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The monomials of block term 4 of the second family. -/
theorem faceDualSecond_term_4 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock4 0 3 3 x =
      5593051577529181362636541440000 * siteMonomial x 0 0 0 3 3 + 4375794928121486186342423040000 *
      siteMonomial x 0 0 1 2 3 + 1190051280715719345951674880000 * siteMonomial x 0 0 2 1 3
      + 96906962489241610644618240000 * siteMonomial x 0 0 3 0 3 + 4375794928121486186342423040000 *
      siteMonomial x 0 1 0 2 3 + 2784953143261470327917829120000 * siteMonomial x 0 1 1 1 3
      + 381170672753143383670694400000 * siteMonomial x 0 1 2 0 3
      + 1190051280715719345951674880000 * siteMonomial x 0 2 0 1 3
      + 381170672753143383670694400000 * siteMonomial x 0 2 1 0 3 + 96906962489241610644618240000 *
      siteMonomial x 0 3 0 0 3 + 1392476571630735163958914560000 * siteMonomial x 1 0 0 2 3
      + 762341345506286767341388800000 * siteMonomial x 1 0 1 1 3 + 66929065306894836095339520000 *
      siteMonomial x 1 0 2 0 3 + 762341345506286767341388800000 * siteMonomial x 1 1 0 1 3
      + 233970353674590253831096320000 * siteMonomial x 1 1 1 0 3 + 66929065306894836095339520000 *
      siteMonomial x 1 2 0 0 3 + 116985176837295126915548160000 * siteMonomial x 2 0 0 1 3
      + 3209987934363021745559040000 * siteMonomial x 2 0 1 0 3 + 3209987934363021745559040000 *
      siteMonomial x 2 1 0 0 3 + 7771553294188880724111360000 * siteMonomial x 3 0 0 0 3 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock4, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 10 of the second family. -/
theorem faceDualSecond_term_10 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock10 1 3 1 x =
      -1133798039178289425893376000 * siteMonomial x 0 1 1 3 1 + 2720130362165958506311680000 *
      siteMonomial x 0 1 2 2 1 + 785307740706809688075264000 * siteMonomial x 0 1 3 1 1
      - 105064255072567241054208000 * siteMonomial x 0 1 4 0 1 + 2720130362165958506311680000 *
      siteMonomial x 0 2 1 2 1 - 5276637029676655983900672000 * siteMonomial x 0 2 2 1 1
      - 980455690862725038990336000 * siteMonomial x 0 2 3 0 1 + 785307740706809688075264000 *
      siteMonomial x 0 3 1 1 1 - 980455690862725038990336000 * siteMonomial x 0 3 2 0 1
      - 105064255072567241054208000 * siteMonomial x 0 4 1 0 1 + 1133798039178289425893376000 *
      siteMonomial x 1 0 0 4 1 - 2720130362165958506311680000 * siteMonomial x 1 0 1 3 1
      - 785307740706809688075264000 * siteMonomial x 1 0 2 2 1 + 105064255072567241054208000 *
      siteMonomial x 1 0 3 1 1 - 2720130362165958506311680000 * siteMonomial x 1 1 0 3 1
      + 2638318514838327991950336000 * siteMonomial x 1 1 1 2 1 - 980455690862725038990336000 *
      siteMonomial x 1 1 2 1 1 + 386567005293644483635200000 * siteMonomial x 1 1 3 0 1
      - 785307740706809688075264000 * siteMonomial x 1 2 0 2 1 - 980455690862725038990336000 *
      siteMonomial x 1 2 1 1 1 - 947446832479709419481088000 * siteMonomial x 1 2 2 0 1
      + 105064255072567241054208000 * siteMonomial x 1 3 0 1 1 + 386567005293644483635200000 *
      siteMonomial x 1 3 1 0 1 + 2638318514838327991950336000 * siteMonomial x 2 0 0 3 1
      + 1960911381725450077980672000 * siteMonomial x 2 0 1 2 1 - 386567005293644483635200000 *
      siteMonomial x 2 0 2 1 1 + 1960911381725450077980672000 * siteMonomial x 2 1 0 2 1
      + 473723416239854709740544000 * siteMonomial x 2 1 1 1 1 + 184699527487567262797824000 *
      siteMonomial x 2 1 2 0 1 - 386567005293644483635200000 * siteMonomial x 2 2 0 1 1
      + 184699527487567262797824000 * siteMonomial x 2 2 1 0 1 + 473723416239854709740544000 *
      siteMonomial x 3 0 0 2 1 - 184699527487567262797824000 * siteMonomial x 3 0 1 1 1
      - 184699527487567262797824000 * siteMonomial x 3 1 0 1 1 - 24412949079027684719616000 *
      siteMonomial x 3 1 1 0 1 + 24412949079027684719616000 * siteMonomial x 4 0 0 1 1 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock10, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

end DepolarizingThreshold
