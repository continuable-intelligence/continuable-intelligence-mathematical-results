import DepolarizingThreshold.DecomposableEdgeDualSecondTermsFive

/-! Monomial expansion of the block terms 6, 13, 1, 5, 11, 0, 3, 8, 15 of the second family of the
six-site dual pair in `x`.

Each lemma is one polynomial identity of degree six closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The monomials of block term 6 of the second family. -/
theorem edgeDualSecond_term_6 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock6 0 4 2 x =
      347988757611400817399036300136960000 * siteMonomial x 0 0 0 4 2
      + 332655467781516188597344656414720000 * siteMonomial x 0 0 1 3 2
      + 108243513417141039337815265320960000 * siteMonomial x 0 0 2 2 2
      + 10336575954712789515095494686720000 * siteMonomial x 0 0 3 1 2
      - 202699098330550363633717969920000 * siteMonomial x 0 0 4 0 2
      + 332655467781516188597344656414720000 * siteMonomial x 0 1 0 3 2
      + 253676654693193495790454769037440000 * siteMonomial x 0 1 1 2 2
      + 54054768313826126720158560906240000 * siteMonomial x 0 1 2 1 2
      + 2015013694568511233708641532160000 * siteMonomial x 0 1 3 0 2
      + 108243513417141039337815265320960000 * siteMonomial x 0 2 0 2 2
      + 54054768313826126720158560906240000 * siteMonomial x 0 2 1 1 2
      + 5994187000704437818720941181440000 * siteMonomial x 0 2 2 0 2
      + 10336575954712789515095494686720000 * siteMonomial x 0 3 0 1 2
      + 2015013694568511233708641532160000 * siteMonomial x 0 3 1 0 2
      - 202699098330550363633717969920000 * siteMonomial x 0 4 0 0 2
      + 84558884897731165263484923012480000 * siteMonomial x 1 0 0 3 2
      + 54054768313826126720158560906240000 * siteMonomial x 1 0 1 2 2
      + 6045041083705533701125924596480000 * siteMonomial x 1 0 2 1 2
      - 514117049866085251757339112960000 * siteMonomial x 1 0 3 0 2
      + 54054768313826126720158560906240000 * siteMonomial x 1 1 0 2 2
      + 23976748002817751274883764725760000 * siteMonomial x 1 1 1 1 2
      + 1275217594383889593879301797120000 * siteMonomial x 1 1 2 0 2
      + 6045041083705533701125924596480000 * siteMonomial x 1 2 0 1 2
      + 1275217594383889593879301797120000 * siteMonomial x 1 2 1 0 2
      - 514117049866085251757339112960000 * siteMonomial x 1 3 0 0 2
      + 5994187000704437818720941181440000 * siteMonomial x 2 0 0 2 2
      + 1275217594383889593879301797120000 * siteMonomial x 2 0 1 1 2
      - 174432291371464807377277171200000 * siteMonomial x 2 0 2 0 2
      + 1275217594383889593879301797120000 * siteMonomial x 2 1 0 1 2
      + 390470927915122041129871069440000 * siteMonomial x 2 1 1 0 2
      - 174432291371464807377277171200000 * siteMonomial x 2 2 0 0 2
      + 130156975971707347043290356480000 * siteMonomial x 3 0 0 1 2
      + 30435355846672878764923614720000 * siteMonomial x 3 0 1 0 2
      + 30435355846672878764923614720000 * siteMonomial x 3 1 0 0 2
      + 6359747163407473360341634560000 * siteMonomial x 4 0 0 0 2 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock6, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 13 of the second family. -/
theorem edgeDualSecond_term_13 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock13 1 4 0 x =
      -3128665697750756773158086234880000 * siteMonomial x 0 1 1 4 0
      - 1924493226133767548978016599040000 * siteMonomial x 0 1 2 3 0
      - 43090442129883619969955550720000 * siteMonomial x 0 1 3 2 0
      + 191454571014985998258221675520000 * siteMonomial x 0 1 4 1 0
      + 38144930248466882145069937920000 * siteMonomial x 0 1 5 0 0
      - 1924493226133767548978016599040000 * siteMonomial x 0 2 1 3 0
      - 888839493824662994693174745600000 * siteMonomial x 0 2 2 2 0
      - 12476310732674753762817146880000 * siteMonomial x 0 2 3 1 0
      + 29397392776077153255091687680000 * siteMonomial x 0 2 4 0 0
      - 43090442129883619969955550720000 * siteMonomial x 0 3 1 2 0
      - 12476310732674753762817146880000 * siteMonomial x 0 3 2 1 0
      - 400653873026478286263123840000 * siteMonomial x 0 3 3 0 0
      + 191454571014985998258221675520000 * siteMonomial x 0 4 1 1 0
      + 29397392776077153255091687680000 * siteMonomial x 0 4 2 0 0
      + 38144930248466882145069937920000 * siteMonomial x 0 5 1 0 0
      + 3128665697750756773158086234880000 * siteMonomial x 1 0 0 5 0
      + 1924493226133767548978016599040000 * siteMonomial x 1 0 1 4 0
      + 43090442129883619969955550720000 * siteMonomial x 1 0 2 3 0
      - 191454571014985998258221675520000 * siteMonomial x 1 0 3 2 0
      - 38144930248466882145069937920000 * siteMonomial x 1 0 4 1 0
      + 1924493226133767548978016599040000 * siteMonomial x 1 1 0 4 0
      + 592559662549775329795449830400000 * siteMonomial x 1 1 1 3 0
      + 58794785552154306510183375360000 * siteMonomial x 1 1 3 1 0
      + 23437777379987435916960000000000 * siteMonomial x 1 1 4 0 0
      + 43090442129883619969955550720000 * siteMonomial x 1 2 0 3 0
      - 1201961619079434858789371520000 * siteMonomial x 1 2 2 1 0
      + 1421748903051621645391157760000 * siteMonomial x 1 2 3 0 0
      - 191454571014985998258221675520000 * siteMonomial x 1 3 0 2 0
      + 58794785552154306510183375360000 * siteMonomial x 1 3 1 1 0
      + 1421748903051621645391157760000 * siteMonomial x 1 3 2 0 0
      - 38144930248466882145069937920000 * siteMonomial x 1 4 0 1 0
      + 23437777379987435916960000000000 * siteMonomial x 1 4 1 0 0
      + 296279831274887664897724915200000 * siteMonomial x 2 0 0 4 0
      + 12476310732674753762817146880000 * siteMonomial x 2 0 1 3 0
      - 88192178328231459765275063040000 * siteMonomial x 2 0 2 2 0
      - 23437777379987435916960000000000 * siteMonomial x 2 0 3 1 0
      + 12476310732674753762817146880000 * siteMonomial x 2 1 0 3 0
      + 1201961619079434858789371520000 * siteMonomial x 2 1 1 2 0
      + 555427873848472002235653120000 * siteMonomial x 2 1 3 0 0
      - 88192178328231459765275063040000 * siteMonomial x 2 2 0 2 0
      - 8804546494741969546195065600000 * siteMonomial x 2 2 2 0 0
      - 23437777379987435916960000000000 * siteMonomial x 2 3 0 1 0
      + 555427873848472002235653120000 * siteMonomial x 2 3 1 0 0 + 400653873026478286263123840000 *
      siteMonomial x 3 0 0 3 0 - 1421748903051621645391157760000 * siteMonomial x 3 0 1 2 0
      - 555427873848472002235653120000 * siteMonomial x 3 0 2 1 0
      - 1421748903051621645391157760000 * siteMonomial x 3 1 0 2 0
      + 5869697663161313030796710400000 * siteMonomial x 3 1 1 1 0
      - 2337660265650200812492485120000 * siteMonomial x 3 1 2 0 0
      - 555427873848472002235653120000 * siteMonomial x 3 2 0 1 0
      - 2337660265650200812492485120000 * siteMonomial x 3 2 1 0 0
      + 2934848831580656515398355200000 * siteMonomial x 4 0 0 2 0
      + 2337660265650200812492485120000 * siteMonomial x 4 0 1 1 0
      + 2337660265650200812492485120000 * siteMonomial x 4 1 0 1 0
      - 465565263291900360520865280000 * siteMonomial x 4 1 1 0 0 + 465565263291900360520865280000 *
      siteMonomial x 5 0 0 1 0 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock13, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 1 of the second family. -/
theorem edgeDualSecond_term_1 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock1 0 1 5 x =
      282007230938137934803239081177600000 * siteMonomial x 0 0 0 1 5
      + 38732626314986398592378870131200000 * siteMonomial x 0 0 1 0 5
      + 38732626314986398592378870131200000 * siteMonomial x 0 1 0 0 5
      + 52661996917541663282959993666560000 * siteMonomial x 1 0 0 0 5 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock1, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 5 of the second family. -/
theorem edgeDualSecond_term_5 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock5 1 1 3 x =
      -1564944810817577366030195404800000 * siteMonomial x 0 1 1 1 3
      + 406349399314178559456315125760000 * siteMonomial x 0 1 2 0 3
      + 406349399314178559456315125760000 * siteMonomial x 0 2 1 0 3
      + 1564944810817577366030195404800000 * siteMonomial x 1 0 0 2 3
      - 406349399314178559456315125760000 * siteMonomial x 1 0 1 1 3
      - 406349399314178559456315125760000 * siteMonomial x 1 1 0 1 3
      - 105511971251567751998345487360000 * siteMonomial x 1 1 1 0 3
      + 105511971251567751998345487360000 * siteMonomial x 2 0 0 1 3 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock5, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 11 of the second family. -/
theorem edgeDualSecond_term_11 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock11 2 1 1 x =
      208776616930632958572061658880000 * siteMonomial x 0 2 2 1 1
      - 108606789998417041234873459200000 * siteMonomial x 0 2 3 0 1
      - 108606789998417041234873459200000 * siteMonomial x 0 3 2 0 1
      - 417553233861265917144123317760000 * siteMonomial x 1 1 1 2 1
      + 217213579996834082469746918400000 * siteMonomial x 1 1 2 1 1
      + 217213579996834082469746918400000 * siteMonomial x 1 2 1 1 1
      + 56497877933049622675593331200000 * siteMonomial x 1 2 2 0 1
      + 208776616930632958572061658880000 * siteMonomial x 2 0 0 3 1
      - 108606789998417041234873459200000 * siteMonomial x 2 0 1 2 1
      - 108606789998417041234873459200000 * siteMonomial x 2 1 0 2 1
      - 112995755866099245351186662400000 * siteMonomial x 2 1 1 1 1
      + 56497877933049622675593331200000 * siteMonomial x 3 0 0 2 1 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock11, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 0 of the second family. -/
theorem edgeDualSecond_term_0 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock0 0 0 6 x =
      128774226014542337222491601541120000 * siteMonomial x 0 0 0 0 6 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock0, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 3 of the second family. -/
theorem edgeDualSecond_term_3 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock3 1 0 4 x =
      -4929440170023970673754885292800000 * siteMonomial x 0 1 1 0 4
      + 4929440170023970673754885292800000 * siteMonomial x 1 0 0 1 4 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock3, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 8 of the second family. -/
theorem edgeDualSecond_term_8 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock8 2 0 2 x =
      337205190304465494727680000 * siteMonomial x 0 2 2 0 2 - 674410380608930989455360000 *
      siteMonomial x 1 1 1 1 2 + 337205190304465494727680000 * siteMonomial x 2 0 0 2 2 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock8, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 15 of the second family. -/
theorem edgeDualSecond_term_15 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock15 3 0 0 x =
      -959764940430243672960000 * siteMonomial x 0 3 3 0 0 + 2879294821290731018880000 *
      siteMonomial x 1 2 2 1 0 - 2879294821290731018880000 * siteMonomial x 2 1 1 2 0
      + 959764940430243672960000 * siteMonomial x 3 0 0 3 0 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock15, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

end DepolarizingThreshold
