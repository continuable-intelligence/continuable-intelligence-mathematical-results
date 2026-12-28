import DepolarizingThreshold.DecomposableEdgeDualFirstTermsFive

/-! Monomial expansion of the block terms 6, 13, 1, 5, 11, 0, 3, 8, 15 of the first family of the
six-site dual pair in `y`.

Each lemma is one polynomial identity of degree six closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The monomials of block term 6 of the first family. -/
theorem edgeDualFirst_term_6 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock6 0 4 2 y =
      440332786267481942944455399114240000 * siteMonomial y 0 0 0 4 2
      + 534315509037640370837366213437440000 * siteMonomial y 0 0 1 3 2
      + 275864663187540221462583287408640000 * siteMonomial y 0 0 2 2 2
      + 69113602971486892768936817940480000 * siteMonomial y 0 0 3 1 2
      + 7097992921313847180820556605440000 * siteMonomial y 0 0 4 0 2
      + 534315509037640370837366213437440000 * siteMonomial y 0 1 0 3 2
      + 536288675296208495667833190758400000 * siteMonomial y 0 1 1 2 2
      + 195551884559905665569150779699200000 * siteMonomial y 0 1 2 1 2
      + 25231407674101209631987136593920000 * siteMonomial y 0 1 3 0 2
      + 275864663187540221462583287408640000 * siteMonomial y 0 2 0 2 2
      + 195551884559905665569150779699200000 * siteMonomial y 0 2 1 1 2
      + 38168241829325929377908617328640000 * siteMonomial y 0 2 2 0 2
      + 69113602971486892768936817940480000 * siteMonomial y 0 3 0 1 2
      + 25231407674101209631987136593920000 * siteMonomial y 0 3 1 0 2
      + 7097992921313847180820556605440000 * siteMonomial y 0 4 0 0 2
      + 178762891765402831889277730252800000 * siteMonomial y 1 0 0 3 2
      + 195551884559905665569150779699200000 * siteMonomial y 1 0 1 2 2
      + 75694223022303628895961409781760000 * siteMonomial y 1 0 2 1 2
      + 10264614144212085638223306147840000 * siteMonomial y 1 0 3 0 2
      + 195551884559905665569150779699200000 * siteMonomial y 1 1 0 2 2
      + 152672967317303717511634469314560000 * siteMonomial y 1 1 1 1 2
      + 30443876507661431394090872033280000 * siteMonomial y 1 1 2 0 2
      + 75694223022303628895961409781760000 * siteMonomial y 1 2 0 1 2
      + 30443876507661431394090872033280000 * siteMonomial y 1 2 1 0 2
      + 10264614144212085638223306147840000 * siteMonomial y 1 3 0 0 2
      + 38168241829325929377908617328640000 * siteMonomial y 2 0 0 2 2
      + 30443876507661431394090872033280000 * siteMonomial y 2 0 1 1 2
      + 5626819993659728151052614343680000 * siteMonomial y 2 0 2 0 2
      + 30443876507661431394090872033280000 * siteMonomial y 2 1 0 1 2
      + 12290834268652391758828368967680000 * siteMonomial y 2 1 1 0 2
      + 5626819993659728151052614343680000 * siteMonomial y 2 2 0 0 2
      + 4096944756217463919609456322560000 * siteMonomial y 3 0 0 1 2
      + 1456615415968861757860875110400000 * siteMonomial y 3 0 1 0 2
      + 1456615415968861757860875110400000 * siteMonomial y 3 1 0 0 2
      + 160759622809360404525422845440000 * siteMonomial y 4 0 0 0 2 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock6, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 13 of the first family. -/
theorem edgeDualFirst_term_13 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock13 1 4 0 y =
      -739663706970150657847087841280000 * siteMonomial y 0 1 1 4 0
      - 3929746409463757589597653217280000 * siteMonomial y 0 1 2 3 0
      - 3953726160125044512948804771840000 * siteMonomial y 0 1 3 2 0
      - 1458059920496779829854924062720000 * siteMonomial y 0 1 4 1 0
      - 183816925726794321364846110720000 * siteMonomial y 0 1 5 0 0
      - 3929746409463757589597653217280000 * siteMonomial y 0 2 1 3 0
      - 15686632397309841670962809548800000 * siteMonomial y 0 2 2 2 0
      - 10507721283938780814559070085120000 * siteMonomial y 0 2 3 1 0
      - 1936522374593907035656851517440000 * siteMonomial y 0 2 4 0 0
      - 3953726160125044512948804771840000 * siteMonomial y 0 3 1 2 0
      - 10507721283938780814559070085120000 * siteMonomial y 0 3 2 1 0
      - 3522736766706106055684537180160000 * siteMonomial y 0 3 3 0 0
      - 1458059920496779829854924062720000 * siteMonomial y 0 4 1 1 0
      - 1936522374593907035656851517440000 * siteMonomial y 0 4 2 0 0
      - 183816925726794321364846110720000 * siteMonomial y 0 5 1 0 0
      + 739663706970150657847087841280000 * siteMonomial y 1 0 0 5 0
      + 3929746409463757589597653217280000 * siteMonomial y 1 0 1 4 0
      + 3953726160125044512948804771840000 * siteMonomial y 1 0 2 3 0
      + 1458059920496779829854924062720000 * siteMonomial y 1 0 3 2 0
      + 183816925726794321364846110720000 * siteMonomial y 1 0 4 1 0
      + 3929746409463757589597653217280000 * siteMonomial y 1 1 0 4 0
      + 10457754931539894447308539699200000 * siteMonomial y 1 1 1 3 0
      - 3873044749187814071313703034880000 * siteMonomial y 1 1 3 1 0
      - 977229664142809523161541345280000 * siteMonomial y 1 1 4 0 0
      + 3953726160125044512948804771840000 * siteMonomial y 1 2 0 3 0
      - 10568210300118318167053611540480000 * siteMonomial y 1 2 2 1 0
      - 3896831664713271201600490721280000 * siteMonomial y 1 2 3 0 0
      + 1458059920496779829854924062720000 * siteMonomial y 1 3 0 2 0
      - 3873044749187814071313703034880000 * siteMonomial y 1 3 1 1 0
      - 3896831664713271201600490721280000 * siteMonomial y 1 3 2 0 0
      + 183816925726794321364846110720000 * siteMonomial y 1 4 0 1 0
      - 977229664142809523161541345280000 * siteMonomial y 1 4 1 0 0
      + 5228877465769947223654269849600000 * siteMonomial y 2 0 0 4 0
      + 10507721283938780814559070085120000 * siteMonomial y 2 0 1 3 0
      + 5809567123781721106970554552320000 * siteMonomial y 2 0 2 2 0
      + 977229664142809523161541345280000 * siteMonomial y 2 0 3 1 0
      + 10507721283938780814559070085120000 * siteMonomial y 2 1 0 3 0
      + 10568210300118318167053611540480000 * siteMonomial y 2 1 1 2 0
      - 982722719781943215019282206720000 * siteMonomial y 2 1 3 0 0
      + 5809567123781721106970554552320000 * siteMonomial y 2 2 0 2 0
      - 2155650720940590327715738337280000 * siteMonomial y 2 2 2 0 0
      + 977229664142809523161541345280000 * siteMonomial y 2 3 0 1 0
      - 982722719781943215019282206720000 * siteMonomial y 2 3 1 0 0
      + 3522736766706106055684537180160000 * siteMonomial y 3 0 0 3 0
      + 3896831664713271201600490721280000 * siteMonomial y 3 0 1 2 0
      + 982722719781943215019282206720000 * siteMonomial y 3 0 2 1 0
      + 3896831664713271201600490721280000 * siteMonomial y 3 1 0 2 0
      + 1437100480627060218477158891520000 * siteMonomial y 3 1 1 1 0
      - 362341594759103369481417338880000 * siteMonomial y 3 1 2 0 0
      + 982722719781943215019282206720000 * siteMonomial y 3 2 0 1 0
      - 362341594759103369481417338880000 * siteMonomial y 3 2 1 0 0
      + 718550240313530109238579445760000 * siteMonomial y 4 0 0 2 0
      + 362341594759103369481417338880000 * siteMonomial y 4 0 1 1 0
      + 362341594759103369481417338880000 * siteMonomial y 4 1 0 1 0
      - 45691840866571344269437132800000 * siteMonomial y 4 1 1 0 0
      + 45691840866571344269437132800000 * siteMonomial y 5 0 0 1 0 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock13, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 1 of the first family. -/
theorem edgeDualFirst_term_1 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock1 0 1 5 y =
      346680624471233794596939289812480000 * siteMonomial y 0 0 0 1 5
      + 23611213174112789586893517473280000 * siteMonomial y 0 0 1 0 5
      + 23611213174112789586893517473280000 * siteMonomial y 0 1 0 0 5
      + 52512326740865819903025204195840000 * siteMonomial y 1 0 0 0 5 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock1, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 5 of the first family. -/
theorem edgeDualFirst_term_5 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock5 1 1 3 y =
      -1424063239654862300451840000 * siteMonomial y 0 1 1 1 3 - 337126350282522357473280000 *
      siteMonomial y 0 1 2 0 3 - 337126350282522357473280000 * siteMonomial y 0 2 1 0 3
      + 1424063239654862300451840000 * siteMonomial y 1 0 0 2 3 + 337126350282522357473280000 *
      siteMonomial y 1 0 1 1 3 + 337126350282522357473280000 * siteMonomial y 1 1 0 1 3
      - 755736784848791224197120000 * siteMonomial y 1 1 1 0 3 + 755736784848791224197120000 *
      siteMonomial y 2 0 0 1 3 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock5, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 11 of the first family. -/
theorem edgeDualFirst_term_11 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock11 2 1 1 y =
      1708381724940337295793256888320000 * siteMonomial y 0 2 2 1 1
      + 592881853531501832774299176960000 * siteMonomial y 0 2 3 0 1
      + 592881853531501832774299176960000 * siteMonomial y 0 3 2 0 1
      - 3416763449880674591586513776640000 * siteMonomial y 1 1 1 2 1
      - 1185763707063003665548598353920000 * siteMonomial y 1 1 2 1 1
      - 1185763707063003665548598353920000 * siteMonomial y 1 2 1 1 1
      + 205755477087103853175397969920000 * siteMonomial y 1 2 2 0 1
      + 1708381724940337295793256888320000 * siteMonomial y 2 0 0 3 1
      + 592881853531501832774299176960000 * siteMonomial y 2 0 1 2 1
      + 592881853531501832774299176960000 * siteMonomial y 2 1 0 2 1
      - 411510954174207706350795939840000 * siteMonomial y 2 1 1 1 1
      + 205755477087103853175397969920000 * siteMonomial y 3 0 0 2 1 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock11, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 0 of the first family. -/
theorem edgeDualFirst_term_0 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock0 0 0 6 y =
      260958880880869286428859948405760000 * siteMonomial y 0 0 0 0 6 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock0, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 3 of the first family. -/
theorem edgeDualFirst_term_3 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock3 1 0 4 y =
      -4249678283301357960606720000 * siteMonomial y 0 1 1 0 4 + 4249678283301357960606720000 *
      siteMonomial y 1 0 0 1 4 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock3, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 8 of the first family. -/
theorem edgeDualFirst_term_8 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock8 2 0 2 y =
      196589985503167338749164984320000 * siteMonomial y 0 2 2 0 2
      - 393179971006334677498329968640000 * siteMonomial y 1 1 1 1 2
      + 196589985503167338749164984320000 * siteMonomial y 2 0 0 2 2 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock8, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 15 of the first family. -/
theorem edgeDualFirst_term_15 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock15 3 0 0 y =
      -588979849655011000320000 * siteMonomial y 0 3 3 0 0 + 1766939548965033000960000 *
      siteMonomial y 1 2 2 1 0 - 1766939548965033000960000 * siteMonomial y 2 1 1 2 0
      + 588979849655011000320000 * siteMonomial y 3 0 0 3 0 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock15, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

end DepolarizingThreshold
