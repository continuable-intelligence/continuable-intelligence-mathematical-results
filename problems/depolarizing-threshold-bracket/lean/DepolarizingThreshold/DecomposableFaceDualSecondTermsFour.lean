import DepolarizingThreshold.DecomposableFaceDualSecondTermsFive

/-! Monomial expansion of the block terms 6, 13, 1, 5, 11, 0, 3, 8, 15 of the second family of the
six-site dual pair in `x`.

Each lemma is one polynomial identity of degree six closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The monomials of block term 6 of the second family. -/
theorem faceDualSecond_term_6 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock6 0 4 2 x =
      3477789526787408998043804160000 * siteMonomial x 0 0 0 4 2 + 3327890984605551444067584000000 *
      siteMonomial x 0 0 1 3 2 + 1081361031767854612276331520000 * siteMonomial x 0 0 2 2 2
      + 102545601205947964131502080000 * siteMonomial x 0 0 3 1 2 - 2215559123904999394229760000 *
      siteMonomial x 0 0 4 0 2 + 3327890984605551444067584000000 * siteMonomial x 0 1 0 3 2
      + 2543918950735556114805609600000 * siteMonomial x 0 1 1 2 2
      + 540626596806166259684348160000 * siteMonomial x 0 1 2 1 2 + 19953737653151756248179840000 *
      siteMonomial x 0 1 3 0 2 + 1081361031767854612276331520000 * siteMonomial x 0 2 0 2 2
      + 540626596806166259684348160000 * siteMonomial x 0 2 1 1 2 + 59843592967755918049816320000 *
      siteMonomial x 0 2 2 0 2 + 102545601205947964131502080000 * siteMonomial x 0 3 0 1 2
      + 19953737653151756248179840000 * siteMonomial x 0 3 1 0 2 - 2215559123904999394229760000 *
      siteMonomial x 0 4 0 0 2 + 847972983578518704935203200000 * siteMonomial x 1 0 0 3 2
      + 540626596806166259684348160000 * siteMonomial x 1 0 1 2 2 + 59861212959455268744539520000 *
      siteMonomial x 1 0 2 1 2 - 5376494390112921121735680000 * siteMonomial x 1 0 3 0 2
      + 540626596806166259684348160000 * siteMonomial x 1 1 0 2 2 + 239374371871023672199265280000 *
      siteMonomial x 1 1 1 1 2 + 12610568154197246688679680000 * siteMonomial x 1 1 2 0 2
      + 59861212959455268744539520000 * siteMonomial x 1 2 0 1 2 + 12610568154197246688679680000 *
      siteMonomial x 1 2 1 0 2 - 5376494390112921121735680000 * siteMonomial x 1 3 0 0 2
      + 59843592967755918049816320000 * siteMonomial x 2 0 0 2 2 + 12610568154197246688679680000 *
      siteMonomial x 2 0 1 1 2 - 1801170506238797310336000000 * siteMonomial x 2 0 2 0 2
      + 12610568154197246688679680000 * siteMonomial x 2 1 0 1 2 + 3935559693585389816206080000 *
      siteMonomial x 2 1 1 0 2 - 1801170506238797310336000000 * siteMonomial x 2 2 0 0 2
      + 1311853231195129938735360000 * siteMonomial x 3 0 0 1 2 + 309849326320279898119680000 *
      siteMonomial x 3 0 1 0 2 + 309849326320279898119680000 * siteMonomial x 3 1 0 0 2
      + 67079579099716240565760000 * siteMonomial x 4 0 0 0 2 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock6, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 13 of the second family. -/
theorem faceDualSecond_term_13 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock13 1 4 0 x =
      -31346186463582699168195840000 * siteMonomial x 0 1 1 4 0 - 19291072437817369850649600000 *
      siteMonomial x 0 1 2 3 0 - 423702662403090943272960000 * siteMonomial x 0 1 3 2 0
      + 1920305963057719880171520000 * siteMonomial x 0 1 4 1 0 + 382115193505531775400960000 *
      siteMonomial x 0 1 5 0 0 - 19291072437817369850649600000 * siteMonomial x 0 2 1 3 0
      - 8917023038909460334364160000 * siteMonomial x 0 2 2 2 0 - 122644889740627466711040000 *
      siteMonomial x 0 2 3 1 0 + 294954942906253552331520000 * siteMonomial x 0 2 4 0 0
      - 423702662403090943272960000 * siteMonomial x 0 3 1 2 0 - 122644889740627466711040000 *
      siteMonomial x 0 3 2 1 0 - 4764627917540160647040000 * siteMonomial x 0 3 3 0 0
      + 1920305963057719880171520000 * siteMonomial x 0 4 1 1 0 + 294954942906253552331520000 *
      siteMonomial x 0 4 2 0 0 + 382115193505531775400960000 * siteMonomial x 0 5 1 0 0
      + 31346186463582699168195840000 * siteMonomial x 1 0 0 5 0 + 19291072437817369850649600000 *
      siteMonomial x 1 0 1 4 0 + 423702662403090943272960000 * siteMonomial x 1 0 2 3 0
      - 1920305963057719880171520000 * siteMonomial x 1 0 3 2 0 - 382115193505531775400960000 *
      siteMonomial x 1 0 4 1 0 + 19291072437817369850649600000 * siteMonomial x 1 1 0 4 0
      + 5944682025939640222909440000 * siteMonomial x 1 1 1 3 0 + 589909885812507104663040000 *
      siteMonomial x 1 1 3 1 0 + 234969007954270716057600000 * siteMonomial x 1 1 4 0 0
      + 423702662403090943272960000 * siteMonomial x 1 2 0 3 0 - 14293883752620481941120000 *
      siteMonomial x 1 2 2 1 0 + 14124586682089536687360000 * siteMonomial x 1 2 3 0 0
      - 1920305963057719880171520000 * siteMonomial x 1 3 0 2 0 + 589909885812507104663040000 *
      siteMonomial x 1 3 1 1 0 + 14124586682089536687360000 * siteMonomial x 1 3 2 0 0
      - 382115193505531775400960000 * siteMonomial x 1 4 0 1 0 + 234969007954270716057600000 *
      siteMonomial x 1 4 1 0 0 + 2972341012969820111454720000 * siteMonomial x 2 0 0 4 0
      + 122644889740627466711040000 * siteMonomial x 2 0 1 3 0 - 884864828718760656994560000 *
      siteMonomial x 2 0 2 2 0 - 234969007954270716057600000 * siteMonomial x 2 0 3 1 0
      + 122644889740627466711040000 * siteMonomial x 2 1 0 3 0 + 14293883752620481941120000 *
      siteMonomial x 2 1 1 2 0 + 5589317953674150647040000 * siteMonomial x 2 1 3 0 0
      - 884864828718760656994560000 * siteMonomial x 2 2 0 2 0 - 88759437607423056314880000 *
      siteMonomial x 2 2 2 0 0 - 234969007954270716057600000 * siteMonomial x 2 3 0 1 0
      + 5589317953674150647040000 * siteMonomial x 2 3 1 0 0 + 4764627917540160647040000 *
      siteMonomial x 3 0 0 3 0 - 14124586682089536687360000 * siteMonomial x 3 0 1 2 0
      - 5589317953674150647040000 * siteMonomial x 3 0 2 1 0 - 14124586682089536687360000 *
      siteMonomial x 3 1 0 2 0 + 59172958404948704209920000 * siteMonomial x 3 1 1 1 0
      - 23452340522337137272320000 * siteMonomial x 3 1 2 0 0 - 5589317953674150647040000 *
      siteMonomial x 3 2 0 1 0 - 23452340522337137272320000 * siteMonomial x 3 2 1 0 0
      + 29586479202474352104960000 * siteMonomial x 4 0 0 2 0 + 23452340522337137272320000 *
      siteMonomial x 4 0 1 1 0 + 23452340522337137272320000 * siteMonomial x 4 1 0 1 0
      - 4695616176484506347520000 * siteMonomial x 4 1 1 0 0 + 4695616176484506347520000 *
      siteMonomial x 5 0 0 1 0 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock13, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 1 of the second family. -/
theorem faceDualSecond_term_1 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock1 0 1 5 x =
      2943770579869274322923059200000 * siteMonomial x 0 0 0 1 5 + 345769864003212154666053120000 *
      siteMonomial x 0 0 1 0 5 + 345769864003212154666053120000 * siteMonomial x 0 1 0 0 5
      + 491566537196575371366036480000 * siteMonomial x 1 0 0 0 5 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock1, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 5 of the second family. -/
theorem faceDualSecond_term_5 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock5 1 1 3 x =
      -16692269820064366898580480000 * siteMonomial x 0 1 1 1 3 + 4258271597141278699637760000 *
      siteMonomial x 0 1 2 0 3 + 4258271597141278699637760000 * siteMonomial x 0 2 1 0 3
      + 16692269820064366898580480000 * siteMonomial x 1 0 0 2 3 - 4258271597141278699637760000 *
      siteMonomial x 1 0 1 1 3 - 4258271597141278699637760000 * siteMonomial x 1 1 0 1 3
      - 1253320458487153478323200000 * siteMonomial x 1 1 1 0 3 + 1253320458487153478323200000 *
      siteMonomial x 2 0 0 1 3 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock5, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 11 of the second family. -/
theorem faceDualSecond_term_11 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock11 2 1 1 x =
      2112396580208628685198080000 * siteMonomial x 0 2 2 1 1 - 1101798920505157156742400000 *
      siteMonomial x 0 2 3 0 1 - 1101798920505157156742400000 * siteMonomial x 0 3 2 0 1
      - 4224793160417257370396160000 * siteMonomial x 1 1 1 2 1 + 2203597841010314313484800000 *
      siteMonomial x 1 1 2 1 1 + 2203597841010314313484800000 * siteMonomial x 1 2 1 1 1
      + 576749225611209468568320000 * siteMonomial x 1 2 2 0 1 + 2112396580208628685198080000 *
      siteMonomial x 2 0 0 3 1 - 1101798920505157156742400000 * siteMonomial x 2 0 1 2 1
      - 1101798920505157156742400000 * siteMonomial x 2 1 0 2 1 - 1153498451222418937136640000 *
      siteMonomial x 2 1 1 1 1 + 576749225611209468568320000 * siteMonomial x 3 0 0 2 1 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock11, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 0 of the second family. -/
theorem faceDualSecond_term_0 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock0 0 0 6 x =
      1501270140976231083011688960000 * siteMonomial x 0 0 0 0 6 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock0, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 3 of the second family. -/
theorem faceDualSecond_term_3 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock3 1 0 4 x =
      -47246412588850000820666880000 * siteMonomial x 0 1 1 0 4 + 47246412588850000820666880000 *
      siteMonomial x 1 0 0 1 4 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock3, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 8 of the second family. -/
theorem faceDualSecond_term_8 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock8 2 0 2 x =
      129943569353583962764800000 * siteMonomial x 0 2 2 0 2 - 259887138707167925529600000 *
      siteMonomial x 1 1 1 1 2 + 129943569353583962764800000 * siteMonomial x 2 0 0 2 2 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock8, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 15 of the second family. -/
theorem faceDualSecond_term_15 (x : Fin 5 → ℝ) :
    nodeBlockTerm faceDualSecondBlock15 3 0 0 x =
      -411344030339066712960000 * siteMonomial x 0 3 3 0 0 + 1234032091017200138880000 *
      siteMonomial x 1 2 2 1 0 - 1234032091017200138880000 * siteMonomial x 2 1 1 2 0
      + 411344030339066712960000 * siteMonomial x 3 0 0 3 0 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualSecondBlock15, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

end DepolarizingThreshold
