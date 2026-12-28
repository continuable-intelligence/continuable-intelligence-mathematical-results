import DepolarizingThreshold.DecomposableFaceDualFirstTermsFive

/-! Monomial expansion of the block terms 6, 13, 1, 5, 11, 0, 3, 8, 15 of the first family of the
six-site dual pair in `y`.

Each lemma is one polynomial identity of degree six closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The monomials of block term 6 of the first family. -/
theorem faceDualFirst_term_6 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock6 0 4 2 y =
      4399768314811126209658498560000 * siteMonomial y 0 0 0 4 2 + 5343893689330350575895214080000 *
      siteMonomial y 0 0 1 3 2 + 2758315833376831173020636160000 * siteMonomial y 0 0 2 2 2
      + 690704629795538478293760000000 * siteMonomial y 0 0 3 1 2 + 70966408447575784379128320000 *
      siteMonomial y 0 0 4 0 2 + 5343893689330350575895214080000 * siteMonomial y 0 1 0 3 2
      + 5371458742560110217256396800000 * siteMonomial y 0 1 1 2 2
      + 1956735914501654341165486080000 * siteMonomial y 0 1 2 1 2
      + 252255605669478165751234560000 * siteMonomial y 0 1 3 0 2
      + 2758315833376831173020636160000 * siteMonomial y 0 2 0 2 2
      + 1956735914501654341165486080000 * siteMonomial y 0 2 1 1 2
      + 381639512176676335508014080000 * siteMonomial y 0 2 2 0 2 + 690704629795538478293760000000 *
      siteMonomial y 0 3 0 1 2 + 252255605669478165751234560000 * siteMonomial y 0 3 1 0 2
      + 70966408447575784379128320000 * siteMonomial y 0 4 0 0 2 + 1790486247520036739085465600000 *
      siteMonomial y 1 0 0 3 2 + 1956735914501654341165486080000 * siteMonomial y 1 0 1 2 2
      + 756766817008434497253703680000 * siteMonomial y 1 0 2 1 2 + 102688006674589932536893440000 *
      siteMonomial y 1 0 3 0 2 + 1956735914501654341165486080000 * siteMonomial y 1 1 0 2 2
      + 1526558048706705342032056320000 * siteMonomial y 1 1 1 1 2
      + 303952996726855607177533440000 * siteMonomial y 1 1 2 0 2 + 756766817008434497253703680000 *
      siteMonomial y 1 2 0 1 2 + 303952996726855607177533440000 * siteMonomial y 1 2 1 0 2
      + 102688006674589932536893440000 * siteMonomial y 1 3 0 0 2 + 381639512176676335508014080000 *
      siteMonomial y 2 0 0 2 2 + 303952996726855607177533440000 * siteMonomial y 2 0 1 1 2
      + 56175099344031355365565440000 * siteMonomial y 2 0 2 0 2 + 303952996726855607177533440000 *
      siteMonomial y 2 1 0 1 2 + 122524419453421523822530560000 * siteMonomial y 2 1 1 0 2
      + 56175099344031355365565440000 * siteMonomial y 2 2 0 0 2 + 40841473151140507940843520000 *
      siteMonomial y 3 0 0 1 2 + 14527658637548240214343680000 * siteMonomial y 3 0 1 0 2
      + 14527658637548240214343680000 * siteMonomial y 3 1 0 0 2 + 1604886922079571984744960000 *
      siteMonomial y 4 0 0 0 2 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock6, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 13 of the first family. -/
theorem faceDualFirst_term_13 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock13 1 4 0 y =
      -7408553824912455387555840000 * siteMonomial y 0 1 1 4 0 - 39332225178804861501788160000 *
      siteMonomial y 0 1 2 3 0 - 39569458377966904253859840000 * siteMonomial y 0 1 3 2 0
      - 14587706235241302190387200000 * siteMonomial y 0 1 4 1 0 - 1838069091715232257735680000 *
      siteMonomial y 0 1 5 0 0 - 39332225178804861501788160000 * siteMonomial y 0 2 1 3 0
      - 157001321736183625019781120000 * siteMonomial y 0 2 2 2 0 - 105158898839314128655872000000 *
      siteMonomial y 0 2 3 1 0 - 19373644326516690631495680000 * siteMonomial y 0 2 4 0 0
      - 39569458377966904253859840000 * siteMonomial y 0 3 1 2 0 - 105158898839314128655872000000 *
      siteMonomial y 0 3 2 1 0 - 35254079917185784737669120000 * siteMonomial y 0 3 3 0 0
      - 14587706235241302190387200000 * siteMonomial y 0 4 1 1 0 - 19373644326516690631495680000 *
      siteMonomial y 0 4 2 0 0 - 1838069091715232257735680000 * siteMonomial y 0 5 1 0 0
      + 7408553824912455387555840000 * siteMonomial y 1 0 0 5 0 + 39332225178804861501788160000 *
      siteMonomial y 1 0 1 4 0 + 39569458377966904253859840000 * siteMonomial y 1 0 2 3 0
      + 14587706235241302190387200000 * siteMonomial y 1 0 3 2 0 + 1838069091715232257735680000 *
      siteMonomial y 1 0 4 1 0 + 39332225178804861501788160000 * siteMonomial y 1 1 0 4 0
      + 104667547824122416679854080000 * siteMonomial y 1 1 1 3 0 - 38747288653033381262991360000 *
      siteMonomial y 1 1 3 1 0 - 9771382637218610431119360000 * siteMonomial y 1 1 4 0 0
      + 39569458377966904253859840000 * siteMonomial y 1 2 0 3 0 - 105762239751557354213007360000 *
      siteMonomial y 1 2 2 1 0 - 38985192688443927443435520000 * siteMonomial y 1 2 3 0 0
      + 14587706235241302190387200000 * siteMonomial y 1 3 0 2 0 - 38747288653033381262991360000 *
      siteMonomial y 1 3 1 1 0 - 38985192688443927443435520000 * siteMonomial y 1 3 2 0 0
      + 1838069091715232257735680000 * siteMonomial y 1 4 0 1 0 - 9771382637218610431119360000 *
      siteMonomial y 1 4 1 0 0 + 52333773912061208339927040000 * siteMonomial y 2 0 0 4 0
      + 105158898839314128655872000000 * siteMonomial y 2 0 1 3 0 + 58120932979550071894487040000 *
      siteMonomial y 2 0 2 2 0 + 9771382637218610431119360000 * siteMonomial y 2 0 3 1 0
      + 105158898839314128655872000000 * siteMonomial y 2 1 0 3 0 + 105762239751557354213007360000 *
      siteMonomial y 2 1 1 2 0 - 9826043962378694950840320000 * siteMonomial y 2 1 3 0 0
      + 58120932979550071894487040000 * siteMonomial y 2 2 0 2 0 - 21559512953894368163143680000 *
      siteMonomial y 2 2 2 0 0 + 9771382637218610431119360000 * siteMonomial y 2 3 0 1 0
      - 9826043962378694950840320000 * siteMonomial y 2 3 1 0 0 + 35254079917185784737669120000 *
      siteMonomial y 3 0 0 3 0 + 38985192688443927443435520000 * siteMonomial y 3 0 1 2 0
      + 9826043962378694950840320000 * siteMonomial y 3 0 2 1 0 + 38985192688443927443435520000 *
      siteMonomial y 3 1 0 2 0 + 14373008635929578775429120000 * siteMonomial y 3 1 1 1 0
      - 3621818183164335664128000000 * siteMonomial y 3 1 2 0 0 + 9826043962378694950840320000 *
      siteMonomial y 3 2 0 1 0 - 3621818183164335664128000000 * siteMonomial y 3 2 1 0 0
      + 7186504317964789387714560000 * siteMonomial y 4 0 0 2 0 + 3621818183164335664128000000 *
      siteMonomial y 4 0 1 1 0 + 3621818183164335664128000000 * siteMonomial y 4 1 0 1 0
      - 456491318547244431974400000 * siteMonomial y 4 1 1 0 0 + 456491318547244431974400000 *
      siteMonomial y 5 0 0 1 0 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock13, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 1 of the first family. -/
theorem faceDualFirst_term_1 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock1 0 1 5 y =
      3596967060852475444964567040000 * siteMonomial y 0 0 0 1 5 + 236187665343461299384834560000 *
      siteMonomial y 0 0 1 0 5 + 236187665343461299384834560000 * siteMonomial y 0 1 0 0 5
      + 548721828187354003350159360000 * siteMonomial y 1 0 0 0 5 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock1, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 5 of the first family. -/
theorem faceDualFirst_term_5 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock5 1 1 3 y =
      -627664418759539754588160000 * siteMonomial y 0 1 1 1 3 - 107912832039927075317760000 *
      siteMonomial y 0 1 2 0 3 - 107912832039927075317760000 * siteMonomial y 0 2 1 0 3
      + 627664418759539754588160000 * siteMonomial y 1 0 0 2 3 + 107912832039927075317760000 *
      siteMonomial y 1 0 1 1 3 + 107912832039927075317760000 * siteMonomial y 1 1 0 1 3
      - 320366447877770069299200000 * siteMonomial y 1 1 1 0 3 + 320366447877770069299200000 *
      siteMonomial y 2 0 0 1 3 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock5, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 11 of the first family. -/
theorem faceDualFirst_term_11 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock11 2 1 1 y =
      17161875033288887428761600000 * siteMonomial y 0 2 2 1 1 + 5921884028940624896348160000 *
      siteMonomial y 0 2 3 0 1 + 5921884028940624896348160000 * siteMonomial y 0 3 2 0 1
      - 34323750066577774857523200000 * siteMonomial y 1 1 1 2 1 - 11843768057881249792696320000 *
      siteMonomial y 1 1 2 1 1 - 11843768057881249792696320000 * siteMonomial y 1 2 1 1 1
      + 2044584357718559440803840000 * siteMonomial y 1 2 2 0 1 + 17161875033288887428761600000 *
      siteMonomial y 2 0 0 3 1 + 5921884028940624896348160000 * siteMonomial y 2 0 1 2 1
      + 5921884028940624896348160000 * siteMonomial y 2 1 0 2 1 - 4089168715437118881607680000 *
      siteMonomial y 2 1 1 1 1 + 2044584357718559440803840000 * siteMonomial y 3 0 0 2 1 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock11, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 0 of the first family. -/
theorem faceDualFirst_term_0 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock0 0 0 6 y =
      2734225790589278985108165120000 * siteMonomial y 0 0 0 0 6 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock0, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 3 of the first family. -/
theorem faceDualFirst_term_3 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock3 1 0 4 y =
      -1709187572098418281850880000 * siteMonomial y 0 1 1 0 4 + 1709187572098418281850880000 *
      siteMonomial y 1 0 0 1 4 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock3, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 8 of the first family. -/
theorem faceDualFirst_term_8 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock8 2 0 2 y =
      2214175021240297516646400000 * siteMonomial y 0 2 2 0 2 - 4428350042480595033292800000 *
      siteMonomial y 1 1 1 1 2 + 2214175021240297516646400000 * siteMonomial y 2 0 0 2 2 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock8, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 15 of the first family. -/
theorem faceDualFirst_term_15 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock15 3 0 0 y =
      -255752573363925073920000 * siteMonomial y 0 3 3 0 0 + 767257720091775221760000 *
      siteMonomial y 1 2 2 1 0 - 767257720091775221760000 * siteMonomial y 2 1 1 2 0
      + 255752573363925073920000 * siteMonomial y 3 0 0 3 0 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock15, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

end DepolarizingThreshold
