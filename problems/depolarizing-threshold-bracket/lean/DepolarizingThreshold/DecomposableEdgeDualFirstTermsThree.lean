import DepolarizingThreshold.DecomposableEdgeDualFirstTermsFour

/-! Monomial expansion of the block terms 4, 10 of the first family of the six-site dual pair in
`y`.

Each lemma is one polynomial identity of degree six closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The monomials of block term 4 of the first family. -/
theorem edgeDualFirst_term_4 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock4 0 3 3 y =
      479166674324691754992587271252480000 * siteMonomial y 0 0 0 3 3
      + 315326285067930632053258156185600000 * siteMonomial y 0 0 1 2 3
      + 73511266182631154299239535641600000 * siteMonomial y 0 0 2 1 3
      + 6651608883460346396718013294080000 * siteMonomial y 0 0 3 0 3
      + 315326285067930632053258156185600000 * siteMonomial y 0 1 0 2 3
      + 156170132698797311441078801157120000 * siteMonomial y 0 1 1 1 3
      + 15598401035872589824958227929600000 * siteMonomial y 0 1 2 0 3
      + 73511266182631154299239535641600000 * siteMonomial y 0 2 0 1 3
      + 15598401035872589824958227929600000 * siteMonomial y 0 2 1 0 3
      + 6651608883460346396718013294080000 * siteMonomial y 0 3 0 0 3
      + 78085066349398655720539400578560000 * siteMonomial y 1 0 0 2 3
      + 31196802071745179649916455859200000 * siteMonomial y 1 0 1 1 3
      + 3894831630121192099970390991360000 * siteMonomial y 1 0 2 0 3
      + 31196802071745179649916455859200000 * siteMonomial y 1 1 0 1 3
      + 7580755332425274001414338954240000 * siteMonomial y 1 1 1 0 3
      + 3894831630121192099970390991360000 * siteMonomial y 1 2 0 0 3
      + 3790377666212637000707169477120000 * siteMonomial y 2 0 0 1 3
      + 1048965924434036789649584263680000 * siteMonomial y 2 0 1 0 3
      + 1048965924434036789649584263680000 * siteMonomial y 2 1 0 0 3
      + 101036765492251887924756311040000 * siteMonomial y 3 0 0 0 3 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock4, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 10 of the first family. -/
theorem edgeDualFirst_term_10 (y : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualFirstBlock10 1 3 1 y =
      -7860467866060988585006739240960000 * siteMonomial y 0 1 1 3 1
      - 1885653657188269892200235888640000 * siteMonomial y 0 1 2 2 1
      + 1994238012967506637691385369600000 * siteMonomial y 0 1 3 1 1
      + 513543897098394271166902440960000 * siteMonomial y 0 1 4 0 1
      - 1885653657188269892200235888640000 * siteMonomial y 0 2 1 2 1
      - 333578885760976101386403686400000 * siteMonomial y 0 2 2 1 1
      + 166470615504997254646475397120000 * siteMonomial y 0 2 3 0 1
      + 1994238012967506637691385369600000 * siteMonomial y 0 3 1 1 1
      + 166470615504997254646475397120000 * siteMonomial y 0 3 2 0 1
      + 513543897098394271166902440960000 * siteMonomial y 0 4 1 0 1
      + 7860467866060988585006739240960000 * siteMonomial y 1 0 0 4 1
      + 1885653657188269892200235888640000 * siteMonomial y 1 0 1 3 1
      - 1994238012967506637691385369600000 * siteMonomial y 1 0 2 2 1
      - 513543897098394271166902440960000 * siteMonomial y 1 0 3 1 1
      + 1885653657188269892200235888640000 * siteMonomial y 1 1 0 3 1
      + 166789442880488050693201843200000 * siteMonomial y 1 1 1 2 1
      + 166470615504997254646475397120000 * siteMonomial y 1 1 2 1 1
      + 129136803349825365874880256000000 * siteMonomial y 1 1 3 0 1
      - 1994238012967506637691385369600000 * siteMonomial y 1 2 0 2 1
      + 166470615504997254646475397120000 * siteMonomial y 1 2 1 1 1
      - 343428551968079332600689530880000 * siteMonomial y 1 2 2 0 1
      - 513543897098394271166902440960000 * siteMonomial y 1 3 0 1 1
      + 129136803349825365874880256000000 * siteMonomial y 1 3 1 0 1
      + 166789442880488050693201843200000 * siteMonomial y 2 0 0 3 1
      - 332941231009994509292950794240000 * siteMonomial y 2 0 1 2 1
      - 129136803349825365874880256000000 * siteMonomial y 2 0 2 1 1
      - 332941231009994509292950794240000 * siteMonomial y 2 1 0 2 1
      + 171714275984039666300344765440000 * siteMonomial y 2 1 1 1 1
      - 132888923495465937833201817600000 * siteMonomial y 2 1 2 0 1
      - 129136803349825365874880256000000 * siteMonomial y 2 2 0 1 1
      - 132888923495465937833201817600000 * siteMonomial y 2 2 1 0 1
      + 171714275984039666300344765440000 * siteMonomial y 3 0 0 2 1
      + 132888923495465937833201817600000 * siteMonomial y 3 0 1 1 1
      + 132888923495465937833201817600000 * siteMonomial y 3 1 0 1 1
      - 34286493647634287025066854400000 * siteMonomial y 3 1 1 0 1
      + 34286493647634287025066854400000 * siteMonomial y 4 0 0 1 1 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualFirstBlock10, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

end DepolarizingThreshold
