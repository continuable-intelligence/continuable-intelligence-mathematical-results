import DepolarizingThreshold.DecomposableFaceDualFirstTermsFour

/-! Monomial expansion of the block terms 4, 10 of the first family of the six-site dual pair in
`y`.

Each lemma is one polynomial identity of degree six closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The monomials of block term 4 of the first family. -/
theorem faceDualFirst_term_4 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock4 0 3 3 y =
      4786546907112971782616455680000 * siteMonomial y 0 0 0 3 3 + 3143020707320746465713692160000 *
      siteMonomial y 0 0 1 2 3 + 734045227876209198583272960000 * siteMonomial y 0 0 2 1 3
      + 66680482858539736734766080000 * siteMonomial y 0 0 3 0 3 + 3143020707320746465713692160000 *
      siteMonomial y 0 1 0 2 3 + 1570225240000728127265310720000 * siteMonomial y 0 1 1 1 3
      + 157838537916408807646917120000 * siteMonomial y 0 1 2 0 3 + 734045227876209198583272960000 *
      siteMonomial y 0 2 0 1 3 + 157838537916408807646917120000 * siteMonomial y 0 2 1 0 3
      + 66680482858539736734766080000 * siteMonomial y 0 3 0 0 3 + 785112620000364063632655360000 *
      siteMonomial y 1 0 0 2 3 + 315677075832817615293834240000 * siteMonomial y 1 0 1 1 3
      + 40653780903790857618900480000 * siteMonomial y 1 0 2 0 3 + 315677075832817615293834240000 *
      siteMonomial y 1 1 0 1 3 + 80660679408165284049024000000 * siteMonomial y 1 1 1 0 3
      + 40653780903790857618900480000 * siteMonomial y 1 2 0 0 3 + 40330339704082642024512000000 *
      siteMonomial y 2 0 0 1 3 + 12148867583305303509457920000 * siteMonomial y 2 0 1 0 3
      + 12148867583305303509457920000 * siteMonomial y 2 1 0 0 3 + 1400727881326051902504960000 *
      siteMonomial y 3 0 0 0 3 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock4, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 10 of the first family. -/
theorem faceDualFirst_term_10 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock10 1 3 1 y =
      -78643922319022889698283520000 * siteMonomial y 0 1 1 3 1 - 18825616231893653264271360000 *
      siteMonomial y 0 1 2 2 1 + 19932101892973385458836480000 * siteMonomial y 0 1 3 1 1
      + 5122881744072042578411520000 * siteMonomial y 0 1 4 0 1 - 18825616231893653264271360000 *
      siteMonomial y 0 2 1 2 1 - 3335663851924353039175680000 * siteMonomial y 0 2 2 1 1
      + 1660458455649771610106880000 * siteMonomial y 0 2 3 0 1 + 19932101892973385458836480000 *
      siteMonomial y 0 3 1 1 1 + 1660458455649771610106880000 * siteMonomial y 0 3 2 0 1
      + 5122881744072042578411520000 * siteMonomial y 0 4 1 0 1 + 78643922319022889698283520000 *
      siteMonomial y 1 0 0 4 1 + 18825616231893653264271360000 * siteMonomial y 1 0 1 3 1
      - 19932101892973385458836480000 * siteMonomial y 1 0 2 2 1 - 5122881744072042578411520000 *
      siteMonomial y 1 0 3 1 1 + 18825616231893653264271360000 * siteMonomial y 1 1 0 3 1
      + 1667831925962176519587840000 * siteMonomial y 1 1 1 2 1 + 1660458455649771610106880000 *
      siteMonomial y 1 1 2 1 1 + 1285727115662690454005760000 * siteMonomial y 1 1 3 0 1
      - 19932101892973385458836480000 * siteMonomial y 1 2 0 2 1 + 1660458455649771610106880000 *
      siteMonomial y 1 2 1 1 1 - 3432925577056419602841600000 * siteMonomial y 1 2 2 0 1
      - 5122881744072042578411520000 * siteMonomial y 1 3 0 1 1 + 1285727115662690454005760000 *
      siteMonomial y 1 3 1 0 1 + 1667831925962176519587840000 * siteMonomial y 2 0 0 3 1
      - 3320916911299543220213760000 * siteMonomial y 2 0 1 2 1 - 1285727115662690454005760000 *
      siteMonomial y 2 0 2 1 1 - 3320916911299543220213760000 * siteMonomial y 2 1 0 2 1
      + 1716462788528209801420800000 * siteMonomial y 2 1 1 1 1 - 1324968348966200126530560000 *
      siteMonomial y 2 1 2 0 1 - 1285727115662690454005760000 * siteMonomial y 2 2 0 1 1
      - 1324968348966200126530560000 * siteMonomial y 2 2 1 0 1 + 1716462788528209801420800000 *
      siteMonomial y 3 0 0 2 1 + 1324968348966200126530560000 * siteMonomial y 3 0 1 1 1
      + 1324968348966200126530560000 * siteMonomial y 3 1 0 1 1 - 341451252462342146457600000 *
      siteMonomial y 3 1 1 0 1 + 341451252462342146457600000 * siteMonomial y 4 0 0 1 1 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock10, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

end DepolarizingThreshold
