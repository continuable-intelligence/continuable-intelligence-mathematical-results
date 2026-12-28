import DepolarizingThreshold.DecomposableFaceDualFirstTermsSix

/-! Monomial expansion of the block terms 9, 2, 7, 14 of the first family of the six-site dual pair
in `y`.

Each lemma is one polynomial identity of degree six closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The monomials of block term 9 of the first family. -/
theorem faceDualFirst_term_9 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock9 0 5 1 y =
      460261830515619653640460800000 * siteMonomial y 0 0 0 5 1 + 557636929983632402282304000000 *
      siteMonomial y 0 0 1 4 1 + 330700177279835913442406400000 * siteMonomial y 0 0 2 3 1
      + 110294903390953878423244800000 * siteMonomial y 0 0 3 2 1 + 21485647928353435509888000000 *
      siteMonomial y 0 0 4 1 1 + 1976839287231796126087680000 * siteMonomial y 0 0 5 0 1
      + 557636929983632402282304000000 * siteMonomial y 0 1 0 4 1 + 796159967584078114305177600000 *
      siteMonomial y 0 1 1 3 1 + 434423412402049922567500800000 * siteMonomial y 0 1 2 2 1
      + 89876276630799469128345600000 * siteMonomial y 0 1 3 1 1 + 5155918551193511329459200000 *
      siteMonomial y 0 1 4 0 1 + 330700177279835913442406400000 * siteMonomial y 0 2 0 3 1
      + 434423412402049922567500800000 * siteMonomial y 0 2 1 2 1 + 177786047034516572903577600000 *
      siteMonomial y 0 2 2 1 1 + 18596869086868175367244800000 * siteMonomial y 0 2 3 0 1
      + 110294903390953878423244800000 * siteMonomial y 0 3 0 2 1 + 89876276630799469128345600000 *
      siteMonomial y 0 3 1 1 1 + 18596869086868175367244800000 * siteMonomial y 0 3 2 0 1
      + 21485647928353435509888000000 * siteMonomial y 0 4 0 1 1 + 5155918551193511329459200000 *
      siteMonomial y 0 4 1 0 1 + 1976839287231796126087680000 * siteMonomial y 0 5 0 0 1
      + 199039991896019528576294400000 * siteMonomial y 1 0 0 4 1 + 289615608268033281711667200000 *
      siteMonomial y 1 0 1 3 1 + 134814414946199203692518400000 * siteMonomial y 1 0 2 2 1
      + 20623674204774045317836800000 * siteMonomial y 1 0 3 1 1 + 229458291895656449510400000 *
      siteMonomial y 1 0 4 0 1 + 289615608268033281711667200000 * siteMonomial y 1 1 0 3 1
      + 355572094069033145807155200000 * siteMonomial y 1 1 1 2 1 + 111581214521209052203468800000 *
      siteMonomial y 1 1 2 1 1 + 5887553402042204374886400000 * siteMonomial y 1 1 3 0 1
      + 134814414946199203692518400000 * siteMonomial y 1 2 0 2 1 + 111581214521209052203468800000 *
      siteMonomial y 1 2 1 1 1 + 18094258528595456256230400000 * siteMonomial y 1 2 2 0 1
      + 20623674204774045317836800000 * siteMonomial y 1 3 0 1 1 + 5887553402042204374886400000 *
      siteMonomial y 1 3 1 0 1 + 229458291895656449510400000 * siteMonomial y 1 4 0 0 1
      + 59262015678172190967859200000 * siteMonomial y 2 0 0 3 1 + 55790607260604526101734400000 *
      siteMonomial y 2 0 1 2 1 + 8831330103063306562329600000 * siteMonomial y 2 0 2 1 1
      - 1288344766169610495820800000 * siteMonomial y 2 0 3 0 1 + 55790607260604526101734400000 *
      siteMonomial y 2 1 0 2 1 + 36188517057190912512460800000 * siteMonomial y 2 1 1 1 1
      + 2880937609982985287577600000 * siteMonomial y 2 1 2 0 1 + 8831330103063306562329600000 *
      siteMonomial y 2 2 0 1 1 + 2880937609982985287577600000 * siteMonomial y 2 2 1 0 1
      - 1288344766169610495820800000 * siteMonomial y 2 3 0 0 1 + 6031419509531818752076800000 *
      siteMonomial y 3 0 0 2 1 + 1920625073321990191718400000 * siteMonomial y 3 0 1 1 1
      - 419273048722895336217600000 * siteMonomial y 3 0 2 0 1 + 1920625073321990191718400000 *
      siteMonomial y 3 1 0 1 1 + 814371768878212612454400000 * siteMonomial y 3 1 1 0 1
      - 419273048722895336217600000 * siteMonomial y 3 2 0 0 1 + 203592942219553153113600000 *
      siteMonomial y 4 0 0 1 1 + 103193475413092751462400000 * siteMonomial y 4 0 1 0 1
      + 103193475413092751462400000 * siteMonomial y 4 1 0 0 1 + 32999954829773462369280000 *
      siteMonomial y 5 0 0 0 1 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock9, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 2 of the first family. -/
theorem faceDualFirst_term_2 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock2 0 2 4 y =
      4999758343133073950374848000000 * siteMonomial y 0 0 0 2 4 + 1929399538749796540233907200000 *
      siteMonomial y 0 0 1 1 4 + 181417037977819596545579520000 * siteMonomial y 0 0 2 0 4
      + 1929399538749796540233907200000 * siteMonomial y 0 1 0 1 4
      + 701053373332272308603535360000 * siteMonomial y 0 1 1 0 4 + 181417037977819596545579520000 *
      siteMonomial y 0 2 0 0 4 + 701053373332272308603535360000 * siteMonomial y 1 0 0 1 4
      + 95131762662109702493076480000 * siteMonomial y 1 0 1 0 4 + 95131762662109702493076480000 *
      siteMonomial y 1 1 0 0 4 + 150343580430435352917841920000 * siteMonomial y 2 0 0 0 4 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock2, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 7 of the first family. -/
theorem faceDualFirst_term_7 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock7 1 2 2 y =
      -26350368877555159062159360000 * siteMonomial y 0 1 1 2 2 - 8877370594479811498137600000 *
      siteMonomial y 0 1 2 1 2 + 4434736355132440361978880000 * siteMonomial y 0 1 3 0 2
      - 8877370594479811498137600000 * siteMonomial y 0 2 1 1 2 - 1541098975274411652495360000 *
      siteMonomial y 0 2 2 0 2 + 4434736355132440361978880000 * siteMonomial y 0 3 1 0 2
      + 26350368877555159062159360000 * siteMonomial y 1 0 0 3 2 + 8877370594479811498137600000 *
      siteMonomial y 1 0 1 2 2 - 4434736355132440361978880000 * siteMonomial y 1 0 2 1 2
      + 8877370594479811498137600000 * siteMonomial y 1 1 0 2 2 + 1519079608916536706703360000 *
      siteMonomial y 1 1 2 0 2 - 4434736355132440361978880000 * siteMonomial y 1 2 0 1 2
      + 1519079608916536706703360000 * siteMonomial y 1 2 1 0 2 + 1541098975274411652495360000 *
      siteMonomial y 2 0 0 2 2 - 1519079608916536706703360000 * siteMonomial y 2 0 1 1 2
      - 1519079608916536706703360000 * siteMonomial y 2 1 0 1 2 - 766778802276569854740480000 *
      siteMonomial y 2 1 1 0 2 + 766778802276569854740480000 * siteMonomial y 3 0 0 1 2 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock7, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 14 of the first family. -/
theorem faceDualFirst_term_14 (y : Fin 5 → ℝ) :
    nodeBlockTerm faceDualFirstBlock14 2 2 0 y =
      14769111122639262535680000 * siteMonomial y 0 2 2 2 0 - 20946254310102883000320000 *
      siteMonomial y 0 2 3 1 0 + 3665222488025997926400000 * siteMonomial y 0 2 4 0 0
      - 20946254310102883000320000 * siteMonomial y 0 3 2 1 0 + 16323564902731380449280000 *
      siteMonomial y 0 3 3 0 0 + 3665222488025997926400000 * siteMonomial y 0 4 2 0 0
      - 29538222245278525071360000 * siteMonomial y 1 1 1 3 0 + 41892508620205766000640000 *
      siteMonomial y 1 1 2 2 0 - 7330444976051995852800000 * siteMonomial y 1 1 3 1 0
      + 41892508620205766000640000 * siteMonomial y 1 2 1 2 0 - 16323564902731380449280000 *
      siteMonomial y 1 2 2 1 0 - 5576610469592858849280000 * siteMonomial y 1 2 3 0 0
      - 7330444976051995852800000 * siteMonomial y 1 3 1 1 0 - 5576610469592858849280000 *
      siteMonomial y 1 3 2 0 0 + 14769111122639262535680000 * siteMonomial y 2 0 0 4 0
      - 20946254310102883000320000 * siteMonomial y 2 0 1 3 0 + 3665222488025997926400000 *
      siteMonomial y 2 0 2 2 0 - 20946254310102883000320000 * siteMonomial y 2 1 0 3 0
      - 16323564902731380449280000 * siteMonomial y 2 1 1 2 0 + 11153220939185717698560000 *
      siteMonomial y 2 1 2 1 0 + 3665222488025997926400000 * siteMonomial y 2 2 0 2 0
      + 11153220939185717698560000 * siteMonomial y 2 2 1 1 0 + 1029088592990069299200000 *
      siteMonomial y 2 2 2 0 0 + 16323564902731380449280000 * siteMonomial y 3 0 0 3 0
      - 5576610469592858849280000 * siteMonomial y 3 0 1 2 0 - 5576610469592858849280000 *
      siteMonomial y 3 1 0 2 0 - 2058177185980138598400000 * siteMonomial y 3 1 1 1 0
      + 1029088592990069299200000 * siteMonomial y 4 0 0 2 0 := by
  simp only [nodeBlockTerm, siteMonomial, faceDualFirstBlock14, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

end DepolarizingThreshold
