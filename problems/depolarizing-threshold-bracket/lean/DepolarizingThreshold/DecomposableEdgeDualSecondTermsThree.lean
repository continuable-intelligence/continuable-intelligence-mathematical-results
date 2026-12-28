import DepolarizingThreshold.DecomposableEdgeDualSecondTermsFour

/-! Monomial expansion of the block terms 4, 10 of the second family of the six-site dual pair in
`x`.

Each lemma is one polynomial identity of degree six closed by `ring`. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The monomials of block term 4 of the second family. -/
theorem edgeDualSecond_term_4 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock4 0 3 3 x =
      558975309729657908189876579704320000 * siteMonomial x 0 0 0 3 3
      + 437826541312191982028095590635520000 * siteMonomial x 0 0 1 2 3
      + 119196694980021502839453704248320000 * siteMonomial x 0 0 2 1 3
      + 9715112985374803199541441876480000 * siteMonomial x 0 0 3 0 3
      + 437826541312191982028095590635520000 * siteMonomial x 0 1 0 2 3
      + 277672425408900555546267902085120000 * siteMonomial x 0 1 1 1 3
      + 38218200924594007124804958359040000 * siteMonomial x 0 1 2 0 3
      + 119196694980021502839453704248320000 * siteMonomial x 0 2 0 1 3
      + 38218200924594007124804958359040000 * siteMonomial x 0 2 1 0 3
      + 9715112985374803199541441876480000 * siteMonomial x 0 3 0 0 3
      + 138836212704450277773133951042560000 * siteMonomial x 1 0 0 2 3
      + 76436401849188014249609916718080000 * siteMonomial x 1 0 1 1 3
      + 6766889106726147872665919623680000 * siteMonomial x 1 0 2 0 3
      + 76436401849188014249609916718080000 * siteMonomial x 1 1 0 1 3
      + 23490522319595228462094184581120000 * siteMonomial x 1 1 1 0 3
      + 6766889106726147872665919623680000 * siteMonomial x 1 2 0 0 3
      + 11745261159797614231047092290560000 * siteMonomial x 2 0 0 1 3
      + 372392090580363581088874206720000 * siteMonomial x 2 0 1 0 3
      + 372392090580363581088874206720000 * siteMonomial x 2 1 0 0 3
      + 757831563993244437843702105600000 * siteMonomial x 3 0 0 0 3 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock4, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

/-- The monomials of block term 10 of the second family. -/
theorem edgeDualSecond_term_10 (x : Fin 5 → ℝ) :
    nodeBlockTerm edgeDualSecondBlock10 1 3 1 x =
      -108336436524715584313636356096000 * siteMonomial x 0 1 1 3 1
      + 272611506569775771399160117248000 * siteMonomial x 0 1 2 2 1
      + 79986370074376376523842380800000 * siteMonomial x 0 1 3 1 1
      - 10554310066552606747334476800000 * siteMonomial x 0 1 4 0 1
      + 272611506569775771399160117248000 * siteMonomial x 0 2 1 2 1
      - 531219181558535090091050397696000 * siteMonomial x 0 2 2 1 1
      - 99098168523285370106536925184000 * siteMonomial x 0 2 3 0 1
      + 79986370074376376523842380800000 * siteMonomial x 0 3 1 1 1
      - 99098168523285370106536925184000 * siteMonomial x 0 3 2 0 1
      - 10554310066552606747334476800000 * siteMonomial x 0 4 1 0 1
      + 108336436524715584313636356096000 * siteMonomial x 1 0 0 4 1
      - 272611506569775771399160117248000 * siteMonomial x 1 0 1 3 1
      - 79986370074376376523842380800000 * siteMonomial x 1 0 2 2 1
      + 10554310066552606747334476800000 * siteMonomial x 1 0 3 1 1
      - 272611506569775771399160117248000 * siteMonomial x 1 1 0 3 1
      + 265609590779267545045525198848000 * siteMonomial x 1 1 1 2 1
      - 99098168523285370106536925184000 * siteMonomial x 1 1 2 1 1
      + 38828441240953051966803274752000 * siteMonomial x 1 1 3 0 1
      - 79986370074376376523842380800000 * siteMonomial x 1 2 0 2 1
      - 99098168523285370106536925184000 * siteMonomial x 1 2 1 1 1
      - 94823721909248910451503482880000 * siteMonomial x 1 2 2 0 1
      + 10554310066552606747334476800000 * siteMonomial x 1 3 0 1 1
      + 38828441240953051966803274752000 * siteMonomial x 1 3 1 0 1
      + 265609590779267545045525198848000 * siteMonomial x 2 0 0 3 1
      + 198196337046570740213073850368000 * siteMonomial x 2 0 1 2 1
      - 38828441240953051966803274752000 * siteMonomial x 2 0 2 1 1
      + 198196337046570740213073850368000 * siteMonomial x 2 1 0 2 1
      + 47411860954624455225751741440000 * siteMonomial x 2 1 1 1 1
      + 18421695304647892880907626496000 * siteMonomial x 2 1 2 0 1
      - 38828441240953051966803274752000 * siteMonomial x 2 2 0 1 1
      + 18421695304647892880907626496000 * siteMonomial x 2 2 1 0 1
      + 47411860954624455225751741440000 * siteMonomial x 3 0 0 2 1
      - 18421695304647892880907626496000 * siteMonomial x 3 0 1 1 1
      - 18421695304647892880907626496000 * siteMonomial x 3 1 0 1 1
      - 2386492979860859450195100672000 * siteMonomial x 3 1 1 0 1
      + 2386492979860859450195100672000 * siteMonomial x 4 0 0 1 1 := by
  simp only [nodeBlockTerm, siteMonomial, edgeDualSecondBlock10, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.val_zero, Fin.val_succ,
    add_zero]
  push_cast
  ring

end DepolarizingThreshold
