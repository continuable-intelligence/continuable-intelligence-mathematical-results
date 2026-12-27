# Powers of seven with partial quotients at most five: doubling, the odd junction and carried fold systems

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `ZarembaSeven.lean`, which imports the 80 modules of `ZarembaSeven/`. The question, Zaremba's conjecture at bound 5 for every `7 ^ n` as T. B. Hughes asks it (Conjecture 5, item 2, Edition 7), is the
proposition `ZarembaSeven.Statement` (`ZarembaSeven/Statement.lean`), `∀ n : ℕ, 1 ≤ n → IsZaremba 5 (7 ^ n)`. The project proves the doubling
reduction `ZarembaSeven.statement_of_odd_shaped` (`ZarembaSeven/Doubling.lean`), the cases `Shaped 7`, `Shaped (7 ^ 3)` and
`IsZaremba 5 (7 ^ 7)`, the junction law of the odd step, the theorems on binary carried fold systems ending in
`ZarembaSeven.pure_name_empty_prod` (`ZarembaSeven/PureNameMinimal.lean`), the vanishing of carries `ZarembaSeven.carry_zero`
(`ZarembaSeven/CarryVanish.lean`) and the three-factor valuation law `ZarembaSeven.triple_least_twice`
(`ZarembaSeven/ThreeFactorValuation.lean`). The numbering below is that of the note.

## Formal scope

* `quotients a q` is the list of partial quotients of `a / q = [0; a₁, …, a_L]` produced by the Euclidean algorithm;
  `IsZaremba A q` says that some `a < q` coprime to `q` has all of them at most `A`. `Statement` is
  `∀ n, 1 ≤ n → IsZaremba 5 (7 ^ n)`; `statement_iff_source` (`Sanity.lean`) reads it back clause by clause as the
  conjecture is worded (`1 ≤ a < 7 ^ n`, `gcd(a, 7) = 1`).
* `Mat` is a 2 × 2 integer matrix `[[q, b], [a, s]]`; `mat w` is the continuant matrix of a word `w` (the product of the
  matrices `[[k, 1], [1, 0]]` over its letters), so that `q = den w`, `a = num w`, `a / q = [0; w]` and `b / q = [0; reverse w]`.
  `Letters w` says that every letter lies between one and five.
* `junctionMat X x e Y` is `X [[x, e], [1, 0]] Yᵀ`: for `e = 1` the matrix of `u ++ [x] ++ reverse v`, for `e = -1` the fold of
  `u` and `v` with the connector `x`.
* `StartA t`: `t` begins with a letter from two to four; `StartB t`: `t` begins with a one and a letter from one to three;
  `EndA t w`: `w` is `t` followed by a letter from two to four; `EndB t w`: `w` is `t` followed by a letter from one to three
  and a one. `Shaped q` says that `q` is the denominator of a word `w` with letters from one to five, a start of the form
  `StartA` or `StartB` and an end of the form `EndA` or `EndB`; `oddOrb_shapedList w` says the same of the list `w`.
* A binary carried fold system is the data of the hypotheses of `carried_levels_bits_from`: names `ι`, cofactors
  `s : ι → ℤ`, signs `ε`, connectors `x β U`, productions `X β`, `Y β : ι → ι` (`β ∈ {0, 1}`), links
  `Λ : Set (ι × ι × ℤ × ℤ)` and words `W n U : Mat`, with `W (2 n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W n (Y β U))`
  (`hW`), `(W n U).q = s U * 7 ^ n` (`hq`), `det (W n U) = ε U` (`hdet`), the forward values of two linked words differing by
  the link value (`hlink`: `c₁ (s B a_A - s A a_B) = c₂ s A s B 7 ^ n` for `(A, B, c₂, c₁) ∈ Λ`), the production links `hprod`,
  the balance identities `hε`, `hlam`, `hkap` and the closure `hclosed` of `Λ` under `X γ`. The hypothesis `hends` is
  the end window `q ≤ 6 b ∧ 7 b ≤ 6 q` at every level. A name of cofactor one carries a word of `7 ^ n` at every level.
* A system with a carry `ρ β U` replaces `hW` by `W (2 n + β) U = junctionMat (W n (X β U)) (x β U) (-1) (W (n - ρ β U) (Y β U))`
  for `n ≥ N₀ + ρ β U`; `ρ = 0` is the binary system.
* `OddTower` says that infinitely many odd `c` have `IsZaremba 5 (7 ^ c)`; `OddOrbTower c₀` says that every
  `7 ^ (2 ^ t (c₀ + 1) - 1)` is five-Zaremba.

* Theorem 1. `Shaped.isZaremba`, `Shaped.sq`, `shaped_seven` (`2 / 7 = [0; 3, 2]`), `shaped_seven_cube`
  (`72 / 343 = [0; 4, 1, 3, 4, 4]`).
* Corollary 2. For every `j`, `7 ^ (2 ^ j)` and `7 ^ (3 · 2 ^ j)` are five-Zaremba: induction on `j` with `Shaped.sq` from
  `shaped_seven` and `shaped_seven_cube`; the induction is argued in the note, its steps are the listed declarations.
* Theorem 3. `twisted_two_step_three` and `twisted_five_step_three`: `IsZaremba 5 (7 ^ 7)`, two fixed witnesses, instances of
  `twisted_two_step` and `twisted_step`.
* Theorem 4. `statement_of_odd_shaped` and its strong form `shaped_pow_seven`.
* Theorem 5. `junction_law`. Proposition 6. `shaped_odd_junction`.
* Theorem 7. `carried_levels_bits_from`; `carried_levels_bits_witness` shows that the hypotheses of `carried_levels_bits` are
  satisfiable.
* Proposition 8. `prod_lam_link` (the balance identity and the production links from `hW`, `hq`, `hdet`), through
  `prod_fold_identity`.
* Proposition 9. `fold_height_lower`, `fold_height_upper`, `even_row_data`.
* Proposition 10. `odd_core_set`, `pure_half_odd_demand`, `pure_odd_shapes`, `prod_window`.
* Proposition 11. `odd_row_half`, `half_link_two_adic`, `two_sheet_loc`, `two_sheet_no`.
* Proposition 12. `pure_odd_exchange`, `pure_second_level`, `digit_blind_empty`.
* Theorem 13. `pure_name_empty_prod` (no link set, no `hlam`, `hkap`, `hclosed`), with `pure_name_empty_core` (without
  `hkap`, `hclosed`) and `pure_name_empty` (all laws), through `three_half_dead` and `eight_two_dead`.
* Theorem 14. `no_congruence_certificate`, `middle_word_wall`, `oddOrb_classical_even`, `selfFold_junction_barrier`,
  `linkage_fold_blocked`, `pure_prefix_exclusion`, `pure_suffix_exclusion`.
* Proposition 15. `carried_levels_bits_seven`.
* Theorem 16. `oddOrb_tower_of_sys`, `oddOrb_sysY_oddTower_of_shift`, `oddOrb_oddTower_of_tower`, `oddTower_of_statement`.
* Theorem 17. (a) `carry_balance_split`, from `carry_balance` and `carry_fold_core`; (b) `fold_valuation_left`,
  `fold_valuation_right`; (c) `carry_zero`, `carry_binary`, `carry_pure_empty`.
* Proposition 18. `triple_least_twice`, through `triple_least_left`, `triple_least_mid`, `triple_least_right` and `triple_q_entry`.

| Note | Lean declarations |
| --- | --- |
| Theorem 1 | `ZarembaSeven.Shaped`, `ZarembaSeven.Shaped.isZaremba`, `ZarembaSeven.Shaped.sq`, `ZarembaSeven.shaped_seven`, `ZarembaSeven.shaped_seven_cube`, `ZarembaSeven.shaped_seven_sq`, `ZarembaSeven.StartA`, `ZarembaSeven.StartB`, `ZarembaSeven.EndA`, `ZarembaSeven.EndB`, `ZarembaSeven.fold_word`, `ZarembaSeven.isZaremba_word` |
| Corollary 2 | `ZarembaSeven.Shaped.sq`, `ZarembaSeven.shaped_seven`, `ZarembaSeven.shaped_seven_cube`, `ZarembaSeven.Shaped.isZaremba` |
| Theorem 3 | `ZarembaSeven.twisted_two_step_three`, `ZarembaSeven.twisted_five_step_three`, `ZarembaSeven.twisted_two_step`, `ZarembaSeven.twisted_step` |
| Theorem 4 | `ZarembaSeven.statement_of_odd_shaped`, `ZarembaSeven.shaped_pow_seven`, `ZarembaSeven.Statement`, `ZarembaSeven.IsZaremba`, `ZarembaSeven.quotients`, `ZarembaSeven.statement_iff_source` |
| Theorem 5 | `ZarembaSeven.junction_law`, `ZarembaSeven.junctionMat`, `ZarembaSeven.junction`, `ZarembaSeven.partner_step_seventy_two` |
| Proposition 6 | `ZarembaSeven.shaped_odd_junction`, `ZarembaSeven.shaped_seven_cube` |
| Theorem 7 | `ZarembaSeven.carried_levels_bits_from`, `ZarembaSeven.carried_levels_bits`, `ZarembaSeven.carried_levels_bits_witness`, `ZarembaSeven.carried_levels` |
| Proposition 8 | `ZarembaSeven.prod_fold_identity`, `ZarembaSeven.prod_lam_link` |
| Proposition 9 | `ZarembaSeven.fold_height_lower`, `ZarembaSeven.fold_height_upper`, `ZarembaSeven.even_row_data`, `ZarembaSeven.GcdClosed` |
| Proposition 10 | `ZarembaSeven.odd_core_set`, `ZarembaSeven.pure_half_odd_demand`, `ZarembaSeven.pure_odd_shapes`, `ZarembaSeven.prod_window`, `ZarembaSeven.shaped_window`, `ZarembaSeven.link_window`, `ZarembaSeven.oddOrb_shapedList` |
| Proposition 11 | `ZarembaSeven.odd_row_half`, `ZarembaSeven.half_link_two_adic`, `ZarembaSeven.two_sheet_loc`, `ZarembaSeven.two_sheet_no`, `ZarembaSeven.OddHalf` |
| Proposition 12 | `ZarembaSeven.pure_odd_exchange`, `ZarembaSeven.pure_second_level`, `ZarembaSeven.link_exchange_12`, `ZarembaSeven.link_exchange_23`, `ZarembaSeven.link_exchange_34`, `ZarembaSeven.digit_blind_empty`, `ZarembaSeven.pure_three_half` |
| Theorem 13 | `ZarembaSeven.pure_name_empty_prod`, `ZarembaSeven.pure_name_empty_core`, `ZarembaSeven.pure_name_empty`, `ZarembaSeven.three_half_dead`, `ZarembaSeven.pure_odd_one_two_core`, `ZarembaSeven.pure_two_dead_core`, `ZarembaSeven.pure_odd_one_two`, `ZarembaSeven.three_link_dead`, `ZarembaSeven.two_odd_core`, `ZarembaSeven.eight_two_dead` |
| Theorem 14 | `ZarembaSeven.no_congruence_certificate`, `ZarembaSeven.middle_word_wall`, `ZarembaSeven.Pos`, `ZarembaSeven.oddOrb_classical_even`, `ZarembaSeven.selfFold_junction_barrier`, `ZarembaSeven.linkage_fold_blocked`, `ZarembaSeven.pure_prefix_exclusion`, `ZarembaSeven.pure_suffix_exclusion` |
| Proposition 15 | `ZarembaSeven.carried_levels_bits_seven`, `ZarembaSeven.W7` |
| Theorem 16 | `ZarembaSeven.oddOrb_tower_of_sys`, `ZarembaSeven.oddOrb_sysY_oddTower_of_shift`, `ZarembaSeven.oddOrb_sysY_shift`, `ZarembaSeven.oddOrb_levels_shaped`, `ZarembaSeven.oddOrb_fold_shaped`, `ZarembaSeven.oddOrb_oddTower_of_tower`, `ZarembaSeven.OddOrbTower`, `ZarembaSeven.OddTower`, `ZarembaSeven.oddTower_of_statement`, `ZarembaSeven.oddTower_iff_infinite` |
| Theorem 17 | `ZarembaSeven.carry_balance_split`, `ZarembaSeven.carry_balance`, `ZarembaSeven.carry_fold_core`, `ZarembaSeven.fold_valuation_left`, `ZarembaSeven.fold_valuation_right`, `ZarembaSeven.carry_zero`, `ZarembaSeven.carry_binary`, `ZarembaSeven.carry_pure_empty` |
| Proposition 18 | `ZarembaSeven.triple_least_twice`, `ZarembaSeven.triple_least_left`, `ZarembaSeven.triple_least_mid`, `ZarembaSeven.triple_least_right`, `ZarembaSeven.triple_q_entry` |
| Definitions of Section 1 | `ZarembaSeven.Mat`, `ZarembaSeven.mat`, `ZarembaSeven.den`, `ZarembaSeven.num`, `ZarembaSeven.Letters`, `ZarembaSeven.IsZaremba`, `ZarembaSeven.quotients`, `ZarembaSeven.Statement` |

## Modules

* `Statement.lean`, `Words.lean`, `Sanity.lean`: the question, continuant matrices, the reading of each clause and fixed
  instances.
* `Doubling.lean`: shapes, the doubling and the reduction (Theorems 1, 4, Proposition 6). `Twisted.lean`, `TwistedLayer.lean`,
  `ReverseState.lean`, `Raney.lean`, `Machine.lean`, `Runs.lean`, `Forbidden.lean`, `Certificate.lean`: twisted folds and
  their reading by the Raney layer (Theorem 3).
* `Junction.lean`, `OddLaws.lean`, `Lifts.lean`, `Lineage.lean`, `Barriers.lean`: the junction law and the laws of folds
  (Theorem 5).
* `Carried.lean`, `CarriedBits.lean`, `CarriedBitsFrom.lean`: level assembly (Theorem 7).
* `LetteredLaws.lean`, `PureDemand.lean`, `RowShape.lean`, `PureHalf.lean`, `OddCore.lean`, `OddCoreSet.lean`,
  `FiveFreeDemand.lean`, `OddRow*.lean`, `OddSide*.lean`, `HalfLinkTwoAdic.lean`, `TwoSheetLoc.lean`, `PureRowLaws.lean`,
  `PureExchange.lean`, `LinkExchange.lean`, `PureNameEmpty.lean`, `PureNameMinimal.lean`: binary carried systems
  (Propositions 8 to 12, Theorem 13, Proposition 15).
* `CarryFold.lean`, `CarryVanish.lean`: productions with a carry (Theorem 17). `ThreeFactorValuation.lean`: productions
  with three factors (Proposition 18).
* `Residues.lean`, `Glue.lean`, `OddOrbitNo.lean`, `SelfFoldBarrier.lean`, `Linkage.lean`: obstructions (Theorem 14).
* `OddOrbit.lean`, `OddOrbitTower.lean`, `OddOrbitSysLaws.lean`, `OddOrbitSysYShift.lean`: tower systems (Theorem 16).

No third-party code is copied or adapted. The middle-word wall (`middle_word_wall`) follows a statement written for the prime
eleven in the README of the repository Svyable/zaremba-fold (commit 907cc4821c05), read as text; its code was not used. The classical-fold obstruction
`oddOrb_classical_even` is Lemma 3(2) of T. B. Hughes (Edition 7), read, with our proof; `twisted_two_step` and `twisted_step`
formalize the twisted fold of the same lemma.

## Outside the Lean project

### Argued in the note

* Corollary 2: the induction on `j`.
* The reading of the carried fold systems as constructions of the odd powers: a system with a name of cofactor one whose words are
  shaped lists at every level `n ≥ N₀` gives `Shaped (7 ^ n)` for every such `n`.

### Cited from the literature

* T. B. Hughes, *Zaremba's Conjecture at Bound 5 for Powers of 7 through Odd Part 41 and Exponents 43 and 86*, Edition 7
  (2026), mathdiscoveries.org: the question (Conjecture 5, item 2), the doubling (Proposition 4), the classical folds and the
  twisted fold (Lemma 3), and Theorem 1 (bound 5 for every exponent with odd part at most 41, and for the exponents 43 and 86).
* T. Correia, Zenodo, doi:10.5281/zenodo.24867026, v2.0 (2026), record description: witnesses for the odd parts 43 and 45.
* E. Dubno, *Zaremba's conjecture for geometric sequences: an algorithm*, Amer. Math. Monthly 131 (2024), 530–535, arXiv:2310.11279.
* T. Komatsu, *On a Zaremba's conjecture for powers*, Sarajevo J. Math. 1 (2005), 9–13, Zbl 1068.11004 (cited as in Hughes, Edition 7).
* The README of the repository Svyable/zaremba-fold at commit 907cc4821c05 (2026).
* Z. Wang, *Bounded continued fractions for powers of seven*, Hexagon [`2612.03262v1`](https://hexagonmath.org/2612.03262v1) (17 December 2026, unrefereed): bound 5 through odd part 73, bound 4 through 53, bound 3 through 39.
* `SU-sakana/inazuma-7`, [repository](https://github.com/SU-sakana/inazuma-7) (first public commit 20 December 2026): unrefereed, non-formally-verified computational claim of bound 5 through 99, bound 4 through 59, bound 3 through 41, citing Wang's Lemma 3; no priority claim.
