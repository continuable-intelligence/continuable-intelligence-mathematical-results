# The exact maximum in Lundberg’s family

The family `ε z^n + q + conj q` and its restriction to the `n` lines `Im z^n = 0` are E. Lundberg's, *The valence of
harmonic polynomials viewed through the probabilistic lens*, [arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2), Sections 3 and 4.1-4.2. This Lean
project proves that in the column `deg q = 2`, for every `n ≥ 3`, every member has at most `3n` zeros, and at most
`3n + 2` zeros when `n ≡ 2 (mod 4)`, and that some member attains this value, so it is the exact maximum of the family.

## Build

```sh
lake exe cache get
lake build
```

The entry point is `LundbergFamilyCap.lean`.

| Module | Content |
| --- | --- |
| `LundbergFamilyCap.Statement` | the family, the cap, the yes-object (slope above 3), the statement |
| `LundbergFamilyCap.Sanity` | values of the cap, degrees, the hypotheses together, degenerate objects, the statement excludes the yes-object |
| `LundbergFamilyCap.Arc` | at most (N + 1)/2 of N equally spaced angles in an open half circle |
| `LundbergFamilyCap.Line` | real roots of e u^n + a u² + b u + c: at most 4, at most 2 when e a ≥ 0 (even n ≥ 4) |
| `LundbergFamilyCap.Count` | the zeros lie on the n lines; at most 2n + 2G zeros |
| `LundbergFamilyCap.Main` | the count G of the lines with ε(−1)^j a_j < 0; the main theorem |
| `LundbergFamilyCap.OddCap` | odd n: at most 3 roots per line and 3n zeros; all n ≥ 3: the cap |
| `LundbergFamilyCap.Sharp` | the explicit members with at least 3n and 3n + 2 zeros; the cap is attained; the maximum and its limit slope 3 |
| `HarmonicValenceTwo.*` | The construction with at least 3n zeros, including Statement, RealLine and Lines |
| `WilmshurstColumnTwo.*` | The construction with at least 3n + 2 zeros for n ≡ 2 (mod 4), including Statement, RealLine, Lines and Main |

## Formal scope

`LundbergFamilyCap.main` proves `Statement`: for every `n ≥ 3` with `n % 2 = 0`, every real `ε ≠ 0` and all complex
`α ≠ 0`, `β`, `γ`, if the zero set of `h = p + conj q`, `p = ε z^n + q`, `q = α z² + β z + γ`, is finite, then it has
at most `capValue n` points, where `capValue n = wilmshurst n 2 + (if n % 4 = 2 then 2 else 0)`, that is `3n` for
`n ≡ 0 (mod 4)` and `3n + 2` for `n ≡ 2 (mod 4)`. Points are counted without multiplicity (`Set.ncard`).

`LundbergFamilyCap.capValue_attained` proves sharpness: for every `n ≥ 4` with `n % 2 = 0` there are a real `ε ≠ 0`
and complex `α ≠ 0`, `β`, `γ` whose zero set is finite and has exactly `capValue n` points
(`capValue_attained_all`: the same for every `n ≥ 3`). With `familyCounts n`, the set of the zero counts of the
members with `ε ≠ 0`, `α ≠ 0` and a finite zero set, `isGreatest_familyCounts` and `sSup_familyCounts` state that its
largest element is `capValue n` for every `n ≥ 3`, and `tendsto_sSup_familyCounts_div` that this maximum divided by
`n` tends to `3`.

The theorems answer part of Lundberg's question (Section 4.2), asked inside the family for every `m`: find
members "having asymptotically m · n many zeros" that "saturate the above upper bound coming from Descartes' rule of
signs", the bound `n(m + 2)` of Section 4.1. The part answered is `m = 2` in the saturation reading (`4n`): the family
does not reach slope 4, and along even `n` its slope is not above 3 (`statement_not_slopeAboveThree`); the maximum is
exactly `capValue n` and its slope tends to 3. The explicit cap `capValue n`, its attainment, the slope 3 and the
odd-`n` bound are proved here. The members attaining these bounds come from the two constructions described above. Part II treats a different family of polynomials.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `LundbergFamilyCap.main`, `LundbergFamilyCap.Statement`, `LundbergFamilyCap.capValue`, `LundbergFamilyCap.familyP`, `LundbergFamilyCap.familyQ`, `HarmonicValenceTwo.zeroSet`, `HarmonicValenceTwo.wilmshurst` |
| `thm:all` | `LundbergFamilyCap.cap_all`, `LundbergFamilyCap.cap_odd`, `LundbergFamilyCap.zeroSet_subset_lineZeros`, `LundbergFamilyCap.lineZeros` |
| `thm:sharp` | `LundbergFamilyCap.capValue_attained`, `LundbergFamilyCap.capValue_attained_all`, `LundbergFamilyCap.familyCounts`, `LundbergFamilyCap.isGreatest_familyCounts`, `LundbergFamilyCap.sSup_familyCounts`, `LundbergFamilyCap.exists_eps_three_mul`, `LundbergFamilyCap.exists_eps_three_mul_add_two`, `LundbergFamilyCap.zeroSet_family_eq_wilmshurst`, `HarmonicValenceTwo.valence_lower`, `HarmonicValenceTwo.eventually_lines`, `HarmonicValenceTwo.lineA_ne_zero`, `HarmonicValenceTwo.disc_line`, `HarmonicValenceTwo.zeroSet_eq`, `HarmonicValenceTwo.line_count`, `WilmshurstColumnTwo.valence_lower`, `WilmshurstColumnTwo.eventually_lines`, `WilmshurstColumnTwo.pair_sign`, `WilmshurstColumnTwo.good_pairs` |
| `cor:limit` | `LundbergFamilyCap.tendsto_sSup_familyCounts_div`, `LundbergFamilyCap.capValue_bounds`, `LundbergFamilyCap.sSup_familyCounts` |
| `cor:slope` | `LundbergFamilyCap.statement_not_slopeAboveThree`, `LundbergFamilyCap.SlopeAboveThree` |
| `lem:lines` | `LundbergFamilyCap.famLine`, `LundbergFamilyCap.eval_on_famLine`, `LundbergFamilyCap.famLine_ne_zero`, `LundbergFamilyCap.lineZeros`, `LundbergFamilyCap.zeroSet_subset_lineZeros`, `LundbergFamilyCap.ncard_zeroSet_le_sum`, `HarmonicValenceTwo.exists_line`, `HarmonicValenceTwo.dir`, `HarmonicValenceTwo.dir_pow`, `HarmonicValenceTwo.linePoly`, `HarmonicValenceTwo.eval_linePoly` |
| `lem:line` | `LundbergFamilyCap.card_roots_linePoly_le_four`, `LundbergFamilyCap.card_roots_linePoly_le_two`, `LundbergFamilyCap.card_roots_linePoly_le_three_of_odd`, `LundbergFamilyCap.linePoly_ne_zero_of_lead`, `LundbergFamilyCap.eval_derivative_linePoly`, `LundbergFamilyCap.eval_derivative_two_linePoly`, `LundbergFamilyCap.eval_derivative_three_linePoly`, `Polynomial.card_roots_toFinset_le_derivative` |
| `lem:count` | `LundbergFamilyCap.card_roots_famLine_le`, `LundbergFamilyCap.ncard_zeroSet_le_count` |
| `lem:arc` | `LundbergFamilyCap.cos_neg_reduce`, `LundbergFamilyCap.arc_count`, `LundbergFamilyCap.arc_count_sign` |
| `lem:split` | `LundbergFamilyCap.re_mul_dir_sq`, `LundbergFamilyCap.sum_range_two_mul`, `LundbergFamilyCap.good_lines_le` |
| `prop:checks` | `LundbergFamilyCap.capValue_of_mod_four_eq_zero`, `LundbergFamilyCap.capValue_of_mod_four_eq_two`, `LundbergFamilyCap.capValue_le_descartes`, `LundbergFamilyCap.natDegree_familyP`, `LundbergFamilyCap.natDegree_familyQ`, `LundbergFamilyCap.familyValence`, `HarmonicValenceTwo.ValenceAtLeast`, `LundbergFamilyCap.familyP_eq_pPoly`, `LundbergFamilyCap.familyQ_eq_qPoly`, `HarmonicValenceTwo.pPoly`, `HarmonicValenceTwo.qPoly`, `HarmonicValenceTwo.rot`, `LundbergFamilyCap.hyp_telescope`, `LundbergFamilyCap.zeroSet_eps_zero_infinite`, `LundbergFamilyCap.natDegree_familyQ_alpha_zero` |

The intended axiom bound for `LundbergFamilyCap.main`, `LundbergFamilyCap.capValue_attained`, `LundbergFamilyCap.isGreatest_familyCounts`,
and `LundbergFamilyCap.tendsto_sSup_familyCounts_div` allows only `propext`, `Classical.choice` and `Quot.sound`. The finiteness hypothesis of
`Statement` is not used by the proof of `main`: the zero set lies in the finite set `lineZeros`.

## Outside the Lean project

### Cited from the literature
* The definition of `N(n, m)`, Wilmshurst's conjecture `N(n, m) = 3n − 2 + m(m − 1)`, Sheil-Small's problem,
  Wilmshurst's finiteness theorem and bound `n²`, the upper bound `3n − 2` for `m = 1` (Khavinson, Świątek) and its sharpness
  (Geyer's proof of the Crofoot-Sarason conjecture), all as stated in Lundberg, [arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2), Section 1
  (Wilmshurst's thesis 1994 and paper 1998, Sheil-Small 2002, Khavinson-Świątek 2003 and Geyer 2008: cited indirectly).
* The family `ε z^n + q + conj q` with `ε > 0` and its restriction to the `n` lines `Im z^n = 0` ([arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2),
  Section 3, (3.1)-(3.2)); the bound `m + 2` zeros per line by Descartes' rule of signs, `n(m + 2)` in total (Section
  4.1); the question of saturating that bound (Section 4.2). The reduction to the lines and the ceiling 4 per line at
  `m = 2` are Lundberg's; the Lean proofs of them here (by Rolle's theorem for the ceiling) are ours.
* The bound `N(n, m) ≤ 2m(n − 1) + n` (`5n − 4` at `m = 2`), conjectured by Lee, Lerario, Lundberg as Conj. 1.4 of
  Indiana Univ. Math. J. 64 (2015) (journal version cited in [arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2), Section 4.1, and
  [arXiv:2611.13278v1](https://arxiv.org/abs/2611.13278v1), Section 1). In their [arXiv:1308.6474v1](https://arxiv.org/abs/1308.6474v1), Section 1 and appendix, it is the consequence of their
  conjecture `N₋ ≤ m(n − 1)` for the orientation-reversing zeros of `p + conj q`, for `p + conj q` free of singular
  zeros.
* The bound `(4m + 1)n − 5m` (`9n − 10` at `m = 2`) on the number of distinct zeros of a polynomial in `z` and
  `conj z` of bidegree `(n, m)`, `n > m ≥ 1`, with finitely many zeros: Lundberg, Rosen, Zhang, [arXiv:2611.13278v1](https://arxiv.org/abs/2611.13278v1)
  (preprint), Theorem 1.1.
* `N(n, 2) ≥ 3n` for `n ≥ 3` and `N(n, 2) ≥ 3n + 2` for `n ≡ 2 (mod 4)`, with polynomials of the form
  `ε z^n + q + conj q`: SOTA PROJECT, notes *Wilmshurst's value 3n is attained in the column m = 2 of the valence
  problem for harmonic polynomials* and *Wilmshurst's value is exceeded by at least two in the column m = 2 when
  n = 2 (mod 4)* (2026).
* An example with 12 zeros at `(n, m) = (4, 2)`, reported by Khavinson, Lee, Saez ([arXiv:1508.04439v2](https://arxiv.org/abs/1508.04439v2), caption of
  Figure 3), and 12 as the largest valence achieved there so far (Lee, Saez, [arXiv:1512.03793v1](https://arxiv.org/abs/1512.03793v1), footnote 1); the
  lower bounds of Gao, Liu, Anal. Math. Phys. (2026), [doi:10.1007/s13324-026-01276-6](https://doi.org/10.1007/s13324-026-01276-6) (abstract): cited as in the
  second of the two notes above.
