# column-two-pencil-separated-regime

For the quadratic `q = (i/2) z²` and every `n ≥ 3`, this Lean project proves that the harmonic polynomial
`p + conj q` with `p = εT_n + q`, `T_n = (z − 1)(z − 2)⋯(z − n)`, has a finite zero set with at least
`3n − 2 + 2⌊(n − 1)/2⌋` points (`4n − 3` for odd `n`, `4n − 4` for even `n`) for all sufficiently small real `ε > 0`.
One quadratic `q` serves every `n`. This is the construction branch of the question on `lim N(n, 2)/n` (item 15 of
the problem list *20 Confirmed Wide-Open Moonshot Problems*, dated 17 December 2026), with every fixed `δ < 1`,
and it refutes the bound `N(n, 2) ≤ 3n + C`.

## Build

```sh
lake build
```

The entry point is `ColumnTwoPencil.lean`.

| Module | Content |
| --- | --- |
| `ColumnTwoPencil.Statement` | T_n, q = (i/2) z², Statement (one q, every n ≥ 3), ExplicitStatement (the member εT_n + q) |
| `ColumnTwoPencil.Objects` | the two branches of the question (ConstructionBranch, SlopeHalf, UpperBranch) and, for pencils εT + q with small complex ε ≠ 0, the candidate bound 3n + 2, its negation and a slope form (RegimeCap, RegimeExcess, RegimeSlopeAboveThree) |
| `ColumnTwoPencil.Sanity` | degrees, the count 3n − 2 + 2⌊(n − 1)/2⌋, degenerate member ε = 0, satisfiability witnesses, the consequences for the question |
| `ColumnTwoPencil.Finite` | finiteness of the zero set of p + conj (c z²) for c ≠ 0, deg p ≥ 3 (an eliminant of degree n²) |
| `ColumnTwoPencil.Persist` | persistence of a nondegenerate zero of Φ(t, ·) (inverse function theorem) |
| `ColumnTwoPencil.Crossings` | the zero set as Im T_n = 0, ε Re T_n = 2xy; polar form of T_n(iy); ⌊(n − 1)/2⌋ simple crossings |
| `ColumnTwoPencil.Axis` | zeros near the imaginary-axis crossings |
| `ColumnTwoPencil.Taylor` | real and imaginary parts of a real polynomial at x + iy |
| `ColumnTwoPencil.Critical` | zeros near the n − 1 critical points of T_n |
| `ColumnTwoPencil.Far` | far zeros at scale ε^{−1/(n−2)}: nondegeneracy and persistence |
| `ColumnTwoPencil.FarCount` | the n − 2 + (n mod 2) limit directions of the far zeros |
| `ColumnTwoPencil.Near` | the n + (n − 1) + 2⌊(n − 1)/2⌋ zeros in a fixed disc |
| `ColumnTwoPencil.Asymptote` | for even n, one zero at scale ε^{−1/(n−1)} near the vertical line Re z = (n + 1)/2 |
| `ColumnTwoPencil.Gather` | distinct zeros from persistence at finitely many points; three disjoint bands of the modulus; change of parameter |
| `ColumnTwoPencil.Main` | eventually_count, main_explicit, main |
| `HarmonicValenceTwo.Statement` | copied byte for byte from the Lean project of the published package harmonic-valence-column-two (N(n, 2) ≥ 3n): the zero set zeroSet, Wilmshurst's value wilmshurst, the predicate ValenceAtLeast |

## Formal scope

`ColumnTwoPencil.main` proves `Statement`: there is a polynomial `q` with `natDegree q = 2` such that for every
`n ≥ 3` there is a polynomial `p` with `natDegree p = n` whose zero set `{z : p(z) + conj (q(z)) = 0}` is finite and
has at least `3 * n - 2 + 2 * ((n - 1) / 2)` points (natural-number arithmetic; `Set.ncard` counts points without
multiplicity). `ColumnTwoPencil.main_explicit` proves `ExplicitStatement`: for every `n ≥ 3` there is `ε₀ > 0` such
that for every real `ε` with `0 < ε < ε₀` the zero set of `εT_n + q + conj q`, `q = (i/2) z²`,
`T_n = ∏_{k=1}^{n} (z − k)`, is finite and has at least that many points. `main` is built from `main_explicit`
(`statement_of_explicitStatement`). The number `ε₀` is not explicit.

`Statement` answers part of the question of item 15 of the problem list *20 Confirmed Wide-Open Moonshot Problems*
(dated 17 December 2026), "Determine lim_{n→∞} N(n, 2)/n [...]:
either construct a quadratic q(z) = αz² + βz + γ giving N(n, 2) ≥ (3 + δ)n for some fixed δ > 0 [...], or prove the
universal upper bound N(n, 2) ≤ 3n + C (or Lee–Lerario–Lundberg's N(n, 2) ≤ 5n − 4)": it is the construction
branch, with every fixed `δ < 1`, and it refutes `N(n, 2) ≤ 3n + C` (`statement_not_upperBranch`). The value of
the limit is not a statement of the project.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ColumnTwoPencil.main`, `ColumnTwoPencil.Statement`, `HarmonicValenceTwo.zeroSet`, `ColumnTwoPencil.statement_of_explicitStatement` |
| `thm:explicit` | `ColumnTwoPencil.main_explicit`, `ColumnTwoPencil.ExplicitStatement`, `ColumnTwoPencil.Tn`, `ColumnTwoPencil.qY`, `ColumnTwoPencil.eventually_count`, `ColumnTwoPencil.memberZeros`, `ColumnTwoPencil.memberZeros_finite`, `ColumnTwoPencil.asym_piece_parity` |
| `cor:branch` | `ColumnTwoPencil.statement_imp_valenceAtLeast`, `HarmonicValenceTwo.ValenceAtLeast`, `ColumnTwoPencil.count_ge`, `ColumnTwoPencil.count_odd`, `ColumnTwoPencil.count_even`, `ColumnTwoPencil.statement_imp_slopeHalf`, `ColumnTwoPencil.SlopeHalf`, `ColumnTwoPencil.slopeHalf_imp_constructionBranch`, `ColumnTwoPencil.statement_imp_constructionBranch`, `ColumnTwoPencil.ConstructionBranch`, `ColumnTwoPencil.statement_slope`, `ColumnTwoPencil.count_half` |
| `cor:upper` | `ColumnTwoPencil.statement_not_upperBranch`, `ColumnTwoPencil.UpperBranch`, `ColumnTwoPencil.statement_exceeds_wilmshurst`, `HarmonicValenceTwo.wilmshurst` |
| `lem:carrier` | `ColumnTwoPencil.eval_qY_add_conj`, `ColumnTwoPencil.mem_zeroSet_iff`, `ColumnTwoPencil.eval_Tn_natCast_succ`, `ColumnTwoPencil.natCast_succ_mem_zeroSet` |
| `lem:finite` | `ColumnTwoPencil.zeroSet_C_mul_X_sq_finite`, `ColumnTwoPencil.eliminant`, `ColumnTwoPencil.eval_eliminant_eq_zero`, `ColumnTwoPencil.natDegree_eliminant`, `ColumnTwoPencil.evenPart`, `ColumnTwoPencil.oddPart`, `ColumnTwoPencil.eval_eq_evenPart_add`, `ColumnTwoPencil.natDegree_evenPart_of_even`, `ColumnTwoPencil.natDegree_oddPart_of_odd` |
| `lem:persist` | `ColumnTwoPencil.persist`, `ColumnTwoPencil.persist_of_hasDerivAt`, `ColumnTwoPencil.fderiv_apply_eq_of_hasDerivAt` |
| `lem:crossings` | `ColumnTwoPencil.phi`, `ColumnTwoPencil.cT`, `ColumnTwoPencil.eval_Tn_I_mul`, `ColumnTwoPencil.cT_ne_zero`, `ColumnTwoPencil.im_eval_Tn_I_mul_eq_zero_iff`, `ColumnTwoPencil.phi_strictMono`, `ColumnTwoPencil.phi_zero`, `ColumnTwoPencil.phi_lt`, `ColumnTwoPencil.phi_tendsto`, `ColumnTwoPencil.phi_neg`, `ColumnTwoPencil.ncard_crossings`, `ColumnTwoPencil.phiDeriv_pos`, `ColumnTwoPencil.re_derivative_eq`, `ColumnTwoPencil.re_derivative_ne_zero`, `ColumnTwoPencil.crossPos_finite`, `ColumnTwoPencil.ncard_crossPos` |
| `lem:axis` | `ColumnTwoPencil.toC`, `ColumnTwoPencil.axisMap`, `ColumnTwoPencil.toC_mem_zeroSet_of_axisMap`, `ColumnTwoPencil.axis_persist` |
| `lem:critical` | `ColumnTwoPencil.Tr`, `ColumnTwoPencil.reT`, `ColumnTwoPencil.imQ`, `ColumnTwoPencil.re_eval_map_ofReal`, `ColumnTwoPencil.im_eval_map_ofReal`, `ColumnTwoPencil.imQ_zero`, `ColumnTwoPencil.hasDerivAt_imQ_line`, `ColumnTwoPencil.exists_crit`, `ColumnTwoPencil.crit`, `ColumnTwoPencil.crit_mem`, `ColumnTwoPencil.crit_root`, `ColumnTwoPencil.eval_Tr_ne_zero_of_mem`, `ColumnTwoPencil.crit_deriv2_ne_zero`, `ColumnTwoPencil.critMap`, `ColumnTwoPencil.toC_mem_zeroSet_of_critMap`, `ColumnTwoPencil.crit_persist` |
| `lem:near` | `ColumnTwoPencil.realPts`, `ColumnTwoPencil.critPts`, `ColumnTwoPencil.crossPts`, `ColumnTwoPencil.nearPts`, `ColumnTwoPencil.ncard_nearPts`, `ColumnTwoPencil.near_persist`, `ColumnTwoPencil.near_piece` |
| `lem:far` | `ColumnTwoPencil.farC`, `ColumnTwoPencil.farMap`, `ColumnTwoPencil.farC_zero`, `ColumnTwoPencil.div_mem_zeroSet_of_farMap`, `ColumnTwoPencil.far_persist`, `ColumnTwoPencil.farS`, `ColumnTwoPencil.farBase`, `ColumnTwoPencil.farIdx`, `ColumnTwoPencil.farBase_pow`, `ColumnTwoPencil.toC_farBase_ne_zero`, `ColumnTwoPencil.farBase_injOn`, `ColumnTwoPencil.farS_reflect`, `ColumnTwoPencil.farS_eq_zero_iff`, `ColumnTwoPencil.dvd_two_mul_iff`, `ColumnTwoPencil.card_farIdx`, `ColumnTwoPencil.far_piece` |
| `lem:asym` | `ColumnTwoPencil.sMean`, `ColumnTwoPencil.sgnI`, `ColumnTwoPencil.eval_hasseDeriv_top`, `ColumnTwoPencil.eval_hasseDeriv_pred`, `ColumnTwoPencil.asymMap`, `ColumnTwoPencil.asymMap_zero`, `ColumnTwoPencil.asym_to_member`, `ColumnTwoPencil.etaStar`, `ColumnTwoPencil.etaStar_pow`, `ColumnTwoPencil.asym_persist`, `ColumnTwoPencil.asym_piece` |
| `lem:gather` | `ColumnTwoPencil.eventually_exists_subset`, `ColumnTwoPencil.persist_inter`, `ColumnTwoPencil.ncard_bands`, `ColumnTwoPencil.tendsto_pow_nhdsGT`, `ColumnTwoPencil.eventually_of_pow`, `ColumnTwoPencil.exists_Ioo_of_eventually` |
| `prop:checks` | `ColumnTwoPencil.natDegree_Tn`, `ColumnTwoPencil.natDegree_qY`, `ColumnTwoPencil.natDegree_member`, `ColumnTwoPencil.natDegree_member_eps_zero`, `ColumnTwoPencil.zeroSet_eps_zero_infinite`, `ColumnTwoPencil.count_values`, `ColumnTwoPencil.count_le_sq`, `ColumnTwoPencil.count_le_lll`, `ColumnTwoPencil.count_le_lrz`, `ColumnTwoPencil.main_telescope`, `ColumnTwoPencil.statement_hyp_witness`, `ColumnTwoPencil.explicit_telescope`, `ColumnTwoPencil.explicit_inner_witness` |

Axioms of `ColumnTwoPencil.main`, `ColumnTwoPencil.main_explicit`, `ColumnTwoPencil.eventually_count`,
`ColumnTwoPencil.card_farIdx`, `ColumnTwoPencil.asym_persist`, `ColumnTwoPencil.near_piece`: `propext`,
`Classical.choice`, `Quot.sound`.

The module `Objects` also states, for every pencil `εT + q` with `deg T = n ≥ 3` and `deg q = 2`, the candidate
bound of at most `3n + 2` zeros for all small complex `ε ≠ 0` with a finite zero set (`RegimeCap`);
`explicitStatement_not_regimeCap` refutes it from `ExplicitStatement`. The note does not use it.

## Outside the Lean project

### Cited from the literature
* The definition of `N(n, m)` (`n > m > 1`), Wilmshurst's finiteness theorem and bound `n²`, Wilmshurst's conjecture
  `N(n, m) = 3n − 2 + m(m − 1)` (`3n` at `m = 2`), Sheil-Small's problem, the upper bound `3n − 2` for `m = 1`
  (Khavinson, Świątek) and its sharpness (Geyer's proof of the Crofoot-Sarason conjecture), all as stated in
  E. Lundberg, arXiv:2201.00788v2, Section 1 (Wilmshurst's thesis 1994 and paper 1998, Sheil-Small 2002,
  Khavinson-Świątek 2003 and Geyer 2008: cited, not read). The perturbation `p = εz^n + q`, `ε > 0` (Section 3,
  (3.1)), of which the member `εT_n + q` is a variant with `z^n` replaced by `T_n`; Theorem 1.1 (for each
  `n > m ≥ 1`, polynomials `p`, `q` of degrees `n`, `m` with `p + conj q` of valence at least `⌈n√m⌉`); Remark 2
  (examples with at least `m² + n + m` zeros for all `n > m`, after Khavinson, Lee, Saez, and the suspected
  existence of examples with `n · m` zeros).
* The bound `N(n, m) ≤ 2m(n − 1) + n` (`5n − 4` at `m = 2`), conjectured by Lee, Lerario, Lundberg as Conj. 1.4 of
  Indiana Univ. Math. J. 64 (2015) (journal text cited, not read; as stated in arXiv:2201.00788v2, Section 4.1,
  and, without the number, in arXiv:2611.13278v1, Section 1). In S.-Y. Lee, A. Lerario, E. Lundberg,
  arXiv:1308.6474v1, Section 1 and appendix, it is the consequence of their conjecture `N₋ ≤ m(n − 1)` for the
  orientation-reversing zeros, for zero sets free of singular zeros. A conjecture; `count_le_lll` only compares
  the number `3n − 2 + 2⌊(n − 1)/2⌋` with `5n − 4`.
* "There has been no progress on improving the Bézout bound for 1 < m < n − 1": J. D. Hauenstein, A. Lerario,
  E. Lundberg, D. Mehta, arXiv:1406.5523v1, Section 1; their certified counts (Figure 1) are for `m ≥ 6`.
* The bound `(4m + 1)n − 5m` (`9n − 10` at `m = 2`) on the number of distinct zeros of a polynomial `f(z, conj z)` of
  bidegree `(n, m)`, `n > m ≥ 1`, with finitely many zeros: E. Lundberg, Z. Rosen, T. Zhang, arXiv:2611.13278v1
  (preprint), Theorem 1.1.
* Examples with at least `3n − 2` and at least `m² + m + n` zeros for all `n > m`, and examples with 12 zeros at
  `(n, m) = (4, 2)` and 15 at `(5, 2)`: D. Khavinson, S.-Y. Lee, A. Saez, arXiv:1508.04439v2, Theorems 2 and 3 and the
  caption of Figure 3. "For (n, m) = (4, 2) the maximal valence achieved so far is 12": S.-Y. Lee, A. Saez,
  arXiv:1512.03793v1, footnote 1.
* For regular harmonic polynomials `a₁z^{n₁} + a₂ conj(z)^{n₂} + a₃z^{n₃} + ⋯ + a_{k+1}` in alternating patterns,
  with nonzero coefficients and `n₁ > n₂ > ⋯ > n_k ≥ 1`: at least `n₁ + 2(n₂ + ⋯ + n_k)` zeros when each
  corresponding real polynomial has two distinct positive zeros, and examples with at least `n₁ + n₂(n₂ + 1)` zeros
  under particular conditions: L. Gao, G. Liu, Anal. Math. Phys. (2026), doi:10.1007/s13324-026-01276-6 (abstract only).
* `N(n, 2) ≥ 3n` for `n ≥ 3` and `N(n, 2) ≥ 3n + 2` for `n ≡ 2 (mod 4)`, and the exact maximum `3n` (`3n + 2` when
  `n ≡ 2 (mod 4)`) inside the family `εz^n + q + conj q`: SOTA PROJECT, notes *Wilmshurst's value 3n is attained in the
  column m = 2 of the valence problem for harmonic polynomials*, *Wilmshurst's value is exceeded by at least two in the
  column m = 2 when n = 2 (mod 4)* and *The maximum number of zeros of Lundberg's family εz^n + q + conj q with a
  quadratic q is 3n, and 3n + 2 when n = 2 (mod 4)* (2026).

### Reading of the source
* A family with `N(n, 2) ≥ (3 + δ)n` for a fixed `δ > 0` was not found by the recorded searches of 2026-12-18.
