# rational-plateau-gap

## Build

```sh
lake exe cache get
lake build
```

The main theorem is `RationalPlateauGap.main`, of type `RationalPlateauGap.Statement`; the definitions and the statement
are in `RationalPlateauGap/Statement.lean`.

## Formal scope

The statement is ours. Question 3 of Section 9 of [arXiv:1006.2117](https://arxiv.org/abs/1006.2117) (Hare, Morris, Sidorov and Theys; "If the answer to the previous question is yes, then is it true that r^{-1}(gamma) is not in Q whenever gamma is not in Q?"; the previous question is answered yes by Theorem 2.3(iii) of [arXiv:1107.3506](https://arxiv.org/abs/1107.3506) of Morris and Sidorov) is the next question. Proved is the parameter-free side of a Liouville argument at the plateau endpoints of [arXiv:1107.3506](https://arxiv.org/abs/1107.3506),
Theorem 2.3(ii), stated on its closed formula `e = rho(B1 P)^q / rho(A)^{q1}`, `A = B1 B2`, for all integer matrices
`B1, B2 >= I` (entrywise) of determinant one with `tr A > 2` and all `q1 <= q`:

1. `GapStatement`: `b^2 |A| |a/b - e| |a/b - e'| >= 1` for a rational `a/b` and the roots `e, e'` of an integer quadratic
   that does not vanish at `a/b`;
2. `HeightStatement`: `e` is a root of an integer quadratic with nonzero leading coefficient and coefficients at most
   `2 H^2`, `H = (8 sigma^4)^q`, `sigma` the sum of the entries of `A`;
3. `ExclusionStatement`: a rational `a/b` with `|a/b - e| < 1 / (3 b^2 H^2)` equals `e`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `RationalPlateauGap.Statement`, `RationalPlateauGap.main`, `RationalPlateauGap.heightStatement`, `RationalPlateauGap.exclusionStatement`, `RationalPlateauGap.quadratic_factor` |
| `lem:gap` | `RationalPlateauGap.rat_quadratic_gap`, `RationalPlateauGap.gapStatement` |
| `lem:perron` | `RationalPlateauGap.charpoly_eval_perronRoot`, `RationalPlateauGap.perronProj_facts`, `RationalPlateauGap.tendsto_perronProj`, `RationalPlateauGap.det_mul_perronProj`, `RationalPlateauGap.trace_mul_perronProj_pos` |
| `lem:core` | `RationalPlateauGap.core`, `RationalPlateauGap.leftEndpoint_mul`, `RationalPlateauGap.trace_mul_perronProj`, `RationalPlateauGap.perronRoot_inv`, `RationalPlateauGap.wt_mul`, `RationalPlateauGap.wt_pow`, `RationalPlateauGap.entry_bounds` |
| Statement, quadratic gap | `RationalPlateauGap.rat_quadratic_gap`, `RationalPlateauGap.gapStatement` |
| Statement, height bound | `RationalPlateauGap.core`, `RationalPlateauGap.heightStatement`, `RationalPlateauGap.quadratic_factor` |
| Statement, exclusion | `RationalPlateauGap.exclusionStatement` |
| Main theorem | `RationalPlateauGap.main` |
| The endpoint in `Q(sqrt D)` | `RationalPlateauGap.perronRoot_inv`, `RationalPlateauGap.perronRoot_sub_inv`, `RationalPlateauGap.trace_mul_perronProj`, `RationalPlateauGap.leftEndpoint_mul` |
| Weights on `Z[sqrt d]`, entry bounds | `RationalPlateauGap.wt`, `RationalPlateauGap.wt_mul`, `RationalPlateauGap.wt_pow`, `RationalPlateauGap.entry_bounds` |
| The definitions are the objects of the source | `RationalPlateauGap.charpoly_eval_perronRoot`, `RationalPlateauGap.one_lt_perronRoot`, `RationalPlateauGap.perronRoot_inv_lt`, `RationalPlateauGap.perronProj_facts`, `RationalPlateauGap.tendsto_perronProj`, `RationalPlateauGap.det_mul_perronProj`, `RationalPlateauGap.trace_mul_perronProj_pos` |
| Regression, slope 2/5 | `RationalPlateauGap.leftEndpoint_two_fifths`, `RationalPlateauGap.leftEndpoint_two_fifths_lt`, `RationalPlateauGap.plateau_two_fifths_left_lt` |
| Witnesses | `RationalPlateauGap.statement_witness`, `RationalPlateauGap.leftEndpoint_one` |

Cited from the literature (not checked in Lean):

* the closed formula `rho(B1 P)^q / rho(A)^{q1}` of the left endpoint of `r^{-1}(p/q)` for a standard pair (Theorem 2.3(ii) of [arXiv:1107.3506](https://arxiv.org/abs/1107.3506); that `leftEndpoint` equals it, with `rho(B1 P) = tr(B1 P)`, is Lemma 3 of the note), Theorem 2.3(iii), and the length bound of Corollary 6.6 of [arXiv:1107.3506](https://arxiv.org/abs/1107.3506).

* the observation by [Morris and Sidorov, p. 8, after Theorem 2.3](https://arxiv.org/abs/1107.3506v3) that rational base matrices in their setting give plateau endpoints of degree one or two over the rationals, in the same field in the quadratic case.

For the left endpoint formula, we prove the coefficient bound `2H^2` and the gap `1/(3b^2 H^2)` under the stated integer matrix assumptions, without requiring a standard pair or matching word lengths. The next question on the formula is the right endpoint `rho(A)^{q2} / rho(P B2)^q`.
