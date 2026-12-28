# Wilmshurst's value is exceeded by at least two in the column m = 2 when n ≡ 2 (mod 4)

The family `ε z^n + q + conj q` and its reduction to `n` lines through the origin are E. Lundberg's, *The valence of
harmonic polynomials viewed through the probabilistic lens*, [arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2), Section 3, (3.1)-(3.6) (there with
`ε > 0`). This Lean project proves that for every `n ≥ 3` with `n ≡ 2 (mod 4)` one member `ε z^n + q + conj q` of the
family, with `q = (w²/4) z² + w z + 1/2`, `w = exp(iπ/(8n))`, and real `ε` small of a suitable sign, has a finite zero set
of at least `3n + 2` points.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`. The entry point is `WilmshurstColumnTwo.lean`.

| Module | Content |
| --- | --- |
| `WilmshurstColumnTwo.Statement` | the zero set of `p + conj q`, Wilmshurst's value, the predicate `N(n, m) ≥ k`, the statement |
| `WilmshurstColumnTwo.Sanity` | checks of the definitions |
| `WilmshurstColumnTwo.RealLine` | real roots of `e u^n + a u² + b u + c` for small e (copied) |
| `WilmshurstColumnTwo.Lines` | the family on the n lines, the zero set as a disjoint union, the count (copied) |
| `WilmshurstColumnTwo.Main` | the pairing of the lines j and j + n/2, the sign of ε by majority, the theorem |

`RealLine` and `Lines` are copies, with the namespace renamed, of the modules of our companion note on the attained value
`3n` in the column `m = 2`. The definitions of `Statement.lean` and the checks `wilmshurst_two`, `zeroSet_X_zero`,
`valenceAtLeast_one_zero_one`, `not_valenceAtLeast_one_zero_two` and `zeroSet_X_neg_X_infinite` of `Sanity.lean` are the
same as there.

## Formal scope

`WilmshurstColumnTwo.main` proves `Statement`: for every `n ≥ 3` with `n % 4 = 2` there are `p, q ∈ ℂ[X]` with
`natDegree p = n`, `natDegree q = 2`, such that `zeroSet p q = {z ∈ ℂ : p(z) + conj(q(z)) = 0}` is finite and has at
least `wilmshurst n 2 + 2 = 3n + 2` points (`ValenceAtLeast n 2 (wilmshurst n 2 + 2)`). Points are counted without
multiplicity (`Set.ncard`). At `n = 6` the bound is `20` points (`hyp_witness`).

The question is Wilmshurst's conjecture `N(n, m) = 3n − 2 + m(m − 1)`, in the form
`N_F ≤ 3n − 2 + m(m − 1)` of Lee, Lerario and Lundberg ([arXiv:1308.6474v1](https://arxiv.org/abs/1308.6474v1), Section 1). `Statement` gives
`N(n, 2) ≥ 3n + 2 > 3n`, so the conjecture fails at the pairs `(n, 2)` with `n ≡ 2 (mod 4)`. It is a lower bound
only: it does not say that `3n + 2` is the value of `N(n, 2)`, and it says nothing about other `n`.

The witnesses are `p = ε z^n + q`, `q = (w²/4) z² + w z + 1/2`, `w = exp(iπ/(8n))`, with real `ε ≠ 0` close to `0`; for
`n = 2h`, `h` odd, the lines `j` and `j + h` have the same sign of `c_j = (−1)^j a_j` (`pair_sign`), and the sign of
`ε` is chosen so that `ε c_j < 0` on a majority of the lines `j < h` and on their partners, at least `h + 1` lines.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `WilmshurstColumnTwo.main`, `WilmshurstColumnTwo.Statement`, `WilmshurstColumnTwo.ValenceAtLeast`, `WilmshurstColumnTwo.zeroSet`, `WilmshurstColumnTwo.wilmshurst`, `WilmshurstColumnTwo.hyp_telescope` |
| `lem:count` | `WilmshurstColumnTwo.eventually_lines`, `WilmshurstColumnTwo.valence_lower`, `WilmshurstColumnTwo.lineA_ne_zero`, `WilmshurstColumnTwo.disc_line`, `WilmshurstColumnTwo.line_count`, `WilmshurstColumnTwo.eval_on_line`, `WilmshurstColumnTwo.exists_line`, `WilmshurstColumnTwo.line_index_eq`, `WilmshurstColumnTwo.zeroSet_eq`, `WilmshurstColumnTwo.card_zeroFinset`, `WilmshurstColumnTwo.natDegree_pPoly`, `WilmshurstColumnTwo.natDegree_qPoly` |
| `lem:pair` | `WilmshurstColumnTwo.pair_sign` |
| `lem:good` | `WilmshurstColumnTwo.good_pairs` |
| `prop:checks` | `WilmshurstColumnTwo.wilmshurst_two`, `WilmshurstColumnTwo.hyp_witness`, `WilmshurstColumnTwo.bound_by_square`, `WilmshurstColumnTwo.zeroSet_X_zero`, `WilmshurstColumnTwo.valenceAtLeast_one_zero_one`, `WilmshurstColumnTwo.not_valenceAtLeast_one_zero_two`, `WilmshurstColumnTwo.zeroSet_X_neg_X_infinite` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| `q`, `p_ε`, lines, `θ_j`, `a_j` | `WilmshurstColumnTwo.qPoly`, `WilmshurstColumnTwo.pPoly`, `WilmshurstColumnTwo.rot`, `WilmshurstColumnTwo.dir`, `WilmshurstColumnTwo.ang`, `WilmshurstColumnTwo.lineA`, `WilmshurstColumnTwo.lineB`, `WilmshurstColumnTwo.linePoly`, `WilmshurstColumnTwo.lineRoots`, `WilmshurstColumnTwo.zeroFinset` |

The intended axiom bound for `WilmshurstColumnTwo.main` allows only `propext`, `Classical.choice` and `Quot.sound`.

## Outside the Lean project

### Cited from the literature
* The definition of `N(n, m)` and Wilmshurst's conjecture `N(n, m) = 3n − 2 + m(m − 1)` (Lundberg, [arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2),
  Section 1); the bound `N_F ≤ 3n − 2 + m(m − 1)` and the conjecture `N_− ≤ m(n − 1)` for the orientation-reversing
  zeros, which they show implies `N_F ≤ 2m(n − 1) + n` when `F` has no singular zeros (Lee, Lerario, Lundberg,
  [arXiv:1308.6474v1](https://arxiv.org/abs/1308.6474v1), Section 1 and appendix); that conjecture in the form `N(n, m) ≤ 2m(n − 1) + n` as stated in
  [arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2), Section 4.1.
* The family `ε z^n + q + conj q` and its restriction to the `n` lines `Im z^n = 0` ([arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2), Section 3,
  (3.1)-(3.6)); the Descartes bound `n(m + 2)` for that family (Section 4.1) and the problem of choosing `q`
  deterministically (Section 4.2); Theorem 1.1 (`N(n, m) ≥ ⌈n √m⌉`) and Remark 2.
* Earlier counterexamples to Wilmshurst's conjecture for `m = n − 3`, `m = n − 2`, in certified finite cases and for
  fixed `m > 9` and large `n`; Wilmshurst's `n²` bound and the case `m = n − 1` (Wilmshurst; cited, not read); the
  case `m = 1` (Khavinson, Świątek; Geyer's proof of the Crofoot-Sarason conjecture; cited, not read); all as cited
  in [arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2), Section 1 and Remark 2.
* Theorems 2 (`3n − 2` roots) and 3 (`m² + m + n` roots) and the caption of Figure 3 (12 roots at `(4, 2)`, 15 at
  `(5, 2)`, for parameters chosen by hand in pictures of two curves): Khavinson, Lee, Saez, [arXiv:1508.04439v2](https://arxiv.org/abs/1508.04439v2).
* Footnote 1 ("For (n, m) = (4, 2) the maximal valence achieved so far is 12"): Lee, Saez, [arXiv:1512.03793v1](https://arxiv.org/abs/1512.03793v1)
  (Comput. Methods Funct. Theory 17 (2017)).
* Lower bounds `n_1 + 2(n_2 + … + n_k)` for regular harmonic polynomials in alternating patterns whose associated real
  polynomials each have two distinct positive zeros: Gao, Liu, Anal. Math.
  Phys. (2026), [doi:10.1007/s13324-026-01276-6](https://doi.org/10.1007/s13324-026-01276-6) (abstract).
* The bound `(4m + 1)n − 5m` for polynomials in `z` and `conj z` of bidegree `(n, m)` with finitely many zeros: Lundberg,
  Rosen, Zhang, [arXiv:2611.13278v1](https://arxiv.org/abs/2611.13278v1), Theorem 1.1.

### Reading of the source
* [arXiv:1508.04439v2](https://arxiv.org/abs/1508.04439v2) (Section 2.3 and the caption of Figure 3): the counts 12 at `(4, 2)` and 15 at `(5, 2)` are
  read from the pictures of the curves `Γ_T` and `Γ_S`; we found no proof of these counts in the paper.
