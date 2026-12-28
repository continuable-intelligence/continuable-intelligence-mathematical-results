# Wilmshurst's value 3n is attained in the column m = 2

The family `ε z^n + q + conj q` and its reduction to `n` lines through the origin are E. Lundberg's, *The valence of
harmonic polynomials viewed through the probabilistic lens*, [arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2), Section 3, (3.1)-(3.6) (there with
`ε > 0`). This Lean project proves that for every `n ≥ 3` one member `ε z^n + q + conj q` of the family, with
`q = (w²/4) z² + w z + 1/2`, `w = exp(iπ/(8n))`, and real `ε` small of a suitable sign, has a finite zero set of at least
`3n` points.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`. The entry point is `HarmonicValenceTwo.lean`.

| Module | Content |
| --- | --- |
| `HarmonicValenceTwo.Statement` | the zero set of `p + conj q`, Wilmshurst's value, the predicate `N(n, m) ≥ k`, the statement |
| `HarmonicValenceTwo.Sanity` | checks of the definitions |
| `HarmonicValenceTwo.RealLine` | real roots of `e u^n + a u² + b u + c` for small e |
| `HarmonicValenceTwo.Lines` | the family on the n lines, the zero set as a disjoint union, the count |
| `HarmonicValenceTwo.Main` | the sign of `ε` by majority, the theorem |

## Formal scope

`HarmonicValenceTwo.main` proves `Statement`: for every `n ≥ 3` there are `p, q ∈ ℂ[X]` with `natDegree p = n`,
`natDegree q = 2`, such that `zeroSet p q = {z ∈ ℂ : p(z) + conj(q(z)) = 0}` is finite and has at least
`wilmshurst n 2 = 3n − 2 + 2·1 = 3n` points (`ValenceAtLeast n 2 (wilmshurst n 2)`). Points are counted without
multiplicity (`Set.ncard`).

The question is Wilmshurst's equality `N(n, m) = 3n − 2 + m(m − 1)` for the maximum valence
`N(n, m) = max |{z : p(z) + conj(q(z)) = 0}|` ([arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2), Section 1). `Statement` is its lower half
`N(n, 2) ≥ 3n` in the column `m = 2` for every `n ≥ 3`; it does not determine `N(n, 2)`. At `n = 3` the value is
`9 = n²`, the known case `m = n − 1` (`wilmshurst_pred`).

The witnesses are `p = ε z^n + q`, `q = (w²/4) z² + w z + 1/2`, `w = exp(iπ/(8n))`, with real `ε ≠ 0` close to `0`: any
sign for odd `n`, for even `n` the sign that makes `ε (−1)^j a_j < 0` on at least `n/2` lines (`a_j = cos(2θ_j)/2`, `θ_j = π(8j+1)/(8n)`).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `HarmonicValenceTwo.main`, `HarmonicValenceTwo.Statement`, `HarmonicValenceTwo.ValenceAtLeast`, `HarmonicValenceTwo.zeroSet`, `HarmonicValenceTwo.wilmshurst`, `HarmonicValenceTwo.hyp_telescope` |
| `lem:lines` | `HarmonicValenceTwo.eval_on_line`, `HarmonicValenceTwo.q_add_conj_line`, `HarmonicValenceTwo.dir_pow`, `HarmonicValenceTwo.exists_line`, `HarmonicValenceTwo.line_index_eq`, `HarmonicValenceTwo.ne_zero_of_mem_lineRoots`, `HarmonicValenceTwo.zeroSet_eq`, `HarmonicValenceTwo.card_zeroFinset`, `HarmonicValenceTwo.natDegree_pPoly`, `HarmonicValenceTwo.natDegree_qPoly` |
| `lem:coeff` | `HarmonicValenceTwo.lineA_ne_zero`, `HarmonicValenceTwo.disc_line` |
| `lem:oneline` | `HarmonicValenceTwo.line_count`, `HarmonicValenceTwo.quad_signs`, `HarmonicValenceTwo.far_point`, `HarmonicValenceTwo.le_card_roots_of_signs`, `HarmonicValenceTwo.exists_root_of_mul_neg` |
| `lem:all` | `HarmonicValenceTwo.eventually_lines`, `HarmonicValenceTwo.valence_lower` |
| `prop:checks` | `HarmonicValenceTwo.wilmshurst_two`, `HarmonicValenceTwo.wilmshurst_one`, `HarmonicValenceTwo.wilmshurst_pred`, `HarmonicValenceTwo.hyp_witness_first`, `HarmonicValenceTwo.zeroSet_X_zero`, `HarmonicValenceTwo.valenceAtLeast_one_zero_one`, `HarmonicValenceTwo.not_valenceAtLeast_one_zero_two`, `HarmonicValenceTwo.zeroSet_X_neg_X_infinite` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| `q`, `p_ε`, lines, `θ_j`, `a_j`, `b_j`, `g_{j,ε}` | `HarmonicValenceTwo.qPoly`, `HarmonicValenceTwo.pPoly`, `HarmonicValenceTwo.rot`, `HarmonicValenceTwo.dir`, `HarmonicValenceTwo.ang`, `HarmonicValenceTwo.lineA`, `HarmonicValenceTwo.lineB`, `HarmonicValenceTwo.linePoly`, `HarmonicValenceTwo.lineRoots`, `HarmonicValenceTwo.zeroFinset` |

The intended axiom bound for `HarmonicValenceTwo.main` allows only `propext`, `Classical.choice` and `Quot.sound`.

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
* Wilmshurst's finiteness and `n²` bound, the sharp case `m = n − 1` (Wilmshurst; Bshouty, Hengartner, Suez; cited,
  not read), the case `m = 1` (Khavinson, Świątek; Geyer's proof of the Crofoot-Sarason conjecture; cited, not read),
  and the counterexamples for `m = n − 3`, `m = n − 2` and in certified finite cases, all as cited in
  [arXiv:2201.00788v2](https://arxiv.org/abs/2201.00788v2), Section 1.
* Theorems 2 (`3n − 2` roots) and 3 (`m² + m + n` roots) and the caption of Figure 3 (12 roots at `(4, 2)`, 15 at
  `(5, 2)`, for parameters chosen by hand in pictures of two curves): Khavinson, Lee, Saez, [arXiv:1508.04439v2](https://arxiv.org/abs/1508.04439v2).
* Footnote 1 ("For (n, m) = (4, 2) the maximal valence achieved so far is 12"): Lee, Saez, [arXiv:1512.03793v1](https://arxiv.org/abs/1512.03793v1)
  (Comput. Methods Funct. Theory 17 (2017)).
* A condition for exactly 9 zeros of `z³ + a conj(z)² + b z + 1`: Gao, Liu, Anal. Math. Phys. (2026),
  [doi:10.1007/s13324-026-01276-6](https://doi.org/10.1007/s13324-026-01276-6) (abstract).
* The bound `(4m + 1)n − 5m` for polynomials in `z` and `conj z` of bidegree `(n, m)` with finitely many zeros: Lundberg,
  Rosen, Zhang, [arXiv:2611.13278v1](https://arxiv.org/abs/2611.13278v1), Theorem 1.1.

### Reading of the source
* [arXiv:1508.04439v2](https://arxiv.org/abs/1508.04439v2) (Section 2.3 and the caption of Figure 3): the counts 12 at `(4, 2)` and 15 at `(5, 2)` are
  read from the pictures of the curves `Γ_T` and `Γ_S`; we found no proof of these counts in the paper.
