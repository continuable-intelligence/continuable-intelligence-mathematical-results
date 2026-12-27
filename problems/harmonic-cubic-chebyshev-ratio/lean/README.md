# The smallest Chebyshev ratio of a harmonic cubic form in three variables

This Lean project accompanies the note "The smallest Chebyshev ratio of a harmonic cubic form in three variables" by
SOTA PROJECT. The question is the half `n = 3` of Conjecture 6.8 of V. Tkachev, arXiv:2610.13532v1.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `HarmonicCubic.lean`. The main theorem is `HarmonicCubic.main`, of type
`HarmonicCubic.Statement`; the definitions and the statement are in `HarmonicCubic/Statement.lean`.

## Formal scope

A harmonic cubic form is a polynomial `p : MvPolynomial (Fin n) ℝ`, homogeneous of degree three with zero Laplacian.
`supNorm p` is the supremum of `|p|` on the unit sphere of `EuclideanSpace ℝ (Fin n)` (attained for `n = 3`,
`supNorm_attained`), `meanSq p` the average of `p²` with respect to the surface measure, `ratio p` the quotient of
`supNorm p ^ 2` by `meanSq p` (the denominator is positive for `p ≠ 0`, `meanSq_pos`). `Statement` says that the least
ratio for `n = 3` is `35 / 9` and that it is attained exactly by the forms `c * q (A x)` with `c ≠ 0`, `A` a linear
isometry and `q = X 0 * X 1 * X 2`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `HarmonicCubic.main` |
| `lem:change` | `HarmonicCubic.isHarmonicCubic_change`, `HarmonicCubic.laplacian_change`, `HarmonicCubic.val_change`, `HarmonicCubic.ratio_of_val` |
| `lem:normal` | `HarmonicCubic.normal_form`, `HarmonicCubic.exists_cubic`, `HarmonicCubic.laplacian_cubic`, `HarmonicCubic.crit`, `HarmonicCubic.val_cubic`, `HarmonicCubic.exists_normal`, `HarmonicCubic.exists_isometry`, `HarmonicCubic.value_on_meridian` |
| `lem:mean` | `HarmonicCubic.meanSq_normal`, `HarmonicCubic.meanSq_prodForm`, `HarmonicCubic.supNorm_prodForm`, `HarmonicCubic.polar`, `HarmonicCubic.mean_eq`, `HarmonicCubic.hasG_mono`, `HarmonicCubic.hasG_sq`, `HarmonicCubic.mom_two`, `HarmonicCubic.mom_four`, `HarmonicCubic.mom_six`, `HarmonicCubic.mom_odd` |
| `lem:meridian` | `HarmonicCubic.meridian` |
| `lem:extremal` | `HarmonicCubic.extremal` |
| `lem:three` | `HarmonicCubic.exists_cos_ge` |
| `lem:product` | `HarmonicCubic.exists_product` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 4, the sup norm of a normal form | `HarmonicCubic.supNorm_normal` |
| Section 4, the ratio of the product of the coordinates | `HarmonicCubic.ratio_prodForm` |

## Outside the Lean project

### Cited from the literature
* Dimension four, the other half of Conjecture 6.8 (`κ₄ = 32/9` with the Lawson cubic): our note [SO] ("The smallest Chebyshev
  ratios of harmonic cubic forms in dimensions three and four"), proved in its own Lean project (`HarmonicCubicFour.main`), quoted
  in the paragraph "Further questions".
* The independent public parallel posting on the dimension-three clause by Zixuan He, "The global Chebyshev optimum for harmonic ternary
  cubics", dated 10 December 2026: [Synapse page](https://synapsesocial.com/papers/6b1ce58ba1d630fa6412be4c), DOI
  [10.5281/zenodo.25039178](https://doi.org/10.5281/zenodo.25039178) (Zenodo record removed 18 December 2026; the Synapse page remains available).
* The bound `κ₃ ≥ 5/2` (Proposition 6.5 of Tkachev, from Agrachev, Kozhasov and Uschmajew, whose paper is cited, not read) and the strict local minimality of
  `x₁x₂x₃` modulo rotations and scaling (Theorem E of Tkachev), quoted in the remark on the literature.
* The normal form at a maximum and the algebraic equation of the boundary of the set of forms whose global maximum is the pole, in
  Sections 2 and 4 of Chen, Qi and Virga (after Gaeta and Virga, cited, not read), quoted in the remark on the literature.

### Reading of the source
* That the ratio `R` is not considered in Chen, Qi and Virga, and that our literature search of 11 December 2026 found no proof of the
  equality, in the remark on the literature. The collection's companion note on dimensions three and four, dated 4 December 2026,
  already proved `n = 3` and `n = 4`.

### Scope
* The rest of Problem 11.2 of Tkachev (whether `κ_n` is attained by a Hsiang cubic for every `n`, and if so by the one maximizing
  `tr K`) was the next question, but a later preprint by Daniele Del Gobbo, *Reconstructing Hsiang Cubics from Their Maxima:
  Volume Quadrature, Two Sharp Chebyshev Minima and a Counterexample in Dimension Ten* (version 1.0, 21 December 2026, DOI
  `10.5281/zenodo.25476676`), claims an explicit non-polar ten-dimensional harmonic cubic with ratio `560/81 < 70/9`, challenging
  universal Hsiang attainment. The preprint postdates this record (11 December 2026) and is not a priority claim; it is unrefereed
  and GPT-assisted, its proof has not been independently verified, its non-polar `n = 10` exclusion relies on Tkachev
  arXiv:1009.5409v2 Table 1 outside Lean, and its external Lean/FLINT/Arb archive was not independently rebuilt.
* The question of Remark 6.6 of Tkachev, whether the Chebyshev form is extremal among all cubic forms in four variables, is a
  further question.
