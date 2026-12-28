# The smallest Chebyshev ratio of a harmonic cubic form in three variables

This Lean project accompanies the note "The smallest Chebyshev ratio of a harmonic cubic form in three variables" by
SOTA PROJECT. The question is the half `n = 3` of Conjecture 6.8 of V. Tkachev, [arXiv:2610.13532v1](https://arxiv.org/abs/2610.13532v1).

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
* The bound `κ₃ ≥ 5/2` (Proposition 6.5 of Tkachev, from Agrachev, Kozhasov and Uschmajew, whose paper is cited, not read) and the strict local minimality of
  `x₁x₂x₃` modulo rotations and scaling (Theorem E of Tkachev), quoted in the remark on the literature.
* The normal form at a maximum and the algebraic equation of the boundary of the set of forms whose global maximum is the pole, in
  Sections 2 and 4 of Chen, Qi and Virga (after Gaeta and Virga, cited, not read), quoted in the remark on the literature.

### Reading of the source
* We read Chen, Qi and Virga as treating the normal form and its boundary without studying the ratio `R`.

### Publication history

The [companion note](../../harmonic-cubic-chebyshev-four/) of 4 December 2026 already proved both cases, including the Lawson orbit in dimension four. This standalone treatment of dimension three was published on 11 December 2026.

Zixuan He's parallel work [The global Chebyshev optimum for harmonic ternary cubics](https://api.datacite.org/dois/10.5281/zenodo.25039178) is dated 10 December 2026. Its DataCite abstract (DOI [10.5281/zenodo.25039178](https://doi.org/10.5281/zenodo.25039178)) states the same minimum $`35/9`$ and the same orbit of $`x_1x_2x_3`$ for surface probability measure. Zenodo removed the version record on 18 December 2026. These dates document the publication history without establishing priority.

### Scope

Tkachev's [Problem 11.2](https://arxiv.org/abs/2610.13532v1) also asks whether a Hsiang cubic attains $`\kappa_n`$ in every dimension. Daniele Del Gobbo's [unrefereed, GPT-assisted preprint](https://doi.org/10.5281/zenodo.25476676) (21 December 2026, DOI [10.5281/zenodo.25476676](https://doi.org/10.5281/zenodo.25476676)) postdates both notes. Theorems 2 and 3 report the same minima and equality cases in dimensions three and four. Theorems 4 and 5 give a harmonic cubic $`U`$ in dimension ten and claim $`\kappa_{10}\le R(U)=560/81<70/9=R(H)`$ for every nontrivial Hsiang cubic $`H`$ there. This would rule out universal attainment while leaving the exact minimum in dimension ten undetermined.

The exclusion of non-polar Hsiang cubics in dimension ten relies on [Tkachev, arXiv:1009.5409v2, Table 1](https://arxiv.org/abs/1009.5409v2), outside Lean (Del Gobbo, Table 1, p. 19). We have not independently verified this proof or rebuilt the external Lean, FLINT and Arb material.

For normalized Hsiang cubics in fixed dimension, minimizing $`R`$ within that class amounts to maximizing $`\mathrm{tr}\,K`$ by Tkachev's (6.6). Remark 6.6 asks a separate question. Does every nonzero cubic form $`p`$ on $`\mathbb R^4`$ satisfy $`\lVert p\rVert_\infty^2/\lVert p\rVert_B^2\ge1/10`$, where the denominator uses the Bombieri norm?
