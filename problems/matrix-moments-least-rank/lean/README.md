# The least total rank of a representing matrix measure on two crossing lines

This Lean project accompanies the note "The least total rank of a representing matrix measure on two
crossing lines" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `CrossRank.lean`. The main theorem is `CrossRank.main`, of type
`CrossRank.Statement`; the definitions and the statement are in `CrossRank/Statement.lean`.

## Formal scope

The data are `q × q` complex matrices: the mass `S₀` and the moments `a j`, `b j`, `1 ≤ j ≤ 2k`, of
`x^j` and `y^j` on the union of the two axes; all sizes `q` and all degrees `2k` are covered,
including zero. The moments of `x^i y^j` with `i, j ≥ 1` are zero, as `x y = 0` on the axes.
Representing measures are finitely atomic with positive semidefinite masses at real points of the
axes; the points need not be distinct. The total rank is the sum of the ranks of the masses.

`Statement`: if the moment matrix `M` is positive semidefinite and recursive along both axes, the
least total rank of a representing measure is `rank M + excess`, and it is attained, where

`excess = max (0, n_x + n_y + rho(L_x, L_y) - rho(N_x, L_y) - rho(L_x, N_y) - r)`,

- `N_x`, `L_x` (`kerShifted k a`, `kerBoth k a`) are the kernel of `(a_{i+j+1})` and its intersection
  with the kernel of `(a_{i+j+2})`, `0 ≤ i, j < k`; `N_y`, `L_y` are the same for `b`;
- `rho(U, U')` is the rank on `U × U'` of the moment form between the polynomials `∑ g_i x^i` and
  `∑ g'_i y^i`;
- `n_x` (`dimX`) is the dimension of `N_x` minus the dimension of its subspace of all `g` such that
  `∑ g_i x^i` plus a polynomial in `y` without constant term is in the kernel of `M` (`nullX`);
  `n_y` (`dimY`) is the same for the other axis;
- `r = rank M - rank (a_{i+j+2}) - rank (b_{i+j+2})`.

The truncated subtractions in the definitions agree with the subtractions of integers, except for
the outer one, which is the maximum with zero.

`CrossRank/Solvable.lean` has the fact that the hypotheses hold exactly for the data with a
representing measure (`represented_iff`). `CrossRank/Sanity.lean` has the case of a positive definite
moment matrix (`least_of_posDef`) and a singular instance with `q = 2`, `k = 1` where the least total
rank is four, the rank of the moment matrix ([`CrossRank.least_singular`](CrossRank/Sanity.lean#L279)). The excess is zero.

The proof of [`CrossRank.exists_four`](CrossRank/Sanity.lean#L168) takes `u = (1, 0)` and `v = (1, 1)`.
It places `u u*` at `x = ±1` and `(3/2) v v*` at `y = ±√(2/3)`.
Its type asserts `∃ N, HasTotalRank 1 massS momA momB N ∧ N ≤ 4`.
It proves the upper bound by checking the moments, positivity and a rank bound of one for each mass.
The minimum in `least_singular` makes the upper bound sharp. Neither statement names the masses.

For positive definite `M` the proof of [`CrossRank.least_of_posDef`](CrossRank/Sanity.lean#L87)
specializes the general theorem with `L_x = L_y = 0`, `n_x = dim ker A`, `n_y = dim ker B` and `r = q`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `CrossRank.main` |
| proof of `thm:main`, one axis with ranks | `CrossRank.exists_axis_rank`, `CrossRank.exists_atoms_rank` |
| `lem:flags` (b), (c) | `CrossRank.exists_split`, `CrossRank.exists_pair`, `CrossRank.exists_general_compl`, `CrossRank.exists_common_compl` |
| `lem:flags` (a) | `CrossRank.finrank_pair_le`, `CrossRank.excessOf_eq`, `CrossRank.excessOf`, `CrossRank.rankOn` |
| `lem:rest` | `CrossRank.excess_eq`, `CrossRank.rho_eq`, `CrossRank.dimX_eq`, `CrossRank.dimY_eq`, `CrossRank.rank_moment` |
| proof of `thm:main`, upper bound | `CrossRank.exists_small_rank` |
| proof of `thm:main`, lower bound | `CrossRank.totalRank_ge`, `CrossRank.rank_add_finrank`, `CrossRank.finrank_le_comap` |
| `prop:solv` | `CrossRank.represented_iff`, `CrossRank.necessity` |
| `cor:posdef` | `CrossRank.least_of_posDef` |
| `prop:example` | `CrossRank.least_singular`, `CrossRank.massS`, `CrossRank.momA`, `CrossRank.momB` |
| Remark after Proposition 4 | `CrossRank.exists_four` (construction in the proof) |
| the definitions | `CrossRank.Mon`, `CrossRank.moment`, `CrossRank.momentMatrix`, `CrossRank.HasTotalRank`, `CrossRank.mulX`, `CrossRank.mulY`, `CrossRank.RecursiveX`, `CrossRank.RecursiveY`, `CrossRank.shifted`, `CrossRank.core`, `CrossRank.polyX`, `CrossRank.polyY`, `CrossRank.kerShifted`, `CrossRank.kerBoth`, `CrossRank.pairing`, `CrossRank.perpPart`, `CrossRank.rho`, `CrossRank.nullX`, `CrossRank.nullY`, `CrossRank.dimX`, `CrossRank.dimY`, `CrossRank.excess`, `CrossRank.Statement` |

## Outside the Lean project

### Cited from the literature
* The case `q = 1`, where the total rank is the number of atoms, treated by Curto and Fialkow (Theorem 3.1) and by Bhardwaj
  and Zalar (Remark 6.3), quoted in the first remark of Section 1.
* The [companion paper](../../matrix-moments-crossed-lines/) proves the existence criterion and the positive definite rank formula in its own Lean project. Here these are `represented_iff` and `least_of_posDef`.
* Theorem 2.7.6 of Bakonyi and Woerdeman (cited, not read; as quoted by Zalar and Zobovič, [arXiv:2608.28227v1](https://arxiv.org/abs/2608.28227v1), Theorem
  2.12), named in the first remark of Section 1.

### Reading of the source
* The first remark of Section 1: the quoted aim of Zalar and Zobovič (Section 1, version 1); no sentence read by us asks for
  the least total rank on `xy = 0`, and the statement is ours; no result on the least total rank for `q ≥ 2` was found by the
  search of 24 November 2026, the paper of
  Kimsey and Trachana was not accessible, and Theorem 2.7.6 of Bakonyi and Woerdeman is known only as quoted by Zalar and
  Zobovič.

### Scope
* This project treats finite lists of complex Hermitian masses. The real symmetric version for real data and measures with infinite support are separate questions.

### Argued in the note
* Section 1, the paragraph before the statement: the comparison of Theorem 1 for `q = 1`, where the total rank is the
  number of atoms, with Theorem 3.1 of Curto and Fialkow and Remark 6.3 of Bhardwaj and Zalar.
