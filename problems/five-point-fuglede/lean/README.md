# The Fuglede inequality for normal operators with five eigenvalues

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `FivePointFuglede.lean`. The main theorem is `FivePointFuglede.main`, of type
`FivePointFuglede.Statement`; the definitions and the statement are in
`FivePointFuglede/Statement.lean`.

## Formal scope

Matrix norms are operator norms of Euclidean spaces. A constant of a class of normal matrices `A` is a
real `c` with `‖A*X - XA*‖ ≤ c ‖AX - XA‖` for all `X`. `Statement` says:

1. `2` is a constant for normal matrices of every order with at most five distinct eigenvalues, and the
   least such constant `c₅` exists and lies in `[(1 + √33) / 4, 2]`.
2. `(1 + √33) / 4` is a lower bound already for the diagonal matrix with entries `0, 1, -1, i√3, -i√3`.
3. Bordering: if `c ≥ 0` is a constant for the eigenvalues in a set `S` in order `n`, then
   `(c + √(c² + 4)) / 2` is a constant for the eigenvalues in `S ∪ {p}` in order `n`, for every point `p`.
4. The constants of a set `S` of eigenvalues are unchanged by a fractional linear map
   `z ↦ (az + b) / (cz + d)` with `ad - bc ≠ 0` and `cz + d ≠ 0` on `S`.
5. They are unchanged by complex conjugation.
6. For `n ≥ 4`, `(1 + √5) / 2` is the least constant for eigenvalues among the centre and the vertices of
   the regular `n`-gon inscribed in the unit circle, in all orders, and a lower bound in order `n + 1`.

Items 1-6 are parts (a)-(f) of Theorem 1 of the note; the last sentence of (a), for order five, is `FivePointFuglede.bipyramid_mem_le`. The checks of the definitions are in
`Sanity.lean`, and the comparison `bordering c < c + 1` for `c > 0` is in `Extras.lean`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `FivePointFuglede.main`, `FivePointFuglede.two_mem`, `FivePointFuglede.exists_least`, `FivePointFuglede.bipyramid_mem_le`, `FivePointFuglede.bipyramid_le`, `FivePointFuglede.bordering_mem`, `FivePointFuglede.mobius_eq`, `FivePointFuglede.mobius_mem`, `FivePointFuglede.conj_eq`, `FivePointFuglede.conj_mem`, `FivePointFuglede.polygon_least`, `FivePointFuglede.golden_mem`, `FivePointFuglede.polygon_le` |
| `prop:checks` | `FivePointFuglede.bordering_values`, `FivePointFuglede.bordering_one`, `FivePointFuglede.bordering_three_halves`, `FivePointFuglede.zero_mem_point`, `FivePointFuglede.two_points`, `FivePointFuglede.two_points_le`, `FivePointFuglede.neg_one_mem_zero`, `FivePointFuglede.bordering_needs_nonneg`, `FivePointFuglede.bordering_lt_add_one`, `FivePointFuglede.bipyramid_spectrum` |
| `lem:quad` | `FivePointFuglede.bordering_pos`, `FivePointFuglede.bordering_sq`, `FivePointFuglede.quad_le` |
| `lem:block` | `FivePointFuglede.block_le`, `FivePointFuglede.norm_sq_split` |
| `lem:parts` | `FivePointFuglede.exists_parts` |
| `lem:mobius` | `FivePointFuglede.mobius_commutator` |
| `lem:four` | `FivePointFuglede.three_halves_mem`, `FivePointFuglede.FourPoint.norm_le_three_halves` |
| `lem:conf` | `FivePointFuglede.confY`, `FivePointFuglede.confM`, `FivePointFuglede.confV`, `FivePointFuglede.confY_conj_mul`, `FivePointFuglede.norm_confY`, `FivePointFuglede.conj_mul_confY`, `FivePointFuglede.confM_mulVec`, `FivePointFuglede.norm_confM` |
| `lem:circle` | `FivePointFuglede.one_mem_circle` |
| `lem:shift` | `FivePointFuglede.polygon_extremal`, `FivePointFuglede.shift`, `FivePointFuglede.isStarNormal_shift`, `FivePointFuglede.shift_pow`, `FivePointFuglede.spectrum_shift`, `FivePointFuglede.polyX`, `FivePointFuglede.polyX_commutator`, `FivePointFuglede.polyX_star_commutator`, `FivePointFuglede.norm_polyY`, `FivePointFuglede.norm_polyE` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the sets of constants, `g`, `P_n`, `A_5` and `T` | `FivePointFuglede.spectrumConstants`, `FivePointFuglede.fiveConstants`, `FivePointFuglede.matrixConstants`, `FivePointFuglede.bordering`, `FivePointFuglede.centredPolygon`, `FivePointFuglede.bipyramid`, `FivePointFuglede.mobius` |
| Section 1, a matrix has finitely many eigenvalues | `FivePointFuglede.spectrum_finite` |
| Section 2, a factor of norm at most one on both sides | `FivePointFuglede.norm_sandwich` |
| Section 3, the inverse map and its values | `FivePointFuglede.mobius_inv`, `FivePointFuglede.mobius_inv_eval` |
| Section 4, the commutators of `X` with `A_5` | `FivePointFuglede.confX`, `FivePointFuglede.confX_commutators`, `FivePointFuglede.commutator_diagonal`, `FivePointFuglede.star_diagonal`, `FivePointFuglede.bipyramid_injective`, `FivePointFuglede.isStarNormal_diagonal` |
| Section 4, an eigenvalue is at most the norm | `FivePointFuglede.norm_le_of_mulVec_eq` |
| Section 5, the golden ratio and the passage to a subset | `FivePointFuglede.golden_sq`, `FivePointFuglede.spectrumConstants_anti`, `FivePointFuglede.le_of_ratio` |
| remark "relation to [Al]" (not numbered), for `f(z) = conj z` the supremum is `1` and the bound is `c + 1` | `FivePointFuglede.conj_quotient_sup`, `FivePointFuglede.conj_quotient_sup_witness` |

Not used in the note: `FivePointFuglede.bipyramid_witness`, `FivePointFuglede.polygon_witness` (nonzero
commutators with the extremal ratios) and `FivePointFuglede.statement_witness` (the hypotheses are
satisfiable).

The bound `3 / 2` for at most four eigenvalues (`FivePointFuglede.FourPoint.norm_le_three_halves`)
is copied from the Lean project of the note "The Fuglede inequality for normal operators with four
eigenvalues" (files `FourPointDefs.lean`, `FourPointScalar.lean`, `FourPointUpper.lean`).

## Outside the Lean project

### Cited from the literature
* The sources of Section 1 (remark "the sources"): Fuglede's theorem in Sunder's form, Kamowitz's theorem on
  operators with `‖NT - TN‖ = ‖N*T - TN*‖`, Proposition 1 of Moore and Weiss, the definition of commutator
  Lipschitz functions and Theorem 3.1.10 of Aleksandrov and Peller, and the value `3 / 2` for at most four
  points: our earlier work [SO] ("The Fuglede inequality for normal operators with four eigenvalues"), Theorem 1(a),
  proved in its own Lean project; its upper bound is copied into this project, see above.
* The results of Aleksandrov compared with Theorem 1(c), (d) (remark "relation to [Al]"): Lemma 7.4,
  Theorem 7.6 and Corollary 7.7 of that paper, and p. 73 of the survey of Aleksandrov and Peller.
* The neighbouring results of Aleksandrov and Peller (2011), Corollary 4.2 and Theorem 4.8 (remark
  "neighbouring results").

### Reading of the source
* The translation from Russian of Aleksandrov's Lemma 7.4 and of the proof of his Corollary 7.7, and the
  pages of that paper which were read (pp. 5-7 and 31-52).
* The record of the search (remarks "the sources" and "relation to [Al]"): the questions answered here were not
  found in the sources read, the formulation is ours, and Theorem 1(d) for non-affine maps was not found as a
  sentence in Aleksandrov's paper.

### Argued in the note
* The comparison in the remark "relation to [Al]": Lemma 7.4 of Aleksandrov applied to `f(z) = conj z` gives
  the bound `c + 1` (the value `1` of the supremum is `FivePointFuglede.conj_quotient_sup`), and Theorem 1(c)
  gives `g(c)`, which is smaller for `c > 0` by Proposition 2(d); both theorems are in Lean, the application
  of Lemma 7.4 is not.

### Scope
* For the single spectrum `S = {0, ±1, ±i√3}`, the [triangular bipyramid study](../../bipyramid-fuglede/) proves that `t = (1 + √33) / 4` is the least constant valid across all orders (`BipyramidFuglede.least`). Order five already requires `t` (`BipyramidFuglede.le_of_mem_five`).
* For all spectra with at most five points, this project proves `t ≤ c₅ ≤ 2`. Whether `c₅ = t` remains a separate question.
* Least constants for six or more eigenvalues, for pairs `(A, B)`, and in other unitarily invariant norms are
  further questions.
* Points at infinity are the next step; fractional linear maps are applied where they are finite.
