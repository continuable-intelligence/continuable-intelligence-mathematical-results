# The Fuglede inequality for normal operators with four eigenvalues

This Lean project accompanies the note "The Fuglede inequality for normal operators with four
eigenvalues" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `FourPointFuglede.lean`. The main theorem is `FourPointFuglede.main`, of type
`FourPointFuglede.Statement`; the definitions and the statement are in
`FourPointFuglede/Statement.lean`.

## Formal scope

Matrix norms are operator norms of Euclidean spaces. For four points `a 0, ..., a 3` the three
products `side a` sum to zero, so they are the sides of a triangle, and `ptolemyConstant a` is the sum of
the sines of the half-angles of this triangle. `Statement` says:

1. `3 / 2` is the least `c` with `‖A*X - XA*‖ ≤ c ‖AX - XA‖` for all normal matrices `A` of all orders
   with at most four distinct eigenvalues and all `X`; it is the least one for order four.
2. For four distinct points, `ptolemyConstant a` is the least such `c` for all normal matrices of all
   orders with eigenvalues among the points, and for the diagonal matrix of order four alone.
3. `N(A*X - XB*) ≤ 3/2 N(AX - XB)` for every unitarily invariant seminorm `N` and normal `A`, `B` with
   at most four distinct eigenvalues together.
4. The same for the norm of bounded operators of a Hilbert space, for normal `A`, `B` with at most four
   points in the union of the spectra.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `FourPointFuglede.main`, `FourPointFuglede.three_halves_mem`, `FourPointFuglede.three_halves_le`, `FourPointFuglede.le_of_mem_matrixConstants` |
| `prop:values` | `FourPointFuglede.ptolemyConstant_bounds`, `FourPointFuglede.ptolemyConstant_eq_one_iff`, `FourPointFuglede.square_constant`, `FourPointFuglede.ptolemyConstant_eq_three_halves_iff`, `FourPointFuglede.ptolemyConstant_extremalPoints` |
| `prop:extremal` | `FourPointFuglede.extremalPoints`, `FourPointFuglede.extremalX`, `FourPointFuglede.extremal_commutators` |
| `lem:roots` | `FourPointFuglede.exists_roots`, `FourPointFuglede.one_le_halfSum`, `FourPointFuglede.halfSum_eq_one_iff` |
| `lem:half` | `FourPointFuglede.sin_half_angle`, `FourPointFuglede.sin_half_of_roots`, `FourPointFuglede.exists_directions`, `FourPointFuglede.normSq_add_add` |
| `lem:gauge` | `FourPointFuglede.exists_gauge` |
| `lem:three` | `FourPointFuglede.exists_multiplier` |
| `prop:pairs` | `FourPointFuglede.exists_unitary_sum`, `FourPointFuglede.norm_le`, `FourPointFuglede.seminorm_le` |
| `lem:lower` | `FourPointFuglede.exists_extremal` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, sides of the Ptolemy triangle and the half-angle sum | `FourPointFuglede.side`, `FourPointFuglede.side_sum`, `FourPointFuglede.side_ne_zero`, `FourPointFuglede.ptolemyConstant` |
| Section 1, the sets of constants of the theorem | `FourPointFuglede.fourConstants`, `FourPointFuglede.spectrumConstants`, `FourPointFuglede.matrixConstants` |
| Section 1, unitarily invariant seminorms | `FourPointFuglede.UnitarilyInvariant` |
| Section 1, normality is needed | `FourPointFuglede.normal_needed` |
| Section 2, formula for `κ` and the bound `3 / 2` | `FourPointFuglede.halfSum`, `FourPointFuglede.normSq_add_add`, `FourPointFuglede.halfSum_le` |
| Section 2, sum of two squares of unimodular numbers | `FourPointFuglede.sq_add_sq_eq` |
| Section 3, the matrix `K` | `FourPointFuglede.kleinMatrix` |
| Section 3, spectral projections and the operator identity | `FourPointFuglede.exists_projections`, `FourPointFuglede.mem_unitary_sum`, `FourPointFuglede.multiplier_identity` |
| Section 4, the diagonal form of `K` and its norm | `FourPointFuglede.halfHadamard`, `FourPointFuglede.kleinMatrix_eq`, `FourPointFuglede.kleinMatrix_norm_le` |
| Section 4, a norm is at least a common row sum | `FourPointFuglede.norm_le_of_row_sums` |
| Section 4, imaginary parts of products of sides | `FourPointFuglede.im_side` |
| Section 4, at most four points are completed to four; the bounds `3 / 2` | `FourPointFuglede.exists_injective`, `FourPointFuglede.norm_le_three_halves`, `FourPointFuglede.seminorm_le_three_halves` |
| Section 4, equilateral triangles | `FourPointFuglede.ptolemyConstant_of_equilateral` |

Not used in the note: `FourPointFuglede.ptolemyConstant_eq` (the half-angle sum through the directions of
the sides), `FourPointFuglede.equality_witness`, `FourPointFuglede.extremal_spectrum`,
`FourPointFuglede.unitarilyInvariant_norm` and `FourPointFuglede.statement_witness` (the hypotheses are
satisfiable).

## Outside the Lean project

### Cited from the literature
* The theorem of Kamowitz on operators with arbitrary spectrum, and the sentence "four points lie on a circle
  or a line exactly when their cross-ratio is real". That the two norms are equal for all `X` exactly for
  four points on a circle or a line is known: H. Kamowitz, [Pacific J. Math. 20 (1967)](https://doi.org/10.2140/pjm.1967.20.65), dimension four;
  R. L. Moore and G. Weiss, [Canad. J. Math. 35 (1983)](https://doi.org/10.4153/CJM-1983-029-9); A. B. Aleksandrov and V. V. Peller,
  [arXiv:1611.01593v1](https://arxiv.org/abs/1611.01593v1) (remarks "the sources" and "the value one").
* The other sources of Section 1 (remark "the sources"): Proposition 1 and Lemma 5 of Moore and Weiss, that
  three points lie on a line or a circle, the definition of commutator Lipschitz functions and Theorem
  3.1.10 of Aleksandrov and Peller.
* The Schur multiplier form of `‖conj z‖_{CL(F)}` (Aleksandrov and Peller, Theorem 3.3.2; Proposition 5.5(i)
  of the paper cited as [KS]) (remark "the value one").
* The neighbouring results (remark "neighbouring results"): the theorem of Weiss in the Hilbert-Schmidt norm,
  Corollary 4.3 of the paper cited as [JW], Corollary 4.2 and Theorem 4.8 of Aleksandrov and Peller (2011),
  and the spaces `CL(F_1, F_2)`.
### Reading of the source
* The record of the search: the question of the exact value was not found in the sources read, the
  formulation is ours, and neither the value for four points, the number `3 / 2`, nor the constants named in
  the section "Scope and further questions" were found by the search of 2026-11-24.
* That the bound `2` for four points is Lemma 7.4 of Aleksandrov applied to three of them and the fourth,
  and that the bound `2` for diagonal matrices of order four with distinct entries is contained in the proof
  of Theorem 2 of the paper cited as [HJS] (remark "the sources").
* The parts of the sources read (Aleksandrov, pp. 41-44; of [KS] the parts on Fuglede sets and Proposition
  5.5) and the two works named as possibly related and not read (remark "neighbouring results").

### Scope
* Least constants for pairs `(A, B)` with separate spectra, and for five or more eigenvalues, are further
  questions.
* The least constant in a given unitarily invariant norm other than the operator norm is a further question.
* A description of all extremal `X` is the next question.

### Argued in the note
* The converse of Kamowitz's theorem (equality of the two norms for all `X` when the spectrum lies on a
  circle or a line, since then `N = αI + βS` with `S` unitary or self-adjoint), and hence that four is the
  least number of eigenvalues for which the two norms can differ (remark "the sources" in Section 1).
