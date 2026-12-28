# The sharp Hundertmark-Simon eigenvalue inequality for block Jacobi matrices

This Lean project accompanies the note "The sharp Hundertmark-Simon eigenvalue inequality for block Jacobi matrices" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`. The main theorem is
`BlockJacobi.main`, of type `BlockJacobi.Statement`; the definitions and the statement are in
`BlockJacobi/Statement.lean`.

## Formal scope

No question asking for this inequality was found in the sources read; the formulation is ours.

`jacobi N A B` is the finite block Jacobi matrix with diagonal blocks `B 0, ..., B (N-1)` and off-diagonal blocks
`A 0, ..., A (N-2)`. `excess A` is `tr (|A| - 1)_+`. `Statement` says:

1. for all `N`, `q`, all Hermitian `B_n` and all `A_n`: the sum of `(E^2 - 4)_+^{1/2}` over all eigenvalues with
   multiplicity is at most `sum tr |B_n| + 4 sum tr (|A_n| - 1)_+`;
2. the one-sided forms, with `sum tr (B_n)_+ + 2 sum tr (|A_n| - 1)_+` above `2` and `tr (B_n)_-` below `-2`;
3. the same inequality for every finite orthonormal family of eigenvectors on the whole line, when both series converge;
4. the constants `1` and `4` are the least possible on the whole line, already for scalar entries.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BlockJacobi.main`, `BlockJacobi.finiteBound`, `BlockJacobi.oneSidedBound`, `BlockJacobi.lineBound`, `BlockJacobi.one_le_of_lineBound`, `BlockJacobi.four_le_of_lineBound` |
| `lem:id` | `BlockJacobi.defect_identity` |
| `prop:var` | `BlockJacobi.posSemidef_poisson`, `BlockJacobi.poisson_variational`, `BlockJacobi.mul_geom`, `BlockJacobi.form_poisson` |
| `lem:mult` | `BlockJacobi.pow_eq_zero_of_graded`, `BlockJacobi.poisson_multiplier`, `BlockJacobi.poisson_level`, `BlockJacobi.posSemidef_multiplier` |
| `lem:above` | `BlockJacobi.trace_le_above`, `BlockJacobi.exists_trace_eq_above`, `BlockJacobi.above_hadamard_le`, `BlockJacobi.above_add_le`, `BlockJacobi.card_le_of_form`, `BlockJacobi.above_zero` |
| `lem:bs` | `BlockJacobi.posSemidef_bs`, `BlockJacobi.trace_bs`, `BlockJacobi.above_bs_mono`, `BlockJacobi.birman_schwinger` |
| `thm:core` | `BlockJacobi.core`, `BlockJacobi.partial_sums` |
| `lem:split` | `BlockJacobi.exists_split`, `BlockJacobi.exists_pos`, `BlockJacobi.exists_neg` |
| `prop:block` | `BlockJacobi.block_core`, `BlockJacobi.form_jacobi`, `BlockJacobi.norm_up_le` |
| `prop:line` | `BlockJacobi.line_upper`, `BlockJacobi.inner_window`, `BlockJacobi.tendsto_gram`, `BlockJacobi.tendsto_boundary`, `BlockJacobi.norm_act_block_le` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the finite matrix and its entries | `BlockJacobi.jacobi`, `BlockJacobi.isHermitian_jacobi`, `BlockJacobi.jacobi_diag`, `BlockJacobi.jacobi_upper`, `BlockJacobi.jacobi_lower`, `BlockJacobi.jacobi_far` |
| Section 1, the traces and the functional calculus | `BlockJacobi.traceAbs`, `BlockJacobi.tracePos`, `BlockJacobi.traceNeg`, `BlockJacobi.excess`, `BlockJacobi.traceAbs_eq`, `BlockJacobi.tracePos_eq`, `BlockJacobi.excess_eq`, `BlockJacobi.excess_eq_zero` |
| Section 1, admissible pairs | `BlockJacobi.LineBound`, `BlockJacobi.not_lineBound`, `BlockJacobi.statement_witness` |
| Section 4, the parameter of an energy | `BlockJacobi.root_spec`, `BlockJacobi.root_le` |
| Section 5, the change of sign and the sum of both halves | `BlockJacobi.jacobi_neg`, `BlockJacobi.excess_neg`, `BlockJacobi.pos_add_neg`, `BlockJacobi.finite_upper` |
| Section 6, the two operators of (d) | `BlockJacobi.point_eigenvector`, `BlockJacobi.two_le` |

## Outside the Lean project

### Cited from the literature
* The scalar inequality is due to Laptev, Loss and Schimmer ([arXiv:2012.13793](https://arxiv.org/abs/2012.13793)); the two operators of part 4 are
  Examples 4.1 and 4.2 of Hundertmark and Simon ([arXiv:math-ph/0112027](https://arxiv.org/abs/math-ph/0112027)).
* The first remark of the note (the sources): the inequality (1.3) and the conjecture of Hundertmark and Simon,
  Theorem 1.1 of Laptev, Loss and Schimmer, the sentence of Section 13 and Corollary 13.2 of Damanik, Killip and
  Simon, Lemma 5.1 of Hundertmark and Simon, and Theorem 1.2 of Schimmer.
* The second remark of the note (relation to the proofs in the literature): the scheme of Hundertmark and Simon and
  of Laptev, Loss and Schimmer; the proofs of the monotonicity after Hundertmark, Laptev and Weidl and after Hundertmark,
  Lieb and Thomas (cited, not read; as reported by Laptev, Loss and Schimmer).
* The remark of the last section: the family of inequalities of Theorem 1.2 of Laptev, Loss and Schimmer for
  `gamma > 1/2`.

### Reading of the source
* That the operator of Hundertmark and Simon, printed with `a_n u(n)` for its last term, has `a_n u(n+1)` there
  (first remark).
* That the sentence of Section 13 of Damanik, Killip and Simon speaks of most bounds on the number of eigenvalues and
  on moments (remark of the last section).
* The record of the search of 24 November 2026: no block inequality with `tr(|A_n| - 1)_+` was found, proved or asked
  (first remark).
* The comparison of the scheme of Hundertmark and Simon and of Laptev, Loss and Schimmer with the proof of the note:
  Lemma `lem:id` replaces their step for `a_n ≤ 1`, and the sums `tr(T - c)_+` replace the sums of the largest
  eigenvalues (second remark).

### Scope
* The statement on the line concerns finite orthonormal families of eigenvectors; boundedness of the operator on the
  line and countability of its eigenvalues are the next question for Lean.
* A separate half-line statement is the next question.
* Optimality of `4` for finite matrices is the next question.
* Moments other than `(E^2 - 4)^{1/2}` are the next question.
