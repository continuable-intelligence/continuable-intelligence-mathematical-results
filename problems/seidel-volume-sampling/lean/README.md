# The worst matrix with a given spectrum and volume sampling

This Lean project accompanies the note "The worst matrix with a given spectrum and volume sampling:
equality for n-2 columns and the value of R_{4,2}" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SeidelVolumeSampling.lean`. The main theorems are `SeidelVolumeSampling.main`, of
type `SeidelVolumeSampling.Statement`, and `SeidelVolumeSampling.main_R42`, of type
`SeidelVolumeSampling.StatementR42`. The definitions and the statements are in
`SeidelVolumeSampling/Statement.lean`.

## Formal scope

`x k lam` and `y k lam` are formulas (15) and (16) of Problem 4.7 in Amsel et al.,
[arXiv:2602.05394v3](https://arxiv.org/abs/2602.05394v3), for positive `lam : Fin n → ℝ` and real orthogonal matrices. `Statement` is the
conjunction of `EqualErrors`, `EqualityCase`, `SeidelCase`, `SimpleSpectra` and `SeidelSimpleSpectra`, all
for `k = n - 2`; `StatementR42` says that `6 / (3 + √5)` is the least upper bound of `y_2 / x_2`.

| Note | Lean declarations |
| --- | --- |
| `thm:equality` | `SeidelVolumeSampling.samplingMean_conj`, `SeidelVolumeSampling.y_eq`, `SeidelVolumeSampling.x_le_y`, `SeidelVolumeSampling.x_eq_y_iff` |
| `prop:balanced` | `SeidelVolumeSampling.equalErrors`, `SeidelVolumeSampling.equalityCase` |
| `prop:seidel` | `SeidelVolumeSampling.seidelCase`, `SeidelVolumeSampling.sq_sub_sq_pos` |
| `thm:simple` | `SeidelVolumeSampling.simpleSpectra`, `SeidelVolumeSampling.seidelSimpleSpectra` |
| `cor:strict` | `SeidelVolumeSampling.not_strict_of_statement`, `SeidelVolumeSampling.main` |
| `thm:R42` | `SeidelVolumeSampling.main_R42`, `SeidelVolumeSampling.statementR42_iff`, `SeidelVolumeSampling.y_le` |
| `lem:split` | `SeidelVolumeSampling.exists_split` |
| `lem:ineq` | `SeidelVolumeSampling.ineq_zero`, `SeidelVolumeSampling.ineq_one`, `SeidelVolumeSampling.ineq_two`, `SeidelVolumeSampling.ineq_three`, `SeidelVolumeSampling.ineq_four` |
| `prop:two` | `SeidelVolumeSampling.x_two_level`, `SeidelVolumeSampling.ratio_two_level` |
| Table 1, used in `lem:ineq` (3) and (4) | `SeidelVolumeSampling.table_three`, `SeidelVolumeSampling.table_three_pos`, `SeidelVolumeSampling.table_four`, `SeidelVolumeSampling.table_four_pos` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the maximum and the minimum in (15) are attained | `SeidelVolumeSampling.isGreatest_x`, `SeidelVolumeSampling.isLeast_bestError` |
| Section 2, equations (1) and (3) | `SeidelVolumeSampling.det_mul_error`, `SeidelVolumeSampling.error_compl_pair` |
| Section 3, the recurrence of the eigenvectors, the direct sum | `SeidelVolumeSampling.chain`, `SeidelVolumeSampling.enlarge_balanced` |
| Section 4, the constant and the orthogonal matrix | `SeidelVolumeSampling.kap_sq`, `SeidelVolumeSampling.three_kap`, `SeidelVolumeSampling.frame_mem` |
| Section 5, comparison with Holden's formula | `SeidelVolumeSampling.holden_form` |
| Section 4, the number `s` and its bounds | `SeidelVolumeSampling.level`, `SeidelVolumeSampling.level_pos`, `SeidelVolumeSampling.le_level` |

The hypotheses of the five parts of `Statement` are satisfiable
(`SeidelVolumeSampling.statement_witness`).

Attribution. The lower bound `R_{4,2} ≥ 6 / (3 + √5)`, the exact value of `x_2` at spectra with two double
values, and `x_1 = y_1` for all positive spectra are due to S. Holden (OpenProblemsInNLA, TR-03).
`TwoLevel` proves what is used of the first two; the case `n = 3` of `SimpleSpectra` is a case of the third.

[The Blank Beyond, Theorem 1.1, 28 November 2026](https://doi.org/10.5281/zenodo.24876046) gives a strict inequality for each positive spectrum in dimension four, with an optimal uniform constant. The present proof uses a rotation and five polynomial inequalities to establish the least upper bound.

**Shared Lean code.** The [two-column project](../../two-column-equality/) shares seven `SeidelVolumeSampling` modules with this project. They include `Mean`, `Spectra` and `Main`, whose `SeidelVolumeSampling.main` covers the case of n − 2 columns. The proof of the sharp ratio in dimension four uses additional modules here. The companion adds `TwoColumnEquality.main` for two columns when n ≥ 5.

Not claimed in Lean:

* the exact value of `x_2` at two-level spectra (only an upper bound for it is proved), `x_1 = y_1` for all
  spectra, and any bound for `R_{n,k}` with `(n, k) ≠ (4, 2)`;
* equality at spectra of distinct numbers for `2 ≤ k ≤ n - 3`;
* a closed condition on `lam` for `x_{n-2} = y_{n-2}`: `EqualityCase` is a condition on the orbit;
* attainment of the supremum in `R_{4,2}`;
* the remarks of the note, which concern the literature.
