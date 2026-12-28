# qubit-mub-blocks

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `QubitMubBlocks.lean`. The main theorem is `QubitMubBlocks.main`, of type
`QubitMubBlocks.Statement`; the definitions and the statement are in `QubitMubBlocks/Statement.lean`.

**Shared Lean code.** The 21 shared `QubitMub` modules from the [dimension-three project](../../qubit-mub-incompatibility/) include `Statement` and `Main`. In `QubitMubBlocks/Correction.lean`, `QubitMub.jointlyMeasurable_three` supplies the correction for a block of size three. The theorem `QubitMubBlocks.main` proves the bound for the block class and sharpness in dimensions at least two.

## Formal scope

`robustness`, `depolarise`, `JointlyMeasurable`, `measurement`, `qMUBValue` are the definitions of the
case `d = 3`, word for word ([arXiv:1906.00448v5](https://arxiv.org/abs/1906.00448v5), Definition 3, Eq. (2), noise (22), Eq. (80)).
`BlockThree a b`: after a permutation of the rows and one of the columns the overlap matrix
`(⟨a_i, b_j⟩)` is block diagonal with consecutive blocks of at most three indices. `IsQMUB a b`: the
overlap matrix is `(1/√2) [[1, 1], [1, -1]]` on the first two indices and the identity on the others
(Eq. (78) for `d = 3`).

`Statement` says:

1. for all `d` and all orthonormal bases `a`, `b` of `C^d` with `BlockThree a b`, the pair depolarised
   with `η = qMUBValue d` is jointly measurable, and `qMUBValue d ≤ robustness`;
2. for all `d ≥ 2` and all `a`, `b` with `IsQMUB a b`: `BlockThree a b`, and the robustness is
   `qMUBValue d`;
3. for all `d ≥ 2`, `qMUBValue d` is the least element of the set of the robustnesses of the pairs with
   `BlockThree a b`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `QubitMubBlocks.Statement`, `QubitMubBlocks.main`, `QubitMubBlocks.jointlyMeasurable_of_blockThree`, `QubitMubBlocks.le_robustness_of_jointlyMeasurable`, `QubitMubBlocks.robustness_of_isQMUB`, `QubitMubBlocks.blockThree_of_isQMUB` |
| `prop:class` | `QubitMubBlocks.blockThree_of_le_three`, `QubitMubBlocks.blockThree_self`, `QubitMubBlocks.robustness_self`, `QubitMubBlocks.qMUBValue_lt_one`, `QubitMubBlocks.exists_isQMUB`, `QubitMubBlocks.exists_isQMUB'`, `QubitMubBlocks.statement_witness` |
| `lem:corr` | `QubitMubBlocks.HasCorrection`, `QubitMubBlocks.hasCorrection_iff`, `QubitMubBlocks.hasCorrection_of_jointlyMeasurable`, `QubitMubBlocks.jointlyMeasurable_of_hasCorrection`, `QubitMub.jointlyMeasurable_of_correction`, `QubitMub.form_cell`, `QubitMub.sum_cell_right`, `QubitMub.sum_cell_left` |
| `lem:plane` | `QubitMubBlocks.plane_cell`, `QubitMub.form_nonneg` |
| `lem:small` | `QubitMubBlocks.hasCorrection_of_le_three`, `QubitMubBlocks.hasCorrection_zero`, `QubitMubBlocks.hasCorrection_one`, `QubitMubBlocks.hasCorrection_two`, `QubitMubBlocks.hasCorrection_three`, `QubitMub.jointlyMeasurable_three` |
| `lem:block` | `QubitMubBlocks.block_correction`, `QubitMubBlocks.exists_block_pair`, `QubitMubBlocks.form_conj`, `QubitMubBlocks.sum_conj_overlap_mul`, `QubitMubBlocks.coord_basisFun` |
| `prop:sum` | `QubitMubBlocks.jointlyMeasurable_of_blocks`, `QubitMubBlocks.jointlyMeasurable_of_blockThree`, `QubitMub.jointlyMeasurable_of_reindex` |
| `prop:upper` | `QubitMubBlocks.le_of_jointlyMeasurable_isQMUB`, `QubitMubBlocks.le_of_jointlyMeasurable_qMUB`, `QubitMub.weak_duality`, `QubitMub.plane_form` |
