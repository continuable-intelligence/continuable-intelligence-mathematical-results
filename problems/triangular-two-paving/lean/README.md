# Two-paving of triangular matrices

This Lean project accompanies the note "Two-paving of triangular matrices" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `TriangularPaving.lean`. The main theorem is `TriangularPaving.main`, of type
`TriangularPaving.Statement`; the definitions and the statement are in
`TriangularPaving/Statement.lean`.

## Formal scope

This answers, as posed, the second sentence of Remark 1.4.6 (3) of G. Weiss and V. Zarikian, Operators and
Matrices 4 (2010): "In that case, is there an n in N and A in M^0_n(C)_△ such that beta_2(A) = 1?" (`M^0_n(C)_△`: strictly upper
triangular) Answer: no.
The first sentence ("Is lim_{n→∞} beta_2(M^0_n(C)_△) = 1?") is not touched.

`compress A S` is the principal submatrix, `beta₂ A` the minimum of `max ‖A_S‖ ‖A_{Sᶜ}‖ / ‖A‖` over the
sets `S` of indices, with operator norms, and `IsZeroDiagTriangular` means strictly upper or strictly
lower triangular. `Statement` says: every nonzero such matrix has a set `S` with both norms smaller
than `‖A‖`; `beta₂ A = 1` for no nonzero matrix of the class; for every order `beta₂ ≤ c < 1` with some `c`.

| Note | Lean declarations |
| --- | --- |
| Theorem 1 (`thm:main`) | `TriangularPaving.main`, `TriangularPaving.exists_paving`, `TriangularPaving.beta₂_lt_one`, `TriangularPaving.exists_bound` |
| after Theorem 1 | `TriangularPaving.norm_compress`, `TriangularPaving.norm_compress_le`, `TriangularPaving.nontrivial_of_paving`, `TriangularPaving.exists_beta₂_eq`, `TriangularPaving.beta₂_le`, `TriangularPaving.beta₂_nonneg`, `TriangularPaving.beta₂_le_one`, `TriangularPaving.sSup_beta₂_lt_one`, `TriangularPaving.eq_zero_of_order_lt_two`, `TriangularPaving.exists_triangular` |
| Proposition 2 (`prop:shift`) | `TriangularPaving.beta₂_cyclicShift`, `TriangularPaving.norm_cyclicShift` |
| Proposition 3 (`prop:acyclic`) | `TriangularPaving.exists_paving_acyclic` |
| Theorem 4 (`thm:color`) | `TriangularPaving.exists_coloring` |
| Lemma 5 (`lem:mean`) | `TriangularPaving.sum_prod_sgn` |
| Lemma 6 (`lem:signs`) | `TriangularPaving.exists_signs` |
| Lemma 7 (`lem:echelon`) | `TriangularPaving.eq_zero_of_pivots`, `TriangularPaving.exists_echelon` |
| Lemma 8 (`lem:rows`) | `TriangularPaving.exists_rows` |
| Lemma 9 (`lem:lt`) | `TriangularPaving.norm_compress_lt`, `TriangularPaving.exists_attain`, `TriangularPaving.adjoint_eq` |
| proof of Theorem 1 | `TriangularPaving.exists_paving_lower`, `TriangularPaving.norm_compress_conjTranspose`, `TriangularPaving.beta₂_smul`, `TriangularPaving.isCompact_unitMatrices`, `TriangularPaving.continuousOn_beta₂`, `TriangularPaving.statement_witness` |

Not claimed in Lean:

* the limit of the supremum over triangular matrices of order `n`, as `n` grows;
* an explicit `c` for given `n`;
* any statement about the literature.
