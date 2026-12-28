# The two-paving supremum for nonzero strictly upper triangular complex matrices tends to one

This Lean project accompanies the note "The two-paving parameters of triangular matrices tend to one"
by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `TriangularLimit.lean`. The main theorem is `TriangularLimit.main`, of type
`TriangularLimit.Statement`; the definitions and the statement are in
`TriangularLimit/Statement.lean`.

## Formal scope

This answers, as posed, the first sentence of Remark 1.4.6, item 3, of G. Weiss and V. Zarikian, Operators and
Matrices 4 (2010): "Is lim_{n→∞} beta_2(M^0_n(C)_△) = 1?" (`M^0_n(C)_△`: strictly upper triangular). Answer:
yes. The second sentence (attainment) is the subject of another package of this collection.

`compress A S` is the principal submatrix, `beta₂ A` the minimum of `max ‖A_S‖ ‖A_{Sᶜ}‖ / ‖A‖` over the
sets `S` of indices, with operator norms, `IsStrictUpper` means strictly upper triangular, and `supBeta₂ n`
is the supremum of `beta₂` over the nonzero strictly upper triangular matrices of order `n` (`0` for
`n ≤ 1`, where there are none). `Statement` says that `supBeta₂ n` tends to one.

| Note | Lean declarations |
| --- | --- |
| Theorem 1 (`thm:main`) | `TriangularLimit.main`, `TriangularLimit.supBeta₂_le_one`, `TriangularLimit.bddAbove_beta₂` |
| before Theorem 1 | `TriangularLimit.norm_compress`, `TriangularLimit.norm_compress_le`, `TriangularLimit.exists_beta₂_eq`, `TriangularLimit.beta₂_le`, `TriangularLimit.beta₂_nonneg`, `TriangularLimit.beta₂_le_one` |
| Theorem 2 (`thm:unitary`) | `TriangularLimit.exists_unitary`, `TriangularLimit.exists_net_uniform` |
| Lemma 3 (`lem:tail`) | `TriangularLimit.sum_exp_le`, `TriangularLimit.card_norm_le` |
| Lemma 4 (`lem:net`) | `TriangularLimit.exists_net` |
| Lemma 5 (`lem:step`) | `TriangularLimit.exists_step` |
| Lemma 6 (`lem:total`) | `TriangularLimit.total_le`, `TriangularLimit.total_eq_zero` |
| Lemma 7 (`lem:bad`) | `TriangularLimit.card_bad_le` |
| Lemma 8 (`lem:test`) | `TriangularLimit.exists_test` |
| Lemma 9 (`lem:haar`) | `TriangularLimit.measure_good_le`, `TriangularLimit.measure_good_inv`, `TriangularLimit.lintegral_total`, `TriangularLimit.isClosed_good` |
| Lemma 10 (`lem:compl`) | `TriangularLimit.good_compl` |
| Lemma 11 (`lem:count`) | `TriangularLimit.sum_pairs`, `TriangularLimit.sum_weight_le`, `TriangularLimit.exists_m` |
| Lemma 12 (`lem:block`) | `TriangularLimit.norm_blockMat_le`, `TriangularLimit.le_norm_compress` |
| Lemma 13 (`lem:dich`) | `TriangularLimit.exists_vector`, `TriangularLimit.block_dichotomy` |
| Proposition 14 (`prop:tri`) | `TriangularLimit.le_max_compress` |
| Proposition 15 (`prop:matrix`) | `TriangularLimit.exists_matrix`, `TriangularLimit.xPos_injective`, `TriangularLimit.yPos_injective`, `TriangularLimit.yPos_lt_xPos` |

Not claimed in Lean:

* explicit matrices, a rate of convergence;
* the attainment of the value one (the answer is no, in another package of this collection);
* any statement about the literature.
