# The sharp local contraction of Sinkhorn's algorithm for uniform marginals

This Lean project accompanies the note "The sharp local contraction of Sinkhorn's algorithm for uniform marginals" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in `lean-toolchain` and the
dependencies in `lake-manifest.json`.

The entry point is `SinkhornUniform.lean`. The main theorem is `SinkhornUniform.main`, of type `SinkhornUniform.Statement`; the definitions
and the statement are in `SinkhornUniform/Statement.lean`.

## Formal scope

`Kernel n κ P`: positive entries, row and column sums one, `P i k * P j l ≤ κ * (P i l * P j k)`. `osc` is the oscillation, `halfStep P f i = -log (∑ j, P i j * exp (f j))`, `localFactor P` the infimum of the constants `c ≥ 0` with `osc (halfStep P f) ≤ c * osc f` near `0`, and
`secondValue P` the infimum of the constants bounding the Euclidean norm of `P` on vectors with sum zero. `IsFactor n κ t` is the value of
the theorem. `Statement` says that for `n ≥ 2` and `κ ≥ 1` exactly one `t` satisfies `IsFactor n κ t`, that it is the largest local factor of a
kernel, and that for even `n` and for `n = 3` it is the largest second singular value.

[`secondValue_le_factor`](SinkhornUniform/Main.lean#L156) proves the upper bound in every dimension `n ≥ 2`.
[`exists_kernel_second`](SinkhornUniform/Final.lean#L115) proves attainment for even `n` and for `n = 3`.
At `κ = 1`, `isFactor_one` and uniqueness give `t = T = 0`, where `T = (√κ − 1)/(√κ + 1)`.
For `κ > 1`, [`quadratic_lt_birkhoff`](SinkhornUniform/Sanity.lean#L61) proves `t < T`
whenever `n ≥ 2` is odd and `κ(n − 3)² < (n − 1)²`. Its proof rewrites the quadratic equation as
`n²(κ(1 − t)² − (1 + t)²) = (κ − 1)(1 − (n − 2)t)²` and uses `t(n − 2) < 1`.
For `n = 3` the quadratic branch always applies. The separate proof
[`three_lt_birkhoff`](SinkhornUniform/Sanity.lean#L38) also gives `t < T` for `κ > 1`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `SinkhornUniform.main`, `SinkhornUniform.exists_unique_factor`, `SinkhornUniform.exists_kernel`, `SinkhornUniform.exists_kernel_second`, `SinkhornUniform.localFactor_le_factor`, `SinkhornUniform.secondValue_le_factor` |
| `lem:osc` | `SinkhornUniform.Contr.mulVec_sub_le`, `SinkhornUniform.osc_le` |
| `lem:odds` | `SinkhornUniform.Kernel.odds`, `SinkhornUniform.Kernel.agg_pos`, `SinkhornUniform.Kernel.agg_lt_one`, `SinkhornUniform.Kernel.sum_agg`, `SinkhornUniform.Kernel.transpose` |
| `lem:diff` | `SinkhornUniform.sub_le_factor`, `SinkhornUniform.le_birkhoff`, `SinkhornUniform.le_root`, `SinkhornUniform.Kernel.contr` |
| `lem:local` | `SinkhornUniform.osc_halfStep_le`, `SinkhornUniform.localFactor_le`, `SinkhornUniform.le_localFactor` |
| `lem:spectral` | `SinkhornUniform.norm_mulVec_le`, `SinkhornUniform.eigenvalue_le`, `SinkhornUniform.secondValue_le`, `SinkhornUniform.le_secondValue` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 4, the extremal kernels | `SinkhornUniform.kernel_block`, `SinkhornUniform.block_sum`, `SinkhornUniform.block_mulVec`, `SinkhornUniform.attain`, `SinkhornUniform.odds_of_mem`, `SinkhornUniform.le_secondValue_block` |
| Section 4, existence and uniqueness of the root | `SinkhornUniform.quad_anti` |
| Zero factor for `κ = 1` | [`SinkhornUniform.isFactor_one`](SinkhornUniform/Sanity.lean#L31) |
| Section 1, `t < T` on the quadratic branch for `κ > 1` | [`SinkhornUniform.quadratic_lt_birkhoff`](SinkhornUniform/Sanity.lean#L61) |
| Section 1, `t < T` for `n = 3` and `κ > 1` | [`SinkhornUniform.three_lt_birkhoff`](SinkhornUniform/Sanity.lean#L38) |

Not claimed in Lean:

* the sharp second singular value for odd `n ≥ 5` and `κ > 1`, non-uniform marginals and global rates.
* the remark of the note, which concerns the literature.

## Outside the Lean project

### Cited from the literature
* Sinkhorn's theorem: every positive kernel has a scaling by diagonal matrices with row and column sums one (cited, not
  read; as reported by Peyré and Cuturi, [arXiv:1803.00567v4](https://arxiv.org/abs/1803.00567v4), Section 4.2) (remark of Section 1).
* Birkhoff's factor `T` for every `n` and every pair of positive vectors, in the form of Theorem 4.1 of Peyré and Cuturi
  (Birkhoff's paper cited, not read); their Remark 4.15: the local linear rate of a full cycle of Sinkhorn's algorithm is
  governed by the second eigenvalue of the Jacobian (remark of Section 1).
* Gaubert and Qu, [arXiv:1307.4649](https://arxiv.org/abs/1307.4649) (abstract read): the oscillation seminorm is the infinitesimal form of Hilbert's metric,
  and the operator norm of a stochastic matrix in it is Dobrushin's ergodic coefficient (remark of Section 1).

### Reading of the source
* The record of the search: the sharp value of the theorem was not found in the literature (remark of Section 1).

### Further observation in the note
* For uniform marginals the second eigenvalue of the Jacobian of Remark 4.15 of Peyré and Cuturi is the square of the
  second singular value of the scaled kernel (remark of Section 1).
