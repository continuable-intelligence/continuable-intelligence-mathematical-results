# Unions of orthonormal bases with extremal spark

This Lean project accompanies the note "Unions of orthonormal bases with extremal spark" by SOTA PROJECT. The question is
from R. Gribonval and M. Nielsen, "Sparse representations in unions of bases", INRIA RR-4642, after Lemma 3.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `BasesSpark.lean`. The main theorem is `BasesSpark.main`, of type `BasesSpark.Statement`; the definitions and the
statement are in `BasesSpark/Statement.lean`.

## Formal scope

`union B` is the family of all vectors of the orthonormal bases `B l`, indexed by `Fin L × ι`. `IsSpark 𝕜 D z` says that `z` is the least
size of a linearly dependent finite subfamily, `IsCoherence 𝕜 D μ` that `μ` is the greatest modulus of the inner product of two columns
with different indices. `Extremal 𝕜 L N` says that in dimension `N` some union of `L` orthonormal bases has spark `L` and coherence
`1 / (L - 1)`, and `μ z = 1 + 1 / (L - 1)`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BasesSpark.main`, `BasesSpark.exists_real`, `BasesSpark.extremal_of_sum`, `BasesSpark.exists_complex_basis`, `BasesSpark.extremal_complex_primePow`, `BasesSpark.extremal_real_twoPow` |
| `prop:bound` | `BasesSpark.le_coherence_mul_spark`, `BasesSpark.uncertainty` |
| `prop:context` (a) | `BasesSpark.one_le_card_mul_sq`, `BasesSpark.sq_le_of_extremal` |
| `prop:context` (b) | `BasesSpark.general_lt_iff`, `BasesSpark.general_eq_iff` |
| `lem:form` | `BasesSpark.exists_no_root`, `BasesSpark.quad_eq_zero`, `BasesSpark.quad_add`, `BasesSpark.polar_eq_zero` |
| `lem:sum` | `BasesSpark.norm_esum`, `BasesSpark.esum_zero` |
| `lem:bases` | `BasesSpark.exists_basis`, `BasesSpark.norm_inner_vec`, `BasesSpark.norm_inner_single`, `BasesSpark.sum_vec` |
| `lem:gram` | `BasesSpark.linearIndependent_of_coherence` |
| `lem:refl` (a) | `BasesSpark.refl_eq`, `BasesSpark.refl_self`, `BasesSpark.abs_coeff_le` |
| `lem:refl` (b) | `BasesSpark.abs_inner_simplex_le`, `BasesSpark.abs_inner_refl_le` |
| `lem:simplex` | `BasesSpark.sum_coef_mul`, `BasesSpark.sum_coef`, `BasesSpark.sum_abs_coef` |

Some further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, characters | `BasesSpark.exists_real_char`, `BasesSpark.conj_char`, `BasesSpark.extremal_of_char` |
| Section 3, the complex form of real vectors | `BasesSpark.inner_cvec` |

**Shared Lean code.** `BasesSpark/Sums` and `BasesSpark/Rotate` reproduce the corresponding [BasesSharp modules](../../orthonormal-bases-sharpness/) after namespace renaming. `Field` includes the earlier field lemmas, `Extras` includes `Bound` and parts of `Necessity`, and `Main` includes the `Simplex` argument.

## Outside the Lean project

### Cited from the literature
* The results and words quoted in the remark of Section 1: Theorems I.1 and I.2 of Shen, Yu, Shen and Li (part (c) in dimension
  `q^2`, and their sentence in Section VII); Theorem 1.4 and Problem 1 of Zhang and Ge; the
  sentence of Gribonval and Nielsen in Section 6.3 of their later report; the words of the question in their journal paper of
  2003.

### Argued in the note
* That Theorem I.1 of Shen, Yu, Shen and Li, which has part (c) of Theorem 1 in dimension `q^2`, `q = 2^m`, gives part (b)
  for powers of two at once (remark of Section 1).

### Reading of the source
* The remark of Section 1: part (a) of Theorem 1 is the reading of the question of Gribonval and Nielsen for every `L ≥ 3`.

### Scope
* The [sharpness theorem](../../orthonormal-bases-sharpness/) characterises equality for `L ≥ 3` with dimension free. Over each of `ℝ` and `ℂ`, some union attains the bound at coherence `M` exactly when `M = 1/((L - 1)m)` for an integer `m ≥ 1`. Here `m = 1`, and `m ≥ 2` gives exactly the smaller attainable coherences.
* For each fixed `L,m` the [dimension theorem](../../orthonormal-bases-dimensions/) covers all sufficiently large real dimensions in Problem 1 of Zhang and Ge. At `m = 1` the question of the least dimension remains here when `L - 1` is not a prime power over `ℂ` or not a power of two over `ℝ`.
