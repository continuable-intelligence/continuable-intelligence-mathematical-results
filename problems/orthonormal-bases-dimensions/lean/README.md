# Dimensions of unions of orthonormal bases with extremal spark

This Lean project accompanies the note "Dimensions of unions of orthonormal bases with extremal spark" by SOTA PROJECT. The
question is Problem 1 of T. Zhang and G. Ge, [arXiv:2401.15571](https://arxiv.org/abs/2401.15571).

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `BasesDim.lean`. The main theorem is `BasesDim.main`, of type `BasesDim.Statement`; the definitions and the
statement are in `BasesDim/Statement.lean`.

## Formal scope

`union B` is the family of all vectors of the orthonormal bases `B l`, indexed by `Fin d × Fin n`. `IsSpark ℝ D z` says that `z` is the least
size of a linearly dependent finite subfamily, `IsCoherence ℝ D μ` that `μ` is the greatest modulus of the inner product of two columns
with different indices. `Attains n d μ` says that some union of `d` orthonormal bases of `ℝⁿ` has coherence `μ` and spark `z` with
`μ z = 1 + 1 / (d - 1)`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BasesDim.main`, `BasesDim.sq_le_of_attains`, `BasesDim.exists_of_attains`, `BasesDim.blocks_inequality`, `BasesDim.uncertainty` |
| repeated basis, `d = 2` and `m = 1` | `BasesDim.attains_two` |
| `lem:sum` | `BasesDim.Good.sum`, `BasesDim.Good.add`, `BasesDim.Good.mul` |
| `lem:prime` | `BasesDim.good_prime`, `BasesDim.good_of_field`, `BasesDim.exists_no_root`, `BasesDim.quad_eq_zero`, `BasesDim.quad_add`, `BasesDim.polar_eq_zero`, `BasesDim.norm_esum`, `BasesDim.norm_inner_vec`, `BasesDim.orthonormal_vec` |
| `lem:even` | `BasesDim.exists_good` |
| `prop:stage` | `BasesDim.Stage.step`, `BasesDim.Stage.iterate`, `BasesDim.refl_eq`, `BasesDim.abs_coeff_le`, `BasesDim.abs_inner_simplex_le`, `BasesDim.abs_inner_refl_le` |
| `lem:blocks` | `BasesDim.sum_bcoef_mul`, `BasesDim.sum_bcoef`, `BasesDim.sum_abs_bcoef` |
| `prop:good` | `BasesDim.attains_of_good`, `BasesDim.attains_of_blocks`, `BasesDim.le_coherence_mul_card` |

**Shared Lean code.** The [BasesSharp project](../../orthonormal-bases-sharpness/) and `BasesDim` share `Sums`, `Necessity`, `Rotate`, `Field` and `Bound` up to namespace renaming. The coefficient lemmas in `Blocks` and `Simplex` relax `3 ≤ L` to `2 ≤ L`. `Stage` also adapts parts of `BasesSharp/Main`.

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark of Section 1: Shen, Yu, Shen and Li and Zhang and Ge (Theorem 1.4) settle
  `(n, d) = (q^{2t}, q + 1)` with `q = 2^r`; the real bases of Lemma 3 come from the passage from `ℂ^N` to `ℝ^{2N}` of Yang,
  Zhang, Wen and Feng (Theorem 4.1), applied to mutually unbiased bases of `ℂ^{p^2}`.
* Our earlier work [SO] ("When the spark bound for unions of orthonormal bases is sharp"), proved in its own Lean project:
  equality for all `d ≥ 3` and `m ≥ 1` in some dimension, a power of four, and part (b) of Theorem 1 without the bound for `n`,
  quoted in the remark of Section 1.

### Reading of the source
* The remark of Section 1: the step from the dimensions of [SO] to all large dimensions is the use of flat bases in all large even
  dimensions (Lemma 4) and one more reflection for odd dimensions.

### Argued in the note
* That two orthonormal bases of `ℝⁿ` have coherence at least `n^{-1/2}`: proved in the note (proof of Theorem 1(b), last
  sentence) and in Lean (`BasesDim.sq_le_of_attains`); the remark of Section 1 calls it well known and cites no source for it.
* The cases `(n, d) = (q^{2t}, q + 1)`, `q = 2^r`, settled by Shen, Yu, Shen and Li and by Zhang and Ge give at once, with
  `t = 1`, that the bound `n ≥ (d - 1)^2` is attained for `d = 2^r + 1` (remark of Section 1).

### Scope
* Which of the finitely many dimensions `(d - 1)^2 ≤ n < n_0` occur for a given `d ≥ 3` is the next question, stated in
  "Further questions".
