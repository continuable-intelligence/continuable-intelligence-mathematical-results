# Splitting of the singular values of banded Toeplitz matrices with explicit constants

This Lean project accompanies the note "Splitting of the singular values of banded Toeplitz matrices
with explicit constants" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ToeplitzSplitting.lean`. The main theorem is `ToeplitzSplitting.main`, of type
`ToeplitzSplitting.Statement`; the definitions and the statement are in
`ToeplitzSplitting/Statement.lean`.

## Formal scope

No question asking for these constants was found in the sources read; the
formulation is ours. The splitting and the exponential decay, with the exponent `min (log 1/r) (log R)`
of a zero-free annulus `r ≤ |z| ≤ R`, are known (Roch and Silbermann, cited, not read, as reported by Böttcher
and Grudsky 1999 and by Böttcher 1997; Böttcher 1997; Böttcher and Grudsky 1999); the exponent here comes from a convexity condition on one circle, and the two
exponents are not compared. For triangular matrices explicit bounds for the smallest singular value
are known (Reichel and Trefethen 1992, Theorem 2.2); for `κ = 0` the bound of item 1 is known for the
infinite matrix (Böttcher, Grudsky and Silbermann 1997, Theorem 8.1, (65); that the case `ε = 0` of (65) is the theorem of
Brown and Halmos is our reading, and their paper is cited, not read); beyond that
no explicit constant was found in the sources read. Items 4 and 5 are items 1 and 2 with Weyl's
inequality and for `c + z^{-κ} e`; perturbations of the same band are the subject of Böttcher, Grudsky
and Kozak 2002 (abstract only read).

A Laurent polynomial is a finitely supported `c : ℤ →₀ ℂ`; `toeplitz n c` is the matrix `(c_{i-j})` of
order `n`; `shift κ c` is `z^κ c(z)`. `gap c r` is the distance from `0` to the convex hull of the
values of `c` on `|z| = r`, `supNorm c r` the maximum of `|c|` there, `offSum c = ∑_{m ≠ 0} |c_m|`.
`sv A i` is the singular value number `i` (from `0`, decreasing order) and
`decay κ n γ = e^{-|γ|(n + 1 - |κ|)}`. For every `c`, every integer `κ` and every `n`, with
`A = toeplitz n (shift κ c)`, `Statement` says:

1. `gap c 1 ≤ sv A i` for `i < n - |κ|`.
2. `sv A i ≤ supNorm c 1 ^ 2 / gap c e^γ * decay κ n γ` for `i ≥ n - |κ|`, for every real `γ` with
   `κ γ ≤ 0` and `gap c e^γ > 0`.
3. If `c` is supported in `[-s, s]` and `d = gap c 1 > 0`, the same with `γ = log (1 + d / (2 offSum c)) / s`
   and the constant `2 supNorm c 1 ^ 2 / d`.
4. For every matrix `E`, with the operator norm: item 1 for `A + E` with `gap c 1 - ‖E‖`, item 2 with
   `+ ‖E‖`.
5. For a Laurent polynomial `e`: item 1 for `A + toeplitz n e` with `gap c 1 - supNorm e 1`; and, if
   `e^{-κγ} supNorm e e^γ < gap c e^γ`, item 2 with the constant
   `(supNorm c 1 + supNorm e 1)² / (gap c e^γ - e^{-κγ} supNorm e e^γ)`.

Orders `n ≤ |κ|` and `κ = 0` are included. Division by zero is zero in Lean: for `offSum c = 0` or
`s = 0` the exponent of item 3 is `0`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ToeplitzSplitting.main` |
| `thm:main`, the parts | `ToeplitzSplitting.gap_le_sv`, `ToeplitzSplitting.sv_le`, `ToeplitzSplitting.sv_add_le`, `ToeplitzSplitting.sv_le_sv_add`, `ToeplitzSplitting.sv_add_toeplitz_le` |
| `prop:read` | `ToeplitzSplitting.le_gap_iff`, `ToeplitzSplitting.exists_log`, `ToeplitzSplitting.exists_exponent` |
| `prop:ex` | `ToeplitzSplitting.example₁`, `ToeplitzSplitting.symbol_example₁`, `ToeplitzSplitting.toeplitz_example₁`, `ToeplitzSplitting.gap_example₁`, `ToeplitzSplitting.sv_example₁_le`, `ToeplitzSplitting.sv_shift_one`, `ToeplitzSplitting.exists_data` |
| `lem:sv` | `ToeplitzSplitting.le_singularValues`, `ToeplitzSplitting.singularValues_le`, `ToeplitzSplitting.singularValues_le_add`, `ToeplitzSplitting.sv_add_le`, `ToeplitzSplitting.sv_le_sv_add` |
| `lem:symbol` | `ToeplitzSplitting.gap_mul_norm_le`, `ToeplitzSplitting.norm_toeplitz_apply_le` |
| `lem:block` | `ToeplitzSplitting.toeplitz_hi`, `ToeplitzSplitting.corner` |
| `lem:gap` | `ToeplitzSplitting.gap_le_sv_neg` |
| `lem:tail` | `ToeplitzSplitting.norm_mul_norm_le`, `ToeplitzSplitting.tail_le` |
| `lem:small` | `ToeplitzSplitting.sv_neg_le` |
| `lem:flip` | `ToeplitzSplitting.sv_shift_flip`, `ToeplitzSplitting.gap_flip`, `ToeplitzSplitting.supNorm_flip` |
| `lem:exponent` | `ToeplitzSplitting.half_gap_le`, `ToeplitzSplitting.gap_sub_le` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, singular values beyond the order | `LinearMap.singularValues_of_finrank_le` |
| Section 1, the matrices, the numbers, `z^κ c` | `ToeplitzSplitting.symbol`, `ToeplitzSplitting.toeplitz`, `ToeplitzSplitting.shift`, `ToeplitzSplitting.shift_apply`, `ToeplitzSplitting.symbol_shift`, `ToeplitzSplitting.gap`, `ToeplitzSplitting.supNorm`, `ToeplitzSplitting.offSum`, `ToeplitzSplitting.sv`, `ToeplitzSplitting.decay` |
| Section 1, all singular values for `κ = 0` | `ToeplitzSplitting.gap_le_sv_of_index_zero` |
| Section 1, the hypotheses of the theorem hold together | `ToeplitzSplitting.statement_witness` |
| Section 2, the form as an average over roots of unity | `ToeplitzSplitting.sum_zpow_root`, `ToeplitzSplitting.coeff_eq_avg`, `ToeplitzSplitting.hat`, `ToeplitzSplitting.exists_average` |
| Section 2, the subspaces | `ToeplitzSplitting.norm_sq_eq_sum`, `ToeplitzSplitting.exists_mem_of_card_lt`, `ToeplitzSplitting.exists_subspace_le` |
| Section 3, the lower rows, `y'` and `y''`, the rows of `(x, 0)` | `ToeplitzSplitting.hi`, `ToeplitzSplitting.lo`, `ToeplitzSplitting.trunc`, `ToeplitzSplitting.tail`, `ToeplitzSplitting.ext`, `ToeplitzSplitting.toeplitz_hi_ext` |
| Section 3, the vector `z`, the Laurent polynomial `c(rz)` | `ToeplitzSplitting.norm_sq_smul_add`, `ToeplitzSplitting.dil`, `ToeplitzSplitting.gap_dil`, `ToeplitzSplitting.toeplitz_dil_apply` |
| Section 4, the Laurent polynomial `c(1/z)`, reversal | `ToeplitzSplitting.flip`, `ToeplitzSplitting.flip_shift`, `ToeplitzSplitting.sv_flip` |
| Section 4, change of the gap with the symbol, on the circle `e^γ` | `ToeplitzSplitting.gap_le_add`, `ToeplitzSplitting.gap_le_gap_exp_add` |
| Section 4, the norm of `T_n(e)`, the symbol of `T_n(b) + T_n(e)` | `ToeplitzSplitting.norm_toeplitz_le`, `ToeplitzSplitting.toeplitz_add_shift`, `ToeplitzSplitting.supNorm_shift_le` |

Not used in the note: `ToeplitzSplitting.gap_zero` (the gap of the zero polynomial is zero).

Not claimed in Lean:

* a positive bound for the largest `n - |κ|` singular values when `0` is in the convex hull of `c(𝕋)`;
  small values when no circle `|z| = e^γ`, `κ γ ≤ 0`, has positive gap; rational symbols; the norms of
  `ℓ^p` with `p ≠ 2`;
* a lower bound for the last `|κ|` singular values;
* the sharpness of the constant or of the exponent, and any comparison of the exponent with the one of
  a zero-free annulus;
* the remarks of the note, and any statement about the literature.
