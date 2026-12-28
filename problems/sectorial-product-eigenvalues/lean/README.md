# Eigenvalues and singular values of a product of two sectorial matrices

This Lean project accompanies the note "Eigenvalues and singular values of a product of two sectorial
matrices" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SectorialProduct.lean`. The main theorem is `SectorialProduct.main`, of type
`SectorialProduct.Statement`; the definitions and the statement are in
`SectorialProduct/Statement.lean`.

## Formal scope

No question about the eigenvalues or the singular values of a product of two sectorial
matrices in terms of those of the product of their Hermitian parts was found in the sources read; the
formulation is ours.

`Sector α A` says that the numerical range of the complex `n × n` matrix `A` lies in
`{z : Re z > 0, |Im z| ≤ tan α * Re z}`. For `A` in the sector of half-angle `α` and `B` in the sector
of half-angle `β`, `0 ≤ α, β < π / 2`, and `k ≤ n`, the moduli of the eigenvalues of `A B` (with
multiplicity) and its singular values are compared with those of `Re A Re B`, whose eigenvalues are
positive. `Statement` says:

1. The least `c` with `∏ (k largest of A B) ≤ c ∏ (k largest of Re A Re B)` is
   `(cos α cos β)⁻¹ ^ k`; it is `sec^(2k) α` for equal angles.
2. The greatest `c` with `c ∏ (k smallest of Re A Re B) ≤ ∏ (k smallest of A B)` is `1`.
3. For the product of all `n` singular values the best constants are `(cos α cos β)⁻¹ ^ n` above and
   `1` below.
4. With `S = (1 + (n - 1) sin α) (1 + (n - 1) sin β)`, the product of the `k` largest moduli of `A B`
   is at least `S⁻¹ ^ k` times that of `Re A Re B`, and the product of the `k` smallest ones is at
   most `(cos α cos β)⁻¹ ^ n * S ^ (n - k)` times that of `Re A Re B`.
5. For `1 ≤ k < n` no constant better than `((1 + sin α) (1 + sin β))⁻¹`, respectively
   `((1 - sin α) (1 - sin β))⁻¹`, is admissible in the two inequalities of item 4; if `α > 0` or `β > 0`,
   the constant `1` of item 2 is false for the `k` largest eigenvalues
   (`SectorialProduct.one_notMem_lowerConstants_of_pos`).
6. For `1 ≤ k < n` and `α > 0` or `β > 0` the products of the `k` largest singular values are not
   comparable: there is no upper constant and no positive lower constant.
7. For `n = 2`, `k = 1` the constants of item 5 are the best ones.

All constants refer to the whole class of pairs `(A, B)` for given `n, k, α, β`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `SectorialProduct.main` |
| `thm:main`(i), item 1 | `SectorialProduct.largest_le`, `SectorialProduct.isLeast_largest` |
| `thm:main`(ii), item 2 | `SectorialProduct.smallest_le`, `SectorialProduct.isGreatest_smallest` |
| `thm:main`(iii), item 3 | `SectorialProduct.isLeast_singular`, `SectorialProduct.isGreatest_singular` |
| `thm:main`(iv), item 4 | `SectorialProduct.largest_hermitianPart_le`, `SectorialProduct.mem_lowerConstants_largest`, `SectorialProduct.mem_upperConstants_smallest` |
| `thm:main`(v), item 5 | `SectorialProduct.exists_extremal`, `SectorialProduct.lowerConstants_largest`, `SectorialProduct.upperConstants_smallest` |
| `thm:main`(vi), item 6 | `SectorialProduct.exists_large`, `SectorialProduct.exists_small`, `SectorialProduct.upperConstants_singular`, `SectorialProduct.lowerConstants_singular`, `SectorialProduct.singular_swap` |
| `thm:main`(vii), item 7 | `SectorialProduct.sharp_two` |
| `cor:one` | `SectorialProduct.one_notMem_lowerConstants_of_pos` |
| `lem:wedge`(a) | `SectorialProduct.wedgeMatrix`, `SectorialProduct.wedgeMatrix_apply`, `SectorialProduct.wedgeMatrix_mul`, `SectorialProduct.wedgeMatrix_conjTranspose`, `SectorialProduct.wedgeMatrix_diagonal` |
| `lem:wedge`(b) | `SectorialProduct.norm_wedgeMatrix`, `SectorialProduct.singular_eq`, `SectorialProduct.norm_wedge_le_pow` |
| `lem:wedge`(c) | `SectorialProduct.largest_le_norm_wedge`, `SectorialProduct.norm_wedge_eq_largest`, `SectorialProduct.exists_unitary_upperTriangular` |
| `lem:wedge`(d) | `SectorialProduct.largest_mul_smallest`, `SectorialProduct.largest_self`, `SectorialProduct.singular_self`, `SectorialProduct.singular_eq_smallest` |
| `lem:factor` | `SectorialProduct.Sector.exists_factor`, `SectorialProduct.Sector.exists_factor_norm` |
| `lem:triangular` | `SectorialProduct.exists_congr_upperTriangular` |
| `lem:entry` | `SectorialProduct.entry_le` |
| `lem:blocks` | `SectorialProduct.sector_crossBlock`, `SectorialProduct.hermitianPart_crossBlock`, `SectorialProduct.sector_lowerBlock`, `SectorialProduct.hermitianPart_lowerBlock`, `SectorialProduct.Sector.pad` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, numerical range in the sector, real part | `SectorialProduct.Sector`, `SectorialProduct.sector_iff`, `SectorialProduct.hermitianPart`, `SectorialProduct.hermitianPart_eq_realPart` |
| Section 1, positive definite real part, invertibility, `α = 0`, positive eigenvalues of `Re A Re B` | `SectorialProduct.Sector.posDef`, `SectorialProduct.Sector.det_ne_zero`, `SectorialProduct.sector_zero_iff`, `SectorialProduct.roots_hermitianPart_mul` |
| Section 1, `P_k`, `p_k`, `Q_k` | `SectorialProduct.moduli`, `SectorialProduct.largest`, `SectorialProduct.smallest`, `SectorialProduct.singular` |
| Section 1, upper and lower constants | `SectorialProduct.UpperConstants`, `SectorialProduct.LowerConstants` |
| Section 2, formula (1) | `SectorialProduct.largest_mul_le` |
| Section 3, real part of a triangular matrix with unimodular diagonal | `SectorialProduct.norm_wedge_hermitianPart_le` |
| `P_k` and `p_k` are the extreme products of `k` moduli of eigenvalues (the last inequality for invertible matrices) | `SectorialProduct.length_moduli`, `SectorialProduct.prod_norm_le_largest`, `SectorialProduct.exists_prod_norm_eq_largest`, `SectorialProduct.smallest_le_prod_norm`, `SectorialProduct.smallest_attained` |

Not used in the note: `SectorialProduct.prod_norm_le` and `SectorialProduct.le_prod_norm` (items 1 and 2 for any
`k` eigenvalues, the first one for equal angles), `SectorialProduct.one_notMem_lowerConstants`,
`SectorialProduct.singular_one`, `SectorialProduct.largest_zero`, `SectorialProduct.smallest_zero`,
`SectorialProduct.exists_sector`, `SectorialProduct.statement_witness` (the classes of matrices and of
constants are inhabited).

Not claimed in Lean:

* the best constants of item 4 for `n ≥ 3` and `1 ≤ k < n`;
* cases of equality;
* unbounded operators and infinite dimension;
* the remarks of the note and any statement about the literature.

The inequalities of items 1 and 2, without the sharpness of the constants, are short consequences of Zhang
2015, Corollary 2 and its proof (`Λ = I + iK`, `1 ≤ σ_j(Λ) ≤ sec α`), and of the inequalities of Weyl and Horn
(`|λ| ≺_log σ`, `σ(XY) ≺_log σ(X) ∘ σ(Y)`; cited, not read: as quoted by Wang, Chen, Khong and Qiu,
[arXiv:1904.07211v2](https://arxiv.org/abs/1904.07211v2), Section 1, from Marshall, Olkin and Arnold, 9.E.1 and 9.H.1). The derivation is an argument of
the note (remark "what was known"), not checked in Lean.
