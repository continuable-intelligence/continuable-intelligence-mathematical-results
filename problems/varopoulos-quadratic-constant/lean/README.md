# The quadratic von Neumann constant of triples of real Varopoulos operators

This Lean project accompanies the note "The quadratic von Neumann constant of triples of real
Varopoulos operators" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `VaropoulosConstant.lean`. The main theorem is `VaropoulosConstant.main`, of type
`VaropoulosConstant.Statement`; the definitions and the statement are in
`VaropoulosConstant/Statement.lean`.

## Formal scope

No question asking for this value was found in the sources read; the formulation is ours.

`varopoulos x` is the matrix `[[0, xᵀ, 0], [0, 0, x], [0, 0, 0]]` of order `m + 2` of a real vector
`x` of `ℝᵐ`, with the operator norm of Euclidean spaces. `p_A(z) = ∑ A_jk z_j z_k` with a complex
symmetric `3 × 3` matrix `A`. `BoundedBy A M` says `|p_A| ≤ M` on the closed unit polydisc of `ℂ³`.
With `cStar = √((35 + 13 √13) / 54)`, `Statement` says:

1. `cStar` is the least `c` with `‖p_A(T)‖ ≤ c M` for all `m`, all triples `T` of matrices
   `varopoulos (x j)` with `‖x j‖ ≤ 1`, all symmetric `A` and all bounds `M` of `p_A`.
2. It is the least such `c` for `m = 2` alone (`4 × 4` matrices).
3. It is the least `c` with `|∑ A_jk z_j w_k| ≤ c M` for all `z`, `w` in the closed unit polydisc, all
   symmetric `A` and all bounds `M` of `p_A` (the polarization constant `c(2, ℓ_∞³(ℂ))`).

The three items are one number in three forms.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `VaropoulosConstant.main`, `VaropoulosConstant.cStar_mem_vonNeumannConstants`, `VaropoulosConstant.cStar_mem_polarizationConstants`, `VaropoulosConstant.cStar_le_of_mem`, `VaropoulosConstant.cStar_le_of_mem_polarization` |
| `thm:main`, the last sentence: the maximum over polynomials of norm at most one | `VaropoulosConstant.isGreatest_norm` |
| `prop:gram` | `VaropoulosConstant.gram_bound` |
| `lem:pairs` | `VaropoulosConstant.frame_bound` |
| `lem:harm` | `VaropoulosConstant.harmonic`, `VaropoulosConstant.harmonic_le` |
| `prop:simple` | `VaropoulosConstant.cut_bound`, `VaropoulosConstant.simple_bound`, `VaropoulosConstant.simple_five_fourths` |
| `lem:sharp` | `VaropoulosConstant.sharp_bound` |
| `prop:five` | `VaropoulosConstant.five_fourths_mem` |
| `lem:disc` | `VaropoulosConstant.discriminant_identity`, `VaropoulosConstant.extremal_boundedBy`, `VaropoulosConstant.cStar_mul_extremalNorm` |

`five_fourths_mem` is deduced from `main`; the direct estimate of the note is `simple_five_fourths`.

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, operators, polynomials, norms | `VaropoulosConstant.varopoulos`, `VaropoulosConstant.quad`, `VaropoulosConstant.bilin`, `VaropoulosConstant.quadOp`, `VaropoulosConstant.BoundedBy`, `VaropoulosConstant.varopoulos_mulVec` |
| Section 1, products, commutation, norm, the value of a polynomial | `VaropoulosConstant.varopoulos_mul`, `VaropoulosConstant.varopoulos_commute`, `VaropoulosConstant.norm_varopoulos`, `VaropoulosConstant.norm_quadOp_varopoulos` |
| Section 1, the number and its bracket | `VaropoulosConstant.cStar`, `VaropoulosConstant.cStar_bracket`, `VaropoulosConstant.one_lt_cStar` |
| Section 2, polynomials on the torus, `p[S]`, real parts, three pairs of points | `VaropoulosConstant.form`, `VaropoulosConstant.TorusBound`, `VaropoulosConstant.corr`, `VaropoulosConstant.norm_reForm_le`, `VaropoulosConstant.exists_polar`, `VaropoulosConstant.three_pairs` |
| Section 2, the sharp estimate: tangent, constants, quadratic inequality | `VaropoulosConstant.sqrt_le_tangent`, `VaropoulosConstant.cStar_eq`, `VaropoulosConstant.sharp_identity`, `VaropoulosConstant.sharp_quadratic` |
| Section 3, determinant, changes of signs, the three cases | `VaropoulosConstant.gram_det_nonneg`, `VaropoulosConstant.TorusBound.flip₁`, `VaropoulosConstant.TorusBound.flip₂`, `VaropoulosConstant.TorusBound.flip₃`, `VaropoulosConstant.corr_bound_of_nonneg`, `VaropoulosConstant.corr_bound`, `VaropoulosConstant.six_fifths_le_cStar` |
| Section 3, polarization | `VaropoulosConstant.bilin_torus`, `VaropoulosConstant.linear_bound`, `VaropoulosConstant.bilin_bound` |
| Section 4, the polynomial, its bound on the torus and on the polydisc | `VaropoulosConstant.alpha`, `VaropoulosConstant.extremal`, `VaropoulosConstant.extremalNorm`, `VaropoulosConstant.extremal_torus`, `VaropoulosConstant.polydisc_bound` |
| Section 4, the frame and the cube roots of unity | `VaropoulosConstant.frame`, `VaropoulosConstant.frame_inner`, `VaropoulosConstant.extremal_frame`, `VaropoulosConstant.roots`, `VaropoulosConstant.extremal_roots` |
| Section 4, equality for contractions and a positive bound | `VaropoulosConstant.statement_witness` |

Not claimed in Lean:

* triples of operators which are not Varopoulos operators of real vectors (pairs `T_{x,y}` with `x ≠ y`,
  complex vectors, general commuting triples of `4 × 4` contractions), and the constant `C(3, 2)` of all
  commuting triples;
* polynomials which are not homogeneous of degree two;
* a separate statement for an infinite-dimensional middle space (`gram_bound` holds in every real
  inner product space);
* more than three variables;
* the remarks of the note and any statement about the literature.

The number `cStar`, the polynomial `extremal` and the triple `frame` are in [arXiv:1208.2288v1](https://arxiv.org/abs/1208.2288v1) (2012),
Proposition 6.1 and Remark 6.2, where the number is printed, without proof, as the maximum over a
one-parameter family. Proved here are the upper bounds.
