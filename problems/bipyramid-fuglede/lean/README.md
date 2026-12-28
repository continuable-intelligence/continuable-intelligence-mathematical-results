# The exact Fuglede constant of the triangular bipyramid

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `BipyramidFuglede.lean`. The main theorem is `BipyramidFuglede.main`, of type
`BipyramidFuglede.Statement`; the definitions and the statement are in
`BipyramidFuglede/Statement.lean`.

## Formal scope

Matrix norms are operator norms of Euclidean spaces. A constant of a class of normal matrices `A` is a
real `c` with `‖A*X - XA*‖ ≤ c ‖AX - XA‖` for all `X`. Let `S = {0, 1, -1, i√3, -i√3}`. `Statement`
says:

1. `(1 + √33) / 4` is the least constant for normal matrices of every order with eigenvalues in `S`
   (multiplicities arbitrary).
2. Every constant for these matrices in order five is at least `(1 + √33) / 4`.
3. For every fractional linear map `T(z) = (az + b) / (cz + d)` with `ad - bc ≠ 0` and `cz + d ≠ 0` on
   `S`, the least constant for eigenvalues in `T(S)`, and for eigenvalues in the complex conjugate of
   `T(S)`, is again `(1 + √33) / 4`.

Items 1-3 are parts (a)-(c) of Theorem 1 of the note (where the coefficient `a` is written `a'`, and
`c`, `d` are written `γ`, `δ`). The upper bound is an explicit factorisation of the Schur multiplier
`conj(a_i - a_j) / (a_i - a_j)` through `ℂ⁵` with weights (`Certificate.lean`), fed to the bound of a
Schur multiplier by its Haagerup tensor norm (Aleksandrov and Peller, [arXiv:1611.01593v1](https://arxiv.org/abs/1611.01593v1), Section 2.3,
p. 41), proved here in block form for any complete family of orthogonal projections of a Hilbert space
(`Haagerup.lean`); the spectral projections of `A` give the block form (`Upper.lean`). The lower bound,
the fractional linear invariance and the conjugation invariance are copied, file by file, from the Lean
project of the note "The Fuglede inequality for normal operators with five eigenvalues" (second library
`FivePointFuglede`, files unchanged).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BipyramidFuglede.main`, `BipyramidFuglede.least`, `BipyramidFuglede.t_mem`, `BipyramidFuglede.le_of_mem_five`, `BipyramidFuglede.least_of_eq`, `BipyramidFuglede.mobius_eq`, `BipyramidFuglede.conj_mobius_eq` |
| `prop:checks` | `BipyramidFuglede.t_rel`, `BipyramidFuglede.t_bounds`, `BipyramidFuglede.bipyramidSet_ncard`, `BipyramidFuglede.conj_bipyramidSet`, `BipyramidFuglede.bipyramid_vertices`, `BipyramidFuglede.bipyramid_witness`, `BipyramidFuglede.mobius_example` |
| `lem:block` | `BipyramidFuglede.norm_block_sum_le`, `BipyramidFuglede.norm_sq_sum_smul` |
| `lem:spectral` | `BipyramidFuglede.exists_projections`, `BipyramidFuglede.star_commutator_eq` |
| `lem:cert` | `BipyramidFuglede.dR`, `BipyramidFuglede.uC`, `BipyramidFuglede.vC`, `BipyramidFuglede.dR_nonneg`, `BipyramidFuglede.mult_eq`, `BipyramidFuglede.unorm_0`, `BipyramidFuglede.unorm_1`, `BipyramidFuglede.unorm_2`, `BipyramidFuglede.unorm_3`, `BipyramidFuglede.unorm_4`, `BipyramidFuglede.vnorm_0`, `BipyramidFuglede.vnorm_1`, `BipyramidFuglede.vnorm_2`, `BipyramidFuglede.vnorm_3`, `BipyramidFuglede.vnorm_4`, `BipyramidFuglede.conj_pts` |
| `lem:conf` | `FivePointFuglede.confY`, `FivePointFuglede.confM`, `FivePointFuglede.confV`, `FivePointFuglede.confX`, `FivePointFuglede.confY_conj_mul`, `FivePointFuglede.norm_confY`, `FivePointFuglede.conj_mul_confY`, `FivePointFuglede.confM_mulVec`, `FivePointFuglede.norm_confM`, `FivePointFuglede.confX_commutators`, `FivePointFuglede.bipyramid_le` |
| `lem:mobius` | `FivePointFuglede.mobius_eq`, `FivePointFuglede.conj_eq` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the sets of constants, `S`, `t`, `ω`, `a`, `A_5` and `T` | `BipyramidFuglede.spectrumConstants`, `BipyramidFuglede.matrixConstants`, `BipyramidFuglede.bipyramidSet`, `BipyramidFuglede.t`, `BipyramidFuglede.ω`, `BipyramidFuglede.pts`, `BipyramidFuglede.cpts`, `BipyramidFuglede.range_pts`, `BipyramidFuglede.pts_injective`, `FivePointFuglede.bipyramid`, `BipyramidFuglede.bipyramid_eq_pts`, `BipyramidFuglede.range_bipyramid`, `BipyramidFuglede.mobius` |
| Section 2, `2t² = t + 4`, `1 ≤ t ≤ 5/2`, `ω² + ω + 1 = 0`, `conj ω = -1 - ω`, `i√3 = 2ω + 1` | `BipyramidFuglede.t_relC`, `BipyramidFuglede.one_le_t`, `BipyramidFuglede.t_le`, `BipyramidFuglede.ω_rel`, `BipyramidFuglede.conj_ω`, `BipyramidFuglede.sqrt3_I` |
| Section 2, the norms through `Matrix.toEuclideanCLM`, `∑ d_k ‖w_k‖² = ∑ d_k w_k conj w_k` | `BipyramidFuglede.weighted_norm_sq`, `BipyramidFuglede.unorm`, `BipyramidFuglede.vnorm` |
| Section 3, `A_5` is normal with spectrum `S` | `BipyramidFuglede.isStarNormal_diagonal` |

Not used in the note: `BipyramidFuglede.statement_witness` (the hypotheses are satisfiable) and the
25 single identities `BipyramidFuglede.mult_i_j` assembled in `mult_eq`.

Not claimed in Lean:

* the remarks of the note;
* the value of `c₅` for five arbitrary points (`S` is one five-point set);
* which five-point sets have least constant exactly `(1 + √33) / 4` (the converse of item 3);
* sets containing `∞`, such as `{0, ∞, 1, ω, ω²}`: fractional linear maps are applied only where they
  are finite (`bipyramid_vertices` gives the four finite vertices);
* the bound for bounded operators on a Hilbert space (the block inequality is proved there, the
  statement is for matrices), for pairs `(A, B)`, and in other unitarily invariant norms;
* any statement about the literature.

The question answered here was not found in the sources read; the formulation is ours.
