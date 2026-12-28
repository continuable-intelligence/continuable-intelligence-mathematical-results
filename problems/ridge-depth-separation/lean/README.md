# Depth two and depth three on a ball of polynomial radius

This Lean project accompanies the note "Depth two and depth three on a ball of polynomial radius"
by SOTA PROJECT.

[Zhu and Ren, arXiv:2612.41251v1](https://arxiv.org/abs/2612.41251v1) (24 December 2026,
Theorems 2.1 and 3.1) give the optimal Euclidean support-radius orders for exponential
depth-two versus depth-three ReLU separation at sufficiently small fixed mean squared error
for globally 1-Lipschitz targets in `[0,1]`. The orders are `Θ(√d)` among product laws and
`Θ(d)` among uniform cubes. Their Table 1 cites this study. Our `Cd³` theorem for the uniform
ball is independent of that later work and makes no optimality claim. This project does
not formalize their results.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `RidgeDepthSeparation.lean`. The main theorems are `RidgeDepthSeparation.main`, of
type `RidgeDepthSeparation.Statement`, and `RidgeDepthSeparation.ridge_main`, of type
`RidgeDepthSeparation.RidgeStatement`; the definitions and the statements are in
`RidgeDepthSeparation/Statement.lean`.

## Formal scope

Networks, depth and width follow [arXiv:2608.23877v2](https://arxiv.org/abs/2608.23877v2). `uniformBall d R` is the uniform probability law
on the closed ball of radius `R` of `ℝ^d`. The squared error is the Bochner integral of `(N - f)²`;
the integrand is integrable for every network of depth two and for all square integrable ridge
functions (`integrable_network_error`, `integrable_ridge_error`).

`Statement`: for every `A` there is a `C` such that for every `d ≥ 2` some `1`-Lipschitz function from
`ℝ^d` to `[0, 1]`, computed by a ReLU network of depth three and width at most `C d³`, has squared error
at least `1 / 24`, under the uniform law on the ball of radius `C d³`, against every ReLU network of depth
two of width at most `A ^ d` (arbitrary real weights) and against every sum of at most `A ^ d` square
integrable ridge functions. The constant `C` depends on `A`.

`RidgeStatement`: the inequality of Theorem 3 of the note, for all `d ≥ 1`, all `m` and `r`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `RidgeDepthSeparation.main`, `RidgeDepthSeparation.statement_of_unit_ball`, `RidgeDepthSeparation.unit_ball_ridge_bound` |
| `cor:source` | `RidgeDepthSeparation.Statement.source_form` applied to `RidgeDepthSeparation.main` |
| `thm:ridge` | `RidgeDepthSeparation.ridge_main`, `RidgeDepthSeparation.ridge_uniform`, `RidgeDepthSeparation.ridge_polynomial`, `RidgeDepthSeparation.ridge_memLp` |
| `lem:parts` | `RidgeDepthSeparation.ballInt_pderiv_weight`, `RidgeDepthSeparation.ballInt_dop_weight`, `RidgeDepthSeparation.ballInt_rsq_pow_mul`, `RidgeDepthSeparation.exists_dop_rsq_pow` |
| `lem:rodrigues` | `RidgeDepthSeparation.ballInt_tOp_mul_of_ne`, `RidgeDepthSeparation.exists_ballInt_tOp`, `RidgeDepthSeparation.tOp_rsq_pow`, `RidgeDepthSeparation.natDegree_radPoly`, `RidgeDepthSeparation.ballInt_tOp_mul_ridge` |
| `lem:christoffel` | `RidgeDepthSeparation.exists_christoffel` |
| `lem:energy` | `RidgeDepthSeparation.energy_uniformBall`, `RidgeDepthSeparation.energy_bound` |
| `lem:network` | `RidgeDepthSeparation.exists_network`, `RidgeDepthSeparation.exists_depthThree` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the law, networks, depth and width | `RidgeDepthSeparation.uniformBall`, `RidgeDepthSeparation.relu`, `RidgeDepthSeparation.IsDepthTwo`, `RidgeDepthSeparation.IsDepthThree` |
| Section 2, `I`, `ρ`, `A(∂)`, `T_n A` | `RidgeDepthSeparation.ballInt`, `RidgeDepthSeparation.rsq`, `RidgeDepthSeparation.dop`, `RidgeDepthSeparation.tOp` |
| Section 2, symmetry of the pairing, `A(∂)` on ridge polynomials | `RidgeDepthSeparation.constantCoeff_dop_comm`, `RidgeDepthSeparation.dop_ridge` |
| Section 2, expansion in the `R_k` | `RidgeDepthSeparation.exists_radPoly_expansion` |
| Section 2, dimension of `Hom_m` | `RidgeDepthSeparation.HomPoly.finrank_eq` |
| Section 2, Borel profiles, density of polynomials | `RidgeDepthSeparation.exists_measurable_profile`, `RidgeDepthSeparation.exists_polynomial_profile` |
| Section 3, `|x|^d` is uniform on `[0, 1]` | `RidgeDepthSeparation.integral_radial_closedBall` |
| Section 3, the binomial coefficient | `RidgeDepthSeparation.sixteen_mul_pow_le_choose` |
| Section 3, dilation | `RidgeDepthSeparation.ridge_bound_scale`, `RidgeDepthSeparation.lipschitz_scale` |
| Section 3, networks of depth two as sums of ridge functions | `RidgeDepthSeparation.network_bound_of_ridge_bound` |

**Shared Lean code.** The shared code with the [Gaussian ridge study](../../gaussian-ridge-approximation/) uses the namespaces `GaussianRidge` and `RidgeDepthSeparation`. `Energy` includes the argument of `Oscillation`, starting with `integral_sin_sq_half`. `Density` includes `exists_measurable_profile` from `Profile`. Both longer modules continue with additional results.

Not claimed in Lean:

* comparisons with earlier and later work, and any statement about the literature;
* a support radius bounded by an absolute constant, or depths other than two and three;
* one constant `C` for all `A`;
* bounds on the weights of the network of depth three;
* ridge functions that are not square integrable.
