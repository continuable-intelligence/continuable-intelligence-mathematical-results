# kuramoto-four-cluster-saddle

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `KuramotoFourCluster.lean`. The main theorem is `KuramotoFourCluster.main`, of type
`KuramotoFourCluster.Statement`; the definitions and the statement are in `KuramotoFourCluster/Statement.lean`.

## Formal scope

We formulated `Statement` to describe the algebraic part of the exactly clustered case in [Lepsveridze and Zhang, Remark 1](https://arxiv.org/abs/2608.20010). It contains no differential equation or assertion about measure. The comment in `Statement.lean` describes the question as it stood in that paper.

Two preprints submitted on 16 December 2026 address the dynamics. [Huang’s Proposition 11.1](https://arxiv.org/abs/2612.29420v1) proves that on any connected graph the union of the basins of nonsynchronous square equilibria has Lebesgue measure zero. Huang’s Theorem 1.1 and [O’Keeffe’s Theorem 1](https://arxiv.org/abs/2612.25900v1) independently give the sharp static and dynamical threshold `μ₀ = 0.69290770636958636…`. These are external results.

For every graph `G` on `Fin n` and every partition `B : Fin n → ZMod 4` whose quarter-turn configuration
`θ_v = π B(v) / 2` satisfies the source's conditions of order one (`IsEquilibrium`) and two
(`IsSecondOrder`), with `m = pairCount G B 0 1` and `A = s₂ - s₀`, `C = s₁ - s₃`, `D = s₀ + s₂ - s₁ - s₃`:

1. there are no edges between opposite clusters, the four numbers of edges between consecutive clusters are
   equal to `m` (Lemma 2 of the note, by the argument of the proof of Lemma 11 of [arXiv:2608.20010](https://arxiv.org/abs/2608.20010)), and `energy G (rigid B s) = 4m + 4m sin(A/2) sin(C/2) sin(D/2)` for all `s`;
2. `energy G (rigid B s) - 4m - (m/2) A C D = O(‖s‖⁴)` as `s → 0`;
3. `A`, `C`, `D` are linearly independent and vanish on `(1, 1, 1, 1)`;
4. in every three-dimensional real inner product space, for three linearly independent linear forms, every
   critical point `u` of `p = l₀ l₁ l₂` on the unit sphere with `p(u) ≥ 0` has a unit tangent direction with
   negative second derivative of `p` along the great circle, and the critical points of `p` form a finite set
   of isolated points (Definition 1.1 of [arXiv:2511.23268v2](https://arxiv.org/abs/2511.23268v2), second bullet, and tameness).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `KuramotoFourCluster.Statement`, `KuramotoFourCluster.main`, `KuramotoFourCluster.rigid_clause`, `KuramotoFourCluster.taylor_clause`, `KuramotoFourCluster.forms_clause`, `KuramotoFourCluster.sphere_clause` |
| `lem:structure` | `KuramotoFourCluster.rigid_clause`, `KuramotoFourCluster.sum_adj_fiber`, `KuramotoFourCluster.second_order_test`, `KuramotoFourCluster.equilibrium_balance`, `KuramotoFourCluster.pairCount_symm` |
| `lem:sin` | `KuramotoFourCluster.sum_sin_four_of_sum_zero`, `KuramotoFourCluster.sum_cube_four_of_sum_zero` |
| `prop:sphere` | `KuramotoFourCluster.sphere_clause`, `KuramotoFourCluster.weakly_strict`, `KuramotoFourCluster.zero_case`, `KuramotoFourCluster.pairs_zero`, `KuramotoFourCluster.crit_inj`, `KuramotoFourCluster.amgm_step`, `KuramotoFourCluster.sphereCrit_finite`, `KuramotoFourCluster.isolated_of_finite` |

| Clause | Lean declarations |
| --- | --- |
| `Statement` | `KuramotoFourCluster.main` |
| clause 1 | `KuramotoFourCluster.rigid_clause`, `KuramotoFourCluster.energy_rigid_eq`, `KuramotoFourCluster.sum_adj_fiber`, `KuramotoFourCluster.second_order_test`, `KuramotoFourCluster.equilibrium_balance`, `KuramotoFourCluster.pairCount_symm`, `KuramotoFourCluster.sum_sin_four_of_sum_zero` |
| clause 2 | `KuramotoFourCluster.taylor_clause`, `KuramotoFourCluster.sin_sub_self_le`, `KuramotoFourCluster.prod_sin_sub_le` |
| clause 3 | `KuramotoFourCluster.forms_clause` |
| clause 4 | `KuramotoFourCluster.sphere_clause`, `KuramotoFourCluster.weakly_strict`, `KuramotoFourCluster.zero_case`, `KuramotoFourCluster.pairs_zero`, `KuramotoFourCluster.sphereCrit_finite`, `KuramotoFourCluster.crit_inj`, `KuramotoFourCluster.amgm_step`, `KuramotoFourCluster.isolated_of_finite` |
| derivatives along great circles | `KuramotoFourCluster.deriv_alongCircle_zero`, `KuramotoFourCluster.deriv_deriv_alongCircle_zero`, `KuramotoFourCluster.dP_eq_of_crit` |
| `Σ d_j³ = −3ACD` for `d_j = s_{j+1} − s_j` (cubic identity) | `KuramotoFourCluster.sum_cube_four_of_sum_zero` |
| checks | `KuramotoFourCluster.const_rigid`, `KuramotoFourCluster.cycle_isEquilibrium`, `KuramotoFourCluster.cycle_isSecondOrder`, `KuramotoFourCluster.cycle_pairCount`, `KuramotoFourCluster.cycle_escape`, `KuramotoFourCluster.main_witness` |

## Outside this Lean project

* The weakly strict saddle condition for the energy on the full torus, the centre-manifold reduction, invariance of the rigid torus, any measure estimate and the dynamical theorem. For `m > 0` the direction of common rotation on the full torus is a critical point of the leading term on the sphere, with value and Morse index zero.
* The Hessian at the square is a direct sum of the within-cluster graph Laplacians. For `m > 0` and minimum degree at least `(3/4 − η)n` with `η < 1/28`, its kernel has dimension four. Indeed all clusters are nonempty, so the absence of opposite edges bounds each cluster size by `C = (1/4 + η)n − 1`. If a cluster were disconnected, a vertex in its smallest component would have degree at most `C/2 − 1 + 2C < (3/4 − η)n`.
* The exact count of fourteen critical points of `p` in Appendix D of [arXiv:2612.02130](https://arxiv.org/abs/2612.02130). Our Lean theorem proves finiteness and isolation.
* Theorem 1 of [arXiv:2608.20010](https://arxiv.org/abs/2608.20010) and Theorems 1.3, 1.5, 1.6 of [arXiv:2511.23268v2](https://arxiv.org/abs/2511.23268v2).
* The preprints submitted on 16 December 2026 by T.-C. Huang ([arXiv:2612.29420v1](https://arxiv.org/abs/2612.29420v1), Theorem 1.1 and Proposition 11.1) and K. P. O’Keeffe ([arXiv:2612.25900v1](https://arxiv.org/abs/2612.25900v1), Theorem 1). For `n ≥ 2`, minimum degree `δ ≥ μ₀(n − 1)` ensures that every local minimum is synchronous and almost every initial phase vector leads to synchrony. Huang’s Proposition 11.1 proves the null-basin result for nonsynchronous squares on every connected graph. He proves the threshold theorem even for `(δ + 1)/n ≥ μ₀`. His [external Lean formalization](https://github.com/tch-netizen/kuramoto-critical-connectivity) takes the Łojasiewicz gradient inequality and the Kurdyka–Mostowski–Parusiński limiting-secant theorem as hypotheses for the dynamical theorem (§15.1).
* The extension in the note from Huang’s connected-graph result to our orbit when `m₀₁ > 0`. The restriction to a connected component containing a `B₀`–`B₁` edge is still a nonsynchronous square, and Fubini’s theorem applies.
* The earlier bound `δ ≥ 0.717n − 1` in [O’Keeffe, Theorem 1](https://arxiv.org/abs/2612.02130v1), conditional on the certificates of Theorems 2 and 3 of [arXiv:2611.40684v1](https://arxiv.org/abs/2611.40684v1). These external results are not checked by this Lean project.

## Reading of the source

* The identity of clause 1 (written with `x = (A/2, -C/2, -D/2)`), the cubic of clause 2 and the critical points of `p`
  behind clause 4 (six axis points, one point in each octant, for every positive definite metric) appear in Sec. III and
  Appendix D of [arXiv:2612.02130](https://arxiv.org/abs/2612.02130), posted on 1 December 2026; the Lean proof dates from 26 November 2026, and the two were
  obtained independently (remark "sources").
  The preprints submitted on 16 December 2026 by [Huang](https://arxiv.org/abs/2612.29420v1) and [O’Keeffe](https://arxiv.org/abs/2612.25900v1) analyse square states and their cubic variations. Huang gives the connected-graph null-basin result, and the sharp threshold in both papers supersedes the earlier sufficient degree bound.
