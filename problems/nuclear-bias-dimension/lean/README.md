# The nuclear norm conjecture for gradient flow holds exactly up to size two

This Lean project accompanies the note "The nuclear norm conjecture for gradient flow holds exactly up to size
two" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `NuclearBiasDimension.lean`. The main theorem is `NuclearBiasDimension.main`; the definitions
are in `NuclearBiasDimension/Defs.lean` and the statement is in `NuclearBiasDimension/Statement.lean`.

## Formal scope

`observe` (the measurements), `force` (`M(X)`), `IsFlow` (solutions on `[0, ∞)`, entry by entry), `nuclearNorm`
(the trace of the square root of `Zᵀ Z`) and `NuclearConjecture n` are defined there.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `NuclearBiasDimension.main`, `NuclearBiasDimension.main_isLeast` |
| `prop:example` | `NuclearBiasDimension.Example3.observe_E`, `NuclearBiasDimension.Example3.observe_Z`, `NuclearBiasDimension.Example3.posSemidef_E`, `NuclearBiasDimension.Example3.posSemidef_Z`, `NuclearBiasDimension.Example3.trace_E`, `NuclearBiasDimension.Example3.trace_Z`, `NuclearBiasDimension.Example3.flows_converge`, `NuclearBiasDimension.isClosed_posSemidef` |
| `lem:flow` | `NuclearBiasDimension.flow_exists`, `NuclearBiasDimension.flow_unique`, `NuclearBiasDimension.flow_root`, `NuclearBiasDimension.IsFlow.posSemidef`, `NuclearBiasDimension.IsRoot.loss_antitoneOn`, `NuclearBiasDimension.IsRoot.normSq_le` |
| `thm:phase` | `NuclearBiasDimension.first_phase` |
| `lem:stable` | `NuclearBiasDimension.stable_rank_one` |
| `lem:easy` | `NuclearBiasDimension.BiasData.of_zero`, `NuclearBiasDimension.BiasData.of_line` |
| `thm:planar` | `NuclearBiasDimension.PlanarFlow.converges` |
| `lem:key` | `NuclearBiasDimension.PlanarFlow.vel_nonneg` |
| `lem:semi` | `NuclearBiasDimension.PlaneData.semi_limit`, `NuclearBiasDimension.PlaneData.above`, `NuclearBiasDimension.PlaneData.trace_le` |
| `lem:indef` | `NuclearBiasDimension.PlaneData.exists_isotropic`, `NuclearBiasDimension.Isotropic.limit`, `NuclearBiasDimension.Isotropic.exists_end` |
| `lem:critical` | `NuclearBiasDimension.Example3.critical`, `NuclearBiasDimension.Example3.force_apply` |
| `lem:attract` | `NuclearBiasDimension.Example3.E_attracts`, `NuclearBiasDimension.isClosed_posSemidef`, `NuclearBiasDimension.IsFlow.posSemidef` |
| `lem:succ` | `NuclearBiasDimension.conjecture_of_succ` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the nuclear norm of feasible matrices | `NuclearBiasDimension.nuclearNorm_eq_trace`, `NuclearBiasDimension.nuclearNorm_eq_sum` |
| Section 2, leading vectors and trajectories from the origin | `NuclearBiasDimension.TopEig`, `NuclearBiasDimension.VecTraj`, `NuclearBiasDimension.Leaves`, `NuclearBiasDimension.TopEig.exists_leaves`, `NuclearBiasDimension.Leaves.rank_one`, `NuclearBiasDimension.first_phase_reaches` |
| Section 3, the planar system | `NuclearBiasDimension.PlanarFlow`, `NuclearBiasDimension.PlanarFlow.exists_switch`, `NuclearBiasDimension.PlanarFlow.not_region`, `NuclearBiasDimension.PlanarFlow.exists_lower` |
| Section 3, the case of two feasible matrices | `NuclearBiasDimension.PlaneData`, `NuclearBiasDimension.PlaneData.exists_topEig`, `NuclearBiasDimension.PlaneData.qf_pos_of_isotropic`, `NuclearBiasDimension.top_sign`, `NuclearBiasDimension.semi_bound`, `NuclearBiasDimension.PlaneData.stable`, `NuclearBiasDimension.BiasData.eq_of_stable_ultrafilter`, `NuclearBiasDimension.conjecture_two` |
| Section 4, the example and all sizes | `NuclearBiasDimension.Example3.topEig`, `NuclearBiasDimension.Example3.traj_tendsto`, `NuclearBiasDimension.Example3.reaches`, `NuclearBiasDimension.Example3.half_feasible`, `NuclearBiasDimension.BlockFlow.converges`, `NuclearBiasDimension.Example3.not_conjecture`, `NuclearBiasDimension.not_conjecture_of_ge` |

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark of Section 1: the proof of the conjecture by Gunasekar et al. for commuting `A_i` and
  `X_init = I`; the counterexample of size four of Li, Luo and Lyu, a matrix completion problem whose rank one stationary
  points have zero loss and none has the least nuclear norm; the partial results of Belabbas for positive semidefinite `A_i`
  under a condition on the spectrum of `∑ A_i`; the `2 × 2` example of Razin and Cohen.

### Reading of the source
* The remark of Section 1: the question for the least size is ours, and no source read by us asks it; Proposition 2 uses the
  idea of Li, Luo and Lyu for block diagonal matrices only and is not a matrix completion problem; for size two the result of
  Belabbas concerns two measurements of rank one (`g_12 = 0` in Theorem 7), and the passage to full rank `X_init` is not
  carried out there; the example of Razin and Cohen concerns nonsymmetric products `W_2 W_1`; Theorem 4 is a form of the
  results of Li, Luo and Lyu on the first phase of greedy low rank learning.

### Scope
* Matrix completion problems of size three, listed in "Further questions", are settled negatively for the universal question by
  the companion record `nuclear-bias-pairs`: its Theorem 3 says the matrix completion conjecture holds for all problems of size
  `n` if and only if `n ≤ 2`, and its Proposition 5 gives the explicit size-three counterexample `X_{12} = 3`, `X_{13} = 3`,
  `X_{23} = 1`. The finer classification of which masks satisfy the conjecture, including size-three masks with four entries,
  remains open there.
* Nonsymmetric factorisations are the next question, stated in "Further questions".
