# Leaders that control a weighted Laplacian for all positive weights

This Lean project accompanies the note "Leaders that control a weighted Laplacian for all positive
weights" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `LaplacianSignedForts.lean`. The main theorems are `LaplacianSignedForts.main`, of
type `LaplacianSignedForts.Statement`, and `LaplacianSignedForts.gap_main`, of type
`LaplacianSignedForts.GapStatement`; the definitions and the statements are in
`LaplacianSignedForts/Statement.lean`.

## Formal scope

`weightedLaplacian G w` is the Laplacian of the finite simple graph `G` with weights `w` on the
unordered pairs (only the edges enter), `leaderInput S` the matrix with the unit columns of the
leaders, `Controllable` the Kalman rank condition, `ControlsAllWeights G S` controllability for all
weights that are positive on the edges, `IsSignedFort` the signed forts and `IsZeroForcing` the sets
from which the zero forcing process blackens every vertex. `Statement` is the criterion for all finite
graphs and all leader sets, without connectedness. `GapStatement` concerns the layer graphs with
`k + 1 ≥ 2` layers: they are connected, the least number of leaders for all weights is `3` and the zero
forcing number is `k + 3`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `LaplacianSignedForts.main` |
| `prop:zf` | `LaplacianSignedForts.IsZeroForcing.controlsAllWeights`, `LaplacianSignedForts.controlsAllWeights_iff_isZeroForcing`, `LaplacianSignedForts.controlsAllWeights_iff_oneSign` |
| `thm:gap` | `LaplacianSignedForts.gap_main`, `LaplacianSignedForts.octahedron` |
| `prop:ex` | `LaplacianSignedForts.path_four_not_controlsAllWeights`, `LaplacianSignedForts.crown_not_controlsAllWeights` |
| `lem:pbh` | `LaplacianSignedForts.controllable_iff` |
| `lem:suff` | `LaplacianSignedForts.isSignedFort_of_eigenvector` |
| `lem:anti` | `LaplacianSignedForts.exists_positive_solution` |
| `lem:nec` | `LaplacianSignedForts.exists_weights_of_isSignedFort` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the Laplacian, leaders, controllability | `LaplacianSignedForts.weightedLaplacian`, `LaplacianSignedForts.leaderInput`, `LaplacianSignedForts.Controllable`, `LaplacianSignedForts.ControlsAllWeights` |
| Section 1, the Laplacian as a sum over neighbours | `LaplacianSignedForts.weightedLaplacian_mulVec` |
| Section 1, signed forts and zero forcing | `LaplacianSignedForts.IsSignedFort`, `LaplacianSignedForts.IsZeroForcing`, `LaplacianSignedForts.isZeroForcing_iff_sequence` |
| Section 1, zero forcing sets meet forts | `LaplacianSignedForts.IsZeroForcing.exists_mem`, `LaplacianSignedForts.IsZeroForcing.exists_ne_zero`, `LaplacianSignedForts.isZeroForcing_iff` |
| Section 1, the class of one-sign matrices | `LaplacianSignedForts.IsOneSign` |
| Section 1, the graphs `H_k`, the octahedron | `LaplacianSignedForts.layerGraph`, `LaplacianSignedForts.layerGraph_one_adj` |
| Section 2, leaders that meet all signed forts | `LaplacianSignedForts.controllable_of_forall_signedFort` |
| Section 2, the flows, the weights and the eigenvector | `LaplacianSignedForts.channel`, `LaplacianSignedForts.outflow`, `LaplacianSignedForts.fortWeight`, `LaplacianSignedForts.fortWeight_pos`, `LaplacianSignedForts.fortWeight_mulVec` |
| Section 3, potentials in a forest | `LaplacianSignedForts.exists_potential` |
| Section 3, the first layer, two leaders, the bound `k + 3` | `LaplacianSignedForts.layer_meets_signedFort`, `LaplacianSignedForts.two_lt_card_of_controlsAllWeights`, `LaplacianSignedForts.IsZeroForcing.exists_first_force`, `LaplacianSignedForts.IsZeroForcing.le_card`, `LaplacianSignedForts.isZeroForcing_layer` |

## Outside the Lean project

### Cited from the literature
* Monshizadeh, Zhang and Camlibel ([arXiv:1403.4868](https://arxiv.org/abs/1403.4868)): zero forcing characterizes controllability for all symmetric matrices with
  a given graph and an arbitrary diagonal, Proposition 2(a), and their note that for the class of Proposition 2(c) "the converse
  does not hold in general"; the survey [arXiv:2610.09787v2](https://arxiv.org/abs/2610.09787v2), Section 4, on Laplacian dynamics; in the remark after Theorem 3.
* Goldberg and Berman ([arXiv:1307.2198](https://arxiv.org/abs/1307.2198)), zero forcing for sign patterns and its variant with branching, and Mousavi, Haeri
  and Mesbahi ([arXiv:1908.05732](https://arxiv.org/abs/1908.05732), Theorem 3); in the remark after Theorem 3.
* Goldberg and Berman, Theorem 7.1 (for trees the signed and the classical zero forcing number and the maximal nullity agree),
  the numbers `3` and `4` for the octahedron and the unbounded difference for hypercubes; sufficient conditions of Park et al.
  ([arXiv:2205.05275](https://arxiv.org/abs/2205.05275)); the conditions announced by Tsatsomeros and by Hartung, Reissig and Svaricek; in the remark after
  Theorem 3.

### Reading of the source
* That no source asking for Theorem 1 was found, that sufficiency in Theorem 1 is essentially in Goldberg and Berman and in
  Mousavi, Haeri and Mesbahi (Theorem 3), that only the abstracts of the papers of Tsatsomeros and of Hartung, Reissig and Svaricek were read, and that the search
  of 24 November 2026 found neither necessity for symmetric weighted Laplacians nor graphs with a bounded number of leaders and
  unbounded zero forcing number; in the remark after Theorem 3.
* That a figure of [arXiv:2209.07236](https://arxiv.org/abs/2209.07236) presents the graph of Proposition 4(b), without edges among the `a_i` and among the `b_j`, as
  strongly structurally controllable from one side for Laplacian dynamics; in the remark after Proposition 4.

### Argued in the note
* That the three vertices of the layer `0` control all weights of `H_k` follows at once from the results of Goldberg and
  Berman and of Mousavi, Haeri and Mesbahi, applied to the graphs `H_k` of the note (remark after Theorem 3); in the note it is
  part of Theorem 3, proved in Lean.
* That the numbers of Proposition 2(b) agree for trees follows from Theorem 7.1 of Goldberg and Berman, so this part is known
  (remark after Theorem 3).

### Scope
* The complexity of the criterion, directed graphs, and weights that are not symmetric are the next questions.
* The dimension of the controllable subspace is a further question.
