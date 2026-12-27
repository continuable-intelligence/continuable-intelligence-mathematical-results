# The nuclear norm conjecture for gradient flow: number of measurements and matrix completion

This Lean project accompanies the note "The nuclear norm conjecture for gradient flow: number of measurements
and matrix completion" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `NuclearBiasPairs.lean`. The main theorems are `NuclearBiasPairs.independent_main`,
`NuclearBiasPairs.measurement_main` and `NuclearBiasPairs.completion_main`; the definitions are in
`NuclearBiasPairs/Defs.lean` and `NuclearBiasPairs/Statement.lean`.

## Formal scope

`observe`, `force`, `IsFlow`, `nuclearNorm`, `ConjectureAt`, `NuclearConjectureFor`, `NuclearConjectureIndep`,
`entryMatrix` and `CompletionConjecture` are defined there. A counterexample with its data is `Counter`.

| Note | Lean declarations |
| --- | --- |
| `thm:indep` | `NuclearBiasPairs.independent_main` |
| `thm:meas` | `NuclearBiasPairs.measurement_main` |
| `thm:compl` | `NuclearBiasPairs.completion_main` |
| `prop:two` | `NuclearBiasPairs.ExampleTwo.observe_E`, `NuclearBiasPairs.ExampleTwo.observe_Z`, `NuclearBiasPairs.ExampleTwo.posSemidef_E`, `NuclearBiasPairs.ExampleTwo.posSemidef_Z`, `NuclearBiasPairs.ExampleTwo.trace_lt`, `NuclearBiasPairs.ExampleTwo.not_conjecture` |
| `prop:compl` | `NuclearBiasPairs.Completion3.observe_E`, `NuclearBiasPairs.Completion3.observe_Z`, `NuclearBiasPairs.Completion3.posSemidef_E`, `NuclearBiasPairs.Completion3.posSemidef_Z`, `NuclearBiasPairs.Completion3.trace_lt`, `NuclearBiasPairs.Completion3.not_conjecture` |
| `lem:tool` | `NuclearBiasPairs.exists_counter`, `NuclearBiasPairs.Counter.not_indep`, `NuclearBiasPairs.not_conjectureAt` |
| `lem:attr` | `NuclearBiasPairs.attracts_rank_one` |
| `lem:region` | `NuclearBiasPairs.ExampleTwo.Plane.region` |
| `lem:symm` | `NuclearBiasPairs.Completion3.vfield_symm`, `NuclearBiasPairs.Completion3.bounds`, `NuclearBiasPairs.Completion3.system_bound` |
| `lem:add` | `NuclearBiasPairs.Counter.snoc`, `NuclearBiasPairs.Counter.emb`, `NuclearBiasPairs.Counter.emb_diag` |
| `lem:span` | `NuclearBiasPairs.one_mem_span` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, trajectories and the first phase | `NuclearBiasPairs.TopEig`, `NuclearBiasPairs.VecTraj`, `NuclearBiasPairs.first_phase`, `NuclearBiasPairs.first_phase_reaches` |
| Section 3, the region and the limit | `NuclearBiasPairs.ExampleTwo.topEig`, `NuclearBiasPairs.ExampleTwo.attracts`, `NuclearBiasPairs.ExampleTwo.traj_tendsto`, `NuclearBiasPairs.pos_of_deriv_ge`, `NuclearBiasPairs.flow_conj_perm` |
| Section 4, the symmetric vectors and the limit | `NuclearBiasPairs.Completion3.topEig`, `NuclearBiasPairs.Completion3.cases_P`, `NuclearBiasPairs.Completion3.traj_tendsto` |
| Section 5, the induction | `NuclearBiasPairs.hasCounter`, `NuclearBiasPairs.Counter.add_column`, `NuclearBiasPairs.blockCounter_two`, `NuclearBiasPairs.blockCounter_three`, `NuclearBiasPairs.not_for`, `NuclearBiasPairs.not_completion`, `NuclearBiasPairs.BiasData.of_line`, `NuclearBiasPairs.BiasData.of_one_mem`, `NuclearBiasPairs.conjecture_two` |

## Outside the Lean project

### Cited from the literature
* The results quoted in the remark of Section 1: the proof of the conjecture by Gunasekar et al. for commuting `A_i` and
  `X_init = I`, and their grid search over `3 × 3` completion problems with four observed entries; the counterexample of
  size four of Li, Luo and Lyu, and their loss, in which an off-diagonal observation counts twice; the study of completion by
  nonsymmetric factorisations of Bai, Zhao and Zhang.
* Our earlier work [SO] ("The nuclear norm conjecture for gradient flow holds exactly up to size two"), proved in its own
  Lean project: the conjecture is true for all measurements of size at most two and false for some measurements of every size
  at least three, quoted in the remark of Section 1. The modules of that project used here (the first phase theorem, the case
  of multiples of one matrix, size two) are contained in this Lean project and listed in the tables above.

### Reading of the source
* The record in the remark of Section 1 that the statements are formulated here and that no source read by us asks them.

### Scope
* Which masks of matrix completion satisfy the conjecture, in particular the masks of size three with four entries, is the
  next question, stated in "Further questions". The universal size question is settled in the companion
  record `nuclear-bias-dimension`.

### Argued in the note
* The remark of Section 1: Theorem 2 is contained in Theorem 1 except for dependent families.
* The remark of Section 1: with the loss of Li, Luo and Lyu, in which an off-diagonal observation counts twice, the positive
  half of Theorem 3 and Proposition 5 hold, by a change of the weights of the measurements or of the time scale.
