# Minimal realizations of a switched linear system with a known switching signal

This Lean project accompanies the note "Minimal realizations of a switched linear system with a known
switching signal" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SwitchedMinimal.lean`. The main theorems are `SwitchedMinimal.main`, of type
`SwitchedMinimal.Statement`, and `SwitchedMinimal.uniform_main`, of type
`SwitchedMinimal.UniformStatement`; the definitions and the statements are in
`SwitchedMinimal/Statement.lean`.

## Formal scope

`System n p q` is a switched linear system with `p` inputs, `q` outputs and `n k` states in mode `k`,
with one jump map from each mode to the next one; matrices are continuous linear maps of
coordinate spaces. Mode `k` is active on `[s k, s (k+1))`. `Switched.flow` and `Switched.output` are the
solution and output formulas (6) and (7) of Hossain and Trenn, `SameIO` is equality of the outputs on
`[s 0, s (m+1))` for the zero initial value and all locally integrable inputs. `Switched.reachable` and
`Switched.unobservable` are (8) and (9), `Switched.extendedReach` and `Switched.restrictedUnobs` are
(11) and (12) of that paper.

`Statement`: for one signal, `Switched.minDim` is in every mode a lower bound for the dimension of every
realization, one realization attains it in all modes, and every realization of the smallest total
dimension has these dimensions. The reduced system may depend on the signal. `UniformStatement`: if one
system realizes the behaviour for all dwell times in an open box, its dimension in mode `k` is at least
`Switched.uniformDim`, and one system attains these numbers and has the behaviour for all signals.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `SwitchedMinimal.main`, `SwitchedMinimal.Switched.exists_realization` |
| `thm:uniform` | `SwitchedMinimal.uniform_main`, `SwitchedMinimal.Switched.uniformDim_le`, `SwitchedMinimal.Switched.exists_uniform_realization` |
| `prop:special` | `SwitchedMinimal.Switched.minDim_le_uniformDim`, `SwitchedMinimal.Switched.minDim_le_finrank`, `SwitchedMinimal.Switched.minDim_first`, `SwitchedMinimal.Switched.minDim_last`, `SwitchedMinimal.Switched.minDim_single`, `SwitchedMinimal.Switched.minDim_of_input_zero`, `SwitchedMinimal.Switched.minDim_of_output_zero` |
| `prop:one` | `SwitchedMinimal.Switched.minDim_one_switch` |
| `prop:example` | `SwitchedMinimal.example19_minDim_zero`, `SwitchedMinimal.example19_minDim_one`, `SwitchedMinimal.example19_minDim_two`, `SwitchedMinimal.example19_uniformDim_one`, `SwitchedMinimal.example19_minDim_lt_uniformDim`, `SwitchedMinimal.example19_not_minimal` |
| `lem:orbit` | `SwitchedMinimal.exp_mem_rel`, `SwitchedMinimal.integral_mem_rel`, `SwitchedMinimal.pow_mem_of_exp_mem`, `SwitchedMinimal.reach_le_of_integral_mem` |
| `lem:zero` | `SwitchedMinimal.Switched.zero_output`, `SwitchedMinimal.Switched.entrySpace_le` |
| `lem:count` | `SwitchedMinimal.finrank_count` |
| `lem:lower` | `SwitchedMinimal.Switched.minDim_le` |
| `lem:block` | `SwitchedMinimal.exists_block` |
| `lem:box` | `SwitchedMinimal.Switched.extendedReach_le_of_zero`, `SwitchedMinimal.Switched.mem_restrictedUnobs`, `SwitchedMinimal.Switched.extendedReach_le_restrictedUnobs` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, systems, solutions, realizations | `SwitchedMinimal.Switched`, `SwitchedMinimal.System`, `SwitchedMinimal.Switched.flow`, `SwitchedMinimal.Switched.entry`, `SwitchedMinimal.Switched.output`, `SwitchedMinimal.SameIO` |
| Section 1, invariant hull and core | `SwitchedMinimal.reach`, `SwitchedMinimal.unobs`, `SwitchedMinimal.isLeast_reach`, `SwitchedMinimal.isGreatest_unobs` |
| Section 1, the spaces | `SwitchedMinimal.Switched.localReach`, `SwitchedMinimal.Switched.localUnobs`, `SwitchedMinimal.Switched.reachable`, `SwitchedMinimal.Switched.unobservable`, `SwitchedMinimal.Switched.entrySpace`, `SwitchedMinimal.Switched.exitSpace`, `SwitchedMinimal.Switched.extReach`, `SwitchedMinimal.Switched.silent`, `SwitchedMinimal.Switched.extendedReach`, `SwitchedMinimal.Switched.restrictedUnobs` |
| Section 1, the numbers | `SwitchedMinimal.Switched.minDim`, `SwitchedMinimal.Switched.correction`, `SwitchedMinimal.Switched.uniformDim` |
| Section 1, the second formula of (2) | `SwitchedMinimal.Switched.mem_unobservable` |
| Section 1, Example 19 | `SwitchedMinimal.example19`, `SwitchedMinimal.exp_rotationGen` |
| Section 2, the difference system and its projections | `SwitchedMinimal.Switched.diff`, `SwitchedMinimal.Switched.diff_output`, `SwitchedMinimal.Switched.diff_flow`, `SwitchedMinimal.Switched.map_fst_localReach`, `SwitchedMinimal.Switched.map_snd_localReach`, `SwitchedMinimal.Switched.map_fst_entrySpace`, `SwitchedMinimal.Switched.map_fst_extReach`, `SwitchedMinimal.Switched.map_fst_extendedReach`, `SwitchedMinimal.Switched.mem_localUnobs_iff`, `SwitchedMinimal.Switched.mem_exitSpace_iff`, `SwitchedMinimal.Switched.mem_restrictedUnobs_iff` |
| Sections 3 and 4, linear algebra | `SwitchedMinimal.exists_coords`, `SwitchedMinimal.exists_factor`, `SwitchedMinimal.exists_split`, `SwitchedMinimal.Switched.minDim_le_of_diff` |
| Section 5, the reduction | `SwitchedMinimal.Switched.extendedReach_invariant`, `SwitchedMinimal.Switched.restrictedUnobs_invariant`, `SwitchedMinimal.Switched.sameIO_of_rel` |
| satisfiability of the hypotheses | `SwitchedMinimal.statement_witness`, `SwitchedMinimal.uniform_witness` |

Not claimed in Lean:

* uniqueness of a minimal realization up to a change of coordinates, and any algorithm or complexity;
* that the sets of reachable states equal the spaces (8) (only the inclusion that is used is proved);
* nonzero initial values, switching signals that depend on the state;
* the remarks of the note, and any statement about the literature.
