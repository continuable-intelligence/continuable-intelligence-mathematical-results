# One quadratic form against m quadratic pieces for switched linear systems

This Lean project accompanies the note "One quadratic form against m quadratic pieces for switched linear
systems" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SwitchedLyapunovRatio.lean`. The main theorems are `SwitchedLyapunovRatio.ratio_main`,
`SwitchedLyapunovRatio.dwell_main` and `SwitchedLyapunovRatio.stable_main`; the definitions and the statements
are in `SwitchedLyapunovRatio/Statement.lean`.

## Formal scope

`Transition A t Φ` (products of matrices `exp (s • A i)` with durations that add up to `t`), `maxQuad`,
`HasMaxQuad` (certificates with `m` positive definite pieces), `HasQuad`, `HasDwellQuad` and `ExpBounded` are
defined in `Statement.lean`. The norm in `ExpBounded` is the supremum norm; the constant is arbitrary. `Dwell` in the names refers to the length
of a time span under arbitrary switching, not to a dwell time of switching signals.

| Note | Lean declarations |
| --- | --- |
| `thm:ratio` | `SwitchedLyapunovRatio.ratio_main` |
| `thm:dwell` | `SwitchedLyapunovRatio.dwell_main` |
| `thm:stable` | `SwitchedLyapunovRatio.stable_main` |
| `cor:three` | `SwitchedLyapunovRatio.ratio_dim_three` |
| `lem:sum` | `SwitchedLyapunovRatio.HasMaxQuad.hasQuad` |
| `lem:det` | `SwitchedLyapunovRatio.quad_le_of_det_max` |
| `lem:john` | `SwitchedLyapunovRatio.ExpBounded.hasQuad`, `SwitchedLyapunovRatio.HasMaxQuad.expBounded` |
| `lem:exp` | `SwitchedLyapunovRatio.IsChain.exp_chainComb`, `SwitchedLyapunovRatio.IsChain.tendsto_exp_mode`, `SwitchedLyapunovRatio.op_isChain` |
| `lem:system` | `SwitchedLyapunovRatio.system_hasMaxQuad` |
| `lem:reach` | `SwitchedLyapunovRatio.exists_word`, `SwitchedLyapunovRatio.op_word_single` |
| `lem:key` | `SwitchedLyapunovRatio.exists_system` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 2, products of transitions | `SwitchedLyapunovRatio.Transition.comp`, `SwitchedLyapunovRatio.smul_congr_mem_hull`, `SwitchedLyapunovRatio.trace_le_of_det_le`, `SwitchedLyapunovRatio.quad_le_trace` |
| Section 3, the operators and the pieces | `SwitchedLyapunovRatio.op`, `SwitchedLyapunovRatio.piece`, `SwitchedLyapunovRatio.quad_piece_op_le`, `SwitchedLyapunovRatio.maxQuad_exp_mode_le` |
| Section 3, limits of transitions, signs | `SwitchedLyapunovRatio.isLimit_op`, `SwitchedLyapunovRatio.isLimit_top`, `SwitchedLyapunovRatio.isLimit_of_mem_words`, `SwitchedLyapunovRatio.exists_limit_sign`, `SwitchedLyapunovRatio.exists_signs`, `SwitchedLyapunovRatio.quad_add_le` |

Not claimed in Lean:

* the remark of the note, and any statement about the literature;
* measurable switching signals.
