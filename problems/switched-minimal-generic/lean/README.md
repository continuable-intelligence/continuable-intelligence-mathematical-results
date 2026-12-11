# The minimal dimensions of a switched linear system for almost all switching times

This Lean project accompanies the note "The minimal dimensions of a switched linear system for almost all
switching times" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `SwitchedGeneric.lean`. The main theorem is `SwitchedGeneric.main`, of type
`SwitchedGeneric.Statement`; the definitions and the statement are in `SwitchedGeneric/Statement.lean`.

## Formal scope

`System n p q` is a switched linear system with `p` inputs, `q` outputs and `n k` states in mode `k`,
with one jump map from each mode to the next one. Mode `k` is active on `[s k, s (k+1))`, `SameIO` is
equality of the outputs on `[s 0, s (m+1))` for the zero initial value and all locally integrable
inputs. `IsMinimalProfile m s S d` says that some realization for the signal `s` has the dimensions
`d 0, ..., d m` and that no realization has a smaller total dimension. `Switched.uniformDim` is the
dimension kept by the reduction of Hossain and Trenn, `Switched.minDim` the minimal dimension given by a
formula. `AlmostAllSignals` means Lebesgue almost all vectors of positive dwell times and, for every
fixed initial and final time, Lebesgue almost all vectors of switching times between them.

`Statement`: for every system there are numbers `g k` that are the minimal dimensions for almost all
signals; either the dimensions `uniformDim` are minimal for almost all signals, or they are not minimal
for almost all signals.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `SwitchedGeneric.Statement`, `SwitchedGeneric.main`, `SwitchedGeneric.second_case_smaller`, `SwitchedGeneric.isMinimalProfile_iff`, `SwitchedGeneric.almostAllSignals_of_analytic` |
| `prop:analytic` | `SwitchedGeneric.exists_generic_isMinimalProfile`, `SwitchedGeneric.exists_generic_profile`, `SwitchedGeneric.isMinimalProfile_iff`, `SwitchedGeneric.Switched.minDim_congr` |
| `prop:cases` | `SwitchedGeneric.not_both`, `SwitchedGeneric.AlmostAllSignals.exists_signal`, `SwitchedGeneric.AlmostAllSignals.exists_signal_fixed`, `SwitchedGeneric.one_switch_first_case`, `SwitchedGeneric.example19_second_case`, `SwitchedGeneric.example19_exceptional`, `SwitchedGeneric.example19_generic`, `SwitchedGeneric.example19_smaller`, `SwitchedGeneric.example19_minDim_zero`, `SwitchedGeneric.example19_minDim_one`, `SwitchedGeneric.example19_minDim_two`, `SwitchedGeneric.example19_uniformDim_one` |
| `lem:zeros` | `SwitchedGeneric.volume_zeros_eq_zero` |
| `lem:adj` | `SwitchedGeneric.ker_eq_range`, `SwitchedGeneric.range_eq_ker` |
| `lem:families` | `SwitchedGeneric.AnMat.exists_compression`, `SwitchedGeneric.AnSub.finrank`, `SwitchedGeneric.AnSub.sup`, `SwitchedGeneric.AnSub.inf`, `SwitchedGeneric.AnSub.map`, `SwitchedGeneric.AnSub.comap`, `SwitchedGeneric.AnSub.reach`, `SwitchedGeneric.AnSub.unobs`, `SwitchedGeneric.Switched.exists_generic_minDim` |

Not claimed in Lean:

* a criterion for the first case in terms of the matrices without generic ranks, and any algorithm;
* nonzero initial values, switching signals that depend on the state;
* any statement about the literature.
