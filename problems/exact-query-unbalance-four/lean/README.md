# The exact quantum query complexity of EXACT with gap four

This Lean project accompanies the note "The exact quantum query complexity of EXACT^n_{k,k+4}" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ExactUnbalance.lean`. The main theorem is `ExactUnbalance.main`, of type
`ExactUnbalance.Statement`; the definitions and the statement are in `ExactUnbalance/Statement.lean`.

## Formal scope

This settles the case `l - k = 4` of Conjecture 1 of arXiv:1608.02374v2, for all `n`, `k`: the least number
of queries of an exact quantum algorithm for `EXACT^n_{k,k+4}` is `max {n - k, k + 4} - 1`. Both bounds are
proved; the lower bound is Theorem 5 of that paper.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ExactUnbalance.main`, `ExactUnbalance.upper`, `ExactUnbalance.lower_left`, `ExactUnbalance.lower_right` |
| `prop:realize` | `ExactUnbalance.computesExactly_of_solv`, `ExactUnbalance.exists_run`, `ExactUnbalance.exists_unitary` |
| `prop:step` | `ExactUnbalance.solv_step`, `ExactUnbalance.onestep`, `ExactUnbalance.level_identity`, `ExactUnbalance.pair_sum`, `ExactUnbalance.Mk_swap` |
| `lem:recursion` | `ExactUnbalance.R_succ`, `ExactUnbalance.U_succ`, `ExactUnbalance.U_zero` |
| `thm:base` | `ExactUnbalance.R_four`, `ExactUnbalance.R_six`, `ExactUnbalance.R_eight` |
| `lem:chain` | `ExactUnbalance.gam_bound`, `ExactUnbalance.gam_small`, `ExactUnbalance.envelope` |
| `prop:lower` | `ExactUnbalance.lower_bound`, `ExactUnbalance.alternating`, `ExactUnbalance.finalState_mem`, `ExactUnbalance.finalState_ne_zero` |
| Section 1, the model | `ExactUnbalance.phase`, `ExactUnbalance.finalState`, `ExactUnbalance.ComputesExactly`, `ExactUnbalance.weight`, `ExactUnbalance.exactFn`, `ExactUnbalance.Statement` |
| Section 2, solved kernels | `ExactUnbalance.Solv`, `ExactUnbalance.Solv.mono`, `ExactUnbalance.Solv.add`, `ExactUnbalance.Solv.congr`, `ExactUnbalance.Solv.smul`, `ExactUnbalance.Solv.fold`, `ExactUnbalance.IsGram` |
| Section 2, nested kernels and levels | `ExactUnbalance.Ker`, `ExactUnbalance.Level`, `ExactUnbalance.pre`, `ExactUnbalance.swap`, `ExactUnbalance.sA_erase` |
| Section 3, the states | `ExactUnbalance.R`, `ExactUnbalance.U`, `ExactUnbalance.next`, `ExactUnbalance.gam` |
| Section 3, the matrices | `ExactUnbalance.w4_0`, `ExactUnbalance.w4_1`, `ExactUnbalance.w6_0`, `ExactUnbalance.w6_1`, `ExactUnbalance.w6_2`, `ExactUnbalance.w8_0`, `ExactUnbalance.w8_1`, `ExactUnbalance.w8_2`, `ExactUnbalance.w8_3` |
| Section 3, the identities | `ExactUnbalance.start4`, `ExactUnbalance.start6`, `ExactUnbalance.start8`, `ExactUnbalance.link4_0`, `ExactUnbalance.link6_0`, `ExactUnbalance.link6_1`, `ExactUnbalance.link8_0`, `ExactUnbalance.link8_1`, `ExactUnbalance.link8_2` |
| Section 3, the final kernels | `ExactUnbalance.good4`, `ExactUnbalance.good6`, `ExactUnbalance.good8`, `ExactUnbalance.Ker_cross`, `ExactUnbalance.adm_sA` |
| Section 3, the infinite chain | `ExactUnbalance.R_chain`, `ExactUnbalance.U_chain`, `ExactUnbalance.U_even` |

In Lean the matrices of Section 3 are written as two rank-one terms with rational weights, as explained
in the note.

## Outside the Lean project

### Cited from the literature
* The question (remark of Section 1): the definition of `EXACT^n_{k,l}` and Conjecture 1 quoted from
  arXiv:1608.02374v2, the results of that paper for `d ∈ {2, 3}`, the lower bound for all `d` and the upper
  bound for `d ≥ 4`, the cases of Yao and Ye, and the nine certificates of the anonymous note
  (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)).
* The semidefinite characterization of exact query algorithms by Barnum, Saks and Szegedy (cited, not read; as quoted
  in Lemma 1 of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172))) (remark "sources" at the end).

### Reading of the source
* The record of the literature search of 24 November 2026 (remark of Section 1): no proof for an infinite family with
  `d ≥ 4` other than `k = 0`, `l = n` and `(1, n - 1)` was found.
* The identification of the properties `R` and `U` with the states of the subroutine and of the main routine
  of arXiv:1608.02374v2, of Lemma `lem:recursion` (a), (b) with its Lemma 4 for `d = 4` and its Lemma 5, of
  the padding with its Lemma 3, and of `prop:lower` with its Theorem 5 (remark "sources").

### Argued in the note
* The case `l = n` of Conjecture 1 from the case `k = 0` of Yao and Ye, by taking complements of the input (remark of
  Section 1).

### Scope
* The gap `d = 5` is settled by the companion note "The exact quantum query complexity of EXACT^n_{k,k+5}", proved in its own Lean project in the same release (11 December 2026); the remaining frontier for the general family is `d ≥ 9`.
