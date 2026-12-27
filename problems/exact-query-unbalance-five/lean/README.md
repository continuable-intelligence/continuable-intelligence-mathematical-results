# The exact quantum query complexity of EXACT with gap five

This Lean project accompanies the note "The exact quantum query complexity of EXACT^n_{k,k+5}" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ExactUnbalanceFive.lean`. The main theorem is `ExactUnbalanceFive.main`, of type
`ExactUnbalanceFive.Statement`; the definitions and the statement are in
`ExactUnbalanceFive/Statement.lean`.

## Formal scope

This settles the case `l - k = 5` of Conjecture 1 of arXiv:1608.02374v2, for all `n`, `k`: the least
number of queries of an exact quantum algorithm for `EXACT^n_{k,k+5}` is `max {n - k, k + 5} - 1`.
Both bounds are proved; the lower bound is Theorem 5 of that paper, proved again for every gap `d`.

The recursion of the source (the subroutine step and the main step) and the lower bound are proved for
every gap `d`. The five base subroutines on 5, 7, 9, 11 and 13 variables are exact rational points
computed by a deterministic generator (an analytic centre in the face of the problem, rounding of the
free variables to multiples of 1/100, exact solution of the linear equations over the rationals); every
identity and every sign condition of these points is checked by the Lean kernel. The bases for `d = 5`
are computed exact points without a formula. The chain uses the envelope
`γ_m ≤ 2 / (m + 14)` from `m = 441` on, with explicit rational bounds below.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ExactUnbalanceFive.main`, `ExactUnbalanceFive.upper`, `ExactUnbalanceFive.lower_left`, `ExactUnbalanceFive.lower_right` |
| `prop:realize` | `ExactUnbalanceFive.computesExactly_of_solv`, `ExactUnbalanceFive.exists_run`, `ExactUnbalanceFive.exists_unitary` |
| `prop:step` | `ExactUnbalanceFive.solv_step`, `ExactUnbalanceFive.onestep`, `ExactUnbalanceFive.level_identity`, `ExactUnbalanceFive.Mk_swap` |
| `lem:recursion` | `ExactUnbalanceFive.R_succ`, `ExactUnbalanceFive.U_succ`, `ExactUnbalanceFive.U_zero`, `ExactUnbalanceFive.solv_factor` |
| `thm:base` | `ExactUnbalanceFive.R_5`, `ExactUnbalanceFive.R_7`, `ExactUnbalanceFive.R_9`, `ExactUnbalanceFive.R_11`, `ExactUnbalanceFive.R_13` |
| proof of `thm:base`, the end of a subroutine | `ExactUnbalanceFive.solv_end`, `ExactUnbalanceFive.Ker_cross`, `ExactUnbalanceFive.good_level`, `ExactUnbalanceFive.good_lt` |
| `lem:chain`, proof of `thm:main` | `ExactUnbalanceFive.gam_bound`, `ExactUnbalanceFive.gam_small`, `ExactUnbalanceFive.envelope`, `ExactUnbalanceFive.R_chain`, `ExactUnbalanceFive.U_chain`, `ExactUnbalanceFive.U_odd` |
| remark after `lem:chain`, the constant 14 is the least integer above 27/2 and the coefficient of `m^3` is a positive multiple of `8a - 108` | `ExactUnbalanceFive.envNum`, `ExactUnbalanceFive.envelope_numerator`, `ExactUnbalanceFive.envelope_denominator_pos`, `ExactUnbalanceFive.envNum_natDegree`, `ExactUnbalanceFive.envNum_coeff_three`, `ExactUnbalanceFive.envelope_constant` |
| remark "the data" after `thm:base`, every denominator of the base data has at most 117 digits, and a weight of step 5 on 13 variables has 117; the deterministic generator is a description of the method | `ExactUnbalanceFive.base_den_max`, `ExactUnbalanceFive.w13_5_den_attained`, `ExactUnbalanceFive.baseSteps`, `ExactUnbalanceFive.StepBelow`, `ExactUnbalanceFive.RatBelow`, `ExactUnbalanceFive.PolyBelow`, `ExactUnbalanceFive.below_of_stepOk`, `ExactUnbalanceFive.attained_of_stepAny` |
| `prop:lower` | `ExactUnbalanceFive.lower_bound`, `ExactUnbalanceFive.alternating`, `ExactUnbalanceFive.finalState_mem` |
| Section 1, the model | `ExactUnbalanceFive.phase`, `ExactUnbalanceFive.finalState`, `ExactUnbalanceFive.ComputesExactly`, `ExactUnbalanceFive.weight`, `ExactUnbalanceFive.exactFn`, `ExactUnbalanceFive.Statement` |
| checks | `ExactUnbalanceFive.equality_five`, `ExactUnbalanceFive.case_twelve`, `ExactUnbalanceFive.statement_witness` |

## Outside the Lean project

### Cited from the literature
* The question (remark of Section 1): the definition of `EXACT^n_{k,l}` and Conjecture 1 quoted from
  arXiv:1608.02374v2, the results of that paper for `d ∈ {2, 3}`, the lower bound for all `d` and the upper
  bound for `d ≥ 4`, the cases of Yao and Ye, and the nine certificates of the anonymous Zenodo
  dataset *Rational certificates for the exact quantum query complexity of nine open cases of
  EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)* (anonymous creator, version 1.0.0, 20 October
  2026, [DOI 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)).
* Conjecture 1 for `d = 4` and all `n`, `k`: our earlier work [SO] ("The exact quantum query complexity of
  EXACT^n_{k,k+4}"), proved in its own Lean project (remark of Section 1).
* The semidefinite characterization of exact query algorithms by Barnum, Saks and Szegedy (cited, not read; as quoted
  in Lemma 1 of the same anonymous Zenodo dataset; version 1.0.0, 20 October 2026,
  [DOI 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)) (remark "sources" at the end).

### Reading of the source
* The record of the literature search of 26 November 2026 (remark of Section 1): no proof for an infinite family with
  `d = 5` other than `k = 0` and `l = n` was found.
* The identification of the properties `R` and `U` with the states of the subroutine and of the main routine
  of arXiv:1608.02374v2, of Lemma `lem:recursion` (a), (b) with its Lemmas 4 and 5, of the padding with its
  Lemma 3, and of `prop:lower` with its Theorem 5 (remark "sources").

### Argued in the note
* The case `l = n` of Conjecture 1 from the case `k = 0` of Yao and Ye, by taking complements of the input (remark of
  Section 1).

### Scope
* The gap `d = 6` is settled by the companion note "The exact quantum query complexity of EXACT^n_{k,k+6}", proved in its own Lean project in the same release (11 December 2026); the remaining frontier for the general family is `d ≥ 9`.
* A formula for the base points as functions of `m` and `d`, which with a bound for the chain of each `d`
  would give every odd `d`, is the next question (remark "the data").
