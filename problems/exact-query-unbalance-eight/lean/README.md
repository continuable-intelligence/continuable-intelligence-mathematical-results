# The exact quantum query complexity of EXACT with gap eight

This Lean project accompanies the note "The exact quantum query complexity of EXACT^n_{k,k+8}" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ExactUnbalanceEight.lean`. The main theorem is `ExactUnbalanceEight.main`, of type
`ExactUnbalanceEight.Statement`; the definitions and the statement are in
`ExactUnbalanceEight/Statement.lean`.

## Formal scope

This settles the case `l - k = 8` of Conjecture 1 of arXiv:1608.02374v2, for all `n`, `k`: the least
number of queries of an exact quantum algorithm for `EXACT^n_{k,k+8}` is `max {n - k, k + 8} - 1`.
Both bounds are proved; the lower bound is Theorem 5 of that paper, proved again for every gap `d`.

The recursion of the source (the subroutine step and the main step) and the lower bound are proved for
every gap `d`. The thirteen starting subroutines `R(m, 0, m/2 + 2)` on 8, 10, ..., 32 variables are
explicit exact rational data (levels of triples with rational weights and polynomials with rational
coefficients); every identity and every sign condition of these data is checked by the Lean kernel in
exact arithmetic. The data were located with the floating-point conic solver Clarabel after an exact
rational parametrisation of the linear equations, then rounded and solved exactly over the rationals;
no floating-point number enters a proof. The chain starts at `γ_32 = 0`, has explicit rational bounds
up to 130 variables, and uses the envelope `γ_m ≤ 2 / (m + 53)` from 130 variables on.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ExactUnbalanceEight.main`, `ExactUnbalanceEight.upper`, `ExactUnbalanceEight.lower_left`, `ExactUnbalanceEight.lower_right` |
| `prop:realize` | `ExactUnbalanceEight.computesExactly_of_solv`, `ExactUnbalanceEight.exists_run`, `ExactUnbalanceEight.exists_unitary` |
| `prop:step` | `ExactUnbalanceEight.solv_step`, `ExactUnbalanceEight.onestep`, `ExactUnbalanceEight.level_identity`, `ExactUnbalanceEight.Mk_swap` |
| `lem:recursion` | `ExactUnbalanceEight.R_succ`, `ExactUnbalanceEight.U_succ`, `ExactUnbalanceEight.U_zero`, `ExactUnbalanceEight.solv_factor`, `ExactUnbalanceEight.next` |
| `thm:base` | `ExactUnbalanceEight.R_8`, `ExactUnbalanceEight.R_10`, `ExactUnbalanceEight.R_12`, `ExactUnbalanceEight.R_14`, `ExactUnbalanceEight.R_16`, `ExactUnbalanceEight.R_18`, `ExactUnbalanceEight.R_20`, `ExactUnbalanceEight.R_22`, `ExactUnbalanceEight.R_24`, `ExactUnbalanceEight.R_26`, `ExactUnbalanceEight.R_28`, `ExactUnbalanceEight.R_30`, `ExactUnbalanceEight.R_32` |
| proof of `thm:base`, the start, the links and the end of a subroutine | `ExactUnbalanceEight.solv_start`, `ExactUnbalanceEight.solv_link'`, `ExactUnbalanceEight.solv_end`, `ExactUnbalanceEight.Ker_cross`, `ExactUnbalanceEight.Good`, `ExactUnbalanceEight.good_level`, `ExactUnbalanceEight.good_lt` |
| remark "the data" after `thm:base`, the exact data on 32 variables (the other sizes alike); the way the data were located is a description of the method | `ExactUnbalanceEight.start32`, `ExactUnbalanceEight.link32_16`, `ExactUnbalanceEight.nonneg_w32_17`, `ExactUnbalanceEight.good32` |
| `lem:chain` | `ExactUnbalanceEight.gam`, `ExactUnbalanceEight.next_nonneg`, `ExactUnbalanceEight.next_mono`, `ExactUnbalanceEight.gam_step`, `ExactUnbalanceEight.gam_small`, `ExactUnbalanceEight.envelope`, `ExactUnbalanceEight.gam_bound` |
| proof of `thm:main`, upper bound | `ExactUnbalanceEight.R_chain`, `ExactUnbalanceEight.U_six`, `ExactUnbalanceEight.U_eight`, `ExactUnbalanceEight.U_chain`, `ExactUnbalanceEight.U_even`, `ExactUnbalanceEight.padSign`, `ExactUnbalanceEight.sum_bitSign`, `ExactUnbalanceEight.upper` |
| remark after `lem:chain`, the coefficient `8a - 264` of `m^3`, whose least integer `a` with a positive value is 34 | `ExactUnbalanceEight.envNum`, `ExactUnbalanceEight.envelope_numerator`, `ExactUnbalanceEight.envelope_denominator_pos`, `ExactUnbalanceEight.envNum_natDegree`, `ExactUnbalanceEight.envNum_coeff_three`, `ExactUnbalanceEight.envelope_constant` |
| `prop:lower` | `ExactUnbalanceEight.lower_bound`, `ExactUnbalanceEight.alternating`, `ExactUnbalanceEight.finalState_mem` |
| Section 2, properties of solved kernels (more queries; sums, nonnegative multiples and `h(x)h(y)K`; removal of a variable with a constant sign; `s_{A∖{i,j}}(x) = s_A(x)` when `x_i ≠ x_j`) | `ExactUnbalanceEight.Solv.mono`, `ExactUnbalanceEight.Solv.add`, `ExactUnbalanceEight.Solv.smul`, `ExactUnbalanceEight.Solv.congr`, `ExactUnbalanceEight.Solv.fold`, `ExactUnbalanceEight.sA_erase` |
| Section 1, the model | `ExactUnbalanceEight.phase`, `ExactUnbalanceEight.finalState`, `ExactUnbalanceEight.ComputesExactly`, `ExactUnbalanceEight.weight`, `ExactUnbalanceEight.exactFn`, `ExactUnbalanceEight.Statement` |
| checks of the definitions | `ExactUnbalanceEight.statement_witness`, `ExactUnbalanceEight.exactFn_eight_const`, `ExactUnbalanceEight.exactFn_values`, `ExactUnbalanceEight.exactFn_top`, `ExactUnbalanceEight.exactFn_zero_left` |

## Outside the Lean project

### Cited from the literature
* The question (remark of Section 1): the definition of `EXACT^n_{k,l}` and Conjecture 1 quoted from
  arXiv:1608.02374v2, and the results of that paper for `d ∈ {2, 3}`, the lower bound for all `d` and the
  upper bound for `d ≥ 4`; Theorem 2 of arXiv:2303.10935v5 (Yao and Ye: the case `k = 0` and the case
  `k = 1`, `l = n - 1`); the nine triples of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)), whose
  gaps are 4, 5 and 6.
* A Lean 4 formalization of arXiv:2303.10935v5, including its Theorem 2 (`ExactKL.theorem_kl`: the cases
  `k = 0` and `(k, l) = (1, n - 1)`), in the repository github.com/google-deepmind/formal-papers-2023,
  folder `arxiv/2303.10935`, commit `1e0b6083` (7 December 2026); read as text, the project neither
  built nor run (remark of Section 1).
* Conjecture 1 for `d = 4`, `5`, `6` and `7`, all `n`, `k`: our earlier notes ("The exact quantum
  query complexity of EXACT^n_{k,k+4}", "... EXACT^n_{k,k+5}", "... EXACT^n_{k,k+6}" and
  "... EXACT^n_{k,k+7}"), each proved in its own Lean project (remark of Section 1).
* The semidefinite characterization of exact query algorithms by Barnum, Saks and Szegedy (cited, not read;
  as quoted in Lemma 1 of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172))) (remark "sources").

### Reading of the source
* The identification of the notion of a solved kernel with the primal side of the semidefinite
  characterization of Barnum, Saks and Szegedy as quoted in Lemma 1 of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)), of the
  properties `R` and `U` with the states of the subroutine and of the main
  routine of arXiv:1608.02374v2, of Lemma `lem:recursion` (a), (b) with its Lemmas 4 and 5, of the padding
  with its Lemma 3, and of `prop:lower` with its Theorem 5 (remark "sources").
* The case `k = 1`, `l = n - 1` of Yao and Ye at `d = 8` is the triple `(10, {1, 9})`, and none of the
  nine triples of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)) has `d = 8` (remark of Section 1).

### Scope
* The gaps `d ≥ 9` are the next question (remark "the next question"): for a gap `d`, starting
  subroutines `R(m, γ_m, (m + d)/2 - 2)` on `d, d + 2, ..., n_0` variables with a chain that stays in
  `[0, 1)` from `n_0` on; for `d = 9` these are `R(m, γ_m, (m + 5)/2)`. A rational evaluation of the
  recursion from `γ = 0`, every value rounded up, outside every proof, reaches 1 for `d = 8` from 30
  variables, and for `d = 9` from 39 variables but not from 41. For general `d`: a formula in `m` and
  `d` for the starting subroutines, with a bound for the chain of each `d`.
