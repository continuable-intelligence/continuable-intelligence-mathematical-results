# The exact quantum query complexity of EXACT with gap seven

This Lean project accompanies the note "The exact quantum query complexity of EXACT^n_{k,k+7}" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ExactUnbalanceSeven.lean`. The main theorem is `ExactUnbalanceSeven.main`, of type
`ExactUnbalanceSeven.Statement`; the definitions and the statement are in
`ExactUnbalanceSeven/Statement.lean`.

## Formal scope

This settles the case `l - k = 7` of Conjecture 1 of arXiv:1608.02374v2, for all `n`, `k`: the least
number of queries of an exact quantum algorithm for `EXACT^n_{k,k+7}` is `max {n - k, k + 7} - 1`.
Both bounds are proved; the lower bound is Theorem 5 of that paper, proved again for every gap `d`.

The recursion of the source (the subroutine step and the main step) and the lower bound are proved for
every gap `d`. The ten starting subroutines `R(m, 1/400, (m + 3)/2)` on 7, 9, ..., 25 variables are
explicit exact rational data (levels of triples with rational weights and polynomials with rational
coefficients); every identity and every sign condition of these data is checked by the Lean kernel in
exact arithmetic. The data were located with the floating-point conic solver Clarabel (for 21, 23 and 25
variables after an exact rational parametrisation of the linear equations), then rounded and solved
exactly over the rationals; no floating-point number enters a proof. The chain starts at
`γ_25 = 1/400`, has explicit rational bounds up to 173 variables, and uses the envelope
`γ_m ≤ 2 / (m + 32)` from 173 variables on.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ExactUnbalanceSeven.main`, `ExactUnbalanceSeven.upper`, `ExactUnbalanceSeven.lower_left`, `ExactUnbalanceSeven.lower_right` |
| `prop:realize` | `ExactUnbalanceSeven.computesExactly_of_solv`, `ExactUnbalanceSeven.exists_run`, `ExactUnbalanceSeven.exists_unitary` |
| `prop:step` | `ExactUnbalanceSeven.solv_step`, `ExactUnbalanceSeven.onestep`, `ExactUnbalanceSeven.level_identity`, `ExactUnbalanceSeven.Mk_swap` |
| `lem:recursion` | `ExactUnbalanceSeven.R_succ`, `ExactUnbalanceSeven.U_succ`, `ExactUnbalanceSeven.U_zero`, `ExactUnbalanceSeven.solv_factor`, `ExactUnbalanceSeven.next` |
| `thm:base` | `ExactUnbalanceSeven.R_7`, `ExactUnbalanceSeven.R_9`, `ExactUnbalanceSeven.R_11`, `ExactUnbalanceSeven.R_13`, `ExactUnbalanceSeven.R_15`, `ExactUnbalanceSeven.R_17`, `ExactUnbalanceSeven.R_19`, `ExactUnbalanceSeven.R_21`, `ExactUnbalanceSeven.R_23`, `ExactUnbalanceSeven.R_25` |
| proof of `thm:base`, the start, the links and the end of a subroutine | `ExactUnbalanceSeven.solv_start`, `ExactUnbalanceSeven.solv_link'`, `ExactUnbalanceSeven.solv_end`, `ExactUnbalanceSeven.Ker_cross`, `ExactUnbalanceSeven.Good`, `ExactUnbalanceSeven.good_level`, `ExactUnbalanceSeven.good_lt` |
| remark "the data" after `thm:base`, the exact data on 25 variables (the other sizes alike); the way the data were located is a description of the method | `ExactUnbalanceSeven.start25`, `ExactUnbalanceSeven.link25_12`, `ExactUnbalanceSeven.nonneg_w25_13`, `ExactUnbalanceSeven.good25` |
| `lem:chain` | `ExactUnbalanceSeven.gam`, `ExactUnbalanceSeven.next_nonneg`, `ExactUnbalanceSeven.next_mono`, `ExactUnbalanceSeven.gam_step`, `ExactUnbalanceSeven.gam_small`, `ExactUnbalanceSeven.envelope`, `ExactUnbalanceSeven.gam_bound` |
| proof of `thm:main`, upper bound | `ExactUnbalanceSeven.R_chain`, `ExactUnbalanceSeven.U_five`, `ExactUnbalanceSeven.U_chain`, `ExactUnbalanceSeven.U_odd`, `ExactUnbalanceSeven.padSign`, `ExactUnbalanceSeven.sum_bitSign`, `ExactUnbalanceSeven.upper` |
| remark after `lem:chain`, the coefficient `8a - 204` of `m^3`, whose least integer `a` with a positive value is 26 | `ExactUnbalanceSeven.envNum`, `ExactUnbalanceSeven.envelope_numerator`, `ExactUnbalanceSeven.envelope_denominator_pos`, `ExactUnbalanceSeven.envNum_natDegree`, `ExactUnbalanceSeven.envNum_coeff_three`, `ExactUnbalanceSeven.envelope_constant` |
| `prop:lower` | `ExactUnbalanceSeven.lower_bound`, `ExactUnbalanceSeven.alternating`, `ExactUnbalanceSeven.finalState_mem` |
| Section 2, properties of solved kernels (more queries; sums, nonnegative multiples and `h(x)h(y)K`; removal of a variable with a constant sign; `s_{A∖{i,j}}(x) = s_A(x)` when `x_i ≠ x_j`) | `ExactUnbalanceSeven.Solv.mono`, `ExactUnbalanceSeven.Solv.add`, `ExactUnbalanceSeven.Solv.smul`, `ExactUnbalanceSeven.Solv.congr`, `ExactUnbalanceSeven.Solv.fold`, `ExactUnbalanceSeven.sA_erase` |
| Section 1, the model | `ExactUnbalanceSeven.phase`, `ExactUnbalanceSeven.finalState`, `ExactUnbalanceSeven.ComputesExactly`, `ExactUnbalanceSeven.weight`, `ExactUnbalanceSeven.exactFn`, `ExactUnbalanceSeven.Statement` |
| checks of the definitions | `ExactUnbalanceSeven.statement_witness`, `ExactUnbalanceSeven.exactFn_seven_const`, `ExactUnbalanceSeven.exactFn_values`, `ExactUnbalanceSeven.exactFn_top`, `ExactUnbalanceSeven.exactFn_zero_left` |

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
* Conjecture 1 for `d = 4`, `d = 5` and `d = 6`, all `n`, `k`: our earlier notes ("The exact quantum
  query complexity of EXACT^n_{k,k+4}", "... EXACT^n_{k,k+5}" and "... EXACT^n_{k,k+6}"), each proved
  in its own Lean project (remark of Section 1).
* The semidefinite characterization of exact query algorithms by Barnum, Saks and Szegedy (cited, not read;
  as quoted in Lemma 1 of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172))) (remark "sources").

### Reading of the source
* The identification of the notion of a solved kernel with the primal side of the semidefinite
  characterization of Barnum, Saks and Szegedy as quoted in Lemma 1 of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)), of the
  properties `R` and `U` with the states of the subroutine and of the main
  routine of arXiv:1608.02374v2, of Lemma `lem:recursion` (a), (b) with its Lemmas 4 and 5, of the padding
  with its Lemma 3, and of `prop:lower` with its Theorem 5 (remark "sources").
* The case `k = 1`, `l = n - 1` of Yao and Ye at `d = 7` is the triple `(9, {1, 8})`, and none of the
  nine triples of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)) has `d = 7` (remark of Section 1).

### Scope
* The gaps `d ≥ 8` are the next question (remark "the next question"): for a gap `d`, starting
  subroutines `R(m, γ_m, (m + d)/2 - 2)` on `d, d + 2, ..., n_0` variables with a chain that stays in
  `[0, 1)` from `n_0` on; for `d = 8` these are `R(m, γ_m, m/2 + 2)`. A rational evaluation of the
  recursion from `γ = 0`, every value rounded up, outside every proof, reaches 1 for `d = 7` from 23
  variables, and for `d = 8` from 30 variables but not from 32. For even `d` and for general `d`: a
  formula in `m` and `d` for the starting subroutines, with a bound for the chain of each `d`.
