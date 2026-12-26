# The exact quantum query complexity of EXACT with gap six

This Lean project accompanies the note "The exact quantum query complexity of EXACT^n_{k,k+6}" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `ExactUnbalanceSix.lean`. The main theorem is `ExactUnbalanceSix.main`, of type
`ExactUnbalanceSix.Statement`; the definitions and the statement are in
`ExactUnbalanceSix/Statement.lean`.

## Formal scope

This settles the case `l - k = 6` of Conjecture 1 of arXiv:1608.02374v2, for all `n`, `k`: the least
number of queries of an exact quantum algorithm for `EXACT^n_{k,k+6}` is `max {n - k, k + 6} - 1`.
Both bounds are proved; the lower bound is Theorem 5 of that paper, proved again for every gap `d`.

The recursion of the source (the subroutine step and the main step) and the lower bound are proved for
every gap `d`. The seven starting subroutines on 6, 8, 10, 12, 14, 16 and 18 variables are explicit
exact rational data (levels of triples with rational weights and polynomials with rational
coefficients); every identity and every sign condition of these data is checked by the Lean kernel in
exact arithmetic. The data were located with floating-point interior-point solvers (the conic solver
Clarabel for 16 and 18 variables), then rounded and solved exactly over the rationals; no
floating-point number enters a proof. The chain starts at `γ_18 = 1/500`, has explicit rational bounds
up to 480 variables, and uses the envelope `γ_m ≤ 2 / (m + 20)` from 480 variables on.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ExactUnbalanceSix.main`, `ExactUnbalanceSix.upper`, `ExactUnbalanceSix.lower_left`, `ExactUnbalanceSix.lower_right` |
| `prop:realize` | `ExactUnbalanceSix.computesExactly_of_solv`, `ExactUnbalanceSix.exists_run`, `ExactUnbalanceSix.exists_unitary` |
| `prop:step` | `ExactUnbalanceSix.solv_step`, `ExactUnbalanceSix.onestep`, `ExactUnbalanceSix.level_identity`, `ExactUnbalanceSix.Mk_swap` |
| `lem:recursion` | `ExactUnbalanceSix.R_succ`, `ExactUnbalanceSix.U_succ`, `ExactUnbalanceSix.U_zero`, `ExactUnbalanceSix.solv_factor`, `ExactUnbalanceSix.next` |
| `thm:base` | `ExactUnbalanceSix.R_6`, `ExactUnbalanceSix.R_8`, `ExactUnbalanceSix.R_10`, `ExactUnbalanceSix.R_12`, `ExactUnbalanceSix.R_14`, `ExactUnbalanceSix.R_16`, `ExactUnbalanceSix.R_18` |
| proof of `thm:base`, the start, the links and the end of a subroutine | `ExactUnbalanceSix.solv_start`, `ExactUnbalanceSix.solv_link'`, `ExactUnbalanceSix.solv_end`, `ExactUnbalanceSix.Ker_cross`, `ExactUnbalanceSix.Good`, `ExactUnbalanceSix.good_level`, `ExactUnbalanceSix.good_lt` |
| remark "the data" after `thm:base`, the exact data on 18 variables (the other sizes alike); the way the data were located is a description of the method | `ExactUnbalanceSix.start18`, `ExactUnbalanceSix.link18_8`, `ExactUnbalanceSix.nonneg_w18_9`, `ExactUnbalanceSix.good18` |
| `lem:chain` | `ExactUnbalanceSix.gam`, `ExactUnbalanceSix.next_nonneg`, `ExactUnbalanceSix.next_mono`, `ExactUnbalanceSix.gam_step`, `ExactUnbalanceSix.gam_small`, `ExactUnbalanceSix.envelope`, `ExactUnbalanceSix.gam_bound` |
| proof of `thm:main`, upper bound | `ExactUnbalanceSix.R_chain`, `ExactUnbalanceSix.U_four`, `ExactUnbalanceSix.U_chain`, `ExactUnbalanceSix.U_even`, `ExactUnbalanceSix.padSign`, `ExactUnbalanceSix.sum_bitSign`, `ExactUnbalanceSix.upper` |
| remark after `lem:chain`, the constant 20 is the least integer `a` with a positive coefficient `8a - 152` of `m^3` | `ExactUnbalanceSix.envNum`, `ExactUnbalanceSix.envelope_numerator`, `ExactUnbalanceSix.envelope_denominator_pos`, `ExactUnbalanceSix.envNum_natDegree`, `ExactUnbalanceSix.envNum_coeff_three`, `ExactUnbalanceSix.envelope_constant` |
| `prop:lower` | `ExactUnbalanceSix.lower_bound`, `ExactUnbalanceSix.alternating`, `ExactUnbalanceSix.finalState_mem` |
| Section 2, properties of solved kernels (more queries; sums, nonnegative multiples and `h(x)h(y)K`; removal of a variable with a constant sign; `s_{A∖{i,j}}(x) = s_A(x)` when `x_i ≠ x_j`) | `ExactUnbalanceSix.Solv.mono`, `ExactUnbalanceSix.Solv.add`, `ExactUnbalanceSix.Solv.smul`, `ExactUnbalanceSix.Solv.congr`, `ExactUnbalanceSix.Solv.fold`, `ExactUnbalanceSix.sA_erase` |
| Section 1, the model | `ExactUnbalanceSix.phase`, `ExactUnbalanceSix.finalState`, `ExactUnbalanceSix.ComputesExactly`, `ExactUnbalanceSix.weight`, `ExactUnbalanceSix.exactFn`, `ExactUnbalanceSix.Statement` |
| remark after `thm:main`, the instances `(6, 0)`, `(8, 1)`, `(9, 1)` | `ExactUnbalanceSix.equality_six`, `ExactUnbalanceSix.case_eight`, `ExactUnbalanceSix.case_nine` |
| checks of the definitions | `ExactUnbalanceSix.statement_witness`, `ExactUnbalanceSix.exactFn_six_const`, `ExactUnbalanceSix.exactFn_values`, `ExactUnbalanceSix.exactFn_top`, `ExactUnbalanceSix.exactFn_zero_left` |

## Outside the Lean project

### Cited from the literature
* The question (remark of Section 1): the definition of `EXACT^n_{k,l}` and Conjecture 1 quoted from
  arXiv:1608.02374v2, and the results of that paper for `d ∈ {2, 3}`, the lower bound for all `d` and the
  upper bound for `d ≥ 4`; Theorem 2 of arXiv:2303.10935v5 (Yao and Ye: the case `k = 0` and the case
  `k = 1`, `l = n - 1`); the nine triples of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)), of which
  `(9, {1, 7})` has `d = 6`.
* A Lean 4 formalization of arXiv:2303.10935v5, including its Theorem 2 (`ExactKL.theorem_kl`: the cases
  `k = 0` and `(k, l) = (1, n - 1)`), in the repository github.com/google-deepmind/formal-papers-2023,
  folder `arxiv/2303.10935`, commit `1e0b6083` (7 December 2026); its README read as text, the project
  neither built nor run (remark of Section 1).
* Conjecture 1 for `d = 4` and for `d = 5`, all `n`, `k`: our earlier notes ("The exact quantum query
  complexity of EXACT^n_{k,k+4}" and "... EXACT^n_{k,k+5}"), each proved in its own Lean project (remark
  of Section 1).
* The semidefinite characterization of exact query algorithms by Barnum, Saks and Szegedy (cited, not read;
  as quoted in Lemma 1 of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172))) (remark "sources").

### Reading of the source
* The identification of the notion of a solved kernel with the primal side of the semidefinite
  characterization of Barnum, Saks and Szegedy as quoted in Lemma 1 of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)), of the
  properties `R` and `U` with the states of the subroutine and of the main
  routine of arXiv:1608.02374v2, of Lemma `lem:recursion` (a), (b) with its Lemmas 4 and 5, of the padding
  with its Lemma 3, and of `prop:lower` with its Theorem 5 (remark "sources").
* The identification of the instances `(6, 0)`, `(8, 1)` and `(9, 1)` with cases of Yao and Ye and of the
  anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)) (remark after `thm:main`).

### Scope
* The gaps `d ≥ 7` are the next question (remark "the next question"). For `d = 7`: starting subroutines on
  `7, 9, ..., n_0` variables with a chain that stays in `[0, 1)` from `n_0` on; a floating-point evaluation
  of the recursion from `γ = 0` up to 20000 variables, outside every proof, stays below 1 from 25 variables
  and not from 23. For even `d`: a formula in `m` and `d` for the starting subroutines, with a bound for
  the chain of each `d`.
