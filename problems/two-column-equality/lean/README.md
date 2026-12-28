# two-column-equality

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `TwoColumnEquality.lean`. The main theorem is `TwoColumnEquality.main`, of type
`TwoColumnEquality.Statement`; the definitions and the statement are in
`TwoColumnEquality/Statement.lean`. The library `SeidelVolumeSampling` is the Lean project of the case
`k = n - 2` (files `Statement`, `Sanity`, `Mean`, `Equality`, `Chain`, `Spectra`, `Main`), included
file by file without change; it supplies `x_eq_y_iff`, `exists_conj`, `threshold_spectrum` and the
other tools named below.

## Formal scope

`x`, `y`, `error`, `conj`, `bestError`, `samplingMean` are the definitions of the case `k = n - 2`,
word for word ([arXiv:2602.05394v3](https://arxiv.org/abs/2602.05394v3), Section 4.2, Problem 4.7, formulas (15) and (16)); the bridges
`x_eq_source`, `y_eq_source`, `error_eq_source`, `conj_eq_source` are `rfl`.

`Statement` says: for every `n ≥ 5` there is `lam : Fin n → ℝ` with all `lam i > 0`, `lam` injective
and `x 2 lam = y 2 lam`. Neither [arXiv:2602.05394v3](https://arxiv.org/abs/2602.05394v3) nor entry TR-03 of OpenProblemsInNLA asks whether
`x_k = y_k` holds at some spectrum of distinct numbers; the question for `k = 2` and the exact statement are ours.

Notation of the note and Lean: `e_m(λ)` is `SeidelVolumeSampling.e m lam`; `Π` is `Pair n`; `B(u)` is `Bm u` (entries `ent u`); `s` is `ee c u`;
`M` is `MM c ε u`; `K` is `KK c ε u`; `D_{ab}` is `DD`; `N_{abj}` is `TT`; `g_{ab}` is `gg`; `Φ` is
`Phi c (pair01 _)`; `Kr` is `krylov`; `S_m` is `SeidelVolumeSampling.threshold m`; `T ⊕ (0)` is
`SeidelVolumeSampling.enlarge T 0 0`; the bases are `evenBase`, `oddBase`, `oddC`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `TwoColumnEquality.Statement`, `TwoColumnEquality.main`, `TwoColumnEquality.statement_witness` |
| `prop:criterion` | `TwoColumnEquality.y_two`, `TwoColumnEquality.x_le_y`, `TwoColumnEquality.x_eq_y_iff`, `SeidelVolumeSampling.x_eq_y_iff`, `SeidelVolumeSampling.samplingMean_conj`, `SeidelVolumeSampling.det_mul_error` |
| `lem:error` | `TwoColumnEquality.error_KK`, `TwoColumnEquality.det_block_triple`, `TwoColumnEquality.gg_zero`, `TwoColumnEquality.contDiffAt_gg` |
| `lem:ift` | `TwoColumnEquality.exists_of_injective`, `TwoColumnEquality.exists_ne_zero_of_mem_nhds` |
| `lem:krylov` | `TwoColumnEquality.mul_krylov`, `TwoColumnEquality.injective_of_krylov`, `TwoColumnEquality.krylov_ne_zero`, `TwoColumnEquality.continuous_det_krylov` |
| `prop:base` | `TwoColumnEquality.exists_of_base`, `TwoColumnEquality.abs_le_sum_abs` |
| `lem:threshold` | `SeidelVolumeSampling.threshold_coordinate`, `SeidelVolumeSampling.threshold_spectrum`, `SeidelVolumeSampling.injective_of_coordinate`, `TwoColumnEquality.det_threshold_ne_zero` |
| `lem:enlarge` | `TwoColumnEquality.simple_enlarge` |
| `prop:cases` | `TwoColumnEquality.even_case`, `TwoColumnEquality.odd_case`, `TwoColumnEquality.Bm_evenBase`, `TwoColumnEquality.Bm_oddBase_zero`, `TwoColumnEquality.continuous_Bm_oddBase` |

Further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, the supremum in (15) is attained | `SeidelVolumeSampling.isGreatest_x` |
| Section 1, unequal errors of `diag(1, ..., 5)` | `TwoColumnEquality.error_diagonal_ne`, `SeidelVolumeSampling.error_diagonal` |
| Section 2, symmetry in `a, b`; `D = 1` at `ε = 0`; the `2 × 2` block | `TwoColumnEquality.DD_comm`, `TwoColumnEquality.TT_comm`, `TwoColumnEquality.gg_comm`, `TwoColumnEquality.DD_zero`, `SeidelVolumeSampling.det_block_pair` |
| Sections 4 and 5, the spectral theorem | `SeidelVolumeSampling.exists_conj` |
| Section 5, the difference of rows (2) | `SeidelVolumeSampling.entry_diff` |
| definitions (15), (16) | `TwoColumnEquality.x_eq_source`, `TwoColumnEquality.y_eq_source`, `TwoColumnEquality.error_eq_source`, `TwoColumnEquality.conj_eq_source` |

The hypothesis `5 ≤ n` of `Statement` is satisfiable (`TwoColumnEquality.statement_witness`).

**Shared Lean code.** Seven `SeidelVolumeSampling` modules are identical to those of the [companion study](../../seidel-volume-sampling/), including `Mean`, `Spectra` and `Main`. These files supply the definitions and the proofs of `x_le_y`, `x_eq_y_iff`, `threshold_spectrum` and `threshold_coordinate`. The shared `SeidelVolumeSampling.main` treats n − 2 columns. Here `TwoColumnEquality.main` constructs equality for two columns in every dimension n ≥ 5.

Attribution. The simplicity of the spectrum of `S_m` is due to S. Mandal and R. Mehatari ([arXiv:2101.03364](https://arxiv.org/abs/2101.03364), Section 3, Theorems 3.2-3.4);
`x_{n-1} = y_{n-1}` for all spectra is in the source report; `x_1 = y_1` for all spectra and
`R_{n,k} > 1` for `2 ≤ k ≤ n - 2` are in S. Holden's submissions (OpenProblemsInNLA, TR-03).

Not claimed in Lean:

* equality at spectra of distinct numbers for `3 ≤ k ≤ n - 3`, and any bound for `R_{n,k}`;
* the remarks of the note, which concern the literature.
