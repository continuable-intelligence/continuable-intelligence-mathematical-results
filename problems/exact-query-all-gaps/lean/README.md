# The exact quantum query complexity of EXACT^n_{k,l} for every gap: the Lean projects

Three Lake projects, each built on its own with Lean 4 (`leanprover/lean4:v4.33.1`, pinned in `lean-toolchain`) and Mathlib
(pinned in `lake-manifest.json`). The numbering below is that of the note.

## Status and credits

Conjecture 1, the statement of `ExactQueryAllGaps.Statement` for every gap `d = l - k ≥ 2`, remains open. For the general
symmetric-function question, G. Xu, S. Xue, H. Zhang and M. Wu,
[arXiv:2612.09507v1](https://arxiv.org/abs/2612.09507v1) (6 December 2026), and, independently and concurrently, Z. Ye,
Y. Huang, L. Li and S. Zheng, [arXiv:2612.12924v1](https://arxiv.org/abs/2612.12924v1) (8 December 2026), prove that every
nonconstant symmetric total Boolean function `f` on `n` bits has `Q_E(f) ≥ ⌈n/2⌉` (Corollary 3.11 and Corollary 1.2
respectively), tight for parity, hence `D(f) ≤ 2 Q_E(f)`, answering the open question of Ambainis, Iraids and Nagaj
(SOFSEM 2017). arXiv:2612.12924v1 explicitly cites arXiv:2612.09507v1 as independent concurrent work, so the lower bound
is independently proved by both, with arXiv:2612.09507v1 earlier. Neither paper proves Conjecture 1 for `EXACT`, and they
do not alter the Lean statements or proofs here.

## Build

Install [Elan](https://github.com/leanprover/elan) and run, in each of the folders `ExactQueryAllGaps`, `ExactGapFamilyTwo` and
`ExactUnbalanceEight`:

```sh
lake exe cache get
lake build
```

## Entry points

* `ExactQueryAllGaps/ExactQueryAllGaps.lean`: the query model and `ExactQueryAllGaps.Statement`, Conjecture 1 of Ambainis, Iraids
  and Nagaj ([arXiv:1608.02374v2](https://arxiv.org/abs/1608.02374v2)) for every gap `d = l - k ≥ 2`, with checks of the definitions.
* `ExactUnbalanceEight/ExactUnbalanceEight.lean`: `ExactUnbalanceEight.main : ExactUnbalanceEight.Statement`, the conjecture at the
  gap `d = 8` for all `n` and `k` (Theorem 3).
* `ExactGapFamilyTwo/ExactGapFamilyTwo.lean`: the lower bound for every gap (Theorem 2), the kernel calculus (Definition 4,
  Propositions 5 and 6), the columns (Theorems 7 and 8), the laws of Propositions 9 to 13 and the family `k = 2`, `l = n - 2`
  (Theorem 14).

## Formal scope

* `Input n` is `Fin n → Bool`; `phase x` multiplies the basis state `some i` of the query register by `-1` when `x i` holds and
  fixes `none` (the index `0`); `finalState U start x T` is `U_T O_x U_{T-1} ⋯ O_x U_0` applied to the basis state `start`;
  `ComputesExactly f T` says that for some finite workspace, unitaries `U t` independent of the input, a basis state and a
  labelling of the basis states by outputs, every basis state with a nonzero final amplitude carries the label `f x`;
  `weight x` is the number of ones; `exactFn n k l x` holds iff `weight x = k` or `weight x = l`.
* `ExactQueryAllGaps.Statement`: for all `n k l` with `k < l`, `l ≤ n`, `2 ≤ l - k`, the number `max (n - k) l - 1` is the least
  `T` with `ComputesExactly (exactFn n k l) T`. `ExactUnbalanceEight.Statement` is the same at `l = k + 8`, and
  `ExactGapFamilyTwo.Statement` at `k = 2`, `l = n - 2`, `n ≥ 6`, with the value `n - 3`. The definitions of the query model are
  identical, up to the namespace, in the three projects.
* `IsSign χ`: every value `χ x i` is `1` or `-1`. `IsGram K`: `K x y = Σ_w v_w(x) v_w(y)` for a finite family. `Solv χ f T K`:
  `K` is decided with `T` queries (for `T = 0`, `K` is Gram and vanishes between inputs with different values; for `T + 1`, `K` is a
  sum of Gram kernels `M_i` over `i ∈ Option ι` and `Σ_i χ x i χ y i M_i` is decided with `T` queries). `IsUnb χ f d`: `f x`
  holds iff `(Σ_i χ x i)^2 = d^2`. `U χ f m T` and `R χ f m γ T`: the main routine and the subroutine of the recursion of
  Ambainis, Iraids and Nagaj on every set `A` of `m` variables carrying the whole sum; `next d m γ` is their constant.
* `Prom χ f d j b`, `BaseYb`, `BaseY`: the promise problem `s_B ≠ 0` and the sum part of the block law; `BaseG`: the base `G(d)`
  of the top step; `V`: the invariant of the recursion of Yao and Ye ([arXiv:2303.10935v5](https://arxiv.org/abs/2303.10935v5), Lemma 2); `BaseESD`, `BaseESDAll`: the
  degree-two rows `ESD_k(m; a)`; `sep`, `mobA`, `mobB`: the separatrix and the coefficients of the linear form of `next`;
  `tailP`, `tailS`, `tailK`, `tailW`, `tailQ`: the closed form of the chain from `γ = 0`.

## Numbered statements

* Definition 1: `ExactQueryAllGaps.Statement` and the query model.
* Theorem 2: `ExactGapFamilyTwo.lower_left` (`T ≥ n - k - 1`) and `ExactGapFamilyTwo.lower_right` (`T ≥ k + d - 1`) for every
  `d ≥ 1`, `k + d ≤ n`, from `ExactGapFamilyTwo.lower_bound`.
* Theorem 3: `ExactUnbalanceEight.main : ExactUnbalanceEight.Statement`, through `upper` (padding) and `U_even`.
* Propositions 5, 6: `computesExactly_of_solv`, `NoESD.le_pairK_of_dual_noesd`, `R_succ`, `U_succ`.
* Theorems 7, 8: `U_equality`, `U_minority_all`, `U_column_two`, `U_column_three`.
* Propositions 9 to 13: `next_le_envelope`, `U_of_baseYb`, `column_of_prom`, `prom_odd_iff`, `not_R_zero_odd`, `not_promAll_lt`, `riccati_step`, `column_sep`,
  `column_linear`, `tailQ_pos_iff`, `tailQ_pos_onset`, `column_onset`, `U_top_of_G`.
* Theorem 14: `statement_of_ESD_weight_one` and `NoESD.not_baseESDAll_one_four`.

| In the note | Lean declarations |
| --- | --- |
| Definition 1 | `ExactQueryAllGaps.Statement`, `ExactQueryAllGaps.ComputesExactly`, `ExactQueryAllGaps.exactFn`, `ExactQueryAllGaps.finalState`, `ExactQueryAllGaps.phase`, `ExactQueryAllGaps.weight`, `ExactQueryAllGaps.Input` |
| Theorem 2 | `ExactGapFamilyTwo.lower_left`, `ExactGapFamilyTwo.lower_right`, `ExactGapFamilyTwo.lower_bound` |
| Theorem 3 | `ExactUnbalanceEight.main`, `ExactUnbalanceEight.Statement`, `ExactUnbalanceEight.upper`, `ExactUnbalanceEight.U_even`, `ExactUnbalanceEight.R_chain`, `ExactUnbalanceEight.R_32`, `ExactUnbalanceEight.envelope_constant` |
| Definition 4 | `ExactGapFamilyTwo.IsGram`, `ExactGapFamilyTwo.Solv`, `ExactGapFamilyTwo.IsSign`, `ExactGapFamilyTwo.IsUnb`, `ExactGapFamilyTwo.U`, `ExactGapFamilyTwo.R`, `ExactGapFamilyTwo.next` |
| Proposition 5 | `ExactGapFamilyTwo.computesExactly_of_solv`, `ExactGapFamilyTwo.bitSign`, `ExactGapFamilyTwo.exists_unitary`, `ExactGapFamilyTwo.NoESD.le_pairK_of_dual_noesd` |
| Proposition 6 | `ExactGapFamilyTwo.R_succ`, `ExactGapFamilyTwo.U_succ` |
| Theorem 7 | `ExactGapFamilyTwo.U_equality`, `ExactGapFamilyTwo.U_minority_all`, `ExactGapFamilyTwo.V`, `ExactGapFamilyTwo.V_four`, `ExactGapFamilyTwo.V_five`, `ExactGapFamilyTwo.V_succ` |
| Theorem 8 | `ExactGapFamilyTwo.U_column_two`, `ExactGapFamilyTwo.U_column_three`, `ExactGapFamilyTwo.R_two`, `ExactGapFamilyTwo.R_six_gapTwo`, `ExactGapFamilyTwo.R_five_gapThree`, `ExactGapFamilyTwo.R_thirteen_gapThree`, `ExactGapFamilyTwo.env_three` |
| Proposition 9 | `ExactGapFamilyTwo.next_le_envelope`, `ExactGapFamilyTwo.env_num_nonneg` |
| Proposition 10 | `ExactGapFamilyTwo.U_of_baseYb`, `ExactGapFamilyTwo.U_of_baseY`, `ExactGapFamilyTwo.baseYb_iff_prom`, `ExactGapFamilyTwo.column_of_prom`, `ExactGapFamilyTwo.prom_odd_iff`, `ExactGapFamilyTwo.not_prom_odd`, `ExactGapFamilyTwo.not_R_zero_odd`, `ExactGapFamilyTwo.not_U_below`, `ExactGapFamilyTwo.R_zero_iff_prom`, `ExactGapFamilyTwo.not_promAll_lt`, `ExactGapFamilyTwo.not_prom_lt`, `ExactGapFamilyTwo.two_mul_le_of_promAll`, `ExactGapFamilyTwo.not_prom_lt_four`, `ExactGapFamilyTwo.Solv.comap`, `ExactGapFamilyTwo.Prom`, `ExactGapFamilyTwo.BaseYb`, `ExactGapFamilyTwo.BaseY` |
| Proposition 11 | `ExactGapFamilyTwo.sep`, `ExactGapFamilyTwo.riccati_step`, `ExactGapFamilyTwo.column_sep`, `ExactGapFamilyTwo.next_mobius`, `ExactGapFamilyTwo.column_linear`, `ExactGapFamilyTwo.mobA`, `ExactGapFamilyTwo.mobB` |
| Proposition 12 | `ExactGapFamilyTwo.tailQ_rec`, `ExactGapFamilyTwo.tailQ_pos_iff`, `ExactGapFamilyTwo.tailQ_neg_of_gt`, `ExactGapFamilyTwo.onset_sum_le`, `ExactGapFamilyTwo.tailQ_pos_onset`, `ExactGapFamilyTwo.column_onset`, `ExactGapFamilyTwo.tailQ`, `ExactGapFamilyTwo.tailP`, `ExactGapFamilyTwo.tailS`, `ExactGapFamilyTwo.tailK`, `ExactGapFamilyTwo.tailW` |
| Proposition 13 | `ExactGapFamilyTwo.U_top_of_G`, `ExactGapFamilyTwo.BaseG` |
| Theorem 14 | `ExactGapFamilyTwo.Statement`, `ExactGapFamilyTwo.statement_of_ESD_weight_one`, `ExactGapFamilyTwo.BaseESD`, `ExactGapFamilyTwo.BaseESDAll`, `ExactGapFamilyTwo.NoESD.not_baseESDAll_one_four` |
| Checks of the definitions | `ExactQueryAllGaps.deutsch`, `ExactQueryAllGaps.not_computesExactly_zero`, `ExactQueryAllGaps.statement_witness` |

## Exact data

The modules `Base8.lean` to `Base32.lean` of `ExactUnbalanceEight` and the certificate modules of `ExactGapFamilyTwo` hold exact
rational data; the Gram blocks of the former are written in LDL form. The data were located with floating-point semidefinite programs and completed exactly over the
rationals; no floating-point number enters a proof, and the Lean kernel checks every identity and inequality on the exact data.
