# The window numbers of Kharitenko's stability test for the plant G1 equal its absolute-stability margin 73/34 from window length 5 on

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `G1Window.lean`. The main theorem is `G1Window.main`, of type `G1Window.Statement`; the statement is
in `G1Window/Statement.lean`, which imports only the definitions of `G1AbsStability/Statement.lean`,
`G1AbsStability/Copositive.lean` and `G1AbsStability/LmiMatrix.lean`. The certificate modules of the copied library
`G1AbsExact` dominate the build time.

## Formal scope

`G1Window.main` proves `Statement`:

    kappaAbs = 73/34 ∧ (∀ N : ℕ, 5 ≤ N → kappaWin N = kappaAbs) ∧ (⨆ N : ℕ, kappaWin N) = kappaAbs

* `WindowTest N κ`: Corollary 1 of arXiv:2607.23599v1 with condition (9) in place of (8), at window length
  `N = M + 1`, for the loop-transformed plant `G1 - 1/κ` in the realization `A = [[-9/5, -9/10], [1, 0]]`,
  `B = (1, 0)`, `C = (11/10, 3/5)` with the plant state first and the filter state of Lemma 4 there second: a
  symmetric `Π` and a matrix `X` with `-lmi7 M κ Π X` positive definite, `X ⪰ 0`, `tr X = 1`, and for every
  permutation `σ` of the `N + 1` labels a splitting `K_σᵀ Π K_σ = P + Nn`, `P ⪰ 0`, `Nn ≥ 0` entrywise.
* `kappaWin N = sSup {κ | 0 < κ ∧ WindowTest N κ}` is `κ_N(G1)`; `kappaAbs` is `κ_abs(G1)` of the copied statement
  module (uniform robust stability over the slope class `[0, κ]`, the loop (1) of arXiv:2210.14992v1).

The first conjunct is the main theorem of our note "The absolute-stability margin of the plant G1 of Kharitenko and
Scherer is exactly 73/34" (copied library `G1AbsExact`); the result of this project is the window equation for
`N ≥ 5` and the supremum. The statement concerns the plant `G1` only, the test with (9) only, and says nothing about
`κ_N(G1)` for `N ≤ 4`.

The statement is ours: the question (is `sup_N κ_N(G) = κ_abs(G)` for every stable `G` of order 2) is posed in Section 4
("Other plants") of our note on the interval `107/50 ≤ κ_abs(G1) ≤ 73/34`, not in a read source; the statement
answers it at `G1`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `G1Window.main`, `G1Window.Statement`, `G1Window.kappaWin_eq`, `G1Window.iSup_kappaWin`, `G1AbsExact.main` |
| `lem:sound` | `G1Window.robustlyStable_of_windowTest`, `G1Window.exists_margin`, `G1AbsStability.robustlyStable_of_cert9`, `G1AbsStability.hS_of_vform`, `G1AbsStability.dForm_zero_eq_vform`, `G1AbsStability.loop_split`, `G1AbsStability.partner` |
| `prop:upper` | `G1AbsStability.not_robustlyStable`, `G1AbsStability.lt_of_robustlyStable`, `G1AbsStability.hasFreeOscillation`, `G1Window.windowTest_lt`, `G1Window.bddAbove_win`, `G1Window.kappaWin_le`, `G1Window.kappaWin_le_all`, `G1Window.not_windowTest_boundary` |
| `lem:norm` | `G1Window.PreTest`, `G1Window.trace_pos`, `G1Window.lmi7_smul`, `G1Window.windowTest_of_pre`, `G1Window.posDef_of_margin`, `G1Window.posSemidef_of_form` |
| `lem:partner` | `G1Window.partner_symm`, `G1Window.lmat_partner`, `G1Window.revG`, `G1Window.kmat_partner`, `G1Window.cone_partner`, `G1Window.split_congr`, `G1Window.congr_nonneg`, `G1Window.symM`, `G1Window.vform_symM`, `G1Window.congr_symM`, `G1Window.lmi7_symM`, `G1Window.pre_of_forms` |
| `lem:mono` | `G1Window.lab`, `G1Window.subPerm`, `G1Window.colU`, `G1Window.colU_mono`, `G1Window.gmat`, `G1Window.gmat_nonneg`, `G1Window.lmat_mul_gmat`, `G1Window.cutM`, `G1Window.ghat`, `G1Window.cut_mul_kmat`, `G1Window.cone_succ`, `G1Window.Xext`, `G1Window.Qext`, `G1Window.vform_Xext`, `G1Window.vform_Qext`, `G1Window.dForm_ext`, `G1Window.step_of_margin`, `G1Window.pre_succ`, `G1Window.windowTest_succ`, `G1Window.windowTest_mono` |
| `prop:five` | `G1Window.windowTest_five`, `G1AbsExact.Family.hS_family`, `G1AbsExact.Family.hX_family`, `G1AbsExact.Family.hcert_family`, `G1AbsExact.Family.hSpairF`, `G1AbsExact.Family.FS`, `G1AbsExact.Family.cQ`, `G1AbsExact.Family.cOK_true` |
| `prop:sanity` | `G1Window.not_windowTest_zero`, `G1Window.kappaWin_zero`, `G1Window.statement_witness`, `G1Window.windowTest_satisfiable`, `G1Window.not_windowTest_boundary`, `G1AbsExact.lhs_witness`, `G1AbsExact.member_linear` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| plant, class, loop, robust stability, `κ_abs` | `G1AbsStability.G1Out`, `G1AbsStability.SlopeRestricted`, `G1AbsStability.Loop`, `G1AbsStability.Total`, `G1AbsStability.Causal`, `G1AbsStability.RobustlyStable`, `G1AbsStability.kappaAbs` |
| window test, `L_κ`, `L_σ`, `K_σ`, `κ_N` | `G1Window.WindowTest`, `G1Window.kappaWin`, `G1AbsStability.lmi7`, `G1AbsStability.phiM`, `G1AbsStability.i0M`, `G1AbsStability.omegaM`, `G1AbsStability.rowX`, `G1AbsStability.rowS`, `G1AbsStability.Lmat`, `G1AbsStability.Kmat`, `G1AbsStability.plantOut` |

The axioms of `G1Window.main` are `propext`, `Classical.choice` and `Quot.sound`. The modules `G1Window/*` contain no
`decide`; `windowTest_five` uses the copied fixed-certificate lemma `cOK_true`, which the copied modules prove with
`decide +kernel` (no `native_decide`, no compiled code). No `maxHeartbeats` option.

## Modules

* `G1Window/Statement.lean`: `WindowTest`, `kappaWin`, `Statement` (definitions only).
* `G1Window/Sanity.lean`, `G1Window/Witness.lean`: the telescope witness, the empty window, feasibility at
  `N = 5`, `κ = 107/50`, infeasibility at `κ = 73/34`.
* `G1Window/Basic.lean`: margins, selections, congruences, the test without normalization and the normalization.
* `G1Window/Partner.lean`: sign partners and symmetric parts.
* `G1Window/Mono.lean`: monotonicity in the window length.
* `G1Window/Sound.lean`: soundness and `κ_N(G1) ≤ 73/34`.
* `G1Window/Five.lean`: window length 5 on `[107/50, 73/34)` from the copied family.
* `G1Window/Main.lean`: `main : Statement`.
* `G1AbsStability/*.lean`, `G1AbsExact/*.lean`: byte-identical copies of the Lean sources of the project of our note
  "The absolute-stability margin of the plant G1 of Kharitenko and Scherer is exactly 73/34"; its `G1AbsStability`
  modules are in turn copies from the project of our note on the interval `107/50 ≤ κ_abs(G1) ≤ 73/34`, and
  `G1AbsStability/K73/*` from the project of our note on a period-three orbit at the slope 73/34.

## Outside the Lean project

### Cited from the literature

* Corollary 1 with conditions (7), (8) and (9) (p. 7), Theorem 2 with the matrices `L_σ`, `K_σ` of (3) (p. 5),
  Theorem 3 (pp. 6-7) and Lemma 4 (the filter, p. 7), Example 2 (pp. 7-8: the plant (10), the table of a floating-point bisection
  with condition (9), 0.3317, 1.2304, 2.0784, 2.1466, 2.1466 for `N = 2, ..., 6`, and the rational certificates of
  Appendix A for `N = 4`, `κ = 2`), Remark 5 (p. 8, IQCs with terminal cost): A. Kharitenko, arXiv:2607.23599v1. The
  table is cited as a numerical table; nothing is asserted about its relation to the exact values.
* The interconnection (1) and the uniform notion of robust stability (Section 2.2, p. 2); the plant `G1` (Section 4,
  pp. 5-6): A. Kharitenko and C. W. Scherer, arXiv:2210.14992v1 (IEEE TAC 69 (2024)).
* The definition of `k_AS` (Section I, p. 1), negative feedback: P. Seiler and J. Carrasco, arXiv:2009.02468v1.
