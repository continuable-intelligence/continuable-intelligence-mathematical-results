# Lean build settings

[Build a result](README.md#verify-a-result) · [Workflow](.github/workflows/lean.yml) · [Module index](#module-index) · [Build history](#build-history) · [Mathlib cache and build trust](#mathlib-cache-and-build-trust)

The catalogue contains 210 Lake projects in 202 records. Each project treats emitted warnings as errors. Individual linter settings control which warnings Lean emits. A heartbeat limit bounds the work Lean can spend elaborating a command. Neither setting changes the theorem statement or the kernel’s inference rules.

This inventory counts directives in the checked-in source tree. A directive can affect several lines or none. Its presence alone does not tell us whether Lean would issue a warning or how much work a proof actually used.

## Lean source and axiom checks

Every plan runs the source fixtures and scans all tracked Lean files under `problems/`, including projects whose builds can be reused. The scan checks for `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `unsafe`, `extern` and `implemented_by`. It recognizes nested comments, strings, characters and interpolation in the syntax used by this catalogue. The lexical policy complements the compiled declaration checks.

Each selected project has its tracked inputs hashed before the build. After the build the checker compares the input hashes and imports the compiled modules corresponding to the project's Lean sources. It applies `Lean.collectAxioms` to each project declaration, including definitions, private declarations and theorems. A missing module, unexpected axiom, missing theorem or incomplete transcript fails the check. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. The transcript lists the dependencies of each declaration. An `AXIOM-RECEIPT` records the project, input and checker digests, Lean version, run, declaration counts and transcript digest.

From the repository root, set `project` to the relative path of one Lake project and run the following commands in a clean checkout with its pinned dependencies available.

```bash
set -e
key=$(python3 -I -B scripts/check_lean_axioms.py "$project")
(cd "$project" && lake build)
python3 -I -B scripts/check_lean_axioms.py "$project" --after-build "$key"
```

The optional `--replay MODULE` argument to the last command also runs stock `leanchecker` on one named module without submodules. A separate job on pull requests that modify the workflow or scripts exercises this option on a synthetic fixture. This replay uses Lean's own kernel. It provides no independent implementation of the kernel.

A reused build retains its original evidence. A passing source scan alone establishes no axiom profile. Where a guide or README gives a three-axiom bound, treat it as the stated target unless a corresponding declaration check is available for those inputs. An ordinary successful build alone does not establish that bound.

## Overlapping pushes

Each push to main can discover projects while an earlier build runs. Ordinary groups are listed first. Each selected project with special resource settings and Git dependencies has a separate queue, keyed by its path, complete tracked build inputs and verification rules. Changed inputs get a separate queue. GitHub records the job state and the plan logs its queue. The queue preserves active and pending work up to GitHub’s queue limit. Runner availability still affects start times.

Before setup, a queued job checks again for a successful build of its exact inputs. A match logs the original run, attempt and job. The waiting job skips setup and compilation. Neither a pending run nor a skipped compilation serves as a receipt. If discovery deferred to an active run and the receipt is still unavailable, the job fails. Inspect the earlier run and retry discovery. The overall Lean check requires every selected group, including any certificate needed by that revision. Pull requests and manual runs retain per-ref scheduling.

## Heartbeats and job timeouts

All 977 explicit `maxHeartbeats` settings in 134 source files give a positive limit and use `in` to restrict it to one command. The [module index](#module-index) lists every such file. Of those settings, 892 reach at least 1,000,000 across 98 files in 26 projects.

The largest setting is 100,000,000 for [`six_generating`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableSix.lean#L20-L31), a degree-six polynomial identity in five variables. The two copies of `ExactUnbalanceEight.Base32` each use 27,400,000 for `good32`. Heartbeats measure computational work. They have no fixed conversion to minutes.

The [workflow](.github/workflows/lean.yml) assigns a wall-clock timeout to the **whole build group**, including setup and dependencies. The timeout is the maximum of the member projects’ settings. It is 300 minutes unless the group includes `ExactGapFamilyTwo` or the depolarizing channel project, which raise it to 355 minutes. The index gives each project’s setting. No module gets a separate clock.

Among the 98 files with limits of at least 1,000,000, the workflow explicitly schedules 11 modules for a separate build step before the final project build. Another 27 belong to projects with special resource settings. The remaining 60 use the default schedule. Importing a module may also build it as a dependency.

## Linter settings

The 208 TOML projects request `weak.linter.mathlibStandardSet` and disable `weak.linter.style.header`. These weak options apply where the linters are registered. The [Weyl project](problems/weyl-divisible-not-generated/lean/lakefile.toml#L7-L12) also disables `flexible` and `unusedSimpArgs` in its configuration. The two Lean-based configurations for [isoholonomic length](problems/isoholonomic-exact-minimum/lean/lakefile.lean) and [unitary dilations](problems/unitary-evolution-dilations/lean/lakefile.lean) set `warningAsError` without requesting this linter set.

The source files contain 1,346 disabling directives in 156 files. The counts below exclude Lake settings. A directive ending in `in` applies to one command. Otherwise its setting continues in the surrounding scope until the scope ends or the option changes.

| Linter | Files | With `in` | Without `in` |
| --- | ---: | ---: | ---: |
| `flexible` | 2 | 6 | 0 |
| `style.longLine` | 109 | 1,137 | 47 |
| `style.openClassical` | 31 | 0 | 31 |
| `unreachableTactic` | 7 | 0 | 7 |
| `unusedDecidableInType` | 45 | 3 | 43 |
| `unusedFintypeInType` | 37 | 6 | 32 |
| `unusedSectionVars` | 19 | 0 | 19 |
| `unusedSimpArgs` | 8 | 0 | 8 |
| `unusedTactic` | 7 | 0 | 7 |

All 47 file-wide `style.longLine` exceptions occur in three tree studies. The [route search](problems/path-cover-route-search/) has 27, the [cubic slide distances study](problems/tree-slides-not-quadratic/) has 13 and the [polynomial bound study](problems/tree-path-covers/) has seven. The depolarizing channel project adds 896 long-line exceptions, each limited to a single command.

When editing a proof, prefer a local setting with a short explanation of what needs it. Check whether a broader exception can be narrowed or removed. Update the index when changing a setting and check the affected project under its pinned toolchain.

## Module index

Expand a project to see its modules. Each link goes to the first heartbeat setting of at least 1,000,000, or to the first relevant directive if all limits are smaller. The heartbeat column gives the largest setting in that module followed by the count of settings at or above 1,000,000. An asterisk marks modules explicitly scheduled for a separate build step. Linter names omit the `linter.` prefix.

<details>
<summary>atomic-dual-ternary-sextics/lean · 1 module · 300 min</summary>

[Lake project](problems/atomic-dual-ternary-sextics/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`ToricDualSextics.Certificate`](problems/atomic-dual-ternary-sextics/lean/ToricDualSextics/Certificate.lean#L168) | 3,000,000 / 1 | — | — |

</details>

<details>
<summary>balanced-nyman-positive-gain/lean · 2 modules · 300 min</summary>

[Lake project](problems/balanced-nyman-positive-gain/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`BalancedNymanPositive.AH.FourierBridge`](problems/balanced-nyman-positive-gain/lean/BalancedNymanPositive/AH/FourierBridge.lean#L29) | 1,000,000 / 1 | — | — |
| [`BalancedNymanPositive.AH.SquaredMultiplicity`](problems/balanced-nyman-positive-gain/lean/BalancedNymanPositive/AH/SquaredMultiplicity.lean#L57) | 700,000 / 0 | — | — |

</details>

<details>
<summary>binary-tree-minors-in-bipartite-doubles/lean · 1 module · 300 min</summary>

[Lake project](problems/binary-tree-minors-in-bipartite-doubles/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`DoubleTreeMinors.MarkedSpine`](problems/binary-tree-minors-in-bipartite-doubles/lean/DoubleTreeMinors/MarkedSpine.lean#L88) | 1,000,000 / 1 | — | — |

</details>

<details>
<summary>bipyramid-fuglede/lean · 1 module · 300 min</summary>

[Lake project](problems/bipyramid-fuglede/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`BipyramidFuglede.Certificate`](problems/bipyramid-fuglede/lean/BipyramidFuglede/Certificate.lean#L4) | — | — | `unusedSimpArgs` |

</details>

<details>
<summary>block-jacobi-lieb-thirring/lean · 7 modules · 300 min</summary>

[Lake project](problems/block-jacobi-lieb-thirring/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`BlockJacobi.Blocks`](problems/block-jacobi-lieb-thirring/lean/BlockJacobi/Blocks.lean#L5) | — | — | `unusedDecidableInType`, `unusedFintypeInType`, `unusedSectionVars` |
| [`BlockJacobi.Core`](problems/block-jacobi-lieb-thirring/lean/BlockJacobi/Core.lean#L4) | — | — | `unusedDecidableInType`, `unusedFintypeInType`, `unusedSectionVars` |
| [`BlockJacobi.Finite`](problems/block-jacobi-lieb-thirring/lean/BlockJacobi/Finite.lean#L4) | — | — | `unusedDecidableInType`, `unusedFintypeInType`, `unusedSectionVars` |
| [`BlockJacobi.Line`](problems/block-jacobi-lieb-thirring/lean/BlockJacobi/Line.lean#L4) | — | — | `unusedDecidableInType`, `unusedFintypeInType`, `unusedSectionVars` |
| [`BlockJacobi.Partial`](problems/block-jacobi-lieb-thirring/lean/BlockJacobi/Partial.lean#L4) | — | — | `unusedDecidableInType`, `unusedFintypeInType`, `unusedSectionVars` |
| [`BlockJacobi.Poisson`](problems/block-jacobi-lieb-thirring/lean/BlockJacobi/Poisson.lean#L4) | — | — | `unusedDecidableInType`, `unusedFintypeInType`, `unusedSectionVars` |
| [`BlockJacobi.Sharp`](problems/block-jacobi-lieb-thirring/lean/BlockJacobi/Sharp.lean#L4) | — | — | `unusedDecidableInType`, `unusedFintypeInType`, `unusedSectionVars` |

</details>

<details>
<summary>borcea-one-variance-degree-four/lean · 4 modules · 300 min</summary>

[Lake project](problems/borcea-one-variance-degree-four/lean/) · Special resource settings

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`BorceaDegreeFour.CertL`](problems/borcea-one-variance-degree-four/lean/BorceaDegreeFour/CertL.lean#L32) \* | 19,800,000 / 15 | `style.longLine` × 14 | — |
| [`BorceaDegreeFour.CertU`](problems/borcea-one-variance-degree-four/lean/BorceaDegreeFour/CertU.lean#L33) \* | 19,800,000 / 15 | `style.longLine` × 15 | — |
| [`BorceaDegreeFour.IneqI`](problems/borcea-one-variance-degree-four/lean/BorceaDegreeFour/IneqI.lean#L48) | — | `style.longLine` × 10 | — |
| [`BorceaDegreeFour.TrackerCert`](problems/borcea-one-variance-degree-four/lean/BorceaDegreeFour/TrackerCert.lean#L2980) | 4,000,000 / 1 | `style.longLine` × 27 | — |

</details>

<details>
<summary>cell-gramian-output-control/lean · 1 module · 300 min</summary>

[Lake project](problems/cell-gramian-output-control/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`QuantumOutputControl.KernelSynthesis`](problems/cell-gramian-output-control/lean/QuantumOutputControl/KernelSynthesis.lean#L38) | 500,000 / 0 | — | — |

</details>

<details>
<summary>chebyshev-center-regularization/lean · 1 module · 300 min</summary>

[Lake project](problems/chebyshev-center-regularization/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`ChebyshevRegularization.Negative`](problems/chebyshev-center-regularization/lean/ChebyshevRegularization/Negative.lean#L188) | 800,000 / 0 | — | — |

</details>

<details>
<summary>circulant-copositive-six-parrilo/lean · 1 module · 300 min</summary>

[Lake project](problems/circulant-copositive-six-parrilo/lean/) · Special resource settings

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`CirculantCopositiveSix.ArcMaster`](problems/circulant-copositive-six-parrilo/lean/CirculantCopositiveSix/ArcMaster.lean#L295) | 20,000,000 / 1 | — | — |

</details>

<details>
<summary>depolarizing-threshold-bracket/lean · 37 modules · 355 min</summary>

[Lake project](problems/depolarizing-threshold-bracket/lean/) · Special resource settings

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`DepolarizingThreshold.DecomposableEdgeDualData`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeDualData.lean#L1951) | — | `style.longLine` × 4 | — |
| [`DepolarizingThreshold.DecomposableEdgeDualSix`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeDualSix.lean#L293) | — | `style.longLine` × 2 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperData`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperData.lean#L19) | — | `style.longLine` × 33 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperFirstFactor`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperFirstFactor.lean#L74) | — | `style.longLine` × 7 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperFirstTermsFive`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperFirstTermsFive.lean#L11) | — | `style.longLine` × 4 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperFirstTermsFour`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperFirstTermsFour.lean#L11) | — | `style.longLine` × 9 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperFirstTermsSix`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperFirstTermsSix.lean#L11) | — | `style.longLine` | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperFirstTermsThree`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperFirstTermsThree.lean#L11) | — | `style.longLine` × 2 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperImageFive`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperImageFive.lean#L12) | — | `style.longLine` × 6 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperImageFour`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperImageFour.lean#L12) | — | `style.longLine` × 4 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperImageSix`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperImageSix.lean#L12) | — | `style.longLine` × 2 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperImageThree`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperImageThree.lean#L12) | — | `style.longLine` × 2 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperSecondFactor`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperSecondFactor.lean#L14) | — | `style.longLine` × 17 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperSecondTermsFive`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperSecondTermsFive.lean#L11) | — | `style.longLine` × 4 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperSecondTermsFour`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperSecondTermsFour.lean#L11) | — | `style.longLine` × 8 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperSecondTermsSix`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperSecondTermsSix.lean#L11) | — | `style.longLine` | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperSecondTermsThree`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperSecondTermsThree.lean#L11) | — | `style.longLine` × 2 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperSix`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperSix.lean#L18) | — | `style.longLine` × 4 | — |
| [`DepolarizingThreshold.DecomposableEdgeUpperTarget`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableEdgeUpperTarget.lean#L12) | — | `style.longLine` × 2 | — |
| [`DepolarizingThreshold.DecomposableElevenData`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableElevenData.lean#L23) | — | `style.longLine` × 85 | — |
| [`DepolarizingThreshold.DecomposableElevenFactorFirstA`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableElevenFactorFirstA.lean#L14) | — | `style.longLine` × 84 | — |
| [`DepolarizingThreshold.DecomposableElevenFactorSecondA`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableElevenFactorSecondA.lean#L14) | — | `style.longLine` × 84 | — |
| [`DepolarizingThreshold.DecomposableFaceDualData`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableFaceDualData.lean#L1955) | — | `style.longLine` × 4 | — |
| [`DepolarizingThreshold.DecomposableSix`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableSix.lean#L20) | 100,000,000 / 1 | — | — |
| [`DepolarizingThreshold.DecomposableTenData`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableTenData.lean#L22) | — | `style.longLine` × 73 | — |
| [`DepolarizingThreshold.DecomposableTenFactorFirst`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableTenFactorFirst.lean#L14) | — | `style.longLine` × 72 | — |
| [`DepolarizingThreshold.DecomposableTenFactorSecond`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableTenFactorSecond.lean#L14) | — | `style.longLine` × 72 | — |
| [`DepolarizingThreshold.DecomposableTwelveData`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableTwelveData.lean#L24) | — | `style.longLine` × 99 | — |
| [`DepolarizingThreshold.DecomposableTwelveFactorFirstA`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableTwelveFactorFirstA.lean#L14) | — | `style.longLine` × 98 | — |
| [`DepolarizingThreshold.DecomposableTwelveFactorSecondA`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableTwelveFactorSecondA.lean#L14) | — | `style.longLine` × 98 | — |
| [`DepolarizingThreshold.DecomposableUpperData`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableUpperData.lean#L1977) | — | `style.longLine` × 4 | — |
| [`DepolarizingThreshold.DecomposableUpperImageFive`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableUpperImageFive.lean#L12) | — | `style.longLine` × 3 | — |
| [`DepolarizingThreshold.DecomposableUpperImageFour`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableUpperImageFour.lean#L12) | — | `style.longLine` × 2 | — |
| [`DepolarizingThreshold.DecomposableUpperImageSix`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableUpperImageSix.lean#L12) | — | `style.longLine` | — |
| [`DepolarizingThreshold.DecomposableUpperImageThree`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableUpperImageThree.lean#L12) | — | `style.longLine` | — |
| [`DepolarizingThreshold.DecomposableUpperSecondTermsFour`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/DecomposableUpperSecondTermsFour.lean#L211) | — | `style.longLine` × 2 | — |
| [`DepolarizingThreshold.SoftConcatenation`](problems/depolarizing-threshold-bracket/lean/DepolarizingThreshold/SoftConcatenation.lean#L116) | 400,000 / 0 | — | — |

</details>

<details>
<summary>dominated-competitive-spectral-radius/lean · 3 modules · 300 min</summary>

[Lake project](problems/dominated-competitive-spectral-radius/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`DominatedMatrixGames.DominatedProduct`](problems/dominated-competitive-spectral-radius/lean/DominatedMatrixGames/DominatedProduct.lean#L38) | 1,000,000 / 1 | — | — |
| [`DominatedMatrixGames.FiniteCone`](problems/dominated-competitive-spectral-radius/lean/DominatedMatrixGames/FiniteCone.lean#L166) | 1,500,000 / 1 | — | — |
| [`DominatedMatrixGames.OutputDynamics`](problems/dominated-competitive-spectral-radius/lean/DominatedMatrixGames/OutputDynamics.lean#L71) | 700,000 / 0 | — | — |

</details>

<details>
<summary>exact-mass-closure/lean · 2 modules · 300 min</summary>

[Lake project](problems/exact-mass-closure/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`ExactAtomicMasses.MeasuredScalarFiber`](problems/exact-mass-closure/lean/ExactAtomicMasses/MeasuredScalarFiber.lean#L98) | 1,000,000 / 1 | — | — |
| [`OrderConvexMasses.MeasuredMinimality`](problems/exact-mass-closure/lean/OrderConvexMasses/MeasuredMinimality.lean#L97) | 1,000,000 / 1 | — | — |

</details>

<details>
<summary>exact-query-all-gaps/lean/ExactGapFamilyTwo · 16 modules · 355 min</summary>

[Lake project](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/) · Special resource settings

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`ExactGapFamilyTwo.BaseAC4`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseAC4.lean#L23) \* | — | `style.longLine` | — |
| [`ExactGapFamilyTwo.BaseAC5`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseAC5.lean#L399) \* | 20,000,000 / 17 | `style.longLine` × 3 | — |
| [`ExactGapFamilyTwo.BaseCoefH3`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseCoefH3.lean#L18) | — | `style.longLine` × 2 | — |
| [`ExactGapFamilyTwo.BaseESD03`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseESD03.lean#L26) \* | — | `style.longLine` | — |
| [`ExactGapFamilyTwo.BaseESD15`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseESD15.lean#L28) \* | — | `style.longLine` | — |
| [`ExactGapFamilyTwo.BaseESD16`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseESD16.lean#L430) \* | 20,000,000 / 65 | `style.longLine` × 4 | — |
| [`ExactGapFamilyTwo.BaseESD17`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseESD17.lean#L441) \* | 20,000,000 / 133 | `style.longLine` × 5 | — |
| [`ExactGapFamilyTwo.BaseESD27`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseESD27.lean#L423) \* | 20,000,000 / 110 | `style.longLine` × 4 | — |
| [`ExactGapFamilyTwo.BaseESD28`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseESD28.lean#L705) \* | 20,000,000 / 132 | `style.longLine` × 5 | — |
| [`ExactGapFamilyTwo.BaseGS6`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseGS6.lean#L39) \* | — | `style.longLine` × 4 | — |
| [`ExactGapFamilyTwo.BaseH3`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseH3.lean#L21) \* | — | `style.longLine` | — |
| [`ExactGapFamilyTwo.BaseH4`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BaseH4.lean#L36) | — | `style.longLine` × 4 | — |
| [`ExactGapFamilyTwo.BasePackG5`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BasePackG5.lean#L31) \* | — | `style.longLine` × 37 | — |
| [`ExactGapFamilyTwo.BasePackH3`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/BasePackH3.lean#L23) | — | `style.longLine` × 22 | — |
| [`ExactGapFamilyTwo.ColLamW27`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/ColLamW27.lean#L435) \* | 20,000,000 / 110 | `style.longLine` × 4 | — |
| [`ExactGapFamilyTwo.NoESD`](problems/exact-query-all-gaps/lean/ExactGapFamilyTwo/ExactGapFamilyTwo/NoESD.lean#L46) | — | `style.longLine` × 35 | — |

</details>

<details>
<summary>exact-query-all-gaps/lean/ExactUnbalanceEight · 11 modules · 300 min</summary>

[Lake project](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/) · Special resource settings

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`ExactUnbalanceEight.Base12`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base12.lean#L411) | 600,000 / 0 | — | — |
| [`ExactUnbalanceEight.Base14`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base14.lean#L1664) | 2,800,000 / 1 | — | — |
| [`ExactUnbalanceEight.Base16`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base16.lean#L1243) | 3,200,000 / 3 | — | — |
| [`ExactUnbalanceEight.Base18`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base18.lean#L1351) | 3,600,000 / 4 | — | — |
| [`ExactUnbalanceEight.Base20`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base20.lean#L1057) | 4,000,000 / 5 | — | — |
| [`ExactUnbalanceEight.Base22`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base22.lean#L774) | 5,600,000 / 7 | — | — |
| [`ExactUnbalanceEight.Base24`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base24.lean#L925) | 7,400,000 / 8 | — | — |
| [`ExactUnbalanceEight.Base26`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base26.lean#L1037) | 14,600,000 / 11 | — | — |
| [`ExactUnbalanceEight.Base28`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base28.lean#L1225) | 19,400,000 / 13 | — | — |
| [`ExactUnbalanceEight.Base30`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base30.lean#L1575) | 16,200,000 / 13 | — | — |
| [`ExactUnbalanceEight.Base32`](problems/exact-query-all-gaps/lean/ExactUnbalanceEight/ExactUnbalanceEight/Base32.lean#L659) \* | 27,400,000 / 18 | — | — |

</details>

<details>
<summary>exact-query-unbalance-eight/lean · 11 modules · 300 min</summary>

[Lake project](problems/exact-query-unbalance-eight/lean/) · Special resource settings

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`ExactUnbalanceEight.Base12`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base12.lean#L411) | 600,000 / 0 | — | — |
| [`ExactUnbalanceEight.Base14`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base14.lean#L1664) | 2,800,000 / 1 | — | — |
| [`ExactUnbalanceEight.Base16`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base16.lean#L1243) | 3,200,000 / 3 | — | — |
| [`ExactUnbalanceEight.Base18`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base18.lean#L1351) | 3,600,000 / 4 | — | — |
| [`ExactUnbalanceEight.Base20`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base20.lean#L1057) | 4,000,000 / 5 | — | — |
| [`ExactUnbalanceEight.Base22`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base22.lean#L774) | 5,600,000 / 7 | — | — |
| [`ExactUnbalanceEight.Base24`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base24.lean#L925) | 7,400,000 / 8 | — | — |
| [`ExactUnbalanceEight.Base26`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base26.lean#L1037) | 14,600,000 / 11 | — | — |
| [`ExactUnbalanceEight.Base28`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base28.lean#L1225) | 19,400,000 / 13 | — | — |
| [`ExactUnbalanceEight.Base30`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base30.lean#L1575) | 16,200,000 / 13 | — | — |
| [`ExactUnbalanceEight.Base32`](problems/exact-query-unbalance-eight/lean/ExactUnbalanceEight/Base32.lean#L659) \* | 27,400,000 / 18 | — | — |

</details>

<details>
<summary>exact-query-unbalance-seven/lean · 7 modules · 300 min</summary>

[Lake project](problems/exact-query-unbalance-seven/lean/) · Special resource settings

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`ExactUnbalanceSeven.Base13`](problems/exact-query-unbalance-seven/lean/ExactUnbalanceSeven/Base13.lean#L1194) | 2,600,000 / 2 | — | — |
| [`ExactUnbalanceSeven.Base15`](problems/exact-query-unbalance-seven/lean/ExactUnbalanceSeven/Base15.lean#L978) | 3,000,000 / 3 | — | — |
| [`ExactUnbalanceSeven.Base17`](problems/exact-query-unbalance-seven/lean/ExactUnbalanceSeven/Base17.lean#L1174) | 3,400,000 / 4 | — | — |
| [`ExactUnbalanceSeven.Base19`](problems/exact-query-unbalance-seven/lean/ExactUnbalanceSeven/Base19.lean#L627) | 5,200,000 / 6 | — | — |
| [`ExactUnbalanceSeven.Base21`](problems/exact-query-unbalance-seven/lean/ExactUnbalanceSeven/Base21.lean#L1072) | 5,400,000 / 7 | — | — |
| [`ExactUnbalanceSeven.Base23`](problems/exact-query-unbalance-seven/lean/ExactUnbalanceSeven/Base23.lean#L1145) | 8,600,000 / 8 | — | — |
| [`ExactUnbalanceSeven.Base25`](problems/exact-query-unbalance-seven/lean/ExactUnbalanceSeven/Base25.lean#L1038) \* | 10,600,000 / 9 | — | — |

</details>

<details>
<summary>exact-query-unbalance-six/lean · 2 modules · 300 min</summary>

[Lake project](problems/exact-query-unbalance-six/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`ExactUnbalanceSix.Base16`](problems/exact-query-unbalance-six/lean/ExactUnbalanceSix/Base16.lean#L1370) | 800,000 / 0 | — | — |
| [`ExactUnbalanceSix.Base18`](problems/exact-query-unbalance-six/lean/ExactUnbalanceSix/Base18.lean#L1195) | 800,000 / 0 | — | — |

</details>

<details>
<summary>g1-stability-and-zames-falb/lean/G1Window · 7 modules · 300 min</summary>

[Lake project](problems/g1-stability-and-zames-falb/lean/G1Window/) · Special resource settings

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`G1AbsExact.Family.Cones0`](problems/g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Family/Cones0.lean#L23) \* | — | `style.longLine` × 6 | — |
| [`G1AbsExact.Family.Cones1`](problems/g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Family/Cones1.lean#L23) \* | — | `style.longLine` × 6 | — |
| [`G1AbsExact.Family.Cones2`](problems/g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Family/Cones2.lean#L23) \* | — | `style.longLine` × 6 | — |
| [`G1AbsExact.Family.Cones3`](problems/g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Family/Cones3.lean#L23) \* | — | `style.longLine` × 6 | — |
| [`G1AbsExact.Family.Cones4`](problems/g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Family/Cones4.lean#L23) \* | — | `style.longLine` × 6 | — |
| [`G1AbsExact.Family.Cones5`](problems/g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Family/Cones5.lean#L23) \* | — | `style.longLine` × 6 | — |
| [`G1AbsExact.Family.Data`](problems/g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Family/Data.lean#L22) | — | `style.longLine` × 6 | — |

</details>

<details>
<summary>isoholonomic-exact-minimum/lean · 3 modules · 300 min</summary>

[Lake project](problems/isoholonomic-exact-minimum/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`Isoholonomic.Frames.ExactMinimum.AbnormalControlCompression`](problems/isoholonomic-exact-minimum/lean/Isoholonomic/Frames/ExactMinimum/AbnormalControlCompression.lean#L33) | 1,200,000 / 1 | — | — |
| [`Isoholonomic.Frames.ExactMinimum.MatrixStationarity`](problems/isoholonomic-exact-minimum/lean/Isoholonomic/Frames/ExactMinimum/MatrixStationarity.lean#L20) | 1,000,000 / 5 | — | — |
| [`Isoholonomic.Frames.FrequencyCrossBounds`](problems/isoholonomic-exact-minimum/lean/Isoholonomic/Frames/FrequencyCrossBounds.lean#L32) | 800,000 / 0 | — | — |

</details>

<details>
<summary>low-rank-kalman-bucy/lean · 27 modules · 300 min</summary>

[Lake project](problems/low-rank-kalman-bucy/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`LowRankFiltering.ActualOptimalTrajectory`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/ActualOptimalTrajectory.lean#L51) | 3,000,000 / 1 | — | — |
| [`LowRankFiltering.CovarianceEvolution`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/CovarianceEvolution.lean#L56) | 1,300,000 / 1 | — | — |
| [`LowRankFiltering.ExactGeneralCertificate`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/ExactGeneralCertificate.lean#L52) | 5,000,000 / 1 | — | — |
| [`LowRankFiltering.GaussianClosure`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/GaussianClosure.lean#L20) | 1,000,000 / 1 | — | — |
| [`LowRankFiltering.GaussianProjection`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/GaussianProjection.lean#L30) | 1,400,000 / 1 | — | — |
| [`LowRankFiltering.GeneralGaussianState`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/GeneralGaussianState.lean#L93) | 1,800,000 / 1 | — | — |
| [`LowRankFiltering.HamiltonianFrame`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/HamiltonianFrame.lean#L50) | 1,700,000 / 2 | — | — |
| [`LowRankFiltering.HorizonCompatibility`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/HorizonCompatibility.lean#L40) | 2,100,000 / 1 | — | — |
| [`LowRankFiltering.HorizonFrame`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/HorizonFrame.lean#L21) | 1,500,000 / 1 | — | — |
| [`LowRankFiltering.ImplementedCovariance`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/ImplementedCovariance.lean#L43) | 2,400,000 / 2 | — | — |
| [`LowRankFiltering.KalmanBucyCovariance`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/KalmanBucyCovariance.lean#L29) | 3,000,000 / 1 | — | — |
| [`LowRankFiltering.LinearGaussianSpan`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/LinearGaussianSpan.lean#L42) | 1,400,000 / 1 | — | — |
| [`LowRankFiltering.LiteralStochasticModel`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/LiteralStochasticModel.lean#L61) | 1,400,000 / 1 | — | — |
| [`LowRankFiltering.MixedCovariance`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/MixedCovariance.lean#L78) | 1,200,000 / 1 | — | — |
| [`LowRankFiltering.NoiseProjection`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/NoiseProjection.lean#L77) | 1,850,000 / 1 | — | — |
| [`LowRankFiltering.ObservationCausality`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/ObservationCausality.lean#L33) | 2,200,000 / 1 | — | — |
| [`LowRankFiltering.ObservationCrossCovariance`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/ObservationCrossCovariance.lean#L20) | 1,950,000 / 3 | — | — |
| [`LowRankFiltering.OjaUniqueness`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/OjaUniqueness.lean#L29) | 1,750,000 / 2 | — | — |
| [`LowRankFiltering.ParametricKernels`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/ParametricKernels.lean#L26) | 1,400,000 / 1 | — | — |
| [`LowRankFiltering.ResidualExcess`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/ResidualExcess.lean#L39) | 1,200,000 / 1 | — | — |
| [`LowRankFiltering.ResidualForcing`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/ResidualForcing.lean#L104) | 1,400,000 / 1 | — | — |
| [`LowRankFiltering.ResidualFromCovariances`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/ResidualFromCovariances.lean#L131) | 2,400,000 / 1 | — | — |
| [`LowRankFiltering.StochasticWitness`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/StochasticWitness.lean#L93) | 1,700,000 / 1 | — | — |
| [`LowRankFiltering.TrailingBounds`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/TrailingBounds.lean#L40) | 1,300,000 / 1 | — | — |
| [`LowRankFiltering.TrailingEstimator`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/TrailingEstimator.lean#L32) | 1,200,000 / 1 | — | — |
| [`LowRankFiltering.TrailingKernels`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/TrailingKernels.lean#L69) | 3,000,000 / 1 | — | — |
| [`LowRankFiltering.WitnessGrowth`](problems/low-rank-kalman-bucy/lean/LowRankFiltering/WitnessGrowth.lean#L45) | 1,400,000 / 1 | — | — |

</details>

<details>
<summary>mub-ten-six-parity-classes/lean/MubSixMaximum · 1 module · 300 min</summary>

[Lake project](problems/mub-ten-six-parity-classes/lean/MubSixMaximum/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`MubSixMaximum.Sanity`](problems/mub-ten-six-parity-classes/lean/MubSixMaximum/MubSixMaximum/Sanity.lean#L181) | 4,000,000 / 7 | — | — |

</details>

<details>
<summary>mub-ten-six-parity-classes/lean/MubTenMaximum · 1 module · 300 min</summary>

[Lake project](problems/mub-ten-six-parity-classes/lean/MubTenMaximum/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`MubTenMaximum.Sanity`](problems/mub-ten-six-parity-classes/lean/MubTenMaximum/MubTenMaximum/Sanity.lean#L181) | 4,000,000 / 7 | — | — |

</details>

<details>
<summary>oja-subspace-tracking/lean · 3 modules · 300 min</summary>

[Lake project](problems/oja-subspace-tracking/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`OjaSubspaceTracking.FramePullback`](problems/oja-subspace-tracking/lean/OjaSubspaceTracking/FramePullback.lean#L53) | 800,000 / 0 | — | — |
| [`OjaSubspaceTracking.OscillatoryShear`](problems/oja-subspace-tracking/lean/OjaSubspaceTracking/OscillatoryShear.lean#L25) | 600,000 / 0 | — | — |
| [`OjaSubspaceTracking.PlaneAngle`](problems/oja-subspace-tracking/lean/OjaSubspaceTracking/PlaneAngle.lean#L56) | 1,000,000 / 1 | — | — |

</details>

<details>
<summary>order-convexity-of-exact-masses/lean · 2 modules · 300 min</summary>

[Lake project](problems/order-convexity-of-exact-masses/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`OrderConvexMasses.Decision`](problems/order-convexity-of-exact-masses/lean/OrderConvexMasses/Decision.lean#L101) | 1,000,000 / 1 | — | — |
| [`OrderConvexMasses.MeasuredMinimality`](problems/order-convexity-of-exact-masses/lean/OrderConvexMasses/MeasuredMinimality.lean#L97) | 1,000,000 / 1 | — | — |

</details>

<details>
<summary>partition-polytope-diameter/lean · 16 modules · 300 min</summary>

[Lake project](problems/partition-polytope-diameter/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`PartitionDiameter.Bins`](problems/partition-polytope-diameter/lean/PartitionDiameter/Bins.lean#L8) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Block`](problems/partition-polytope-diameter/lean/PartitionDiameter/Block.lean#L10) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Bounded`](problems/partition-polytope-diameter/lean/PartitionDiameter/Bounded.lean#L10) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Extras`](problems/partition-polytope-diameter/lean/PartitionDiameter/Extras.lean#L13) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Full`](problems/partition-polytope-diameter/lean/PartitionDiameter/Full.lean#L10) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Girth`](problems/partition-polytope-diameter/lean/PartitionDiameter/Girth.lean#L12) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Group`](problems/partition-polytope-diameter/lean/PartitionDiameter/Group.lean#L13) | — | — | `unusedDecidableInType` |
| [`PartitionDiameter.Heavy`](problems/partition-polytope-diameter/lean/PartitionDiameter/Heavy.lean#L8) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Labels`](problems/partition-polytope-diameter/lean/PartitionDiameter/Labels.lean#L13) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Layers`](problems/partition-polytope-diameter/lean/PartitionDiameter/Layers.lean#L9) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Load`](problems/partition-polytope-diameter/lean/PartitionDiameter/Load.lean#L13) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Main`](problems/partition-polytope-diameter/lean/PartitionDiameter/Main.lean#L9) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Peel`](problems/partition-polytope-diameter/lean/PartitionDiameter/Peel.lean#L11) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Polytope`](problems/partition-polytope-diameter/lean/PartitionDiameter/Polytope.lean#L13) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Representatives`](problems/partition-polytope-diameter/lean/PartitionDiameter/Representatives.lean#L14) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionDiameter.Stage`](problems/partition-polytope-diameter/lean/PartitionDiameter/Stage.lean#L8) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |

</details>

<details>
<summary>partition-polytope-distances/lean · 7 modules · 300 min</summary>

[Lake project](problems/partition-polytope-distances/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`PartitionPolytope.Extras`](problems/partition-polytope-distances/lean/PartitionPolytope/Extras.lean#L13) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionPolytope.Further`](problems/partition-polytope-distances/lean/PartitionPolytope/Further.lean#L12) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionPolytope.Layers`](problems/partition-polytope-distances/lean/PartitionPolytope/Layers.lean#L9) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionPolytope.Main`](problems/partition-polytope-distances/lean/PartitionPolytope/Main.lean#L9) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionPolytope.Peel`](problems/partition-polytope-distances/lean/PartitionPolytope/Peel.lean#L11) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionPolytope.Polytope`](problems/partition-polytope-distances/lean/PartitionPolytope/Polytope.lean#L13) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |
| [`PartitionPolytope.Representatives`](problems/partition-polytope-distances/lean/PartitionPolytope/Representatives.lean#L14) | — | — | `unusedDecidableInType`, `unusedFintypeInType` |

</details>

<details>
<summary>path-cover-route-search/lean · 27 modules · 300 min</summary>

[Lake project](problems/path-cover-route-search/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`RouteSearch.Basic`](problems/path-cover-route-search/lean/RouteSearch/Basic.lean#L12) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.BuildTree`](problems/path-cover-route-search/lean/RouteSearch/BuildTree.lean#L9) | — | — | `style.longLine`, `unreachableTactic`, `unusedDecidableInType`, `unusedSectionVars`, `unusedSimpArgs`, `unusedTactic` |
| [`RouteSearch.Closure`](problems/path-cover-route-search/lean/RouteSearch/Closure.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.Comps`](problems/path-cover-route-search/lean/RouteSearch/Comps.lean#L10) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.CompsStep`](problems/path-cover-route-search/lean/RouteSearch/CompsStep.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.Cuts`](problems/path-cover-route-search/lean/RouteSearch/Cuts.lean#L9) | — | — | `style.longLine`, `unreachableTactic`, `unusedDecidableInType`, `unusedSectionVars`, `unusedSimpArgs`, `unusedTactic` |
| [`RouteSearch.FillC`](problems/path-cover-route-search/lean/RouteSearch/FillC.lean#L11) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.Find`](problems/path-cover-route-search/lean/RouteSearch/Find.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.FindGraph`](problems/path-cover-route-search/lean/RouteSearch/FindGraph.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.InvariantC`](problems/path-cover-route-search/lean/RouteSearch/InvariantC.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.Legal`](problems/path-cover-route-search/lean/RouteSearch/Legal.lean#L10) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.Locate`](problems/path-cover-route-search/lean/RouteSearch/Locate.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.MainC`](problems/path-cover-route-search/lean/RouteSearch/MainC.lean#L9) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.Moves`](problems/path-cover-route-search/lean/RouteSearch/Moves.lean#L9) | — | — | `style.longLine`, `unreachableTactic`, `unusedDecidableInType`, `unusedSectionVars`, `unusedSimpArgs`, `unusedTactic` |
| [`RouteSearch.Need`](problems/path-cover-route-search/lean/RouteSearch/Need.lean#L9) | — | — | `style.longLine`, `unreachableTactic`, `unusedDecidableInType`, `unusedSectionVars`, `unusedSimpArgs`, `unusedTactic` |
| [`RouteSearch.PackedC`](problems/path-cover-route-search/lean/RouteSearch/PackedC.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.Reroot`](problems/path-cover-route-search/lean/RouteSearch/Reroot.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.RerootC`](problems/path-cover-route-search/lean/RouteSearch/RerootC.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.RootedC`](problems/path-cover-route-search/lean/RouteSearch/RootedC.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.Rows`](problems/path-cover-route-search/lean/RouteSearch/Rows.lean#L8) | — | — | `style.longLine`, `unreachableTactic`, `unusedDecidableInType`, `unusedSectionVars`, `unusedSimpArgs`, `unusedTactic` |
| [`RouteSearch.Search`](problems/path-cover-route-search/lean/RouteSearch/Search.lean#L9) | — | — | `style.longLine`, `unreachableTactic`, `unusedDecidableInType`, `unusedSectionVars`, `unusedSimpArgs`, `unusedTactic` |
| [`RouteSearch.Slides`](problems/path-cover-route-search/lean/RouteSearch/Slides.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.Static`](problems/path-cover-route-search/lean/RouteSearch/Static.lean#L9) | — | — | `style.longLine` |
| [`RouteSearch.Tick`](problems/path-cover-route-search/lean/RouteSearch/Tick.lean#L12) | — | — | `style.longLine` |
| [`RouteSearch.TickPow`](problems/path-cover-route-search/lean/RouteSearch/TickPow.lean#L8) | — | — | `style.longLine` |
| [`RouteSearch.Up`](problems/path-cover-route-search/lean/RouteSearch/Up.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`RouteSearch.Walks`](problems/path-cover-route-search/lean/RouteSearch/Walks.lean#L352) | 1,600,000 / 1 | — | `style.longLine`, `unreachableTactic`, `unusedDecidableInType`, `unusedSectionVars`, `unusedSimpArgs`, `unusedTactic` |

</details>

<details>
<summary>pentablock-rational-dilation/lean · 1 module · 300 min</summary>

[Lake project](problems/pentablock-rational-dilation/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`PentablockDilation.Boundary`](problems/pentablock-rational-dilation/lean/PentablockDilation/Boundary.lean#L64) | — | `flexible` × 4 | — |

</details>

<details>
<summary>positive-polynomial-adiabatic-reductions/lean · 10 modules · 300 min</summary>

[Lake project](problems/positive-polynomial-adiabatic-reductions/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`AdiabaticPositivity.ChannelJets`](problems/positive-polynomial-adiabatic-reductions/lean/AdiabaticPositivity/ChannelJets.lean#L47) | 1,600,000 / 1 | — | — |
| [`AdiabaticPositivity.CompressionShift`](problems/positive-polynomial-adiabatic-reductions/lean/AdiabaticPositivity/CompressionShift.lean#L69) | 750,000 / 0 | — | — |
| [`AdiabaticPositivity.DecisionAnalytic`](problems/positive-polynomial-adiabatic-reductions/lean/AdiabaticPositivity/DecisionAnalytic.lean#L105) | 1,700,000 / 7 | — | — |
| [`AdiabaticPositivity.DispersiveTensor`](problems/positive-polynomial-adiabatic-reductions/lean/AdiabaticPositivity/DispersiveTensor.lean#L35) | 1,400,000 / 1 | — | — |
| [`AdiabaticPositivity.GeneratorJets`](problems/positive-polynomial-adiabatic-reductions/lean/AdiabaticPositivity/GeneratorJets.lean#L117) | 900,000 / 0 | `unusedFintypeInType` | — |
| [`AdiabaticPositivity.PhysicalReduction`](problems/positive-polynomial-adiabatic-reductions/lean/AdiabaticPositivity/PhysicalReduction.lean#L53) | 1,200,000 / 1 | — | — |
| [`AdiabaticPositivity.ProjectedRepair`](problems/positive-polynomial-adiabatic-reductions/lean/AdiabaticPositivity/ProjectedRepair.lean#L26) | 600,000 / 0 | — | — |
| [`AdiabaticPositivity.SemigroupCriterion`](problems/positive-polynomial-adiabatic-reductions/lean/AdiabaticPositivity/SemigroupCriterion.lean#L81) | 900,000 / 0 | `unusedFintypeInType` | — |
| [`AdiabaticPositivity.SemigroupSufficiency`](problems/positive-polynomial-adiabatic-reductions/lean/AdiabaticPositivity/SemigroupSufficiency.lean#L30) | 750,000 / 0 | — | — |
| [`AdiabaticPositivity.SemigroupTools`](problems/positive-polynomial-adiabatic-reductions/lean/AdiabaticPositivity/SemigroupTools.lean#L89) | 400,000 / 0 | `unusedFintypeInType` × 2 | — |

</details>

<details>
<summary>projected-competitive-spectral-radius/lean · 1 module · 300 min</summary>

[Lake project](problems/projected-competitive-spectral-radius/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`ProjectedShapley.ConeCompactRate`](problems/projected-competitive-spectral-radius/lean/ProjectedShapley/ConeCompactRate.lean#L14) | 1,200,000 / 1 | — | — |

</details>

<details>
<summary>quantum-reset-speed-limit/lean · 6 modules · 300 min</summary>

[Lake project](problems/quantum-reset-speed-limit/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`ResetSpeedLimit.Extras`](problems/quantum-reset-speed-limit/lean/ResetSpeedLimit/Extras.lean#L11) | — | — | `unusedDecidableInType` |
| [`ResetSpeedLimit.Frame`](problems/quantum-reset-speed-limit/lean/ResetSpeedLimit/Frame.lean#L12) | — | — | `unusedDecidableInType`, `unusedSectionVars` |
| [`ResetSpeedLimit.Hamiltonian`](problems/quantum-reset-speed-limit/lean/ResetSpeedLimit/Hamiltonian.lean#L9) | — | — | `unusedDecidableInType`, `unusedSectionVars` |
| [`ResetSpeedLimit.Main`](problems/quantum-reset-speed-limit/lean/ResetSpeedLimit/Main.lean#L9) | — | — | `unusedDecidableInType`, `unusedSectionVars` |
| [`ResetSpeedLimit.Positivity`](problems/quantum-reset-speed-limit/lean/ResetSpeedLimit/Positivity.lean#L14) | — | — | `unusedDecidableInType`, `unusedSectionVars` |
| [`ResetSpeedLimit.Spectral`](problems/quantum-reset-speed-limit/lean/ResetSpeedLimit/Spectral.lean#L11) | — | — | `unusedDecidableInType`, `unusedSectionVars` |

</details>

<details>
<summary>qubit-mub-blocks/lean · 7 modules · 300 min</summary>

[Lake project](problems/qubit-mub-blocks/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`QubitMub.AlphaNumbers`](problems/qubit-mub-blocks/lean/QubitMub/AlphaNumbers.lean#L1166) | 8,000,000 / 1 | — | — |
| [`QubitMub.BetaFrame`](problems/qubit-mub-blocks/lean/QubitMub/BetaFrame.lean#L20) | 800,000 / 0 | — | — |
| [`QubitMub.BetaWeights`](problems/qubit-mub-blocks/lean/QubitMub/BetaWeights.lean#L90) | 800,000 / 0 | — | — |
| [`QubitMub.Pivot`](problems/qubit-mub-blocks/lean/QubitMub/Pivot.lean#L65) | 800,000 / 0 | — | — |
| [`QubitMub.Three`](problems/qubit-mub-blocks/lean/QubitMub/Three.lean#L163) | 1,600,000 / 1 | — | — |
| [`QubitMub.ThreeNumbers`](problems/qubit-mub-blocks/lean/QubitMub/ThreeNumbers.lean#L566) | 4,000,000 / 1 | — | — |
| [`QubitMub.ThreePivots`](problems/qubit-mub-blocks/lean/QubitMub/ThreePivots.lean#L171) | 1,600,000 / 1 | — | — |

</details>

<details>
<summary>qubit-mub-incompatibility/lean · 7 modules · 300 min</summary>

[Lake project](problems/qubit-mub-incompatibility/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`QubitMub.AlphaNumbers`](problems/qubit-mub-incompatibility/lean/QubitMub/AlphaNumbers.lean#L1166) | 8,000,000 / 1 | — | — |
| [`QubitMub.BetaFrame`](problems/qubit-mub-incompatibility/lean/QubitMub/BetaFrame.lean#L20) | 800,000 / 0 | — | — |
| [`QubitMub.BetaWeights`](problems/qubit-mub-incompatibility/lean/QubitMub/BetaWeights.lean#L90) | 800,000 / 0 | — | — |
| [`QubitMub.Pivot`](problems/qubit-mub-incompatibility/lean/QubitMub/Pivot.lean#L65) | 800,000 / 0 | — | — |
| [`QubitMub.Three`](problems/qubit-mub-incompatibility/lean/QubitMub/Three.lean#L163) | 1,600,000 / 1 | — | — |
| [`QubitMub.ThreeNumbers`](problems/qubit-mub-incompatibility/lean/QubitMub/ThreeNumbers.lean#L566) | 4,000,000 / 1 | — | — |
| [`QubitMub.ThreePivots`](problems/qubit-mub-incompatibility/lean/QubitMub/ThreePivots.lean#L171) | 1,600,000 / 1 | — | — |

</details>

<details>
<summary>qubit-ppt-no-symmetric-extension/lean · 3 modules · 300 min</summary>

[Lake project](problems/qubit-ppt-no-symmetric-extension/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`QubitPPTExtension.Moment`](problems/qubit-ppt-no-symmetric-extension/lean/QubitPPTExtension/Moment.lean#L54) | 4,000,000 / 1 | — | — |
| [`QubitPPTExtension.Reduction`](problems/qubit-ppt-no-symmetric-extension/lean/QubitPPTExtension/Reduction.lean#L62) | — | `unusedDecidableInType`, `unusedFintypeInType` | — |
| [`QubitPPTExtension.SixFails`](problems/qubit-ppt-no-symmetric-extension/lean/QubitPPTExtension/SixFails.lean#L76) | — | `unusedDecidableInType` × 2, `unusedFintypeInType` | — |

</details>

<details>
<summary>small-maximal-sidon-sets/lean · 1 module · 300 min</summary>

[Lake project](problems/small-maximal-sidon-sets/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`SmallMaximalSidon.Curves`](problems/small-maximal-sidon-sets/lean/SmallMaximalSidon/Curves.lean#L70) | 2,000,000 / 1 | — | — |

</details>

<details>
<summary>sparse-moment-extensions/lean · 2 modules · 300 min</summary>

[Lake project](problems/sparse-moment-extensions/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`SparseMomentExtension.LastPure`](problems/sparse-moment-extensions/lean/SparseMomentExtension/LastPure.lean#L159) | 800,000 / 0 | — | — |
| [`SparseMomentExtension.LexRestriction`](problems/sparse-moment-extensions/lean/SparseMomentExtension/LexRestriction.lean#L102) | 800,000 / 0 | — | — |

</details>

<details>
<summary>spider-path-covers/lean · 3 modules · 300 min</summary>

[Lake project](problems/spider-path-covers/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`SpiderPathCovers.Encode`](problems/spider-path-covers/lean/SpiderPathCovers/Encode.lean#L11) | — | — | `unusedFintypeInType` |
| [`SpiderPathCovers.Spider`](problems/spider-path-covers/lean/SpiderPathCovers/Spider.lean#L11) | — | — | `unusedFintypeInType` |
| [`SpiderPathCovers.Tree`](problems/spider-path-covers/lean/SpiderPathCovers/Tree.lean#L11) | — | — | `unusedFintypeInType` |

</details>

<details>
<summary>stabilizer-rank-galois/lean · 1 module · 300 min</summary>

[Lake project](problems/stabilizer-rank-galois/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`StabRankGalois.Upper`](problems/stabilizer-rank-galois/lean/StabRankGalois/Upper.lean#L61) | — | `flexible` × 2 | — |

</details>

<details>
<summary>tree-path-covers/lean · 7 modules · 300 min</summary>

[Lake project](problems/tree-path-covers/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`TreePathCovers.Basic`](problems/tree-path-covers/lean/TreePathCovers/Basic.lean#L12) | — | — | `style.longLine`, `style.openClassical` |
| [`TreePathCovers.Invariant`](problems/tree-path-covers/lean/TreePathCovers/Invariant.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`TreePathCovers.Main`](problems/tree-path-covers/lean/TreePathCovers/Main.lean#L9) | — | — | `style.longLine`, `style.openClassical` |
| [`TreePathCovers.Packed`](problems/tree-path-covers/lean/TreePathCovers/Packed.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`TreePathCovers.Reroot`](problems/tree-path-covers/lean/TreePathCovers/Reroot.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`TreePathCovers.Rooted`](problems/tree-path-covers/lean/TreePathCovers/Rooted.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`TreePathCovers.Static`](problems/tree-path-covers/lean/TreePathCovers/Static.lean#L8) | — | — | `style.longLine`, `style.openClassical` |

</details>

<details>
<summary>tree-slides-not-quadratic/lean · 13 modules · 300 min</summary>

[Lake project](problems/tree-slides-not-quadratic/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`TreeSlides.Basic`](problems/tree-slides-not-quadratic/lean/TreeSlides/Basic.lean#L12) | — | — | `style.longLine`, `style.openClassical` |
| [`TreeSlides.Fill`](problems/tree-slides-not-quadratic/lean/TreeSlides/Fill.lean#L11) | — | — | `style.longLine`, `style.openClassical` |
| [`TreeSlides.Invariant`](problems/tree-slides-not-quadratic/lean/TreeSlides/Invariant.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`TreeSlides.Packed`](problems/tree-slides-not-quadratic/lean/TreeSlides/Packed.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`TreeSlides.Reroot`](problems/tree-slides-not-quadratic/lean/TreeSlides/Reroot.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`TreeSlides.Rooted`](problems/tree-slides-not-quadratic/lean/TreeSlides/Rooted.lean#L8) | — | — | `style.longLine`, `style.openClassical` |
| [`TreeSlides.Upper`](problems/tree-slides-not-quadratic/lean/TreeSlides/Upper.lean#L9) | — | — | `style.longLine`, `style.openClassical` |
| [`TreeSlides.Valve3Count`](problems/tree-slides-not-quadratic/lean/TreeSlides/Valve3Count.lean#L8) | — | — | `style.longLine` |
| [`TreeSlides.Valve3Lower`](problems/tree-slides-not-quadratic/lean/TreeSlides/Valve3Lower.lean#L8) | — | — | `style.longLine` |
| [`TreeSlides.Valve3Route`](problems/tree-slides-not-quadratic/lean/TreeSlides/Valve3Route.lean#L8) | — | — | `style.longLine` |
| [`TreeSlides.ValveKCount`](problems/tree-slides-not-quadratic/lean/TreeSlides/ValveKCount.lean#L8) | — | — | `style.longLine` |
| [`TreeSlides.ValveKLower`](problems/tree-slides-not-quadratic/lean/TreeSlides/ValveKLower.lean#L8) | — | — | `style.longLine` |
| [`TreeSlides.ValveKRoute`](problems/tree-slides-not-quadratic/lean/TreeSlides/ValveKRoute.lean#L8) | — | — | `style.longLine` |

</details>

<details>
<summary>tridisc-tetrablock-least-size-three/lean · 1 module · 300 min</summary>

[Lake project](problems/tridisc-tetrablock-least-size-three/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`TridiscTetrablockParrott.Tridisc.YesReduce`](problems/tridisc-tetrablock-least-size-three/lean/TridiscTetrablockParrott/Tridisc/YesReduce.lean#L49) | 400,000 / 0 | — | — |

</details>

<details>
<summary>wigner-dilation-bounds/lean · 12 modules · 300 min</summary>

[Lake project](problems/wigner-dilation-bounds/lean/) · Default schedule

| Module | Max heartbeats / count ≥ 1,000,000 | Linter exceptions with `in` | Without `in` |
| --- | ---: | --- | --- |
| [`WignerDilation.OperatorProofs.BosonCutoffOrder`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/BosonCutoffOrder.lean#L55) | 800,000 / 0 | — | — |
| [`WignerDilation.OperatorProofs.FockPencilMomentEdge`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/FockPencilMomentEdge.lean#L59) | 700,000 / 0 | — | — |
| [`WignerDilation.OperatorProofs.FockSchur`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/FockSchur.lean#L118) | 600,000 / 0 | — | — |
| [`WignerDilation.OperatorProofs.FockSquareNorm`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/FockSquareNorm.lean#L29) | 600,000 / 0 | — | — |
| [`WignerDilation.OperatorProofs.GUEBosonOrder`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/GUEBosonOrder.lean#L92) | 800,000 / 0 | — | — |
| [`WignerDilation.OperatorProofs.GUECyclicMoments`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/GUECyclicMoments.lean#L25) | 2,000,000 / 1 | — | — |
| [`WignerDilation.OperatorProofs.GUESquareSumMoment`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/GUESquareSumMoment.lean#L13) | 2,000,000 / 1 | — | — |
| [`WignerDilation.OperatorProofs.PencilSupportLimits`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/PencilSupportLimits.lean#L86) | 500,000 / 0 | — | — |
| [`WignerDilation.OperatorProofs.PencilTwoWordMoment`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/PencilTwoWordMoment.lean#L34) | 850,000 / 0 | — | — |
| [`WignerDilation.OperatorProofs.PencilWordCovariance`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/PencilWordCovariance.lean#L157) | 1,000,000 / 1 | — | — |
| [`WignerDilation.OperatorProofs.PencilWordMoment`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/PencilWordMoment.lean#L12) | 700,000 / 0 | — | — |
| [`WignerDilation.OperatorProofs.ScalarMatrixBlock`](problems/wigner-dilation-bounds/lean/WignerDilation/OperatorProofs/ScalarMatrixBlock.lean#L62) | 600,000 / 0 | — | — |

</details>

## Mathlib cache and build trust

The [workflow](.github/workflows/lean.yml) pins the setup action by commit. Each project specifies its Lean toolchain and locks its dependencies in `lake-manifest.json`. The build relies on the GitHub runner, the setup action, the Lean toolchain and the dependency sources. It also trusts the precompiled files supplied by [Mathlib’s build cache](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Cache/SECURITY.md).

Both cache switches on `lean-action` disable that action’s automatic caching. For each selected group, the [verifier](scripts/verified_mathlib_cache.py) invokes the pinned Mathlib executable’s [download-only mode](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Cache/Main.lean#L273-L279) in the first project with `get- --cache-from=master`. It uses a new temporary directory and checks the complete file list and each archive’s SHA-256 against the [committed manifest](scripts/mathlib-cache.sha256). Missing, extra, linked or altered files stop the group before unpacking. Successful groups unpack the verified files, discard the temporary archives and share the dependency directory among projects with matching resolved inputs. CI logs the toolchain, Mathlib revision, manifest digest and verifier digest.

Mathlib’s [cache keys](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Cache/Hashing.lean#L95-L151) identify build inputs. Our 8,690 SHA-256 pins identify the archive bytes in a previously retained snapshot for Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and Lean 4.33.1. We trust that initial snapshot. Matching its bytes provides continuity with that edition, without an upstream signature or independent proof of its contents. Earlier build records retain their original assurance. A change in compression alone can change an archive digest. Review any replacement snapshot separately from the download that failed, including its source and toolchain, and update the pins and verifier together.

To compile the required Mathlib modules locally, start in a fresh checkout of the revision you want to check, with no existing build outputs or shared dependency directory. From the chosen Lake project, keep the committed manifest and replace **both** cache and build commands in the [example](README.md#verify-a-result) with this command.

```sh
LAKE_ARTIFACT_CACHE=false MATHLIB_NO_CACHE_ON_UPDATE=1 lake --no-cache build
```

The first setting disables Lake’s artifact cache for packages inheriting the workspace setting. The second disables [Mathlib’s cache download on dependency updates](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/lakefile.lean#L163-L192). The [Lake option](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/lake/Lake/CLI/Help.lean#L60) disables automatic package cache downloads. This alternative still relies on the installed toolchain and can take substantially longer.

## Build history

The [historical index](scripts/lean-builds.tsv) records the successful build job behind each of the 210 Lake project paths at [bcea06d](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/bcea06da6e70fce0b7b64dacc5a9d82edaa927d7). These paths represent 209 different sets of inputs. The index draws on 26 successful jobs in nine runs. For 36 paths the relevant job passed even though the run as a whole failed or was cancelled.

Each row gives the project path, input digest, source revision, original build path, Git blob ID of the workflow, checked-out commit, run, attempt and job. To inspect a job, open `https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/actions/runs/RUN/job/JOB` using the two numbers in the row. GitHub retains logs for a limited time.

The comparison uses tracked paths relative to the Lake root, file modes, object types and Git object IDs. Only the root `README.md` of each Lake project is excluded. The reader checks these entries directly and records a SHA-256 digest of their sorted JSON representation. The earlier build of `LundbergFamilyCap` was in a separate record. The copy of `ExactUnbalanceEight` inside the combined gaps study matches the standalone project.

The [policy digest](.github/lean-policy) binds acceptance of the historical index to a reviewed workflow and scripts. It is the SHA-256 digest of the UTF-8 output of `git ls-tree -r HEAD -- .github/workflows/lean.yml scripts .github/lean-baseline` without the final newline. The indexed files and index revision remain fixed. Reuse of jobs beyond that index requires matching verification rules. New checks apply to new builds. Historical entries retain their original scope.

The index records a build under the workflow shown in each row. It does not certify identical runner environments, independently verified dependency binaries, an axiom inventory or agreement between the written and formal statements. Daniel Ari Friedman suggested tracing every reused build to its job.
