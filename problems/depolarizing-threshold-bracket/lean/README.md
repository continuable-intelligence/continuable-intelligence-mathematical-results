# The qubit depolarizing threshold: the reach of the symmetrized Schwarz test and the bracket 8/100 ≤ p_th ≤ 1/4

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `DepolarizingThreshold.lean`, which imports every module. The wider bracket here contains the more precise estimates cited below. Its two endpoints are
`DepolarizingThreshold.positiveCapacity_of_le_eight_hundredths` (`DepolarizingThreshold/SoftConcatenation.lean`) and
`DepolarizingThreshold.zeroCapacity_of_quarter_le` (`DepolarizingThreshold/ZeroSide.lean`). The numbering below is that of the note.

## Formal scope

* `depolarizing p` is the Kraus family `√(1 − p) 1, √(p/3) X, √(p/3) Y, √(p/3) Z` of
  `D_p(ρ) = (1 − p) ρ + (p/3)(XρX + YρY + ZρZ)`; `krausPow K m` is the family of `K^{⊗m}` on `Fin m → Fin 2`; `comp K L` is
  the composition (`L` applied before `K`); `IsTracePreserving K` is `∑ K_kᴴ K_k = 1`.
* `entanglementFidelity N` is `⟨Φ|(id ⊗ N)(|Φ⟩⟨Φ|)|Φ⟩` with `Φ = (|00⟩ + |11⟩)/√2`.
* `PositiveCapacity p`: for every `ε > 0` some code of one qubit over some number `m` of uses of `D_p` (trace-preserving encoder
  `E` and decoder `D`, each a finite Kraus family) has entanglement fidelity at least `1 − ε`. `ZeroCapacity p`: some `c < 1` bounds
  the entanglement fidelity of every such code over every `m`. `Statement` is the sentence that the capacity is positive for
  `0 ≤ p < 1/4` and zero for `1/4 ≤ p ≤ 1`, that is, `p_th = 1/4`.
* `adjointMap K X = ∑ K_kᴴ X K_k` is the Heisenberg map; `SchwarzTest K` says that `Φ(L Lᴴ + Lᴴ L) − 2 Φ(L) Φ(L)ᴴ` is positive
  semidefinite for every `L`, with `Φ = adjointMap K`.
* All four laws in Theorem 6 quantify over block length. `NormLaw p` and `KappaLaw p` test pairs of Hermitian contractions.
  `DualBlochLaw p` also quantifies over the trace-preserving encoder and two distinct nonidentity Pauli axes.
  `BlochLaw p` uses two such axes and quantifies over trace-preserving encoders and decoders. The decoder determines the two contractions.
* `pauliKer x y z` is the Heisenberg kernel of the Pauli channel whose map has eigenvalues `(x, y, z)` on `(X, Y, Z)`; `CodeKer N χ`
  says that some code over uses of `N` has Heisenberg kernel `χ`; `concatLevel` is the level map
  `(x, y, z) ↦ (z³, (3z²y − y³)/2, (3x − x³)/2)`; `InBox δ v` is `1 − δ ≤ x, z ≤ 1` and `1 − 2δ ≤ y ≤ 1`.
* `InIntervalBox xl xu yl yu zl zu v` is the two-sided box `xl ≤ x ≤ xu`, `yl ≤ y ≤ yu`, `zl ≤ z ≤ zu`.
* `CodeKerOutput` is `CodeKer` with any finite output alphabet of the decoder; `softBitFlipDecoder t g` is the bit-flip decoder that reads the input
  flags and the syndrome, applies the correction pattern or its complement by the rule `t` and writes the output flag `g`;
  `weightedPauliKer t x y z` is a flag block of a flagged Pauli channel with weight `t`.
* `FlagLaw` is a law of (Pauli error, flag), the eight weights of `I, X, Y, Z` with flag `0` and with flag `1`; `softLevel v` is
  one level of the bit-flip code after the flagged Hadamard exchange, decoded by the fixed table `softT` (correct the complement of
  the indicated pattern exactly when the syndrome is nonzero, the indicated site has flag `0` and the other two have flag `1`) and
  the output flag `softG` (`1` exactly when the syndrome is nonzero); `SoftCode N v` says that some code over uses of `N` with a
  flagged output has the flagged Pauli kernel of `v`.
* `complMap K` is the complementary channel `ρ ↦ (tr(K_k ρ K_lᴴ))_{k l}`; `FidelityBound p m` is the fidelity condition of Proposition 10(b), with
  the root fidelity given by its semidefinite form (`F(ρ, σ) ≥ t` iff some `X` makes `[[ρ, X], [Xᴴ, σ]]` positive with `Re tr X ≥ t`).
* `MaxLaw p₀`: some real invariant `Λ` of square Kraus families on finite types is unchanged by `relabelKraus`, obeys
  `Λ (tensor K L) ≤ max (Λ K) (Λ L)`, gives `SchwarzTest K` from `Λ K ≤ 1/2`, and has `Λ (depolarizing p₀) ≤ 1/2`.
* `halfErasure` is the channel `ρ ↦ ρ/2 + tr(ρ) |2⟩⟨2|/2` on `ℂ³`; `tensor K L` is the family of `K ⊗ L`; `HalfErasure.Plateau p` is
  `∀ m, SchwarzTest (tensor (krausPow (depolarizing p) m) halfErasure)`.
* `schwarzThreshold m` is the infimum of the `p ∈ [0, 3/4]` with `SchwarzTest (krausPow (depolarizing p) m)`.
* `DecomposableWith a b c m`: some `P Q : (Fin m → Fin 5) → ℝ` have positive semidefinite `labelMatrix P`, `labelMatrix Q` and
  `∏ a (f i) + ∏ b (f i) − 2 ∏ c (f i) = P f + swapImage Q f` for every `f`; `labelMatrix X` places `X f` at the label pair
  `(pairOne ∘ f, pairTwo ∘ f)`, `pairOne = (0, 0, 1, 1, 2)`, `pairTwo = (0, 1, 0, 1, 2)`; `swapImage Q f = ∑ g, Q g ∏ gammaNine (g i) (f i)`.
  `DecomposableAt p m` is `DecomposableWith` at the site vectors `siteVecOne`, `siteVecTwo`, `siteVecThree` of `η = 1 − 4p/3`.
* `schwarzValue K x L = xᴴ (Φ(L Lᴴ + Lᴴ L) − 2 Φ(L) Φ(L)ᴴ) x`; `LevelTwoSOS K`: positive semidefinite `P`, `Q` with
  `‖x‖² schwarzValue K x L = zᴴ P z + z_Bᴴ Q z_B`, `z = secondVec x L = x ⊗ x ⊗ conj vec L`, `z_B = secondVecB x L = x ⊗ x ⊗ vec L`.
* `PairFormTest K Ψ₁ Ψ₂`: `Ψ₁(H₁²) + Ψ₂(H₂²) − Φ(H₁ + iH₂) Φ(H₁ + iH₂)ᴴ` is positive semidefinite for all Hermitian `H₁`, `H₂`;
  `sldGain ρ Y L = 2 Re tr(Lᴴ Y) − Re tr(ρ (L Lᴴ + Lᴴ L))`.
* `HalfErasure.ValuedRecursionCertificate … η` is a valued recursion certificate of the half-erasure channel: generators in the
  decomposable cone of the erasure site whose weighted sums give `eOne`, `eTwo` and `2 • eThree`, rewritten after one more use of `D_p` (`η = 1 − 4p/3`).

## The numbered statements

* Theorem 1. `positiveCapacity_of_le_eight_hundredths`: `0 ≤ p ≤ 8/100 → PositiveCapacity p`; `zeroCapacity_of_quarter_le`:
  `1/4 ≤ p ≤ 1 → ZeroCapacity p`.
* Theorem 2. `zeroCapacity_iff_not_positiveCapacity`, `positiveCapacity_anti` (downward closure on `[0, 3/4]`),
  `statement_iff_positiveCapacity` and `statement_iff_seq` (`Statement ↔ ∀ k, PositiveCapacity (1/4 − 1/(k + 4))`).
* Theorem 3. `fidelity_code_le`: a trace-preserving `N` that passes `SchwarzTest` bounds every code by `(2 + 3√2)/8`;
  `zeroCapacity_of_schwarzTest`.
* Proposition 4. `schwarzTest_iff_pauli_pair`, `schwarzTest_depolarizing_iff` (`SchwarzTest (depolarizing p) ↔ 2 (1 − 4p/3)² ≤ 1`),
  `schwarzTest_krausPow_mono`, `schwarzTest_depolarizing_mono`, `le_of_schwarzTest`.
* Proposition 5. `schwarzTest_of_twoExtension`, `schwarzTest_of_ppt`, `schwarzTest_quarter`, `schwarzTest_one`,
  `schwarzTest_of_quarter_le_of_le_one`.
* Theorem 6. `normLaw_of_schwarzTest`, `kappaLaw_of_normLaw`, `dualBlochLaw_of_kappaLaw`, `blochLaw_of_dualBlochLaw`,
  `zeroCapacity_of_blochLaw`; the frontier `kappaLaw_frontier` and `quarterFrontier_le_of_blochLaw` (`3(2 − √2)/8 ≤ p`).
* Lemma 7. `bitFlipCode_pauliKer`, `heisKernel_hadamardConj`, `codeKer_nest`, `codeKer_concatLevel`, `entanglementFidelity_of_pauliKer`.
* Lemma 8. `inBox_two` (`InBox δ v → InBox (27/2 δ²) (concatLevel (concatLevel v))` for `0 ≤ δ ≤ 1/15`), `inBox_iter_of_inBox`; at `p = 1/20`,
  `inBox_iter`, `codeKer_iter`, `positiveCapacity_one_twentieth`; at `p = 7/100`, `concatLevel_step` (two-sided bounds `InIntervalBox` pass through
  one level), `inBox_seven_eight` (eight levels from `η = 68/75` reach `InBox (1/15)`), `codeKer_iter_seven`,
  `positiveCapacity_seven_hundredths`, `positiveCapacity_of_le_seven_hundredths`.
* Proposition 9. `codeKerOutput_nest`, `heisKernel_flagDrop`, `codeKer_of_codeKerOutput_flag`, `softBitFlipDecoder_isTracePreserving`, `heisKernel_softBitFlip`,
  `heisKernel_flagHadamardConj`; (e) `heisKernel_softLevel` (one soft level acts on flagged Pauli kernels by `softLevel`), `softLevel_le`
  (monotone on nonnegative laws), `softLevel_total` (total mass cubed), `softCode_level`, `codeKer_of_softCode` (the flag drop),
  `inBox_soft_eight` (eight soft levels from `D_{8/100}` reach `InBox (1/15)`), `positiveCapacity_eight_hundredths`.
* Proposition 10. `not_positive_simulator` (`0 ≤ p < 1/4`), `not_fidelityBound_two` (`0 ≤ p < 1121/5000`), `kappaLaw_of_fidelityBound`.
* Theorem 11. `not_schwarzTest_of_le_frontier` (`0 ≤ p ≤ 22139/100000`, `3 ≤ m`), `not_schwarzTest_three_frontier`, `schwarzTest_three_lowPoint`,
  `schwarzTest_three_of_lowPoint_le` (`23/100 ≤ p ≤ 3/4`).
* Theorem 12. `schwarzTest_six`, `schwarzTest_seven`, `schwarzTest_of_seven` (`m ≤ 7`, `47/200 ≤ p ≤ 3/4`), `schwarzThreshold_seven_le`.
* Theorem 13. `maxLaw_iff` (`0 ≤ p₀ ≤ 1`), `frontier_lt_of_maxLaw`, `maxLaw_quarter`, `not_statement_of_maxLaw`.
* Theorem 14. `HalfErasure.schwarzTest_halfErasure_iff`, `HalfErasure.schwarzTest_two_uses_iff` (`0 ≤ p ≤ 3/4`, `(2 − 4p/3)³ − 4(2 − 4p/3) + 2 ≤ 0`),
  `HalfErasure.cubic_nonpos_of_schwarzTest_uses`, `HalfErasure.zeroCapacity_of_plateau`, `HalfErasure.not_statement_of_plateau`.
* Theorem 15. `schwarzTest_of_decomposableAt`, `zeroCapacity_of_decomposableAt_le`, `decomposableAt_mono`, `decomposableAt_of_le`,
  `decomposableAt_quarter`, `decomposableAt_twelve`, `decomposableAt_of_twelve_le`, `not_decomposableAt_of_le_edge`,
  `decomposableAt_six_edge_bracket`, `not_decomposableAt_of_le_frontier`.
* Theorem 16. `schwarzTest_of_levelTwoSOS`, `levelTwoSOS_krausPow_of_succ`, `levelTwoSOS_of_quarter_le`, `not_levelTwoSOS_depolarizing_of_le`,
  `zeroCapacity_of_levelTwoSOS`.
* Proposition 17. `pairFormTest_iff_schwarzTest`, `schwarzTest_iff_sldGain`.
* Proposition 18. `HalfErasure.ValuedRecursionCertificate.zeroCapacity_of_le`, `HalfErasure.isEmpty_valuedRecursionCertificate_of_lt_quarter`.

| Note | Lean declarations |
| --- | --- |
| Theorem 1 | `DepolarizingThreshold.positiveCapacity_of_le_eight_hundredths`, `DepolarizingThreshold.positiveCapacity_eight_hundredths`, `DepolarizingThreshold.zeroCapacity_of_quarter_le`, `DepolarizingThreshold.positiveCapacity_zero`, `DepolarizingThreshold.PositiveCapacity`, `DepolarizingThreshold.ZeroCapacity`, `DepolarizingThreshold.depolarizing`, `DepolarizingThreshold.entanglementFidelity` |
| Theorem 2 | `DepolarizingThreshold.zeroCapacity_iff_not_positiveCapacity`, `DepolarizingThreshold.positiveCapacity_anti`, `DepolarizingThreshold.statement_iff_positiveCapacity`, `DepolarizingThreshold.statement_iff_seq`, `DepolarizingThreshold.Statement`, `DepolarizingThreshold.not_statement_of_zeroCapacity` |
| Theorem 3 | `DepolarizingThreshold.fidelity_code_le`, `DepolarizingThreshold.const_lt_one`, `DepolarizingThreshold.zeroCapacity_of_schwarzTest`, `DepolarizingThreshold.schwarzTest_comp`, `DepolarizingThreshold.fidelity_le_of_schwarzTest_qubit`, `DepolarizingThreshold.SchwarzTest`, `DepolarizingThreshold.adjointMap` |
| Proposition 4 | `DepolarizingThreshold.schwarzTest_iff_pauli_pair`, `DepolarizingThreshold.schwarzTest_depolarizing_iff`, `DepolarizingThreshold.schwarzTest_krausPow_mono`, `DepolarizingThreshold.schwarzTest_depolarizing_mono`, `DepolarizingThreshold.le_of_schwarzTest`, `DepolarizingThreshold.adjointMap_depolarizing` |
| Proposition 5 | `DepolarizingThreshold.schwarzTest_of_twoExtension`, `DepolarizingThreshold.schwarzTest_of_ppt`, `DepolarizingThreshold.schwarzTest_krausPow_of_extension`, `DepolarizingThreshold.schwarzTest_quarter`, `DepolarizingThreshold.schwarzTest_of_quarter_le`, `DepolarizingThreshold.schwarzTest_one`, `DepolarizingThreshold.schwarzTest_of_quarter_le_of_le_one` |
| Theorem 6 | `DepolarizingThreshold.NormLaw`, `DepolarizingThreshold.KappaLaw`, `DepolarizingThreshold.DualBlochLaw`, `DepolarizingThreshold.BlochLaw`, `DepolarizingThreshold.normLaw_of_schwarzTest`, `DepolarizingThreshold.kappaLaw_of_normLaw`, `DepolarizingThreshold.dualBlochLaw_of_kappaLaw`, `DepolarizingThreshold.blochLaw_of_dualBlochLaw`, `DepolarizingThreshold.zeroCapacity_of_blochLaw`, `DepolarizingThreshold.kappaLaw_frontier`, `DepolarizingThreshold.quarterFrontier_le_of_blochLaw`, `DepolarizingThreshold.not_statement_of_normLaw` |
| Lemma 7 | `DepolarizingThreshold.bitFlipCode_pauliKer`, `DepolarizingThreshold.heisKernel_hadamardConj`, `DepolarizingThreshold.codeKer_nest`, `DepolarizingThreshold.codeKer_concatLevel`, `DepolarizingThreshold.concatLevel`, `DepolarizingThreshold.CodeKer`, `DepolarizingThreshold.pauliKer`, `DepolarizingThreshold.entanglementFidelity_of_pauliKer`, `DepolarizingThreshold.heisKernel_depolarizing_eq_pauliKer` |
| Lemma 8 | `DepolarizingThreshold.InBox`, `DepolarizingThreshold.inBox_two`, `DepolarizingThreshold.inBox_iter`, `DepolarizingThreshold.codeKer_iter`, `DepolarizingThreshold.positiveCapacity_one_twentieth`, `DepolarizingThreshold.positiveCapacity_of_le_one_twentieth`, `DepolarizingThreshold.InIntervalBox`, `DepolarizingThreshold.concatLevel_step`, `DepolarizingThreshold.inBox_seven_eight`, `DepolarizingThreshold.inBox_iter_of_inBox`, `DepolarizingThreshold.codeKer_iter_seven`, `DepolarizingThreshold.positiveCapacity_seven_hundredths`, `DepolarizingThreshold.positiveCapacity_of_le_seven_hundredths` |
| Proposition 9 | `DepolarizingThreshold.CodeKerOutput`, `DepolarizingThreshold.codeKerOutput_nest`, `DepolarizingThreshold.heisKernel_flagDrop`, `DepolarizingThreshold.codeKer_of_codeKerOutput_flag`, `DepolarizingThreshold.softBitFlipDecoder`, `DepolarizingThreshold.softBitFlipDecoder_isTracePreserving`, `DepolarizingThreshold.heisKernel_softBitFlip`, `DepolarizingThreshold.weightedPauliKer`, `DepolarizingThreshold.heisKernel_flagHadamardConj`, `DepolarizingThreshold.FlagLaw`, `DepolarizingThreshold.softLevel`, `DepolarizingThreshold.heisKernel_softLevel`, `DepolarizingThreshold.softLevel_le`, `DepolarizingThreshold.softLevel_total`, `DepolarizingThreshold.SoftCode`, `DepolarizingThreshold.softCode_level`, `DepolarizingThreshold.codeKer_of_softCode`, `DepolarizingThreshold.inBox_soft_eight` |
| Proposition 10 | `DepolarizingThreshold.complMap`, `DepolarizingThreshold.not_positive_simulator`, `DepolarizingThreshold.FidelityBound`, `DepolarizingThreshold.not_fidelityBound_two`, `DepolarizingThreshold.kappaLaw_of_fidelityBound` |
| Theorem 11 | `DepolarizingThreshold.not_schwarzTest_three_frontier`, `DepolarizingThreshold.not_schwarzTest_of_le_frontier`, `DepolarizingThreshold.schwarzTest_three_lowPoint`, `DepolarizingThreshold.schwarzTest_three_of_lowPoint_le` |
| Theorem 12 | `DepolarizingThreshold.schwarzTest_six`, `DepolarizingThreshold.schwarzTest_seven`, `DepolarizingThreshold.schwarzTest_of_seven`, `DepolarizingThreshold.schwarzThreshold`, `DepolarizingThreshold.schwarzThreshold_seven_le` |
| Theorem 13 | `DepolarizingThreshold.MaxLaw`, `DepolarizingThreshold.maxLaw_iff`, `DepolarizingThreshold.frontier_lt_of_maxLaw`, `DepolarizingThreshold.maxLaw_quarter`, `DepolarizingThreshold.not_statement_of_maxLaw` |
| Theorem 14 | `DepolarizingThreshold.halfErasure`, `DepolarizingThreshold.HalfErasure.schwarzTest_halfErasure_iff`, `DepolarizingThreshold.HalfErasure.schwarzTest_two_uses_iff`, `DepolarizingThreshold.HalfErasure.cubic_nonpos_of_schwarzTest_uses`, `DepolarizingThreshold.HalfErasure.Plateau`, `DepolarizingThreshold.HalfErasure.zeroCapacity_of_plateau`, `DepolarizingThreshold.HalfErasure.not_statement_of_plateau` |
| Theorem 15 | `DepolarizingThreshold.DecomposableWith`, `DepolarizingThreshold.DecomposableAt`, `DepolarizingThreshold.schwarzTest_of_decomposableAt`, `DepolarizingThreshold.zeroCapacity_of_decomposableAt_le`, `DepolarizingThreshold.decomposableAt_mono`, `DepolarizingThreshold.decomposableAt_of_le`, `DepolarizingThreshold.decomposableAt_quarter`, `DepolarizingThreshold.decomposableAt_twelve`, `DepolarizingThreshold.decomposableAt_of_twelve_le`, `DepolarizingThreshold.not_decomposableAt_of_le_edge`, `DepolarizingThreshold.decomposableAt_six_edge_bracket`, `DepolarizingThreshold.not_decomposableAt_of_le_frontier` |
| Theorem 16 | `DepolarizingThreshold.LevelTwoSOS`, `DepolarizingThreshold.schwarzTest_of_levelTwoSOS`, `DepolarizingThreshold.levelTwoSOS_krausPow_of_succ`, `DepolarizingThreshold.levelTwoSOS_of_quarter_le`, `DepolarizingThreshold.not_levelTwoSOS_depolarizing_of_le`, `DepolarizingThreshold.zeroCapacity_of_levelTwoSOS` |
| Proposition 17 | `DepolarizingThreshold.PairFormTest`, `DepolarizingThreshold.pairFormTest_iff_schwarzTest`, `DepolarizingThreshold.sldGain`, `DepolarizingThreshold.schwarzTest_iff_sldGain` |
| Proposition 18 | `DepolarizingThreshold.HalfErasure.ValuedRecursionCertificate`, `DepolarizingThreshold.HalfErasure.ValuedRecursionCertificate.zeroCapacity_of_le`, `DepolarizingThreshold.HalfErasure.isEmpty_valuedRecursionCertificate_of_lt_quarter` |

## Outside the Lean project

### Comparison with the quantity of the question

The question is posed for the quantum capacity `Q(D_p)`. `ZeroCapacity p` gives `Q(D_p) = 0` by an elementary argument, and
`PositiveCapacity p` gives `Q(D_p) > 0` through the quantum coding theorem (Lloyd, Shor, Devetak); both transfers are argued in the
note.

### Relation to the literature

#### Known results re-proved in Lean

- [Goel, 13 December 2026, v1.04](https://zenodo.org/records/25162753), Sections 2, 5 and 6.1, states the all-powers criterion for zero capacity, the two-extension and positive-partial-transpose criteria, and the one- and two-use unassisted transition $`2\eta^2=1`$. We prove the zero-capacity implication (`zeroCapacity_of_schwarzTest`), Proposition 5 and the depolarizing specialization of Proposition 4.
- The no-cloning upper bound $`1/4`$ goes back to Bruß et al. and Cerf. Here `zeroCapacity_of_quarter_le` uses a symmetric cloner and the test.

#### Also proved in Lean

- Theorem 3 gives the explicit one-qubit fidelity bound $`(2+3\sqrt2)/8`$. Proposition 4 gives the full pair criterion for Pauli-diagonal qubit channels. For a related norm involving two observables in the CHSH inequality, see Goel, Section 4.1. Here the dual Bloch and Bloch laws connect the norm bound to the explicit fidelity estimate.
- Theorem 11 verifies failure for $`0\le p\le22139/100000`$ and $`m\ge3`$ with an integer witness and proves the test for $`m=3`$ and $`23/100\le p\le3/4`$. The two estimates enclose the more precise three-use transition reported by Aharodni.
- The positive lower end $`8/100`$ comes from a concatenated code whose decoder passes a reliability flag (`positiveCapacity_of_le_eight_hundredths`). The hashing range already implies positivity there. The explicit construction and its verification are the point of this bound.

#### Literature and scope

[Ahmed et al., v3](https://arxiv.org/abs/2609.39747v3) report a numerical lower estimate of $`0.2029161`$. [Yu, 12 December](https://zenodo.org/records/25136214) and [Ahmed et al., 21 December, Table I](https://arxiv.org/abs/2612.35474v1) report positive capacity for $`0\le p<3(1-1/\sqrt2)/4\approx0.2196699`$. Goel, Section 6.5, reports positivity through $`11069611/50000000=0.22139222`$ using a three-use witness and a transfer to positive coherent information. We have not verified that transfer. [Yan and Gan, 23 December, p. 2](https://hexagonmath.org/pdf/2612.06437v1#page=2) treat the proposed transfer to positive capacity as conditional.

For the Schwarz test at a fixed block length, [Aharodni, 26 December](https://github.com/qqhgdkktu/mathematical-proofs/tree/bdb01a59b7726bd7011a9bdaaa2aecbcc44f712e/tasks/depolarizing-threshold) reports computer-assisted bounds $`q_3=q_4\approx0.221392221577`$ and $`q_5<0.221493956`$. For six through eight uses, the reported tests cover restricted input classes, including vectors with at most three nonzero coordinates in a product basis. Our six- and seven-use result allows arbitrary inputs. A bound on a finite-use test alone does not determine capacity. The December reports are unrefereed. We have not independently reproduced the external bounds.

The note relates the two operational predicates to $`Q(\mathcal D_p)`$. The zero-capacity direction is elementary. The positive direction uses the quantum coding theorem of Lloyd, Shor and [Devetak](https://arxiv.org/abs/quant-ph/0304127). These transfers are outside Lean.

For background see [Bruß et al.](https://arxiv.org/abs/quant-ph/9705038) and Cerf, [Phys. Rev. Lett. 84 (2000), 4497](https://doi.org/10.1103/PhysRevLett.84.4497), on no-cloning, Bennett et al., [Phys. Rev. A 54 (1996), 3824](https://doi.org/10.1103/PhysRevA.54.3824), on hashing, [DiVincenzo, Shor and Smolin](https://arxiv.org/abs/quant-ph/9706061) on degenerate codes, Rahn, Doherty and Mabuchi, [Phys. Rev. A 66 (2002), 032304](https://doi.org/10.1103/PhysRevA.66.032304), on effective channels, Poulin, [Phys. Rev. A 74 (2006), 052333](https://doi.org/10.1103/PhysRevA.74.052333), on soft decoding, and [Beigi](https://arxiv.org/abs/1210.1689) on quantum maximal correlation.

### Argued in the note

* The two transfers between `PositiveCapacity`, `ZeroCapacity` and `Q(D_p)`.
* The fixed rational certificates (Theorems 11, 12 and 15) were found by numerical convex programs; the kernel checks the
  rounded exact objects. Decimal values such as `p_E ≈ 0.2436518` are evaluations of exact numbers and enter no proof.

### Reading of the source

* In the convention of Ahmed et al., `D_p` applies each of `X`, `Y`, `Z` with probability `p/3`; `p_th` is the supremum of the
  `p` with `Q(D_p) > 0`; the operational notions of this project are compared with `Q` in the note.