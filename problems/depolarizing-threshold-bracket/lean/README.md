# The qubit depolarizing threshold: the reach of the symmetrized Schwarz test and the bracket 8/100 ≤ p_th ≤ 1/4

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `DepolarizingThreshold.lean`, which imports every module. The two ends of the bracket are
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
* `NormLaw p`, `KappaLaw p`, `DualBlochLaw p` and `BlochLaw p` are the norm law, the kappa law, the dual Bloch law and the Bloch law of
  Theorem 6 of the note, each quantified over every number of uses and every pair of Hermitian contractions (and, for the last two,
  every code).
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

## Outside the Lean project

### Comparison with the quantity of the question

The question is posed for the quantum capacity `Q(D_p)`. `ZeroCapacity p` gives `Q(D_p) = 0` by an elementary argument, and
`PositiveCapacity p` gives `Q(D_p) > 0` through the quantum coding theorem (Lloyd, Shor, Devetak); both transfers are argued in the
note.

### Cited from the literature

* The question (the threshold `p_th` "is not known exactly", p. 1), the bracket `0.2029161 ≤ p_th ≤ 1/4`, the hashing bound
  `0.18929`: R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky,
  D. Leung, L. Schaeffer and G. Smith, arXiv:2609.39747v3.
* The lower bound `0.2196699`, and unrefereed claims not verified here: Ahmed et al., arXiv:2612.35474v1
  (21 December 2026), report improving 0.2029161 to 0.2196699; Yi Yu, Zenodo 10.5281/zenodo.25136213 (12 December 2026), proves
  positive capacity for `0 ≤ p < 3(1 − 1/√2)/4 = 0.2196699141`. Goel, Hexagon hexagon:2612.01781v1 and Zenodo
  10.5281/zenodo.25162753 (13 December 2026, unrefereed), claims positive capacity for all `0 ≤ p ≤ 11069611/50000000 = 0.22139222`
  together with the Schwarz criterion; Aharodni (21 December 2026, unrefereed,
  https://mikitaaharodni.com/papers/depolarizing-threshold/2026-12-21/quadratic.pdf) gives a computer-assisted proof that the
  symmetrized quadratic test has `q3 = q4 = 0.221392221577…` and `q5 < 0.221494976`, while stating that the positive-capacity
  threshold remains open; Yan–Gan, Hexagon hexagon:2612.06437v1 (23 December 2026), calls the transfer to positive capacity
  "proposed" and the exact unassisted threshold open. The proved bracket `8/100 ≤ p_th ≤ 1/4` and Lean declarations are unaffected.
* The upper end `1/4` by no-cloning: D. Bruß, D. P. DiVincenzo, A. Ekert, C. A. Fuchs, C. Macchiavello and J. A. Smolin, Phys. Rev. A
  57 (1998), 2368, arXiv:quant-ph/9705038 (cited from Ahmed et al.). Degenerate codes above the hashing bound: D. P. DiVincenzo,
  P. W. Shor and J. A. Smolin, Phys. Rev. A 57 (1998), 830, arXiv:quant-ph/9706061 (cited from Ahmed et al.).
* The quantum coding theorem: I. Devetak, IEEE Trans. Inf. Theory 51 (2005), 44–55, arXiv:quant-ph/0304127, with S. Lloyd and
  P. W. Shor (cited, not read). The quantum maximal correlation: S. Beigi, J. Math. Phys. 54 (2013), 082202, arXiv:1210.1689 (cited,
  not read).

### Argued in the note

* The two transfers between `PositiveCapacity`, `ZeroCapacity` and `Q(D_p)`.

### Reading of the source

* In the convention of Ahmed et al., `D_p` applies each of `X`, `Y`, `Z` with probability `p/3`; `p_th` is the supremum of the
  `p` with `Q(D_p) > 0`; the operational notions of this project are compared with `Q` in the note.
