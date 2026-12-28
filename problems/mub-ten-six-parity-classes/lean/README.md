# Mutually unbiased bases in dimensions 10 and 6: three bases, a reduction to triples, and 2-adic parity laws

## Build

This folder holds two Lake projects, `MubTenMaximum` (dimension 10) and `MubSixMaximum` (dimension 6). Each is pinned to the
Lean toolchain `leanprover/lean4:v4.33.1` and to one Mathlib commit (`lake-manifest.json`), and each builds on its own. Install
[Elan](https://github.com/leanprover/elan) and run, from this directory:

```sh
cd MubTenMaximum && lake exe cache get && lake build && cd ..
cd MubSixMaximum && lake exe cache get && lake build && cd ..
```

The entry points are `MubTenMaximum/MubTenMaximum.lean` and `MubSixMaximum/MubSixMaximum.lean`. The value `N(10) = 3` is the
proposition `MubTenMaximum.Statement` (`MubTenMaximum/Statement.lean`); `MubTenMaximum.statement_iff_U10 : Statement ↔ U10`
(`MubTenMaximum/Reduction.lean`) reduces it to one formula on triples, and `MubTenMaximum.three_mem : 3 ∈ mubSizes 10`
(`MubTenMaximum/ChirpBasis.lean`) is its lower half. The same holds in dimension six with `MubSixMaximum.Statement`,
`MubSixMaximum.statement_iff_U6` and `MubSixMaximum.three_mem`. The numbering below is that of the note.

## Formal scope

* `Unbiased U V` (`Statement.lean`): `‖(Uᴴ V) i j‖² = 1/d` for all `i, j`. For unitary `U, V` the columns are two orthonormal bases
  whose overlaps all have squared modulus `1/d`.
* `mubSizes d` (`Sanity.lean`): the set of `m` for which `m` unitary matrices of order `d` are pairwise unbiased.
* `Statement`: `IsGreatest` of that set (with `d = 10`, resp. `6`) is `3`, that is `N(d) = 3`.
* `U10`, `U6` (`Reduction.lean`): no three unitary matrices of order `d`, each unbiased to `1`, are pairwise unbiased.
* `chirpBasis` (`ChirpBasis.lean`): `diag(e^{πik²/d}) F_d`, with `F_d` the Fourier matrix `fourier d`.
* `gaussPar` (`TwoAdicParity.lean`): the ring map `ℤ[i] → 𝔽₂[ε]/(ε²)`, `a + bi ↦ (a + b) + bε`; `psi2` (`RamifiedParity.lean`): the ring map
  `ℤ[√-2] → 𝔽₂[ε]/(ε²)`, `a + b√-2 ↦ a + bε`.
* `GaussRational H`: `L √d H` is a matrix over `ℤ[i]` for some odd `L`. `QiEntries H`: every entry of `√d H` lies in `ℚ(i)`.
  `EmbEntries r2_mul_self H`: every entry of `√d H` lies in `ℚ(√-2)`. `Q3Entries H`: every entry of `√d H` lies in `ℚ(√-3)`.
  `EmbEntries r15_mul_self H` (`SqrtNegFifteen.lean`): every entry of `√10 H` lies in `ℚ(√-15)`. `FrameResidues A B`
  (`FiveAdicFrames.lean`): residue data of four frames modulo `ϖ²` at the ramified place over `5`, with `ϖ = √-15`.
* `signInv B e = B diag(e) Bᴴ`; `BalancedSigns e`: entries `±1` with sum `0`; `KRel s`: `s 0, s 1, s 2` pairwise anticommute and `s 3`
  anticommutes with `s 0 * s 1 * s 2`; `KPrime d`: every quadruple `1, H₁, H₂, H₃` of pairwise unbiased unitaries of order `d` carries
  balanced signs whose involutions satisfy `KRel`; `ARel`: three pairwise anticommuting matrices.
* `IsConference C`: an integer matrix, symmetric, zero on the diagonal, `±1` off it, with `C C = (n - 1) 1`; `paley9` is one of order
  `10`; `turyn C = (C + i 1)/√n`; `turynTen = turyn paley9`.
* `confC C`: `C` over `ℂ`; `eigP C a = (C + a)/(2a)` and `eigQ C a = (a - C)/(2a)`, the eigenprojections for `a² = n - 1`.
  `FlatPair u`: `|u x| = 1` and `|(turynTenᴴ u) j|² = 1` for all `x, j`. `StarSplit D u`: `u` unimodular and `u = s + o` with
  `paley9 s = λ s` supported on the star of `D` and `paley9 o = -λ o` supported off it, for the ten stars of the table `starData`.
  `vPlus = (1, 1, 1, 1, -1, -1, -1, 1, 1, 1)`; `mixVec ω` the vector `p + ω q` of the note, Theorem 10(g).

Namespaces: every name below lies in `MubTenMaximum` (folder `MubTenMaximum`) or `MubSixMaximum` (folder `MubSixMaximum`). The
parity laws stated for every `d = 2m` with `m` odd are proved in the project for dimension six and repeated in the project for
dimension ten, where their instances at `d = 10` are added.

* Theorem 1. `three_mem` (both projects): `1`, `fourier d`, `chirpBasis` are pairwise unbiased unitaries, with the law
  `gauss_sq : ‖∑ k : Fin 10, ee (k² + 2 s k)‖² = 10` and `gauss_sq6` (the same at order 6).
* Theorem 2. `normal_form`, `four_mem_iff` (every `d`), `statement_iff_U10 : Statement ↔ U10`, `statement_iff_U6 : Statement ↔ U6`,
  `not_statement_of_four_mem`.
* Theorem 3. `parity_two_step`: for every commutative star ring `R` with `ψ : R →+* 𝔽₂[ε]/(ε²)`, `ψ ∘ star = ψ`, `ψ κ = ε`, and matrices with
  entries of odd `ψ`-image, `Ey * Yyz = κ • Ez` and `Yxy * Eyᴴ = κ • Exᴴ` give `ψ ((Yxy * Yyz) a c) = 0`.
* Theorem 4. `gauss_two_step`, `gauss_no_three`, `no_three_gaussRational` (every odd `m`), `gaussRational_of_qiEntries`,
  `no_four_qi` (every odd `m`), `no_four_qi_ten`, `U10_qi`, `U6_gaussRational`.
* Theorem 5. `parity_no_three`, `no_three_sqrtNegTwo` (every odd `m`), `U6_sqrtNegTwo`, `U10_sqrtNegTwo`.
* Theorem 6. `ne_mul_star_of_odd_valuation`, `no_int_norm_three`, `no_pair_sqrtNegThree` (every odd `m`) with the instances at 6 and 10;
  `no_int_norm_negTwo`, `no_pair_sqrtNegTwo_of_prime`, `no_pair_sqrtNegTwo_ten`.
* Lemma 7. `two_mul_rank_le_of_mul_map_transpose`: `E * (E.map σ)ᵀ = 0 → 2 * E.rank ≤ n` over any field; `split_rank`, `split_chain`,
  `split_support` for a ring map `ψ` to a field and its conjugate `ψ ∘ star`.
* Theorem 8. `four_dvd_of_anticomm_sq`, `four_dvd_of_anticomm3_trace`, `not_kRel_of_odd`, `kPrime_ten_iff_U10 : KPrime 10 ↔ U10`.
* Theorem 9. `no_odd_gaussian_hadamard`, `pair_blocks`, `turyn_not_anticomm`, `turynTen_not_anticomm`, `aRel_chirp_witness`, `et_exists`,
  `et_not_aRel`.
* Theorem 10. `flat_turyn_of_eigen`, `not_unbiased_of_opposite_eigen`, `balance_law`, `cross_split`, `flatPair_split_iff`,
  `starSplit_not_orth`, `starSplit_columns_card`, `unbiased_expect_zero`, `vPlus_not_isolated`, `mixVec_not_isolated`.
* Theorem 11 (namespace `MubTenMaximum.FiveAdic`). `integral_of_embEntries` (the `5`-integrality descent for `ℚ(√-15)`), `no_four_frames_mod_five` (the five-adic
  frame law, in unfolded form of `FrameResidues.false`), `U10_sqrtNegFifteen` (`U10` on the class `ℚ(√-15)`).

| Note | Lean declarations |
| --- | --- |
| Theorem 1 | `MubTenMaximum.three_mem`, `MubTenMaximum.gauss_sq`, `MubTenMaximum.chirpBasis`, `MubTenMaximum.mubSizes`, `MubTenMaximum.Unbiased`, `MubSixMaximum.three_mem`, `MubSixMaximum.gauss_sq6`, `MubSixMaximum.chirpBasis`, `MubSixMaximum.mubSizes`, `MubSixMaximum.Unbiased` |
| Theorem 2 | `MubTenMaximum.normal_form`, `MubTenMaximum.four_mem_iff`, `MubTenMaximum.Statement`, `MubTenMaximum.U10`, `MubTenMaximum.statement_iff_U10`, `MubTenMaximum.not_statement_of_four_mem`, `MubSixMaximum.normal_form`, `MubSixMaximum.four_mem_iff`, `MubSixMaximum.Statement`, `MubSixMaximum.U6`, `MubSixMaximum.statement_iff_U6`, `MubSixMaximum.not_statement_of_four_mem` |
| Theorem 3 | `MubSixMaximum.parity_two_step`, `MubSixMaximum.gaussPar`, `MubSixMaximum.gaussPar_star` |
| Theorem 4 | `MubSixMaximum.gauss_two_step`, `MubSixMaximum.gauss_no_three`, `MubSixMaximum.GaussRational`, `MubSixMaximum.no_three_gaussRational`, `MubSixMaximum.U6_gaussRational`, `MubTenMaximum.QiEntries`, `MubTenMaximum.gaussRational_of_qiEntries`, `MubTenMaximum.no_four_qi`, `MubTenMaximum.no_four_qi_ten`, `MubTenMaximum.U10_qi` |
| Theorem 5 | `MubSixMaximum.parity_no_three`, `MubSixMaximum.psi2`, `MubSixMaximum.EmbEntries`, `MubSixMaximum.no_three_sqrtNegTwo`, `MubSixMaximum.U6_sqrtNegTwo`, `MubTenMaximum.U10_sqrtNegTwo` |
| Theorem 6 | `MubSixMaximum.ne_mul_star_of_odd_valuation`, `MubSixMaximum.no_int_norm_three`, `MubSixMaximum.Q3Entries`, `MubSixMaximum.no_pair_sqrtNegThree`, `MubSixMaximum.no_pair_sqrtNegThree_six`, `MubTenMaximum.no_pair_sqrtNegThree_ten`, `MubTenMaximum.no_int_norm_negTwo`, `MubTenMaximum.no_pair_sqrtNegTwo_of_prime`, `MubTenMaximum.no_pair_sqrtNegTwo_ten` |
| Lemma 7 | `MubSixMaximum.two_mul_rank_le_of_mul_map_transpose`, `MubTenMaximum.split_rank`, `MubTenMaximum.split_chain`, `MubTenMaximum.split_support` |
| Theorem 8 | `MubTenMaximum.four_dvd_of_anticomm_sq`, `MubTenMaximum.four_dvd_of_anticomm3_trace`, `MubTenMaximum.signInv`, `MubTenMaximum.BalancedSigns`, `MubTenMaximum.KRel`, `MubTenMaximum.KPrime`, `MubTenMaximum.not_kRel_of_odd`, `MubTenMaximum.kPrime_ten_iff_U10` |
| Theorem 9 | `MubTenMaximum.no_odd_gaussian_hadamard`, `MubTenMaximum.pair_blocks`, `MubTenMaximum.IsConference`, `MubTenMaximum.turyn`, `MubTenMaximum.unbiased_one_turyn`, `MubTenMaximum.turyn_not_anticomm`, `MubTenMaximum.paley9`, `MubTenMaximum.paley9_isConference`, `MubTenMaximum.turynTen`, `MubTenMaximum.turynTen_not_anticomm`, `MubTenMaximum.ARel`, `MubTenMaximum.aRel_chirp_witness`, `MubTenMaximum.et_exists`, `MubTenMaximum.et_not_aRel` |
| Theorem 10 | `MubTenMaximum.confC`, `MubTenMaximum.eigP`, `MubTenMaximum.eigQ`, `MubTenMaximum.flat_turyn_of_eigen`, `MubTenMaximum.not_unbiased_of_opposite_eigen`, `MubTenMaximum.balance_law`, `MubTenMaximum.cross_split`, `MubTenMaximum.FlatPair`, `MubTenMaximum.flatPair_split_iff`, `MubTenMaximum.StarSplit`, `MubTenMaximum.starSplit_not_orth`, `MubTenMaximum.starSplit_columns_card`, `MubTenMaximum.unbiased_expect_zero`, `MubTenMaximum.vPlus`, `MubTenMaximum.vPlus_not_isolated`, `MubTenMaximum.mixVec`, `MubTenMaximum.mixVec_not_isolated` |
| Theorem 11 | `MubTenMaximum.FiveAdic.integral_of_embEntries`, `MubTenMaximum.FiveAdic.FrameResidues`, `MubTenMaximum.FiveAdic.no_four_frames_mod_five`, `MubTenMaximum.FiveAdic.U10_sqrtNegFifteen` |

Every declaration above is intended to use no axioms beyond `propext`, `Classical.choice` and `Quot.sound`. The fixed tables of
`EtStarSplit.lean` (`starData`) are integer data checked by `decide` on that one table; no floating-point number enters a proof.
