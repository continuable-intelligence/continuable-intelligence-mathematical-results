# Rational dilation fails on the closed symmetrized polydisc Γ_n for every n ≥ 3 not divisible by 6 with commuting 3 × 3 matrices, and the least size 3

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `TridiscTetrablockParrott.lean`. The theorem for every `n ≥ 3` with `¬ 6 ∣ n` is
`TridiscTetrablockParrott.GammaN.gammaN_failure_of_not_six_dvd`, with the least size
`TridiscTetrablockParrott.GammaN.isLeast_gammaFailureSizes_of_not_six_dvd : IsLeast (gammaFailureSizes n) 3`
(`TridiscTetrablockParrott/GammaN/CornerRow.lean`); it combines the odd case `TridiscTetrablockParrott.GammaN.gammaN_odd_failure`
(`GammaN/Main.lean`) and the case `¬ 3 ∣ n`, `TridiscTetrablockParrott.GammaN.gammaN_failure_of_not_three_dvd`. Beside them, `TridiscTetrablockParrott.RowThree.isLeast_tridiscFailureSizes`
(`RowThree/Exact.lean`) gives the least size `3` for `Γ₃` in its own coordinates, `TridiscTetrablockParrott.main_exact : IsLeast
tetrablockFailureSizes 3` (`SizeTwoExact.lean`) the least size for the closed tetrablock, and `TridiscTetrablockParrott.main`, of type
`TridiscTetrablockParrott.Statement` (`Statement.lean`), the explicit `4 × 4` triple with the two dilation clauses. The numbering
below is that of the note.

## Formal scope

Spectral and complete spectral sets are `IsRationalSpectralSet` and `IsCompleteRationalSpectralSet` (`Statement.lean`): for all
polynomials `p, q` with `q` zero-free on `X`, `q(T)` is invertible and `‖p(T) q(T)⁻¹‖ ≤ sup_X |p/q|`; and the same for every
`k × k` matrix of such quotients, with the operator norm on `Hᵏ` on the left and the supremum over `X` of the operator norm on
`ℓ²_k` on the right. A tuple `N` dilates `T` along an isometry `j` if `p(T) = j* p(N) j` for every polynomial `p` (`Dilates`); the
joint spectrum of `N` is the set of `λ` with no bounded `B₁, …, B_d` such that `∑ (N_i − λ_i) B_i = 1` (`jointSpectrum`);
`HasNormalDilation X T` asks for a commuting normal dilation with joint spectrum in `X`; `distinguishedBoundary Ω` is the
intersection of all closed subsets of the closure of `Ω` on which every function continuous on the closure and holomorphic in `Ω`
attains its maximum modulus (`IsClosedBoundary`).

**The sets `Γ_n`.** `GammaN.symmetrizeN n z` is `(e₁(z), …, e_n(z))`, where `e_k` is the unnormalized elementary symmetric
polynomial `MvPolynomial.esymm (Fin n) ℂ k` evaluated at `z` (`e₁ = ∑ zᵢ`, `e₂ = ∑_{i<j} z_i z_j`, …, `e_n = ∏ zᵢ`); these are the
coordinates of S. Pal, [arXiv:1712.05707v3](https://arxiv.org/abs/1712.05707v3). `GammaN.closedSymmetrizedPolydisc n` is `Γ_n = π_n(𝔻̄ⁿ)`, the image of the closed unit
polydisc, and `GammaN.symmetrizedPolydisc n` is `G_n = π_n(𝔻ⁿ)`; `Γ_n` is compact and is the closure of `G_n`, and the
distinguished boundary of `G_n` lies in `Γ_n`. `GammaN.gammaFailureSizes n` is the set of sizes `k` for which some commuting
`n`-tuple of `k × k` complex matrices, acting on `ℂ^k` with the Euclidean norm, has `Γ_n` as a spectral set and not as a complete
spectral set.

**Why the scale does not matter** (argued, not checked in Lean). Other authors use the normalized coordinates `e_j / C(n, j)`. They
give the set `Λ Γ_n` for the invertible diagonal map `Λ = diag(1/C(n, j))`. For every compact `X` and commuting `T`, `p ↦ p ∘ Λ⁻¹` is
a bijection of polynomials with `(p ∘ Λ⁻¹)(ΛT) = p(T)` and `sup_{ΛX} |p ∘ Λ⁻¹| = sup_X |p|`, entrywise for matrices; so `X` is a
(complete) spectral set for `T` exactly when `ΛX` is one for `ΛT`. Dilations, joint spectra and distinguished boundaries move
with `Λ` in the same way. Hence every statement below holds in either coordinate system, with `ΛT` in place of `T`.

**The sets `Γ₃` and `Ē`.** `closedSymmetrizedTridisc` is `Γ₃ = {(z₁ + z₂ + z₃, z₁z₂ + z₂z₃ + z₃z₁, z₁z₂z₃) : |zᵢ| ≤ 1}`, the
same set as `closedSymmetrizedPolydisc 3` written in coordinates; the tetrablock `E = {x ∈ ℂ³ : 1 − x₁z − x₂w + x₃zw ≠ 0 for |z|,
|w| ≤ 1}` is `tetrablock`. `matrixTriple` lets a triple of `m × m` complex matrices act on `ℂ^m` with the Euclidean norm;
`tridiscFailureSizes` (`S⁽³⁾` in the note) and `tetrablockFailureSizes` (`S₀`) are the sets of sizes `m` for which some commuting
triple of `m × m` matrices has `Γ₃`, respectively `Ē`, as a spectral set and not as a complete spectral set.

* Theorem 1. `GammaN.gammaN_odd_failure`: for odd `n ≥ 3`, `D = n² − 2n + 2`, the row Parrott tuple `T_j = [[0, a_j], [0, 0]]` on
  `ℂ¹ ⊕ ℂ² = ℂ³` with `a₁ = (n²(n − 2)/D, 0)`, `a₂ = (0, n(n − 1)/D)`, `a_j = 0` for `j ≥ 3` (`GammaN.rowParrottN (GammaN.rowAN m)`,
  `n = m + 2`) commutes, has `Γ_n` as a spectral set (`GammaN.specN`, every `n ≥ 2`), not as a complete spectral set
  (`GammaN.ncompN`) and has no normal dilation with joint spectrum in `bG_n` (`GammaN.not_hasNormalDilationN`).
  `GammaN.isLeast_gammaFailureSizes`: `3` is the least element of `gammaFailureSizes n` for odd `n ≥ 3`.
  `GammaN.gammaN_failure_of_not_three_dvd`: for `n ≥ 3` with `¬ 3 ∣ n` and `κ = 2(n − 1)/(n² − 4n + 7)` (`GammaN.kappaN`), the tuple
  with `a₁ = (n√(1 − κ²), 0)`, `a₃ = (0, nκ/3)`, `a_j = 0` otherwise (`GammaN.rowA3`, `GammaN.alpha3`, `GammaN.beta3`) has the same
  three clauses; `GammaN.gammaN_failure_of_not_six_dvd` and `GammaN.isLeast_gammaFailureSizes_of_not_six_dvd` cover every
  `n ≥ 3` with `¬ 6 ∣ n`.
* Theorem 2. `RowThree.isLeast_tridiscFailureSizes : IsLeast tridiscFailureSizes 3`. The member `3` is
  `RowThree.three_mem_tridiscFailureSizes`: `a₁ = (9/5, 0)`, `a₂ = (0, 6/5)`, `a₃ = 0` (`Tetra.rowParrottTriple RowThree.rowA`),
  spectral (`RowThree.spec3`) and not completely spectral (`RowThree.ncomp3`) for `Γ₃`; the lower bound is
  `three_le_of_mem_tridiscFailureSizes`, from Theorem 4 at `X = Γ₃ ∋ 0`.
* Theorem 3. For `a′ = ((0, 4/5), (2/5, 0), (3/5, 0))` (`Tetra.witnessRow`) the row triple `R` commutes, has `Ē` as a spectral set
  and not as a complete spectral set, has no normal dilation with joint spectrum in `bE` and no dilation to the restriction of a
  commuting normal triple with joint spectrum in `Ē`; `main_exact : IsLeast tetrablockFailureSizes 3`.
* Theorem 4. `SizeTwo.isCompleteRationalSpectralSet_of_finrank_le_two`: on a finite-dimensional complex Hilbert space `E` with
  `finrank ℂ E ≤ 2`, a nonempty set `X ⊆ ℂᵈ` that is a spectral set of a commuting `d`-tuple is a complete spectral set of it.
* Theorem 5. `main : Statement`: for `A₁ = (5√6/6) E₁₁`, `A₂ = (5√3/12)(E₂₁ − E₁₂)`, `A₃ = (5√6/18) E₂₂` (`tridiscMatrices`) the
  triple `[[0, A_j], [0, 0]]` on `ℂ² ⊕ ℂ²` (`parrottTriple`) satisfies the five clauses of `IsFailureWitness` for `Γ₃` and `bG₃`
  (commutes; spectral; not completely spectral; no normal dilation with joint spectrum in `bG₃`; no dilation to the restriction of a
  commuting normal triple with joint spectrum in `Γ₃` (`HasDilationIn`)), and `3 ∈ tetrablockFailureSizes`,
  `¬ IsLeast tetrablockFailureSizes 4`. `tridiscFailureSizes_bracket` gives `(∀ m ∈ S⁽³⁾, 3 ≤ m) ∧ 4 ∈ S⁽³⁾`.
* Lemma 20, Propositions 21 to 23: the parity law `∑ |Xᵢ| ≤ n − 1 + |∑ Xᵢ|` for `Xᵢ ∈ [−1, 1]` and odd `n`
  (`GammaN.sum_abs_le_of_odd`) and the variance row `|V|² ≤ (n² − 1)(1 − |m|²)` (`GammaN.rowv_odd`, `GammaN.rowgN`); the weighted
  slices and the Schwarz estimate `2n(n − 1)|t₂| ≤ (n − 2)²(1 − n²|t₁|²) + n²(1 − (n − 2)²|t₁|²)` (`GammaN.outer2N`); the spectral clause
  (`GammaN.specN`); the failing row `F = [[s₁/n, c V(s)], [0, 0]]`, `c = 2n/(2n² − 1)`, and the test vector (`GammaN.ncompN`).
* Lemmas 24 to 26, Propositions 27 and 28: the order-three slice condition on `Γ_n` (`GammaN.slice_schur3`, `GammaN.norm_third_le`);
  the corner bound `(n/3)|t₃| ≤ 1 + D_n(1 − n²|t₁|²)`, `D_n = (n − 3)²/(2(n − 1))`, from the slices through `π_n(1, …, 1)` and the
  corner point `π_n(ζ, ζ̄, 1, …, 1)` (`GammaN.corner_of_slices`, `GammaN.cornerPt`); the cubic row: for `¬ 3 ∣ n` some `c > 1` has
  `|m|² + c|P₃|² ≤ 1` on the closed polydisc, `P₃ = (1/n)∑ zᵢ(zᵢ − m)²` (`GammaN.exists_cubicRow_bound`, `GammaN.cubicMoment`,
  `GammaN.three_dvd_of_extremal`), with `P₃` a polynomial in `s` of linear term `(3/n)s₃` (`GammaN.eval_cubicPoly`); the spectral
  clause (`GammaN.specCorner`); the failing row `[[s₁/n, √c P₃], [0, 0]]` and the test vector (`GammaN.ncomp3`,
  `GammaN.not_hasNormalDilation3`).

| Note | Lean declarations |
| --- | --- |
| Theorem 1 | `TridiscTetrablockParrott.GammaN.gammaN_odd_failure`, `TridiscTetrablockParrott.GammaN.gammaFailureSizes`, `TridiscTetrablockParrott.GammaN.isLeast_gammaFailureSizes`, `TridiscTetrablockParrott.GammaN.symmetrizeN`, `TridiscTetrablockParrott.GammaN.symmetrizedPolydisc`, `TridiscTetrablockParrott.GammaN.closedSymmetrizedPolydisc`, `TridiscTetrablockParrott.GammaN.zero_mem_closedSymmetrizedPolydisc`, `TridiscTetrablockParrott.GammaN.rowParrottN`, `TridiscTetrablockParrott.GammaN.rowParrottN_commute`, `TridiscTetrablockParrott.GammaN.rowAN`, `TridiscTetrablockParrott.GammaN.denN`, `TridiscTetrablockParrott.GammaN.alphaN`, `TridiscTetrablockParrott.GammaN.betaN`, `TridiscTetrablockParrott.GammaN.isCompact_closedSymmetrizedPolydisc`, `TridiscTetrablockParrott.GammaN.closure_symmetrizedPolydisc`, `TridiscTetrablockParrott.GammaN.isClosedBoundary_closedSymmetrizedPolydisc`, `TridiscTetrablockParrott.GammaN.distinguishedBoundary_subset_closedSymmetrizedPolydisc`, `TridiscTetrablockParrott.GammaN.gammaN_failure_of_not_six_dvd`, `TridiscTetrablockParrott.GammaN.gammaN_failure_of_not_three_dvd`, `TridiscTetrablockParrott.GammaN.isLeast_gammaFailureSizes_of_not_six_dvd`, `TridiscTetrablockParrott.GammaN.isLeast_gammaFailureSizes_of_not_three_dvd`, `TridiscTetrablockParrott.GammaN.rowA3`, `TridiscTetrablockParrott.GammaN.kappaN`, `TridiscTetrablockParrott.GammaN.alpha3`, `TridiscTetrablockParrott.GammaN.beta3` |
| Theorem 2 | `TridiscTetrablockParrott.RowThree.isLeast_tridiscFailureSizes`, `TridiscTetrablockParrott.RowThree.three_mem_tridiscFailureSizes`, `TridiscTetrablockParrott.RowThree.rowA`, `TridiscTetrablockParrott.RowThree.spec3`, `TridiscTetrablockParrott.RowThree.ncomp3`, `TridiscTetrablockParrott.tridiscFailureSizes`, `TridiscTetrablockParrott.three_le_of_mem_tridiscFailureSizes`, `TridiscTetrablockParrott.Tetra.rowParrottTriple`, `TridiscTetrablockParrott.Tetra.rowParrottTriple_commute`, `TridiscTetrablockParrott.card_rowShape`, `TridiscTetrablockParrott.closedSymmetrizedTridisc`, `TridiscTetrablockParrott.symmetrize`, `TridiscTetrablockParrott.matrixTriple`, `TridiscTetrablockParrott.zero_mem_closedSymmetrizedTridisc` |
| Theorem 3 | `TridiscTetrablockParrott.Tetra.witnessRow`, `TridiscTetrablockParrott.Tetra.isRationalSpectralSet_witness`, `TridiscTetrablockParrott.Tetra.not_isCompleteRationalSpectralSet_witness`, `TridiscTetrablockParrott.Tetra.not_hasNormalDilation_witness`, `TridiscTetrablockParrott.Tetra.not_hasDilationIn_witness`, `TridiscTetrablockParrott.main_exact`, `TridiscTetrablockParrott.three_mem_tetrablockFailureSizes`, `TridiscTetrablockParrott.tetrablock`, `TridiscTetrablockParrott.tetrablockFailureSizes`, `TridiscTetrablockParrott.SizeTwo.isComplete_matrixTriple`, `TridiscTetrablockParrott.zero_mem_tetrablock` |
| Theorem 4 | `TridiscTetrablockParrott.SizeTwo.isCompleteRationalSpectralSet_of_finrank_le_two`, `TridiscTetrablockParrott.SizeTwo.norm_le_one_of_spectral`, `TridiscTetrablockParrott.SizeTwo.exists_common_eigenvector`, `TridiscTetrablockParrott.SizeTwo.exists_joint_covector`, `TridiscTetrablockParrott.SizeTwo.norm_eval_le`, `TridiscTetrablockParrott.SizeTwo.rank_line`, `TridiscTetrablockParrott.SizeTwo.calc_identity`, `TridiscTetrablockParrott.SizeTwo.Gn`, `TridiscTetrablockParrott.SizeTwo.mob_identity`, `TridiscTetrablockParrott.SizeTwo.mob_forward`, `TridiscTetrablockParrott.SizeTwo.mob_backward`, `TridiscTetrablockParrott.SizeTwo.re_inner_le_tensor`, `TridiscTetrablockParrott.SizeTwo.norm_blockOp_sc_le_one` |
| Theorem 5 | `TridiscTetrablockParrott.main`, `TridiscTetrablockParrott.Statement`, `TridiscTetrablockParrott.IsFailureWitness`, `TridiscTetrablockParrott.tridiscMatrices`, `TridiscTetrablockParrott.parrottTriple`, `TridiscTetrablockParrott.parrottTriple_commute`, `TridiscTetrablockParrott.isFailureWitness_tridiscMatrices`, `TridiscTetrablockParrott.four_mem_tridiscFailureSizes`, `TridiscTetrablockParrott.tridiscFailureSizes_bracket`, `TridiscTetrablockParrott.not_isLeast_four_of_three_mem`, `TridiscTetrablockParrott.Tridisc.isRationalSpectralSet_witness`, `TridiscTetrablockParrott.Tridisc.not_isCompleteRationalSpectralSet_witness`, `TridiscTetrablockParrott.Tridisc.not_hasNormalDilation_witness`, `TridiscTetrablockParrott.Tridisc.not_hasDilationIn_witness` |
| Lemma 6 | `TridiscTetrablockParrott.Tridisc.polyEval_parrottTriple`, `TridiscTetrablockParrott.Tetra.polyEval_rowParrottTriple`, `TridiscTetrablockParrott.parrottTriple_mul`, `TridiscTetrablockParrott.Tetra.rowParrottTriple_mul`, `TridiscTetrablockParrott.Tridisc.blk_mul`, `TridiscTetrablockParrott.Tetra.blk_mul`, `TridiscTetrablockParrott.Tridisc.isUnit_blkOp`, `TridiscTetrablockParrott.Tetra.isUnit_blkOp`, `TridiscTetrablockParrott.Tridisc.polyEval_eq_aeval`, `TridiscTetrablockParrott.Tetra.polyEval_eq_aeval` |
| Lemma 7 | `TridiscTetrablockParrott.Tridisc.norm_blkOp_le`, `TridiscTetrablockParrott.Tridisc.real_block`, `TridiscTetrablockParrott.Tetra.norm_blkOp_le`, `TridiscTetrablockParrott.Tetra.real_block`, `TridiscTetrablockParrott.Tetra.rowMap` |
| Lemma 8 | `TridiscTetrablockParrott.Tridisc.block_bound`, `TridiscTetrablockParrott.Tetra.block_bound`, `TridiscTetrablockParrott.Tridisc.mem_jointSpectrum_of_character`, `TridiscTetrablockParrott.Tetra.mem_jointSpectrum_of_character`, `TridiscTetrablockParrott.Tridisc.jointSpectrum_eq_jointSpectrumIn_star`, `TridiscTetrablockParrott.Tridisc.dilates_of_extension`, `TridiscTetrablockParrott.Tetra.dilates_of_extension`, `TridiscTetrablockParrott.jointSpectrum`, `TridiscTetrablockParrott.Dilates`, `TridiscTetrablockParrott.HasNormalDilation`, `TridiscTetrablockParrott.HasDilationIn`, `TridiscTetrablockParrott.HasNormalDilation.hasDilationIn` |
| Lemma 9 | `TridiscTetrablockParrott.Tridisc.wact`, `TridiscTetrablockParrott.Tridisc.wact_symmetrize`, `TridiscTetrablockParrott.Tridisc.wact_mem`, `TridiscTetrablockParrott.Tridisc.schur_three`, `TridiscTetrablockParrott.Tridisc.schwarz_pick`, `TridiscTetrablockParrott.Tridisc.SchurCoeff`, `TridiscTetrablockParrott.Tridisc.eval_wact_expand`, `TridiscTetrablockParrott.Tridisc.quot_expand`, `TridiscTetrablockParrott.Tridisc.slT`, `TridiscTetrablockParrott.Tridisc.slice_schurCoeff` |
| Proposition 10 | `TridiscTetrablockParrott.RowThree.outer2`, `TridiscTetrablockParrott.RowThree.outer_elim`, `TridiscTetrablockParrott.Tridisc.nfP`, `TridiscTetrablockParrott.Tridisc.nfQ`, `TridiscTetrablockParrott.Tridisc.nf_bound`, `TridiscTetrablockParrott.Tridisc.slT_nf`, `TridiscTetrablockParrott.Tridisc.moebius_le_one` |
| Proposition 11 | `TridiscTetrablockParrott.RowThree.rowg`, `TridiscTetrablockParrott.RowThree.fourier_mul`, `TridiscTetrablockParrott.RowThree.fourier_cross`, `TridiscTetrablockParrott.RowThree.real_row`, `TridiscTetrablockParrott.RowThree.torus_row`, `TridiscTetrablockParrott.RowThree.rowForm`, `TridiscTetrablockParrott.RowThree.real_dual`, `TridiscTetrablockParrott.RowThree.torus_rowForm`, `TridiscTetrablockParrott.RowThree.disc_bound`, `TridiscTetrablockParrott.RowThree.polydisc_rowForm`, `TridiscTetrablockParrott.Tridisc.ee`, `TridiscTetrablockParrott.Tridisc.ee_sq_add`, `TridiscTetrablockParrott.Tridisc.parseval` |
| Proposition 12 | `TridiscTetrablockParrott.RowThree.spec3`, `TridiscTetrablockParrott.RowThree.rowA_combo`, `TridiscTetrablockParrott.RowThree.real_spec`, `TridiscTetrablockParrott.RowThree.norm_rowMap_rowA_le` |
| Proposition 13 | `TridiscTetrablockParrott.RowThree.ncomp3`, `TridiscTetrablockParrott.RowThree.fRow3`, `TridiscTetrablockParrott.RowThree.fRow3_form`, `TridiscTetrablockParrott.RowThree.norm_fRow3_le`, `TridiscTetrablockParrott.RowThree.mrow3`, `TridiscTetrablockParrott.RowThree.sum_pderiv_fRow3`, `TridiscTetrablockParrott.RowThree.eval_zero_fRow3`, `TridiscTetrablockParrott.RowThree.polyEval_fRow3`, `TridiscTetrablockParrott.RowThree.blkOp_pair_zero3`, `TridiscTetrablockParrott.RowThree.blkOp_pair_one3`, `TridiscTetrablockParrott.RowThree.testVec3`, `TridiscTetrablockParrott.RowThree.norm_sq_testVec3`, `TridiscTetrablockParrott.RowThree.blockOp_testVec3_zero`, `TridiscTetrablockParrott.RowThree.blockOp_testVec3_one` |
| Lemma 14 | `TridiscTetrablockParrott.Tetra.schwarz_pick`, `TridiscTetrablockParrott.Tetra.quotDeriv`, `TridiscTetrablockParrott.Tetra.derivative_bound_curve`, `TridiscTetrablockParrott.Tetra.derivative_bounds`, `TridiscTetrablockParrott.bidisc_mem_tetrablock`, `TridiscTetrablockParrott.third_axis_mem_tetrablock` |
| Proposition 15 | `TridiscTetrablockParrott.Tetra.isRationalSpectralSet_witness`, `TridiscTetrablockParrott.Tetra.witnessRow_combo`, `TridiscTetrablockParrott.Tetra.norm_rowMap_witness_le`, `TridiscTetrablockParrott.Tetra.real_witness` |
| Proposition 16 | `TridiscTetrablockParrott.Tetra.row_bound`, `TridiscTetrablockParrott.Tetra.le_of_mem_closure`, `TridiscTetrablockParrott.Tetra.closure_bounds`, `TridiscTetrablockParrott.Tetra.pRow`, `TridiscTetrablockParrott.Tetra.boundRow`, `TridiscTetrablockParrott.Tetra.pRow_form`, `TridiscTetrablockParrott.Tetra.norm_pRow_le`, `TridiscTetrablockParrott.Tetra.real_row` |
| Proposition 17 | `TridiscTetrablockParrott.Tetra.not_isCompleteRationalSpectralSet_witness`, `TridiscTetrablockParrott.Tetra.polyEval_pRow`, `TridiscTetrablockParrott.Tetra.testVec`, `TridiscTetrablockParrott.Tetra.norm_sq_testVec`, `TridiscTetrablockParrott.Tetra.blockOp_testVec_zero`, `TridiscTetrablockParrott.Tetra.polyEval_of_dilates`, `TridiscTetrablockParrott.Tetra.isClosedBoundary_closure_tetrablock`, `TridiscTetrablockParrott.Tetra.not_hasNormalDilation_witness`, `TridiscTetrablockParrott.Tetra.not_hasDilationIn_witness` |
| Proposition 18 | `TridiscTetrablockParrott.Tridisc.isRationalSpectralSet_witness`, `TridiscTetrablockParrott.Tridisc.witnessA`, `TridiscTetrablockParrott.tridiscMatrices_eq_witnessA`, `TridiscTetrablockParrott.Tridisc.curvePt_mem`, `TridiscTetrablockParrott.Tridisc.t_conditions`, `TridiscTetrablockParrott.Tridisc.star`, `TridiscTetrablockParrott.Tridisc.CurveCond`, `TridiscTetrablockParrott.Tridisc.norm_witness_le`, `TridiscTetrablockParrott.Tridisc.key_bound` |
| Proposition 19 | `TridiscTetrablockParrott.Tridisc.not_isCompleteRationalSpectralSet_witness`, `TridiscTetrablockParrott.Tridisc.innerPoly`, `TridiscTetrablockParrott.Tridisc.det_innerPoly`, `TridiscTetrablockParrott.Tridisc.phiPoly`, `TridiscTetrablockParrott.Tridisc.djet_phiPoly`, `TridiscTetrablockParrott.Tridisc.norm_phiPoly_le`, `TridiscTetrablockParrott.Tridisc.phiMat`, `TridiscTetrablockParrott.Tridisc.norm_phiMat_le`, `TridiscTetrablockParrott.Tridisc.testVec`, `TridiscTetrablockParrott.Tridisc.exists_orders`, `TridiscTetrablockParrott.Tridisc.polyEval_of_dilates`, `TridiscTetrablockParrott.Tridisc.isClosedBoundary_closedSymmetrizedTridisc`, `TridiscTetrablockParrott.Tridisc.not_hasNormalDilation_witness`, `TridiscTetrablockParrott.Tridisc.not_hasDilationIn_witness` |
| Lemma 20 | `TridiscTetrablockParrott.GammaN.sum_abs_le_of_odd`, `TridiscTetrablockParrott.GammaN.final_arith`, `TridiscTetrablockParrott.GammaN.rowv_real`, `TridiscTetrablockParrott.GammaN.rowv_odd`, `TridiscTetrablockParrott.GammaN.varN`, `TridiscTetrablockParrott.GammaN.varN_symmetrizeN`, `TridiscTetrablockParrott.GammaN.rowgN` |
| Proposition 21 | `TridiscTetrablockParrott.GammaN.wactN`, `TridiscTetrablockParrott.GammaN.wactN_symmetrizeN`, `TridiscTetrablockParrott.GammaN.wactN_mem`, `TridiscTetrablockParrott.GammaN.wdegN`, `TridiscTetrablockParrott.GammaN.slPoly`, `TridiscTetrablockParrott.GammaN.coeff_slPoly`, `TridiscTetrablockParrott.GammaN.tN`, `TridiscTetrablockParrott.GammaN.bN`, `TridiscTetrablockParrott.GammaN.slice_schur2`, `TridiscTetrablockParrott.GammaN.ones_mem`, `TridiscTetrablockParrott.GammaN.ptQ`, `TridiscTetrablockParrott.GammaN.ptQ_mem`, `TridiscTetrablockParrott.GammaN.nfPN`, `TridiscTetrablockParrott.GammaN.nfQN`, `TridiscTetrablockParrott.GammaN.nf_boundN`, `TridiscTetrablockParrott.GammaN.tN_nf`, `TridiscTetrablockParrott.GammaN.outer_elimN`, `TridiscTetrablockParrott.GammaN.outer2N` |
| Proposition 22 | `TridiscTetrablockParrott.GammaN.specN`, `TridiscTetrablockParrott.GammaN.polyEval_rowParrottN`, `TridiscTetrablockParrott.GammaN.real_specN`, `TridiscTetrablockParrott.GammaN.rowAN_combo`, `TridiscTetrablockParrott.GammaN.norm_rowMap_rowAN_le` |
| Proposition 23 | `TridiscTetrablockParrott.GammaN.ncompN`, `TridiscTetrablockParrott.GammaN.not_hasNormalDilationN`, `TridiscTetrablockParrott.GammaN.cN`, `TridiscTetrablockParrott.GammaN.cN_sq_le`, `TridiscTetrablockParrott.GammaN.cN_gt`, `TridiscTetrablockParrott.GammaN.fRowN`, `TridiscTetrablockParrott.GammaN.fRowN_form`, `TridiscTetrablockParrott.GammaN.norm_fRowN_le`, `TridiscTetrablockParrott.GammaN.polyEval_fRowN`, `TridiscTetrablockParrott.GammaN.testVecN`, `TridiscTetrablockParrott.GammaN.xy_gt` |
| Lemma 24 | `TridiscTetrablockParrott.GammaN.slice_schur3`, `TridiscTetrablockParrott.GammaN.bN3`, `TridiscTetrablockParrott.GammaN.cN3`, `TridiscTetrablockParrott.GammaN.dN3`, `TridiscTetrablockParrott.GammaN.norm_third_le`, `TridiscTetrablockParrott.GammaN.add_le_one_of_radius` |
| Lemma 25 | `TridiscTetrablockParrott.GammaN.corner_of_slices`, `TridiscTetrablockParrott.GammaN.corner3N`, `TridiscTetrablockParrott.GammaN.corner_core`, `TridiscTetrablockParrott.GammaN.corner_arith`, `TridiscTetrablockParrott.GammaN.corner_coords`, `TridiscTetrablockParrott.GammaN.cornerRoot`, `TridiscTetrablockParrott.GammaN.cornerPt` |
| Lemma 26 | `TridiscTetrablockParrott.GammaN.exists_cubicRow_bound`, `TridiscTetrablockParrott.GammaN.three_dvd_of_extremal`, `TridiscTetrablockParrott.GammaN.three_dvd_of_sum_eq_zero`, `TridiscTetrablockParrott.GammaN.norm_cubicMoment_le_realVar`, `TridiscTetrablockParrott.GammaN.normSq_meanC_add_realVar_le_one`, `TridiscTetrablockParrott.GammaN.cubicMoment`, `TridiscTetrablockParrott.GammaN.cubicPoly`, `TridiscTetrablockParrott.GammaN.eval_cubicPoly` |
| Proposition 27 | `TridiscTetrablockParrott.GammaN.specCorner`, `TridiscTetrablockParrott.GammaN.real_spec3`, `TridiscTetrablockParrott.GammaN.rowA3_combo`, `TridiscTetrablockParrott.GammaN.norm_rowMap_rowA3_le` |
| Proposition 28 | `TridiscTetrablockParrott.GammaN.ncomp3`, `TridiscTetrablockParrott.GammaN.not_hasNormalDilation3`, `TridiscTetrablockParrott.GammaN.fRow3`, `TridiscTetrablockParrott.GammaN.norm_fRow3_le`, `TridiscTetrablockParrott.GammaN.testVecG`, `TridiscTetrablockParrott.GammaN.xy3_gt` |
| Definitions of Section 1 | `TridiscTetrablockParrott.monomialAt`, `TridiscTetrablockParrott.polyEval`, `TridiscTetrablockParrott.IsRationalSpectralSet`, `TridiscTetrablockParrott.blockOp`, `TridiscTetrablockParrott.IsCompleteRationalSpectralSet`, `TridiscTetrablockParrott.IsClosedBoundary`, `TridiscTetrablockParrott.distinguishedBoundary`, `TridiscTetrablockParrott.IsNormalTupleIn`, `TridiscTetrablockParrott.IsSubnormalIn`, `TridiscTetrablockParrott.symmetrizedTridisc` |
| Checks of the definitions | `TridiscTetrablockParrott.main_telescope`, `TridiscTetrablockParrott.not_isFailureWitness_parrottTriple_zero`, `TridiscTetrablockParrott.four_zero_zero_not_mem`, `TridiscTetrablockParrott.not_mem_tetrablock_one_zero_zero`, `TridiscTetrablockParrott.tridiscMatrices_ne_zero`, `TridiscTetrablockParrott.isCompact_closedSymmetrizedTridisc`, `TridiscTetrablockParrott.not_isLeast_of_mem_of_lt` |

## Modules

* `TridiscTetrablockParrott/GammaN/` (ten modules, namespace `TridiscTetrablockParrott.GammaN`): `RowVar.lean` (Lemma 20, the parity
  law and the variance row on the closed polydisc), `Basic.lean` (`Γ_n`, the slice map, the variance row on `Γ_n`), `Slice.lean`
  (Proposition 21(b)), `Spectral.lean` (Propositions 21(c) and 22), `Complete.lean` (Proposition 23), `Main.lean` (Theorem 1(a)),
  `SliceThree.lean` (Lemma 24), `Corner.lean` (Lemma 25), `CubicMoment.lean` (Lemma 26), `CornerRow.lean` (Propositions 27, 28,
  Theorem 1(b) and the case `¬ 6 ∣ n`).
* `TridiscTetrablockParrott/RowThree/` (five modules): `RowBound.lean` (Proposition 11), `Outer.lean` (Proposition 10),
  `Spectral.lean` (Proposition 12), `Complete.lean` (Proposition 13), `Exact.lean` (Theorem 2).
* `TridiscTetrablockParrott/SizeTwo*.lean` (seven modules, namespace `TridiscTetrablockParrott.SizeTwo`) and `SizeTwoExact.lean`:
  Theorem 4, `main_exact` and `tridiscFailureSizes_bracket`.
* `TridiscTetrablockParrott/Tridisc/`: Theorem 5 and Lemma 9; `TridiscTetrablockParrott/Tetra/`: Theorem 3.
* `Statement.lean` (definitions and `Statement`), `Main.lean` (`main`), `Sanity.lean` (checks of the definitions: the zero triple
  is not a failure witness, `(4, 0, 0) ∉ Γ₃`, `(1, 0, 0) ∉ E`, `tridiscMatrices ≠ 0`, and the hypotheses of `Statement` are
  satisfiable, `main_telescope`).

**Shared Lean code.** Under `TridiscTetrablockParrott`, the `Tridisc` and `Tetra` branches reuse `YesNormal`, `YesBlock`, `YesCalculus` and `YesSpectrum` from [TetrablockParrott](../../tetrablock-parrott-four-by-four/) with renamed namespaces. `Tetra` also reuses `YesClosure`. Parts of `Statement`, `Sanity`, both `YesMain` and `YesSpectral` modules and `Tridisc/YesSchur` adapt that development. The operator calculus, joint spectra, `schwarz_pick`, `hasDerivAt_eval`, `quotDeriv` and `dilates_of_extension` draw on the [pentablock project](../../pentablock-rational-dilation/). The project depends on Lean 4 and Mathlib (Apache License 2.0), pinned by `lean-toolchain` and `lake-manifest.json`. The one-variable Schwarz lemma and spectral theory of normal operators come from Mathlib.

The matrices `A`, the point `e = (−4 + 3i)/5` of Proposition 18 and the split of the proof of `Tridisc.reduce_real` were located by
semidefinite programming in floating point, and the rows `a′` by an exact rational computation guided by Theorem 2.8 and Lemma 3.1 of
[arXiv:2609.37698v1](https://arxiv.org/abs/2609.37698v1); no floating-point number is used in a proof. The constants of Theorem 1 come from Proposition 21 and Lemma 20:
with `y = n²|t₁|²`, `D²(1 − α²|t₁|² − β²|t₂|²) ≥ (n − 2)⁴ y(1 − y)`, and `α²/n² + 4β²/n² = 1` while `c² n² > 1`; for `¬ 3 ∣ n`,
`κ = 1/(1 + D_n)` makes `(1 − κ²)(1 − e) + κ²(1 + D_n e)² ≤ 1` for `e ∈ [0, 1]`, and the test vector gives `‖F(T)‖² ≥ 1 + (c − 1)κ²`. Every inequality
is checked by the Lean kernel in exact arithmetic.

## Outside the Lean project

### Comparison with the definitions of the source (not checked in Lean)

Dilations are asked for polynomials (monomials) only, the joint spectrum is taken relative to all bounded operators, and `bG_n`
is the smallest closed boundary for the functions continuous on `Γ_n` and holomorphic on `G_n`; each choice makes a dilation
easier to have, and the distinguished boundary of S. Pal, [arXiv:1712.05707v3](https://arxiv.org/abs/1712.05707v3), Section 2.3 (`π_n(𝕋ⁿ)`, by Costara's theorem as cited
there) lies in `bG_n`. The proofs of the dilation clauses use only that the joint spectrum lies in `Γ_n`. So the tuples of
Theorem 1 have no `Γ_n`-unitary dilation in the sense of Definition 5.1 there. For a commuting normal tuple the joint spectrum used
here equals the set of character values of the generated C*-algebra (`TridiscTetrablockParrott.Tridisc.jointSpectrum_eq_jointSpectrumIn_star`),
which lies in the Taylor spectrum (a standard fact, not checked in Lean).

### Cited from the literature

* Example 5.11 ("Whether every Γn-contraction consisting of commuting matrices dilates to a Γn-unitary or not remains an open
  problem"), Definition 5.1, Section 2.3 and the definitions of spectral set, complete spectral set and distinguished boundary;
  Holbrook's theorem and Costara's theorem, as cited there: S. Pal, [arXiv:1712.05707v3](https://arxiv.org/abs/1712.05707v3).
* The claim that rational dilation fails on `Γ₃`, with an infinite-dimensional example (Section 7; the arXiv record carries the
  comment "Incomplete"); success on the closed symmetrized bidisc (Agler and Young) and failure on the closed tridisc (Parrott),
  as cited there: S. Pal, [arXiv:1610.00425v2](https://arxiv.org/abs/1610.00425v2).
* Theorem 0.1 (existence of some `n` and `A₁, A₂, A₃ ∈ M_n` with the Parrott triple `[[0, A_j], [0, 0]]` spectral but not
  completely spectral for the closed tetrablock), Arveson's theorem as recalled in the Introduction, the definitions, the tetrablock
  (0.1) (of A. A. Abouhajar, M. C. White and N. J. Young, J. Geom. Anal. 17 (2007), as cited there), Theorem 2.8 and Lemma 3.1:
  S. Mandal and S. K. Ray, [arXiv:2609.37698v1](https://arxiv.org/abs/2609.37698v1).
* Corollary 6.8: R. Gupta, G. Misra and S. K. Ray, [arXiv:2305.13270v3](https://arxiv.org/abs/2305.13270v3). An explicit `4 × 4` Parrott triple for the closed tridisc:
  A. Gupta, S. Mandal, A. Pal and B. Paul, [arXiv:2612.09935v1](https://arxiv.org/abs/2612.09935v1). The hexablock and the pentablock: S. Pal and N. Tomar,
  [arXiv:2612.14194v1](https://arxiv.org/abs/2612.14194v1).
* Schur's algorithm, of which `Tridisc.schur_three` is the beginning (I. Schur, [J. Reine Angew. Math. 147 (1917)](https://doi.org/10.1515/crll.1917.147.205); classical).
* R. Meyer, Adjoining a unit to an operator algebra, [J. Operator Theory 46 (2001), 281-288](https://www.theta.ro/jot/archive/2001-046-002/2001-046-002-004.pdf), Theorem 4.1; T. Bhattacharyya and
  G. Misra, [arXiv:math/0505251v2](https://arxiv.org/abs/math/0505251v2). B. Paul, [arXiv:2609.39711v1](https://arxiv.org/abs/2609.39711v1), Theorem 1.6. Not used in the Lean proof.

### Argued in the note

* The operator-algebra form of Theorem 4 (Meyer's theorem with `d = 2`) and the lower bound from Paul's Theorem 1.6. Not used in
  the Lean proof.
* The scale independence above, and the comparison with the definitions of the source.
* The clause of Theorem 2's triple on dilations to restrictions of commuting normal triples with joint spectrum in `Γ₃`.
* Section 10 for `6 ∣ n`: the statement `(E_n)`, the points where both rows reach the boundary, and two routes for `n = 6`
  (a row on `(s₁, s₅)` from the moment of order five; a polynomial retraction `Γ₆ → Γ₅`).

### Reading of the source

* The size `n` of Theorem 0.1 of S. Mandal and S. K. Ray, [arXiv:2609.37698v1](https://arxiv.org/abs/2609.37698v1), is not determined there.
