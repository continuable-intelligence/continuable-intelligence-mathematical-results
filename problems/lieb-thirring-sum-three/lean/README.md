# The Lieb–Thirring sum in three dimensions: the duality bridge and the reductions of the kinetic energy inequality

## Build

Install [Elan](https://github.com/leanprover/elan). The folder holds two Lake projects, each with its own pinned Lean 4.33.1
toolchain and Mathlib revision; build each from its own directory.

```sh
cd LiebThirringSum
lake exe cache get
lake build
cd ../LiebThirringPair
lake exe cache get
lake build
```

The entry points are `LiebThirringSum/LiebThirringSum.lean` and `LiebThirringPair/LiebThirringPair.lean`. The duality bridge is
`LiebThirringSum.statement_of_kinetic : (∀ N, KineticInequality N) → Statement`
(`LiebThirringSum/LiebThirringSum/Bridge.lean`), where `LiebThirringSum.Statement` (`LiebThirringSum/LiebThirringSum/Statement.lean`)
is the inequality of the question; the converse is `LiebThirringSum.statement_iff_kineticInequality : Statement ↔ ∀ N, KineticInequality N`
(`LiebThirringSum/LiebThirringSum/KineticDual.lean`). A `1`-periodic profile failing the periodic test refutes the question by
`LiebThirringSum.not_statement_of_not_jointLattice` (`LiebThirringSum/LiebThirringSum/JointWith.lean`). The numbering below is that
of the note.

The general `Statement` is open here. For every `g > 0` the theorem
[`negEigenvalueSum_cube_le_semiclassical`](LiebThirringSum/LiebThirringSum/FormTraceBound.lean#L351)
establishes the bound for the potential `g 1_[0,1]³` without assuming the kinetic inequality.

## Formal scope

Space and functions: `ℝ³` is `E3 = EuclideanSpace ℝ (Fin 3)` with Lebesgue measure; functions are complex valued. A weak partial
derivative (`IsWeakPartialDeriv`) is tested against smooth compactly supported functions; `IsH1WithGradient u G` says that `u` and
its three weak partial derivatives `G i` lie in `L²(ℝ³)`.

Spectral side (`LiebThirringSum`): for `V ≥ 0` in `L^{5/2}(ℝ³)`, `IsInFormDomain V u G` says `u ∈ H¹` with `∫ V |u|² < ∞`;
`IsWeakEigenfunction V E u` says `u` lies in the form domain and `∫ ∇φ̄·∇u − ∫ V φ̄ u = E ∫ φ̄ u` for every `φ` of the form domain
(the weak form of `−Δu − Vu = Eu`); `eigenspace V E` is the span in `L²(ℝ³)` of these eigenfunctions and `eigenMultiplicity V E` its
dimension read in `ℕ∞` (an infinite dimension is `⊤`). `negEigenvalueSum V` is the unordered sum in `[0, ∞]` over the negative reals
`E` of `|E|` times the multiplicity of `E`. `Lcl13 = 1/(15π²)`. `Statement`: for every `V ≥ 0` in `L^{5/2}(ℝ³)`,
`negEigenvalueSum V ≤ Lcl13 · ∫ V^{5/2}`. `SpectralBound c` is the same inequality with `c · Lcl13`.

Kinetic side (both projects): `IsOrthonormalFamily u` says `∫ ū_j u_k = δ_{jk}`; `density u = Σ_j |u_j|²`; `kinetic G = Σ_i ∫ |G_i|²`;
`Kcl3 = (3/5)(6π²)^{2/3}`. `KineticInequality N`: for every orthonormal `u₁, …, u_N ∈ H¹(ℝ³)` with weak gradients `G_j`,
`Kcl3 · ∫ (density u)^{5/3} ≤ Σ_j kinetic (G j)`. `KineticInequalityWith K N` is the same with the constant `K`.
`KineticInequalityReal N` restricts it to real functions with real gradients, `KineticInequalityOneNonneg` to one nonnegative real
function with a real gradient. `LiebThirringPair.Statement` is `KineticInequality 2`. `mix W u` is the family `Σ_k W_{jk} u_k`.
`Lcl γ d = Γ(γ + 1)/((4π)^{d/2} Γ(γ + d/2 + 1))`.

Occupations: `KineticInequalityOcc N` is `KineticInequality N` with occupations `0 ≤ ν_j ≤ 1` on density and kinetic energy.

Periodic profiles (`LiebThirringSum`): for a `1`-periodic `φ : ℝ → ℝ`, a torus state of `n` periods is a finite family of
continuous `n`-periodic `u_j : ℝ → ℂ` with `n`-periodic derivatives `u_j'` off a countable set (`HasDerivAt`), `u_j'` and
`‖u_j'‖²` interval integrable, orthonormal in `L²(0, n)`, with occupations `0 ≤ ν_j ≤ 1` and `∑_j ν_j ‖u_j‖² = φ²`.
`JointLattice φ`: `Kcl3 · (∫₀¹ (φ²)^{5/3})³ ≤ 3 (∫₀¹ φ²)² · ((∑_j ν_j ∫₀ⁿ ‖u_j'‖²) + π²/(3n²) ∑_j ν_j)/n` for every torus state
of every `n ≥ 1`; `JointAt φ` is the same without the term `π²/(3n²) ∑_j ν_j`; `JointLimit φ` is `JointAt φ` up to every
`ε > 0` for all large `n`. `trapPhi A a y = √A · min(1, t/a, (1 − t)/a)`, `t = Int.fract y`; `contractionProfile t v =
(1 − t / max t v)²`. `prodPot W a x = W · a(x₁) a(x₂) a(x₃)`; `ProdLT` is the inequality of the question for every product
potential.

Levels on the line: `IsBoundState W R μ ψ` says `μ > 0`, `ψ ≠ 0`, `ψ'' = (μ² − W) ψ` on `ℝ`, `ψ' = μ ψ` on `(−∞, −R]` and
`ψ' = −μ ψ` on `[R, ∞)`; `IsDecaying u du` says `u' = du`, `du` continuous, `|u|, |du| ≤ M e^{−c|x|}` with `c > 0`.
`wellCount t = ⌈√t/π⌉`, `wellDepth t n = t − k_n²` with `k_n` the least `k ∈ [0, √t]` with `k + 2 arcsin(k/√t) ≥ nπ`, and
`cubeLevelSum g = Σ_m Σ_l Σ_j wellDepth (wellDepth (wellDepth g m) l) j` over `m ≤ wellCount g`, `l ≤ wellCount (wellDepth g m)`,
`j ≤ wellCount (wellDepth (wellDepth g m) l)`.

No theorem of either project has `∀ N, KineticInequality N` or `Statement` as a premise taken from the environment: where they
are used they are explicit hypotheses (the bridge, `kinetic_of_frame`, `kineticInequality_of_statement`, `prodLT_of_statement` and
the limit of many periods).

The three directions: `triadX` and `triadY` are the coordinates of `(1, 0)`, `(1/2, √3/2)`, `(-1/2, √3/2)`.

## Numbered statements and their declarations

| Note | Lean declarations |
| --- | --- |
| Theorem 1 | `LiebThirringSum.statement_of_kinetic`, `LiebThirringSum.finite_sum_bound`, `LiebThirringSum.family_bound`, `LiebThirringSum.rank_lt_aleph0` |
| Lemma 2 | `LiebThirringSum.young_pointwise`, `LiebThirringSum.Lcl13_eq`, `LiebThirringPair.Kcl3_dual`, `LiebThirringPair.Lcl13_eq` |
| Lemma 3 | `LiebThirringSum.eigen_identity`, `LiebThirringSum.l2_orthogonal_of_ne`, `LiebThirringSum.isWeakEigenfunction_of_mem_eigenspace` |
| Theorem 4 | `LiebThirringSum.spectralBound_of_kinetic`, `LiebThirringSum.spectral_of_kinetic_with`, `LiebThirringSum.young_scaled`, `LiebThirringSum.SpectralBound.mono`, `LiebThirringSum.spectralBound_one_iff`, `LiebThirringSum.kineticInequalityWith_Kcl3_iff` |
| Theorem 5 | `LiebThirringPair.mix_invariance`, `LiebThirringPair.kineticInequality_iff_real`, `LiebThirringPair.kineticInequality_of_real`, `LiebThirringPair.le_on_hypersimplex`, `LiebThirringPair.kinetic_re_add_im`, `LiebThirringPair.density_re_add_im`, `LiebThirringSum.mix_invariance`, `LiebThirringSum.kineticInequality_iff_real` |
| Lemma 6 | `LiebThirringPair.isH1_posPart`, `LiebThirringPair.isH1_negPart`, `LiebThirringPair.kinetic_eq_posPart_add_negPart`, `LiebThirringPair.isH1_absRe`, `LiebThirringPair.kinetic_absRe`, `LiebThirringPair.isWeakPartialDeriv_comp_re`, `LiebThirringPair.fderiv_mollify_apply`, `LiebThirringPair.tendsto_eLpNorm_mollify_sub` |
| Theorem 7 | `LiebThirringPair.kineticInequality_one_iff_nonneg`, `LiebThirringSum.kineticInequality_one_iff_nonneg`, `LiebThirringSum.statement_of_kineticInequalityOneNonneg`, `LiebThirringPair.kineticInequality_zero` |
| Proposition 8 | `LiebThirringSum.harmonic_sum_lt`, `LiebThirringSum.harmonic_sum_eq`, `LiebThirringSum.harmonic_deficit` |
| Proposition 9 | `LiebThirringSum.legendre_two_two`, `LiebThirringSum.young_two_two` |
| Proposition 10 | `LiebThirringSum.Lcl_mul`, `LiebThirringSum.Lcl_one_three`, `LiebThirringSum.Lcl_one_two`, `LiebThirringSum.Lcl_lift_two_one`, `LiebThirringSum.Lcl_lift_one_two`, `LiebThirringSum.Lcl_lift_one_one`, `LiebThirringSum.kinetic_spectral_two` |
| Proposition 11 | `LiebThirringSum.pair_of_single`, `LiebThirringSum.pair_quartic` |
| Proposition 12 | `LiebThirringSum.dimer_defect`, `LiebThirringSum.homogenized_le` |
| Proposition 13 | `LiebThirringSum.exchange_identity`, `LiebThirringSum.holder_five_thirds`, `LiebThirringSum.prod_of_band`, `LiebThirringSum.Kcl3_lt_pi_sq` |
| Proposition 14 | `LiebThirringSum.rotation_quartic`, `LiebThirringSum.triad_frame`, `LiebThirringSum.triad_rotation`, `LiebThirringSum.lump_exchange_zero`, `LiebThirringSum.triadX`, `LiebThirringSum.triadY` |
| Proposition 15 | `LiebThirringSum.edge_bottom_iff`, `LiebThirringSum.edge_top_iff`, `LiebThirringSum.four_lt_of_edge_top`, `LiebThirringSum.no_edge_below_pi`, `LiebThirringSum.edge_at_pi`, `LiebThirringSum.ten_ninths_lt`, `LiebThirringSum.one_band_window_empty`, `LiebThirringSum.fourier_coeff_le_mean`, `LiebThirringSum.first_order_window_empty`, `LiebThirringSum.sinh_lt_mul_cosh` |
| Lemma 16 | `LiebThirringSum.ofReal_sum_neg_formValue_le_negEigenvalueSum` |
| Lemma 17 | `LiebThirringSum.exists_weakEigenfunction_of_negEigenvalueSum_ne_zero` |
| Theorem 18 | `LiebThirringSum.spectralBound_iff_kineticInequalityWith`, `LiebThirringSum.statement_iff_kineticInequality`, `LiebThirringSum.kineticInequality_of_statement`, `LiebThirringSum.forall_kineticInequalityOcc_iff`, `LiebThirringSum.kineticInequalityOcc_of_le` |
| Theorem 19 | `LiebThirringSum.exists_not_kineticInequality_of_not_jointLattice`, `LiebThirringSum.not_statement_of_not_jointLattice` |
| Proposition 20 | `LiebThirringSum.not_spectralBound_of_lt_rpow_ratio` |
| Proposition 21 | `LiebThirringSum.three_sq_integral_sq_le_lattice`, `LiebThirringSum.jointLattice_of_holder`, `LiebThirringSum.jointLattice_of_bathtub`, `LiebThirringSum.jointLattice_of_not_residual`, `LiebThirringSum.jointLattice_const`, `LiebThirringSum.not_jointAt_one`, `LiebThirringSum.jointLattice_iff_jointLimit` |
| Proposition 22 | `LiebThirringSum.jointLattice_of_cubic` |
| Theorem 23 | `LiebThirringSum.jointLattice_trapPhi` |
| Proposition 24 | `LiebThirringSum.dirichlet_weight_bound`, `LiebThirringSum.jointLattice_of_dirichletWeight` |
| Theorem 25 | `LiebThirringSum.jointLattice_floored_trapezoid` |
| Proposition 26 | `LiebThirringSum.jointLattice_of_contractionProfile` |
| Proposition 27 | `LiebThirringSum.commutation_identity` |
| Proposition 28 | `LiebThirringSum.exists_partner_levels`, `LiebThirringSum.exists_ground_state_riccati` |
| Theorem 29 | `LiebThirringSum.sum_cube_le_of_levels` |
| Proposition 30 | `LiebThirringSum.one_level_form_bound`, `LiebThirringSum.trace_cube_le_of_decaying`, `LiebThirringSum.three_sq_integral_density_sq_le` |
| Theorem 31 | `LiebThirringSum.negEigenvalueSum_cube_le_semiclassical` |
| Proposition 32 | `LiebThirringSum.negEigenvalueSum_cube_le_cubeLevelSum`, `LiebThirringSum.cubeLevelSum_le_five_halves`, `LiebThirringSum.abs_sum_wellDepth_sub_le`, `LiebThirringSum.abs_sum_sqrt_wellDepth_sub_le`, `LiebThirringSum.abs_sum_sq_wellDepth_sub_le`, `LiebThirringSum.abs_sum_rpow_wellDepth_sub_le` |
| Proposition 33 | `LiebThirringSum.not_max_combination` |
| Proposition 34 | `LiebThirringSum.var_sq_circle`, `LiebThirringSum.ang_rotation_lt`, `LiebThirringSum.ang_vortex_le` |
| Definitions | `LiebThirringSum.Statement`, `LiebThirringSum.negEigenvalueSum`, `LiebThirringSum.eigenMultiplicity`, `LiebThirringSum.eigenspace`, `LiebThirringSum.IsWeakEigenfunction`, `LiebThirringSum.IsInFormDomain`, `LiebThirringSum.IsH1WithGradient`, `LiebThirringSum.IsWeakPartialDeriv`, `LiebThirringSum.Lcl13`, `LiebThirringSum.KineticInequality`, `LiebThirringSum.Kcl3`, `LiebThirringSum.kinetic`, `LiebThirringSum.density`, `LiebThirringSum.IsOrthonormalFamily`, `LiebThirringSum.l2Inner`, `LiebThirringSum.KineticInequalityWith`, `LiebThirringSum.SpectralBound`, `LiebThirringSum.Lcl`, `LiebThirringPair.Statement`, `LiebThirringPair.KineticInequality`, `LiebThirringPair.KineticInequalityReal`, `LiebThirringPair.KineticInequalityOneNonneg`, `LiebThirringPair.mix`, `LiebThirringSum.KineticInequalityOcc`, `LiebThirringSum.JointLattice`, `LiebThirringSum.JointAt`, `LiebThirringSum.JointLimit`, `LiebThirringSum.trapPhi`, `LiebThirringSum.contractionProfile`, `LiebThirringSum.prodPot`, `LiebThirringSum.ProdLT`, `LiebThirringSum.IsBoundState`, `LiebThirringSum.IsDecaying`, `LiebThirringSum.wellCount`, `LiebThirringSum.wellDepth`, `LiebThirringSum.cubeLevelSum` |
| Checks of the definitions | `LiebThirringSum.statement_witness`, `LiebThirringSum.statement_at_zero`, `LiebThirringSum.negEigenvalueSum_zero`, `LiebThirringSum.eigenMultiplicity_eq_finrank`, `LiebThirringSum.negEigenvalueSum_eq_top`, `LiebThirringSum.volume_unitBall`, `LiebThirringPair.statement_witness` |

## Further declarations

Besides the numbered statements, the project proves, among others:

* `LiebThirringSum.prodLT_of_statement` and `LiebThirringSum.not_statement_of_not_prodLT`: the question restricted to product
  potentials `W a(x₁) a(x₂) a(x₃)` follows from it, and a product potential violating it refutes it.
* `LiebThirringSum.kinetic_of_frame`: the kinetic energy inequality for every `N` gives the same inequality for every finite family
  with the frame bound `Σ_m |⟨g_m, h⟩|² ≤ ‖h‖²`.
* `LiebThirringSum.jointLattice_trapezoid`: the test on `trapPhi A a` under one explicit polynomial inequality in `A` and `a`;
  `LiebThirringSum.jointLattice_softBox` and `LiebThirringSum.jointLattice_heightLine_all`: the line `a = 3/26` of the
  trapezoid family, also contained in Theorem 23.
* `LiebThirringSum.heightNine_certificates_fail`: at `trapPhi (117/11) (3/26)`, `N = 9` and the sine-level and the soft-box
  certificates of that family both fall below `Kcl3 X³`.
* `LiebThirringSum.not_weizsaeckerCombination`, `LiebThirringSum.not_pauliCombination`, `LiebThirringSum.not_neumannCombination`:
  three further combination laws of lower bounds for `T` are false, each refuted at one explicit density.
* `LiebThirringSum.unitWell_form_lower_bound` and `LiebThirringSum.cube_form_lower_bound`: the form of the unit well and of the
  cube well bounded below by their bound states, behind Proposition 32(i); `LiebThirringSum.abs_sum_sq_wellDepth_sub_le` and
  `LiebThirringSum.abs_sum_rpow_wellDepth_sub_le`: the level sums of the unit well at the exponents `2` and `3/2`.

## Repeated code

`LiebThirringSum/LiebThirringSum/KatoChain.lean` repeats ten modules of the project `LiebThirringPair` of this folder
(mollification, chain rule, Stampacchia's lemma, the kinetic split, mixing, reality, the hypersimplex lemma, the real reduction and
Kato's identity) with the namespace renamed to `LiebThirringSum`, one section per module, and without the corollary about
`LiebThirringPair.Statement`; its last section feeds Kato's identity to the bridge. The definitions of
`LiebThirringSum/LiebThirringSum/Kinetic.lean` repeat those of `LiebThirringPair/LiebThirringPair/Statement.lean`. No third-party
code is copied or adapted; the projects depend on Lean and Mathlib only.

## Cited

* L. Schimmer, [arXiv:2203.06051v1](https://arxiv.org/abs/2203.06051v1): Section 2 (Theorem 3 and the relation (5) between the two constants) for the duality
  between the eigenvalue sum and the kinetic energy inequality; Section 4.1 for the conjecture of Lieb and Thirring and its dual
  version at `γ = 1`.
* L. Read and M. R. Schulz, [arXiv:2609.10478v2](https://arxiv.org/abs/2609.10478v2), Theorem 2: `L_{1,d} ≤ (2/√3) L^cl_{1,d}` for every `d`.
* R. L. Frank, D. Gontier and M. Lewin, [arXiv:2002.04964v3](https://arxiv.org/abs/2002.04964v3), Theorem 1 (for `d ≥ 3`, `γ ≥ 1`, the constant with `N` bound states
  is below the optimal one for every `N`), and [arXiv:2010.02981v2](https://arxiv.org/abs/2010.02981v2), Theorem 1.1 (the periodic constant equals the optimal one).
* R. D. Benguria and M. Loss, [preprint](https://arxiv.org/abs/math-ph/9906024v2), Section II, equations (9)–(11), for the commutation method.
* Cited, not read: E. H. Lieb and W. Thirring (1976), the conjecture, the duality and the sharp constant `3/16` of the
  one-dimensional inequality at the exponent `3/2`; R. D. Benguria and M. Loss, [Math. Res. Lett. 7 (2000)](https://doi.org/10.4310/MRL.2000.v7.n2.a5), journal version of the preprint above; A. Laptev and T. Weidl (2000), lifting in dimension as presented in Schimmer, proof of Theorem 8; M. I. Weinstein (1983), the sharp two-dimensional
  Gagliardo–Nirenberg constant `‖Q‖²/2` of the Townes profile; R. de L. Kronig and W. G. Penney (1931); the unrefereed claim
  `L_{1,3} < 1.13 L^cl_{1,3}` at [doi:10.5281/zenodo.25121252](https://doi.org/10.5281/zenodo.25121252) (2026).

The non-strict oscillator comparison is a special case of R. de la Bretèche (1999). Z. Liu, S. S.-T. Yau
and H. Zuo compute the exact oscillator sum in [equation (2.8)](https://arxiv.org/abs/2610.17704v1).
The paper gives the other comparisons with earlier results. The Lean proofs use no external literature claims as axioms.

## Argued in the note

* The operator part of Proposition 8 for `μ > 0`: `−Δ − (μ − |x|²)₊ ≤ −Δ + |x|² − μ`, the oscillator levels `2n + 3` with multiplicity
  `(n + 1)(n + 2)/2`, min-max, and `Lcl13 · ∫ (μ − |x|²)₊^{5/2} = μ⁴/192`. For `0 < μ < 1` the oscillator has no negative level.
  For `μ ≥ 1` use `μ = 2K + 1 + 2θ` with `K ∈ ℕ` and `0 ≤ θ < 1`. The final summand can be zero at a threshold.
  Lean checks the resulting arithmetic inequality and the exact deficit.
* The Townes profile `Q` (`−ΔQ + Q = Q³` in `ℝ²`), its identities `‖∇Q‖² = ‖Q‖² = N`, `∫ Q⁴ = 2N`, the decay of `Q` and the
  positivity of the frozen-pair defect of Proposition 12 at large distance. Lean checks the algebraic identity.
* The one-band trace of the separable periodic potential and the passage to the product state, in Section 6 of the note. Lean
  checks the Jensen inequality of Proposition 12.
* The average over rotations giving the constant `3/(N + 2)` for `N` real orthonormal functions (remark after Proposition 11).
* The readings of Proposition 13: the split of the kinetic density of a pair into its von Weizsäcker and exchange parts, and the
  kinetic energy per volume `3 T₁ (avg ρ₁)²` of the product of three band projections.
* The three-lump pair of Proposition 14: three translates with disjoint supports of a real `f ∈ C_c^∞(ℝ²)` with `∫ f² = 2/3`,
  their membership in `H¹` and the resulting pair with zero exchange part and rotation defect `∫ ρ²/4`. Lean checks the algebra.
* The band edges of the delta comb as the solutions of `Δ = ±1` (Floquet theory) and the linear-order edges `−A`, `π² − A ∓ B`
  behind Proposition 15. Lean checks every inequality after that identification.
* The bound `Φ = 3N²T/(Kcl3 X³) ≥ 9/Kcl3 = 0.98732` on every torus state, from Proposition 21(i) and Hölder's inequality
  `X³ ≤ N Y²`, and its consequence that one torus state gives at most `L_{1,3} ≥ (Kcl3/9)^{3/2} L = 1.01933 L` through
  Proposition 20.
* The reduction of the Gaussian vortex pair `√(2/π) (x₁, x₂) e^{−|x|²/2}` to circle integrals: the rotation bound `(3/4) J* ∫ ρ²`
  and the angular bound `J* ∫ ρ² (Σ_k ⟨χ_k⁴⟩/(2⟨χ_k²⟩) − (8π/J*) M)` (Gaussian integrals). Lean checks the circle inequality of
  Proposition 34.
* Floating-point values: `9NY²`, `Kcl3 X³`, `π²N⁵` of the floored trapezoids at `ε = 0.21` and `ε = 0.42` (remark after
  Proposition 26). Not used in a proof.
* Numerical values: `‖Q‖² = 11.700894`, `J* = ‖Q‖²/2 = 5.850447`, `π√3/J* = 0.93008`, `K₃^one/K₃^cl = 1.0508`. Not used in
  a proof.
