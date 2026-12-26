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
is the inequality of the question. The numbering below is that of the note.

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

No theorem of either project has `∀ N, KineticInequality N` or `Statement` as a premise taken from the environment: the
inequality for every `N` is the explicit hypothesis of the bridge.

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
| Definitions | `LiebThirringSum.Statement`, `LiebThirringSum.negEigenvalueSum`, `LiebThirringSum.eigenMultiplicity`, `LiebThirringSum.eigenspace`, `LiebThirringSum.IsWeakEigenfunction`, `LiebThirringSum.IsInFormDomain`, `LiebThirringSum.IsH1WithGradient`, `LiebThirringSum.IsWeakPartialDeriv`, `LiebThirringSum.Lcl13`, `LiebThirringSum.KineticInequality`, `LiebThirringSum.Kcl3`, `LiebThirringSum.kinetic`, `LiebThirringSum.density`, `LiebThirringSum.IsOrthonormalFamily`, `LiebThirringSum.l2Inner`, `LiebThirringSum.KineticInequalityWith`, `LiebThirringSum.SpectralBound`, `LiebThirringSum.Lcl`, `LiebThirringPair.Statement`, `LiebThirringPair.KineticInequality`, `LiebThirringPair.KineticInequalityReal`, `LiebThirringPair.KineticInequalityOneNonneg`, `LiebThirringPair.mix` |
| Checks of the definitions | `LiebThirringSum.statement_witness`, `LiebThirringSum.statement_at_zero`, `LiebThirringSum.negEigenvalueSum_zero`, `LiebThirringSum.eigenMultiplicity_eq_finrank`, `LiebThirringSum.negEigenvalueSum_eq_top`, `LiebThirringSum.volume_unitBall`, `LiebThirringPair.statement_witness` |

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
* Cited, not read: E. H. Lieb and W. Thirring (1976), the conjecture and the duality; A. Laptev and T. Weidl (2000), the lifting in dimension; M. I. Weinstein (1983), the sharp two-dimensional
  Gagliardo–Nirenberg constant `‖Q‖²/2` of the Townes profile; R. de L. Kronig and W. G. Penney (1931); the unrefereed claim
  `L_{1,3} < 1.13 L^cl_{1,3}` at [doi:10.5281/zenodo.25121252](https://doi.org/10.5281/zenodo.25121252) (2026).

None of the cited results is used in a Lean proof.

## Argued in the note

* The operator part of Proposition 8: `−Δ − (μ − |x|²)₊ ≤ −Δ + |x|² − μ`, the oscillator levels `2n + 3` with multiplicity
  `(n + 1)(n + 2)/2`, min-max, and `Lcl13 · ∫ (μ − |x|²)₊^{5/2} = μ⁴/192`. Lean checks the arithmetic.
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
* Numerical values: `‖Q‖² = 11.700894`, `J* = ‖Q‖²/2 = 5.850447`, `π√3/J* = 0.93008`, `K₃^one/K₃^cl = 1.0508`. Not used in
  a proof.
