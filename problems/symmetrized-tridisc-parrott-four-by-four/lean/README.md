# A Parrott triple of 4 x 4 matrices for which the closed symmetrized tridisc is spectral but not completely spectral

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `TridiscParrott.lean`. The main theorem is `TridiscParrott.main`, of type
`TridiscParrott.Statement`; the definitions and the statement are in `TridiscParrott/Statement.lean`.

## Formal scope

`TridiscParrott.main` proves `Statement`: there are `A₁, A₂, A₃ ∈ M₂(ℂ)` such that the triple
`T_j = [[0, A_j], [0, 0]]` of operators on `ℂ² ⊕ ℂ²` (`TridiscParrott.parrottTriple`)

* commutes;
* has the closed symmetrized tridisc `Γ₃ = {(z₁ + z₂ + z₃, z₁z₂ + z₂z₃ + z₃z₁, z₁z₂z₃) : |zᵢ| ≤ 1}` as a spectral set:
  for all polynomials `p, q` with `q` zero-free on `Γ₃`, `q(T)` is invertible and `‖p(T) q(T)⁻¹‖ ≤ sup_Γ₃ |p/q|`
  (`IsRationalSpectralSet`);
* does not have `Γ₃` as a complete spectral set: the same inequality fails for some `k × k` matrix of such quotients,
  with the operator norm on `(ℂ² ⊕ ℂ²)ᵏ` on the left and the supremum over `Γ₃` of the operator norm on `ℓ²_k` on the
  right (`IsCompleteRationalSpectralSet`);
* has no normal dilation with joint spectrum in the distinguished boundary `bΓ₃` of the open symmetrized tridisc
  (`HasNormalDilation`);
* has no dilation to the restriction of a commuting normal triple with joint spectrum in `Γ₃` (`HasDilationIn`).

The theorem settles the case `n = 3` of the question of S. Pal, arXiv:1712.05707v3, Example 5.11: "Whether every
Γn-contraction consisting of commuting matrices dilates to a Γn-unitary or not remains an open problem." (A
`Γn`-contraction is a commuting tuple with `Γn` as a spectral set.) The answer is negative, with `4 × 4` matrices; that
the clauses of `Statement` give it in the sense of the source is argued outside Lean (see "Comparison with the
definitions of the source"). The witness of the proof is
`TridiscParrott.witnessA = (5/6) · (√6 E₁₁, (√3/2)(E₂₁ − E₁₂), √(2/3) E₂₂)`; the theorems of the row `thm:explicit`
are the five clauses for these matrices, and `main` is the existential built from them.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `TridiscParrott.main`, `TridiscParrott.Statement`, `TridiscParrott.parrottTriple`, `TridiscParrott.symmetrize`, `TridiscParrott.symmetrizedTridisc`, `TridiscParrott.closedSymmetrizedTridisc` |
| `thm:explicit` | `TridiscParrott.witnessA`, `TridiscParrott.witnessCore`, `TridiscParrott.cA`, `TridiscParrott.cB`, `TridiscParrott.cA_sq`, `TridiscParrott.cB_sq`, `TridiscParrott.parrottTriple_commute`, `TridiscParrott.isRationalSpectralSet_witness`, `TridiscParrott.not_isCompleteRationalSpectralSet_witness`, `TridiscParrott.not_hasNormalDilation_witness`, `TridiscParrott.not_hasDilationIn_witness` |
| `lem:calculus` | `TridiscParrott.polyEval_parrottTriple`, `TridiscParrott.parrottTriple_eq`, `TridiscParrott.parrottTriple_mul`, `TridiscParrott.blk`, `TridiscParrott.blkOp`, `TridiscParrott.blk_mul`, `TridiscParrott.blkOp_mul`, `TridiscParrott.blkOp_add`, `TridiscParrott.blk_zero_right`, `TridiscParrott.blkOp_zero_right`, `TridiscParrott.isUnit_blkOp`, `TridiscParrott.quotDeriv`, `TridiscParrott.polyEval_mul`, `TridiscParrott.polyEval_add`, `TridiscParrott.polyEval_C`, `TridiscParrott.polyEval_X`, `TridiscParrott.polyEval_one`, `TridiscParrott.polyEval_monomial`, `TridiscParrott.polyEval_point`, `TridiscParrott.map_monomialAt`, `TridiscParrott.map_polyEval`, `TridiscParrott.exists_algHom_eq_polyEval`, `TridiscParrott.polyEval_eq_aeval` |
| `lem:block` | `TridiscParrott.norm_blkOp_le`, `TridiscParrott.real_block` |
| `lem:inner` | `TridiscParrott.innerPoly`, `TridiscParrott.costara_combo`, `TridiscParrott.det_innerPoly`, `TridiscParrott.innerPoly_gram`, `TridiscParrott.sum_witnessCore` |
| `lem:schur` | `TridiscParrott.schur_three`, `TridiscParrott.schwarz_pick`, `TridiscParrott.schwarz_pick_le`, `TridiscParrott.schwarz_quot`, `TridiscParrott.hasDerivAt_add_mul`, `TridiscParrott.norm_sq_moebius`, `TridiscParrott.SchurCoeff` |
| `lem:slice` | `TridiscParrott.wact`, `TridiscParrott.wact_symmetrize`, `TridiscParrott.wact_mem`, `TridiscParrott.mi`, `TridiscParrott.mi_apply`, `TridiscParrott.mi_inj`, `TridiscParrott.eq_mi`, `TridiscParrott.cf`, `TridiscParrott.wdeg`, `TridiscParrott.eval_wact_monomial`, `TridiscParrott.trunc3`, `TridiscParrott.wdeg_le_three`, `TridiscParrott.coeff_sub_trunc3`, `TridiscParrott.eval_wact_expand`, `TridiscParrott.quot_expand`, `TridiscParrott.slT`, `TridiscParrott.slB`, `TridiscParrott.slC`, `TridiscParrott.slD`, `TridiscParrott.slice_schurCoeff` |
| `prop:star` | `TridiscParrott.star`, `TridiscParrott.star_identity`, `TridiscParrott.cross_identity`, `TridiscParrott.CurveCond`, `TridiscParrott.eS`, `TridiscParrott.eS_rel`, `TridiscParrott.conj_eS`, `TridiscParrott.norm_eS`, `TridiscParrott.sq_norm_two_add_eS`, `TridiscParrott.norm_two_add_eS`, `TridiscParrott.norm_conj_sub_eS`, `TridiscParrott.ofReal_sq_norm` |
| `prop:norm` | `TridiscParrott.norm_witness_le`, `TridiscParrott.reduce_real`, `TridiscParrott.piece_anti`, `TridiscParrott.piece_star`, `TridiscParrott.piece_aligned`, `TridiscParrott.gS_concave`, `TridiscParrott.gS_of_anti`, `TridiscParrott.gS_of_aligned`, `TridiscParrott.bS`, `TridiscParrott.phiS`, `TridiscParrott.gS`, `TridiscParrott.quad_le_of_gram`, `TridiscParrott.norm_le_of_sq`, `TridiscParrott.sq_norm_ofReal_mul`, `TridiscParrott.sq_norm_det`, `TridiscParrott.sq_norm_star`, `TridiscParrott.two_lt_sqrt_five`, `TridiscParrott.sqrt_five_lt` |
| `prop:spectral` | `TridiscParrott.isRationalSpectralSet_witness`, `TridiscParrott.key_bound`, `TridiscParrott.t_conditions`, `TridiscParrott.curvePt_mem`, `TridiscParrott.slT_nf`, `TridiscParrott.slT_eq`, `TridiscParrott.nf_bound`, `TridiscParrott.moebius_le_one`, `TridiscParrott.moebius_identity`, `TridiscParrott.nfP`, `TridiscParrott.nfQ`, `TridiscParrott.cz`, `TridiscParrott.eval_zero_eq_cf`, `TridiscParrott.eval_zero_pderiv` |
| `lem:power` | `TridiscParrott.nsum`, `TridiscParrott.eval_nsum`, `TridiscParrott.eval_zero_nsum`, `TridiscParrott.djet`, `TridiscParrott.djet_X_mul`, `TridiscParrott.djet_nsum_add_four`, `TridiscParrott.upoly`, `TridiscParrott.eval_upoly`, `TridiscParrott.eval_zero_upoly`, `TridiscParrott.djet_upoly`, `TridiscParrott.rsum`, `TridiscParrott.phiPoly`, `TridiscParrott.eval_zero_phiPoly`, `TridiscParrott.eval_zero_rsum`, `TridiscParrott.djet_phiPoly`, `TridiscParrott.trunc_disc`, `TridiscParrott.phi_value_bound`, `TridiscParrott.norm_phiPoly_le` |
| `prop:phi` | `TridiscParrott.ee`, `TridiscParrott.sqrt_three_sq`, `TridiscParrott.ee_sq_add`, `TridiscParrott.ee_cube`, `TridiscParrott.conj_ee`, `TridiscParrott.norm_ee`, `TridiscParrott.lam`, `TridiscParrott.norm_lam`, `TridiscParrott.muT`, `TridiscParrott.norm_muT`, `TridiscParrott.phiT`, `TridiscParrott.phiMat`, `TridiscParrott.parseval`, `TridiscParrott.row_le`, `TridiscParrott.phiMat_form`, `TridiscParrott.norm_phiMat_le`, `TridiscParrott.gradA`, `TridiscParrott.gradA_add`, `TridiscParrott.gradA_C_mul`, `TridiscParrott.gradA_neg`, `TridiscParrott.gradA_phiT`, `TridiscParrott.kap`, `TridiscParrott.kap_eq`, `TridiscParrott.gradA_phiMat`, `TridiscParrott.pair_entries`, `TridiscParrott.blkOp_pair_gen`, `TridiscParrott.blkOp_pair`, `TridiscParrott.eval_zero_phiMat`, `TridiscParrott.polyEval_phiMat` |
| `prop:notcomplete` | `TridiscParrott.not_isCompleteRationalSpectralSet_witness`, `TridiscParrott.exists_orders`, `TridiscParrott.margin`, `TridiscParrott.testVec` |
| `lem:normal` | `TridiscParrott.block_bound`, `TridiscParrott.scalar_form`, `TridiscParrott.inner_map_map`, `TridiscParrott.re_inner_two_nonneg`, `TridiscParrott.re_inner_nonneg`, `TridiscParrott.charHom`, `TridiscParrott.charHom_real`, `TridiscParrott.starAlg`, `TridiscParrott.starAlg_mul_comm`, `TridiscParrott.mem_starAlg`, `TridiscParrott.gen`, `TridiscParrott.jointSpectrumIn`, `TridiscParrott.polynomialJointSpectrum`, `TridiscParrott.jointSpectrum_subset_jointSpectrumIn`, `TridiscParrott.mem_jointSpectrum_of_character`, `TridiscParrott.exists_character_of_mem`, `TridiscParrott.jointSpectrum_eq_jointSpectrumIn_star`, `TridiscParrott.eq_zero_of_forall_character` |
| `prop:nodilation` | `TridiscParrott.dilates_of_extension`, `TridiscParrott.polyEval_of_dilates`, `TridiscParrott.test_value`, `TridiscParrott.not_hasDilationIn_witness`, `TridiscParrott.isClosedBoundary_closedSymmetrizedTridisc`, `TridiscParrott.distinguishedBoundary_subset_closedSymmetrizedTridisc`, `TridiscParrott.HasNormalDilation.hasDilationIn`, `TridiscParrott.not_hasNormalDilation_witness` |
| `prop:domain` | `TridiscParrott.continuous_symmetrize`, `TridiscParrott.closedPolydisc_eq`, `TridiscParrott.openPolydisc_eq`, `TridiscParrott.isCompact_closedSymmetrizedTridisc`, `TridiscParrott.closure_symmetrizedTridisc`, `TridiscParrott.zero_mem_symmetrizedTridisc`, `TridiscParrott.zero_mem_closedSymmetrizedTridisc`, `TridiscParrott.diagonal_mem`, `TridiscParrott.second_axis_mem`, `TridiscParrott.third_axis_mem`, `TridiscParrott.norm_le_of_mem`, `TridiscParrott.four_zero_zero_not_mem`, `TridiscParrott.mem_slice_iff`, `TridiscParrott.mem_of_roots`, `TridiscParrott.norm_sq_sub_norm_sq`, `TridiscParrott.schurPoint`, `TridiscParrott.schurPoint_mem`, `TridiscParrott.costara_le`, `TridiscParrott.costara_le_polydisc`, `TridiscParrott.costara_den_ne_zero`, `TridiscParrott.convex_three`, `TridiscParrott.zeta_cond` |
| `prop:sanity` | `TridiscParrott.parrottTriple_zero`, `TridiscParrott.monomialAt_zero_tuple`, `TridiscParrott.polyEval_zero_tuple`, `TridiscParrott.isRationalSpectralSet_parrottTriple_zero`, `TridiscParrott.polyEval_zero_mul_inverse`, `TridiscParrott.norm_blockOp_scalar_le`, `TridiscParrott.isCompleteRationalSpectralSet_parrottTriple_zero`, `TridiscParrott.jointSpectrum_zero_subset`, `TridiscParrott.hasDilationIn_parrottTriple_zero`, `TridiscParrott.symmetrize_one`, `TridiscParrott.eq_one_of_six_le`, `TridiscParrott.peak_mem_distinguishedBoundary`, `TridiscParrott.jointSpectrum_const_subset`, `TridiscParrott.hasNormalDilation_peak`, `TridiscParrott.denominator_one`, `TridiscParrott.bound_zero` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| polynomial calculus, spectral and complete spectral set, block operator | `TridiscParrott.monomialAt`, `TridiscParrott.polyEval`, `TridiscParrott.IsRationalSpectralSet`, `TridiscParrott.blockOp`, `TridiscParrott.IsCompleteRationalSpectralSet` |
| distinguished boundary, joint spectrum, dilations | `TridiscParrott.IsClosedBoundary`, `TridiscParrott.distinguishedBoundary`, `TridiscParrott.jointSpectrum`, `TridiscParrott.IsNormalTupleIn`, `TridiscParrott.Dilates`, `TridiscParrott.HasNormalDilation`, `TridiscParrott.IsSubnormalIn`, `TridiscParrott.HasDilationIn` |
| satisfiability telescope of `main` | `TridiscParrott.main_telescope` |

The operator layer of `Statement.lean`, the polynomial calculus (`YesCalculus.lean`), the joint spectra of commuting
normal operators (`YesSpectrum.lean`), the positivity lemmas (`YesNormal.lean`), the block bound (`YesBlock.lean`),
`schwarz_pick`, `norm_le_of_sq`, `quotDeriv`, the block operator lemmas `blk` to `norm_blkOp_le`, `dilates_of_extension`
and `polyEval_of_dilates` are copies from our note on the closed tetrablock with a `4 × 4` Parrott triple, which took
part of them from our note on the failure of rational dilation on the pentablock.

The candidate witness, the point `e = (−4 + 3i)/5` of `prop:star` and the split of the proof of `reduce_real` were
found with a numerical exploration (semidefinite programming and optimisation in floating point); no number from it is
used in a proof: every inequality above is checked by the Lean kernel in exact arithmetic, and the constants
`r = 99/100`, `r₁ = 199/200` and `6/5` enter as exact rationals.

## Outside the Lean project

### Comparison with the definitions of the source (not checked in Lean)

Dilations are asked for polynomials (monomials) only, the joint spectrum is taken relative to all bounded operators,
and `bΓ₃` is the intersection of all closed subsets of `Γ₃` on which every function continuous on `Γ₃` and holomorphic
on `G₃` attains its maximum modulus; each of these choices makes a dilation easier to have, so the two negative clauses
are at least as strong as the absence of a normal `bΓ₃`-dilation (a `Γ₃`-unitary dilation) in the sense of
S. Pal, arXiv:1712.05707v3, Section 2.3 and Definition 5.1.
For a commuting normal triple the joint spectrum used here equals the set of character values of the generated C*-algebra
(`TridiscParrott.jointSpectrum_eq_jointSpectrumIn_star`), which lies in the Taylor spectrum (a standard fact, not checked
in Lean).

### Cited from the literature
* The question on general compact sets and the claim that rational dilation fails on `Γ₃`, with an
  infinite-dimensional example (Section 7; the arXiv record carries the comment "Incomplete"); success on the closed
  symmetrized bidisc (Agler and Young) and failure on the closed tridisc (Parrott), both cited, not read; as cited
  there: S. Pal, arXiv:1610.00425v2.
* Example 5.11 (the question answered here for `n = 3`), Holbrook's dilation of commuting `2 × 2` contractions (cited,
  not read; as cited there), Lemma 5.7, Lemma 5.8 and Theorem 5.10 (`(S, P, 0)` dilates whenever `(S, P)` is a
  `Γ₂`-contraction), the definitions of spectral set, complete spectral set, distinguished boundary and `Γn`-unitary
  dilation: S. Pal, arXiv:1712.05707v3.
* Costara's maps `f_λ` on `G_n`, `z ∈ G_n` iff `sup_{|λ| ≤ 1} |f_λ(z)| < 1` (Theorem 3.2 of Costara, cited, not read;
  as cited there), `γ_{G₃}(0; ·) = ρ₃` on `L_{1,3}` (Proposition 1), `γ_{G₃}(0; e₂) ≤ C₀ = (8/(13√13 − 35))^{1/2}`
  (Lemma 6) and the equality by computer calculations (Remark after Lemma 6): N. Nikolov, P. Pflug, P. J. Thomas and
  W. Zwonek, arXiv:math/0608496v2.
* Necessary conditions in a Schwarz lemma for `G_n`: S. Pal and S. Roy, arXiv:1904.10052v2 (Theorem 3.2) and
  arXiv:2110.04819v1 (Introduction: "we do not expect to achieve a set of necessary and sufficient conditions in the
  Schwarz lemma for Gn when n ≥ 3").
* The Parrott shape `T_j = [[0, A_j], [0, 0]]` and the existence of such a triple of some size for the tetrablock
  (Theorem 0.1): S. Mandal and S. K. Ray, arXiv:2609.37698v1.
* An explicit `4 × 4` Parrott triple for the closed tridisc (Section 5) and, through a polynomial retract onto the
  tridisc, the failure of rational dilation on a seven-dimensional generalized tetrablock (Theorem 6.1):
  A. Gupta, S. Mandal, A. Pal and B. Paul, arXiv:2612.09935v1. Explicit examples on the hexablock and the pentablock:
  S. Pal and N. Tomar, arXiv:2612.14194v1.
* A `Γ₃`-contraction with a `Γ₃`-isometric dilation that fails the condition `E₁*E₁ − E₁E₁* = E₂*E₂ − E₂E₂*` on its
  fundamental operators (abstract): S. Mandal and A. Pal, arXiv:2108.10635v1. Conditional dilations of classes of
  `Γn`-contractions (abstract): A. Pal, arXiv:1704.04508v2.
* Schur's algorithm and the Schwarz-Pick lemma, of which `schur_three` is the first two steps (classical, cited, not
  read; the one-variable Schwarz lemma is taken from Mathlib).
