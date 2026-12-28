# A Parrott triple of 4 x 4 matrices for which the closed tetrablock is spectral but not completely spectral

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `TetrablockParrott.lean`. The main theorem is `TetrablockParrott.main`, of type
`TetrablockParrott.Statement`; the definitions and the statement are in `TetrablockParrott/Statement.lean`.

## Formal scope

`TetrablockParrott.main` proves `Statement`: there are `A₁, A₂, A₃ ∈ M₂(ℂ)` such that the triple
`T_j = [[0, A_j], [0, 0]]` of operators on `ℂ² ⊕ ℂ²` (`TetrablockParrott.parrottTriple`)

* commutes;
* has the closed tetrablock `Ē` as a spectral set: for all polynomials `p, q` with `q` zero-free on `Ē`, `q(T)` is
  invertible and `‖p(T) q(T)⁻¹‖ ≤ sup_Ē |p/q|` (`IsRationalSpectralSet`);
* does not have `Ē` as a complete spectral set: the same inequality fails for some `k × k` matrix of such quotients,
  with the operator norm on `(ℂ² ⊕ ℂ²)ᵏ` on the left and the supremum over `Ē` of the operator norm on `ℓ²_k` on the
  right (`IsCompleteRationalSpectralSet`);
* has no normal dilation with joint spectrum in the distinguished boundary of the tetrablock (`HasNormalDilation`);
* has no dilation to the restriction of a commuting normal triple with joint spectrum in `Ē` (`HasDilationIn`).

The tetrablock is `E = {x ∈ ℂ³ : 1 - x₁z - x₂w + x₃zw ≠ 0 for |z|, |w| ≤ 1}` ([arXiv:2609.37698v1](https://arxiv.org/abs/2609.37698v1), (0.1)). The
spectral and complete spectral sets follow the Introduction of [arXiv:2609.37698v1](https://arxiv.org/abs/2609.37698v1), with the identification
`M_k(B(H)) = B(Hᵏ)` of its (1.2). Dilations are asked for polynomials only and the joint spectrum is taken relative
to all bounded operators, so the two negative clauses are at least as strong as the normal `bE`-dilation of the
source.

The statement is ours. Theorem 0.1 of [arXiv:2609.37698v1](https://arxiv.org/abs/2609.37698v1) states the existence of some `n ∈ ℕ` and `A₁, A₂, A₃ ∈ M_n`
with the spectral and the non-complete clause; the size `n` is not determined there. `Statement` is that sentence
with `n = 2`. No read source asks for the size. The witness of the proof is
`TetrablockParrott.witnessA = ((3/4) E₁₂, (3/4) E₂₁, (1/2) I)`; `Statement` itself is an existential.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `TetrablockParrott.main`, `TetrablockParrott.Statement`, `TetrablockParrott.parrottTriple`, `TetrablockParrott.tetrablock` |
| `prop:witness` | `TetrablockParrott.witnessA`, `TetrablockParrott.witnessB`, `TetrablockParrott.witnessA_combo`, `TetrablockParrott.norm_le_of_sq`, `TetrablockParrott.real_bound`, `TetrablockParrott.norm_witnessA_combo_le`, `TetrablockParrott.norm_witnessA_one`, `TetrablockParrott.norm_witnessA_two`, `TetrablockParrott.norm_witnessB_le`, `TetrablockParrott.norm_witnessB_three`, `TetrablockParrott.witnessW`, `TetrablockParrott.witnessVec`, `TetrablockParrott.witnessW_mulVec`, `TetrablockParrott.one_lt_norm_witnessW`, `TetrablockParrott.c0_witness` |
| `lem:calculus` | `TetrablockParrott.polyEval_parrottTriple`, `TetrablockParrott.parrottTriple_eq`, `TetrablockParrott.blk`, `TetrablockParrott.blkOp`, `TetrablockParrott.blk_mul`, `TetrablockParrott.blkOp_mul`, `TetrablockParrott.blkOp_add`, `TetrablockParrott.blk_zero_right`, `TetrablockParrott.blkOp_zero_right`, `TetrablockParrott.isUnit_blkOp`, `TetrablockParrott.polyEval_mul`, `TetrablockParrott.polyEval_add`, `TetrablockParrott.polyEval_C`, `TetrablockParrott.polyEval_X`, `TetrablockParrott.polyEval_one`, `TetrablockParrott.exists_algHom_eq_polyEval`, `TetrablockParrott.polyEval_eq_aeval`, `TetrablockParrott.parrottTriple_mul`, `TetrablockParrott.parrottTriple_commute` |
| `lem:block` | `TetrablockParrott.norm_blkOp_le`, `TetrablockParrott.real_block` |
| `lem:schwarz` | `TetrablockParrott.schwarz_pick`, `TetrablockParrott.hasDerivAt_eval`, `TetrablockParrott.quotDeriv`, `TetrablockParrott.derivative_bound_curve`, `TetrablockParrott.slice`, `TetrablockParrott.axis`, `TetrablockParrott.hasDerivAt_slice`, `TetrablockParrott.hasDerivAt_axis`, `TetrablockParrott.exists_rotate`, `TetrablockParrott.derivative_bounds`, `TetrablockParrott.bidisc_mem_tetrablock`, `TetrablockParrott.third_axis_mem_tetrablock` |
| `prop:spectral` | `TetrablockParrott.isRationalSpectralSet_witness` |
| `lem:closure` | `TetrablockParrott.le_of_mem_tetrablock`, `TetrablockParrott.le_of_mem_tetrablock'`, `TetrablockParrott.le_of_mem_closure`, `TetrablockParrott.norm_fst_lt_one`, `TetrablockParrott.norm_snd_lt_one`, `TetrablockParrott.norm_le_one_of_mem_closure`, `TetrablockParrott.sq_sub_sq_unimodular`, `TetrablockParrott.two_mul_norm_le`, `TetrablockParrott.closure_bounds` |
| `lem:gram` | `TetrablockParrott.gram_identity`, `TetrablockParrott.norm_o_le`, `TetrablockParrott.two_mul_le_of_sq_le`, `TetrablockParrott.gram_le` |
| `prop:poly` | `TetrablockParrott.rho`, `TetrablockParrott.yPoly`, `TetrablockParrott.sPoly`, `TetrablockParrott.nPoly`, `TetrablockParrott.pPoly`, `TetrablockParrott.boundP`, `TetrablockParrott.norm_pPoly_le`, `TetrablockParrott.pPoly_form` |
| `prop:notcomplete` | `TetrablockParrott.eval_pderiv_mul_zero`, `TetrablockParrott.eval_zero_nPoly`, `TetrablockParrott.eval_zero_sPoly`, `TetrablockParrott.mblk`, `TetrablockParrott.sum_pderiv_pPoly`, `TetrablockParrott.polyEval_pPoly`, `TetrablockParrott.polyEval_pPoly'`, `TetrablockParrott.testVec`, `TetrablockParrott.blockOp_testVec`, `TetrablockParrott.blkOp_pair`, `TetrablockParrott.not_isCompleteRationalSpectralSet_witness` |
| `lem:normal` | `TetrablockParrott.block_bound`, `TetrablockParrott.scalar_form`, `TetrablockParrott.inner_map_map`, `TetrablockParrott.re_inner_two_nonneg`, `TetrablockParrott.re_inner_nonneg`, `TetrablockParrott.charHom`, `TetrablockParrott.charHom_real`, `TetrablockParrott.starAlg`, `TetrablockParrott.mem_jointSpectrum_of_character`, `TetrablockParrott.exists_character_of_mem`, `TetrablockParrott.jointSpectrum_eq_jointSpectrumIn_star`, `TetrablockParrott.eq_zero_of_forall_character` |
| `prop:nodilation` | `TetrablockParrott.dilates_of_extension`, `TetrablockParrott.polyEval_of_dilates`, `TetrablockParrott.not_hasDilationIn_witness`, `TetrablockParrott.isCompact_closure_tetrablock`, `TetrablockParrott.isClosedBoundary_closure_tetrablock`, `TetrablockParrott.distinguishedBoundary_subset_closure`, `TetrablockParrott.HasNormalDilation.hasDilationIn`, `TetrablockParrott.not_hasNormalDilation_witness` |
| `prop:sanity` | `TetrablockParrott.zero_mem_tetrablock`, `TetrablockParrott.not_mem_tetrablock_one_zero_zero`, `TetrablockParrott.parrottTriple_zero`, `TetrablockParrott.monomialAt_zero_tuple`, `TetrablockParrott.polyEval_zero_tuple`, `TetrablockParrott.isRationalSpectralSet_parrottTriple_zero`, `TetrablockParrott.polyEval_zero_mul_inverse`, `TetrablockParrott.norm_blockOp_scalar_le`, `TetrablockParrott.isCompleteRationalSpectralSet_parrottTriple_zero`, `TetrablockParrott.jointSpectrum_zero_subset`, `TetrablockParrott.hasDilationIn_parrottTriple_zero` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| polynomial calculus, spectral and complete spectral set, block operator | `TetrablockParrott.monomialAt`, `TetrablockParrott.polyEval`, `TetrablockParrott.IsRationalSpectralSet`, `TetrablockParrott.blockOp`, `TetrablockParrott.IsCompleteRationalSpectralSet` |
| distinguished boundary, joint spectrum, dilations | `TetrablockParrott.IsClosedBoundary`, `TetrablockParrott.distinguishedBoundary`, `TetrablockParrott.jointSpectrum`, `TetrablockParrott.IsNormalTupleIn`, `TetrablockParrott.Dilates`, `TetrablockParrott.HasNormalDilation`, `TetrablockParrott.IsSubnormalIn`, `TetrablockParrott.HasDilationIn` |
| satisfiability telescope of `main` | `TetrablockParrott.main_telescope` |

The operator layer of `Statement.lean`, the polynomial calculus (`YesCalculus.lean`), the joint spectra of
commuting normal operators (`YesSpectrum.lean`), `schwarz_pick`, `hasDerivAt_eval`, `quotDeriv` and
`dilates_of_extension` are copies from our published [note on rational dilation on the pentablock](../../pentablock-rational-dilation/) with a
`3 × 3` triple.

## Outside the Lean project

### Cited from the literature
* Theorem 0.1 (existence of some `n` and a Parrott triple of size `2n`, spectral but not completely spectral for the
  closed tetrablock; "Consequently, rational dilation fails on the tetrablock"), Corollary 3.3 (with Corollary 3.9 of
  Pisier's book on operator spaces, cited, not read; as cited there), the definitions of spectral set, complete
  spectral set and normal `∂Ω`-dilation (Introduction), the tetrablock (0.1), the slices of Proposition 2.1, the
  inequalities (2.3), (2.4) and the distinguished boundary (2.5) (from Abouhajar, White and Young, cited, not read;
  as cited there), the function `F_ρ` of Theorem 2.6 with `DF_ρ(0) = (B₁, B₂, ρB₃)`, the identification
  `COT₀(Ē) = MIN(ℓ¹₂ ⊕∞ ℂ)` (Theorem 2.8), the formula (2.25), the Parrott-like homomorphism and its calculus
  (3.1)-(3.7), Lemma 3.1 and Theorem 3.2 (a theorem of Paulsen, cited, not read; as stated there):
  S. Mandal and S. K. Ray, [arXiv:2609.37698v1](https://arxiv.org/abs/2609.37698v1).
* A condition on the fundamental operators stated to be necessary for rational dilation of a class of `E`-contractions,
  and an `E`-contraction violating it, presented as a counterexample: S. Pal, [arXiv:1405.4985](https://arxiv.org/abs/1405.4985) (J. Funct. Anal. 269 (2015)).
* An `E`-contraction with a tetrablock-isometric lift that violates "a condition previously thought to be necessary";
  the question "appears to be unresolved at this time": J. A. Ball and H. Sau, [arXiv:1907.10832v1](https://arxiv.org/abs/1907.10832v1) (J. Funct. Anal. 278 (2020)).
* An explicit `4 × 4` Parrott triple for the closed tridisc and the failure of rational dilation on a
  seven-dimensional generalized tetrablock; Remark 6.3 states that no assertion on the ordinary tetrablock is needed:
  A. Gupta, S. Mandal, A. Pal and B. Paul, [arXiv:2612.09935v1](https://arxiv.org/abs/2612.09935v1).
* Explicit counterexamples on the hexablock and the pentablock, and the derivation of the failure on the hexablock
  from Mandal and Ray's theorem: S. Pal and N. Tomar, [arXiv:2612.14194v1](https://arxiv.org/abs/2612.14194v1).

### Argued in the note
* The operator-space form of `prop:witness` (remark after it): by (2.25), Proposition 2.1 and Corollary 2.7 of
  [arXiv:2609.37698v1](https://arxiv.org/abs/2609.37698v1), (a) says that `e_j ↦ A_j` is a contraction `ℓ¹₂ ⊕∞ ℂ → M₂`, and (b), (c) say that it is
  not 2-contractive on `MIN(ℓ¹₂ ⊕∞ ℂ)`.
