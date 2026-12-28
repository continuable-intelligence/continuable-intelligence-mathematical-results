# Trace-preserving and general pairs in the PPT squared question on 4 x 4 matrices

This Lean project accompanies the note "Trace-preserving and general pairs in the PPT squared question on
4 x 4 matrices" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `CptpBridgeFour.lean`. The main theorem is `CptpBridgeFour.main`, of type
`CptpBridgeFour.Statement`; the definitions and the statement are in `CptpBridgeFour/Statement.lean`.

## Formal scope

`Statement` says: for linear maps of the complex `4 × 4` matrices, "for all `Φ, Ψ` that are PPT (the Choi
matrix and its partial transpose are positive semidefinite) and trace preserving, the Choi matrix of `Ψ ∘ Φ`
is a finite sum of projections on product vectors" holds if and only if "for all PPT `Φ, Ψ`, the Choi matrix
of `Ψ ∘ Φ` is a finite sum of projections on product vectors" holds. The left side concerns
trace-preserving maps. The right side is
Conjecture IV.1 of [arXiv:1807.01266v2](https://arxiv.org/abs/1807.01266v2) at `d1 = d2 = d3 = 4`, with entanglement breaking read as separability
of the Choi matrix. The proof is exact: every PPT map is
`Φ' ∘ Ad M` with `Φ'` PPT and trace preserving (`CptpBridgeFour.normalize`), with no perturbation and no
limit. Mathlib's spectral theorem for Hermitian matrices decomposes `traceMat Φ`, the matrix of the functional
`X ↦ tr (Φ X)`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `CptpBridgeFour.main`, `CptpBridgeFour.Statement` |
| `prop:sanity` | `CptpBridgeFour.lhs_witness`, `CptpBridgeFour.rhs_witness`, `CptpBridgeFour.replacer`, `CptpBridgeFour.replacer_ppt`, `CptpBridgeFour.replacer_tp`, `CptpBridgeFour.replacer_comp`, `CptpBridgeFour.replacer_comp_eb`, `CptpBridgeFour.choi_replacer`, `CptpBridgeFour.traceMap`, `CptpBridgeFour.traceMap_ppt`, `CptpBridgeFour.traceMap_not_tp`, `CptpBridgeFour.choi_traceMap`, `CptpBridgeFour.id_tp`, `CptpBridgeFour.id_not_ppt`, `CptpBridgeFour.id_not_eb`, `CptpBridgeFour.partialTranspose_one`, `CptpBridgeFour.partialTranspose_smul` |
| `lem:trace` | `CptpBridgeFour.traceMat`, `CptpBridgeFour.map_apply_choi`, `CptpBridgeFour.trace_map`, `CptpBridgeFour.testVec`, `CptpBridgeFour.quad_traceMat`, `CptpBridgeFour.traceMat_isHermitian`, `CptpBridgeFour.traceMat_posSemidef` |
| `lem:support` | `CptpBridgeFour.choi_mulVec_testVec`, `CptpBridgeFour.star_testVec`, `CptpBridgeFour.choi_kernel_right`, `CptpBridgeFour.choi_kernel_left`, `CptpBridgeFour.map_kernel_left`, `CptpBridgeFour.map_kernel_right` |
| `lem:congr` | `CptpBridgeFour.adMap`, `CptpBridgeFour.choi_comp_adMap`, `CptpBridgeFour.choi_adMap_comp`, `CptpBridgeFour.liftIn`, `CptpBridgeFour.liftOut`, `CptpBridgeFour.ppt_comp_adMap`, `CptpBridgeFour.ppt_adMap_comp`, `CptpBridgeFour.eb_comp_adMap` |
| `lem:fill` | `CptpBridgeFour.fillMap`, `CptpBridgeFour.choi_fillMap`, `CptpBridgeFour.partialTranspose_choi_fillMap`, `CptpBridgeFour.fillMap_ppt`, `CptpBridgeFour.trace_fillMap`, `CptpBridgeFour.choi_add`, `CptpBridgeFour.partialTranspose_add`, `CptpBridgeFour.ppt_add` |
| `prop:normalize` | `CptpBridgeFour.normalize`, `CptpBridgeFour.normalize_core` |

Definitions used in the text:

| Note | Lean declarations |
| --- | --- |
| Choi matrix, partial transpose, PPT, entanglement breaking, trace preserving | `CptpBridgeFour.Mat`, `CptpBridgeFour.choi`, `CptpBridgeFour.partialTranspose`, `CptpBridgeFour.IsPPT`, `CptpBridgeFour.EntanglementBreaking`, `CptpBridgeFour.TracePreserving` |
| the partial transpose of `C_Φ` is the Choi matrix of `ϑ ∘ Φ` | `CptpBridgeFour.partialTranspose_choi` |
| entries of positive semidefinite matrices | `CptpBridgeFour.psd_symm`, `CptpBridgeFour.psd_diag`, `CptpBridgeFour.psd_minor` |

The definitions `Mat`, `choi`, `partialTranspose`, `IsPPT`, `EntanglementBreaking`, the file
`CptpBridgeFour/Psd.lean`, and `partialTranspose_one`, `traceMap`, `choi_traceMap`, `traceMap_ppt`,
`id_not_ppt`, `id_not_eb` of `CptpBridgeFour/Sanity.lean` are adapted from an earlier formalization by the
authors (unchanged up to the namespace).

## Outside the Lean project

### Cited from the literature
* Conjecture IV.1 (Version 2), the definitions of completely copositive maps, entanglement breaking maps and
  quantum channels, and the sentence on Choi's theorem: Christandl, Müller-Hermes, Wolf, [arXiv:1807.01266v2](https://arxiv.org/abs/1807.01266v2)
  (Ann. Henri Poincaré 20 (2019) 2295-2322), Sections I and IV.A.
* Choi's theorem (completely positive maps correspond to positive semidefinite Choi matrices): cited, not read,
  as cited in [arXiv:1807.01266v2](https://arxiv.org/abs/1807.01266v2), Section I.C.
* For trace-preserving maps (left side of `Statement`), the
  equivalence of entanglement breaking with separability of the Choi matrix (Horodecki, Shor, Ruskai,
  [Rev. Math. Phys. 15 (2003) 629-641](https://doi.org/10.1142/S0129055X03001709)): cited, not read; used only to read the definition
  `EntanglementBreaking`, which both sides of `Statement` share. For maps without the trace condition, as on
  the right side, separability of the Choi matrix is the definition used here.
* The conjecture for trace-preserving PPT maps (abstract) and for pairs of PPT maps (Conjecture 1.1):
  Kennedy, Manor, Paulsen, [arXiv:1710.08475v2](https://arxiv.org/abs/1710.08475v2).
* The sentence of Section 7 that it is enough to prove the conjecture for unital and trace-preserving PPT maps
  with trivial multiplicative domain, stated there without proof: Rahaman, Jaques, Paulsen, [arXiv:1801.05542v2](https://arxiv.org/abs/1801.05542v2)
  (J. Math. Phys. 59 (2018) 062201).
* In the proof of Theorem D (an inequality for PPT matrices), the identity `v ∈ ker Tr_B C ⇒ C (v ⊗ e_j) = 0`
  and the normalisation of the partial trace by a local congruence after restriction to the range of `Tr_B C`:
  T. Correia, Zenodo preprint, Version 3.0 (11 December 2026), [doi:10.5281/zenodo.25098858](https://doi.org/10.5281/zenodo.25098858). Credited in the note
  for the mechanism of `lem:support` and `prop:normalize`; `prop:normalize` keeps the dimension `4` by the fill
  map instead of the restriction. The abstract and §1.1 of [the same preprint](https://doi.org/10.5281/zenodo.25098858) record counterexamples for pairs in dimension 10 and single channels in dimension 14.
* The unrestricted conjecture fails in higher dimensions. [OpenAI, *Entanglement with zero distillable secret key in local dimension ten*](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/Entanglement-with-zero-distillable-secret-key-in-local-dimension-ten-September-27-2026/paper.pdf), unrefereed GitHub preprint dated 27 September 2026, gives two PPT maps on `M10(C)` without a trace condition whose composition is not entanglement breaking (Theorem 1.2). Theorem 1.3 gives one trace-preserving PPT channel on `M21(C)` whose square is not entanglement breaking.
* Correia reports single-channel counterexamples in dimensions [14, Theorem 1.1, 11 December 2026](https://doi.org/10.5281/zenodo.25091375) and [10, Theorem 1, 12 December 2026](https://doi.org/10.5281/zenodo.25113569). [Correia and Faisal, arXiv:2612.27195v1](https://arxiv.org/abs/2612.27195v1) (16 December 2026, p. 2) review the successive bounds. These external results are independent of the equivalence proved here.

### Comparison with the literature
This proof establishes the trace-preserving part of the reduction stated by Rahaman, Jaques
and Paulsen at fixed dimension `(4, 4, 4)`. It applies even when `traceMat Φ` is singular.

### Scope
* `Statement` equates the two assertions for pairs at `d1 = d2 = d3 = 4`. Four is the first open complex dimension in the cited literature. The theorem leaves open both the diagonal orthogonal covariant pair question on `M4(C)` and the separate single-map square question there (Christandl, Müller-Hermes and Wolf, Conjecture I.1).
* If either PPT map has Kraus rank at most two, its Choi matrix is separable by [Horodecki, Lewenstein, Vidal and Cirac, §III, Theorem 1 and the preceding rank bound](https://arxiv.org/abs/quant-ph/0002089v1) on the local supports. The composition is then entanglement breaking. This known special case is outside the Lean project.

### Argued in the note
* That `IsPPT` is "completely positive and completely copositive" under Choi's theorem (cited; the identity
  `Γ(C_Φ) = C_{ϑ ∘ Φ}` itself is `CptpBridgeFour.partialTranspose_choi`).
