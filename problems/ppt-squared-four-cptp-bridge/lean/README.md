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
Conjecture IV.1 of arXiv:1807.01266v2 at `d1 = d2 = d3 = 4`, with entanglement breaking read as separability
of the Choi matrix. The proof is exact: every PPT map is
`Φ' ∘ Ad M` with `Φ'` PPT and trace preserving (`CptpBridgeFour.normalize`), with no perturbation and no
limit. Mathlib's spectral theorem for Hermitian matrices decomposes `traceMat Φ`, the matrix of the functional
`X ↦ tr (Φ X)`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `CptpBridgeFour.main`, `CptpBridgeFour.Statement` |
| `prop:sanity` | `CptpBridgeFour.lhs_witness`, `CptpBridgeFour.rhs_witness`, `CptpBridgeFour.replacer`, `CptpBridgeFour.replacer_ppt`, `CptpBridgeFour.replacer_tp`, `CptpBridgeFour.replacer_comp`, `CptpBridgeFour.replacer_comp_eb`, `CptpBridgeFour.choi_replacer`, `CptpBridgeFour.traceMap`, `CptpBridgeFour.traceMap_ppt`, `CptpBridgeFour.traceMap_not_tp`, `CptpBridgeFour.choi_traceMap`, `CptpBridgeFour.id_tp`, `CptpBridgeFour.id_not_ppt`, `CptpBridgeFour.id_not_eb`, `CptpBridgeFour.partialTranspose_one` |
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
  quantum channels, and the sentence on Choi's theorem: Christandl, Müller-Hermes, Wolf, arXiv:1807.01266v2
  (Ann. Henri Poincaré 20 (2019) 2295-2322), Sections I and IV.A.
* Choi's theorem (completely positive maps correspond to positive semidefinite Choi matrices): cited, not read,
  as cited in arXiv:1807.01266v2, Section I.C.
* For trace-preserving maps (left side of `Statement`), the
  equivalence of entanglement breaking with separability of the Choi matrix (Horodecki, Shor, Ruskai,
  Rev. Math. Phys. 15 (2003) 629-641): cited, not read; used only to read the definition
  `EntanglementBreaking`, which both sides of `Statement` share. For maps without the trace condition, as on
  the right side, separability of the Choi matrix is the definition used here.
* The conjecture for trace-preserving PPT maps (abstract) and for pairs of PPT maps (Conjecture 1.1):
  Kennedy, Manor, Paulsen, arXiv:1710.08475v2.
* The sentence of Section 7 that it is enough to prove the conjecture for unital and trace-preserving PPT maps
  with trivial multiplicative domain, stated there without proof: Rahaman, Jaques, Paulsen, arXiv:1801.05542v2
  (J. Math. Phys. 59 (2018) 062201).
* In the proof of Theorem D (an inequality for PPT matrices), the identity `v ∈ ker Tr_B C ⇒ C (v ⊗ e_j) = 0`
  and the normalisation of the partial trace by a local congruence after restriction to the range of `Tr_B C`:
  T. Correia, Zenodo preprint, Version 3.0 (11 December 2026), doi:10.5281/zenodo.25098858. Credited in the note
  for the mechanism of `lem:support` and `prop:normalize`; `prop:normalize` keeps the dimension `4` by the fill
  map instead of the restriction. The abstract of Version 3.0 also records that high-dimensional
  counterexamples refute the unrestricted PPT2 conjecture in local dimension `10` for map pairs and dimension
  `14` for single trace-preserving channels, leaving complex dimension four as the first open dimension.
* The high-dimensional counterexamples: OpenAI Math Release, *Entanglement with zero distillable secret key in
  local dimension ten*, preprint dated 27 September 2026 (public 6 October 2026), Theorems 1.2–1.3 (two PPT maps
  on `M10(C)` whose composition is not entanglement breaking; a trace-preserving PPT channel on `M21(C)` whose
  square is not entanglement breaking).
* Correia and Faisal, *Disproving the PPT^k Conjecture for Every k: No Fixed Power Breaks Entanglement for All
  PPT Channels*, arXiv:2612.27195v1 (16 December 2026): records the dimension-10 and dimension-21 counterexamples
  and that the four-dimensional case remains under study.

### Comparison with the literature
This proof establishes the trace-preserving part of the reduction stated by Rahaman, Jaques
and Paulsen at fixed dimension `(4, 4, 4)`. It applies even when `traceMat Φ` is singular.

### Scope
* `Statement` relates the two forms at `d1 = d2 = d3 = 4`; the answer at `(4, 4, 4)`, in either form, remains
  open. The unrestricted two-map conjecture (Conjecture IV.1) is false in local dimension `10`, and the
  trace-preserving single-channel square question fails in higher dimensions (local dimension `14` as recorded
  by Correia, dimension `21` in OpenAI's Theorem 1.3), so complex dimension four is the first open dimension
  (OpenAI, 27 September 2026, public 6 October 2026; Correia, v3.0, 11 December 2026; Correia and Faisal,
  arXiv:2612.27195, 16 December 2026).
* The pairs covariant under the diagonal orthogonal group and the pairs in which one map has Kraus rank at most
  two are the next questions on the way to it.
* `Statement` is about pairs of maps; the single map composed with itself (Conjecture I.1 of
  arXiv:1807.01266v2) is a further question at `d = 4`.

### Argued in the note
* That `IsPPT` is "completely positive and completely copositive" under Choi's theorem (cited; the identity
  `Γ(C_Φ) = C_{ϑ ∘ Φ}` itself is `CptpBridgeFour.partialTranspose_choi`).
