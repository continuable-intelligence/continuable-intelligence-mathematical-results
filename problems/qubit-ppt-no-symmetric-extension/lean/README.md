# Qubit-qudit states with positive partial transpose and no symmetric extension on the qudit

This Lean project accompanies the note "Qubit-qudit states with positive partial transpose and no
symmetric extension on the qudit" by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `QubitPPTExtension.lean`. The main theorem is `QubitPPTExtension.main`, of type
`QubitPPTExtension.Statement`; the definitions and the statement are in
`QubitPPTExtension/Statement.lean`.

## Formal scope

For every `n ≥ 6` there is a state `ρ` on `ℂ² ⊗ ℂⁿ` (positive semidefinite, trace one) whose partial
transpose on the qubit is positive semidefinite and which has no symmetric extension on the qudit:
there is no positive semidefinite `σ` on `ℂ² ⊗ ℂⁿ ⊗ ℂⁿ`, invariant under the exchange of the two
copies of `ℂⁿ`, whose partial trace over the second copy is `ρ`.

The state on `ℂ² ⊗ ℂ⁶` is `(1 ⊗ T) Δ H Δ* (1 ⊗ T)` with `Δ e_p = ∑_{a+i=p} e_a ⊗ e_i`,
`H = diag(4, 2, 1, 1, 1, 1, 1)` and `T = diag(1, 9/4, 19/6, 19/6, 9/4, 1)`. Its partial transpose is
positive semidefinite by an explicit factorisation `M(H) = Aᴴ A` with a `9 × 12` matrix `A` of
entries in `{0, 1, 2}`. Non-extendibility uses only the diagonal of a putative extension: five vectors
in the kernel of the state, the exchange symmetry and the partial trace give fixed linear relations
between nonnegative numbers, and one call of `linarith` derives a contradiction from them, which the
kernel checks. Zero padding along `Fin 6 ↪ Fin n` reflects symmetric extendibility, which gives every
`n ≥ 6`; the trace is normalised at the end. The state was located with a floating-point semidefinite
programming solver (Clarabel) and rounded to the rational data above; no floating-point number enters a
proof.

| Note | Lean declarations |
| --- | --- |
| Section 2, the definitions | `QubitPPTExtension.Op`, `QubitPPTExtension.Op3`, `QubitPPTExtension.IsState`, `QubitPPTExtension.partialTransposeA`, `QubitPPTExtension.swapBB'`, `QubitPPTExtension.traceB'`, `QubitPPTExtension.HasSymmetricExtension` |
| `thm:main` | `QubitPPTExtension.Statement`, `QubitPPTExtension.main` |
| `prop:checks` | `QubitPPTExtension.isState_ppt_kronecker`, `QubitPPTExtension.hasSymmetricExtension_kronecker`, `QubitPPTExtension.extendible_ppt_state`, `QubitPPTExtension.hasSymmetricExtension_of_one`, `QubitPPTExtension.partialTransposeB`, `QubitPPTExtension.partialTransposeB_eq`, `QubitPPTExtension.partialTransposeB_posSemidef_iff`, `QubitPPTExtension.statement_witness` |
| `lem:moment` | `QubitPPTExtension.mSix`, `QubitPPTExtension.Hsix`, `QubitPPTExtension.DeltaSix`, `QubitPPTExtension.Gsix`, `QubitPPTExtension.Gsix_apply`, `QubitPPTExtension.pptMoment`, `QubitPPTExtension.ptA_Gsix`, `QubitPPTExtension.aval`, `QubitPPTExtension.Asix`, `QubitPPTExtension.pptMoment_hsix`, `QubitPPTExtension.hsix_posSemidef`, `QubitPPTExtension.pptMoment_hsix_posSemidef` |
| `prop:witness` | `QubitPPTExtension.tR`, `QubitPPTExtension.Tsix`, `QubitPPTExtension.rhoSix`, `QubitPPTExtension.rhoSix_apply`, `QubitPPTExtension.rhoSix_posSemidef`, `QubitPPTExtension.ptA`, `QubitPPTExtension.ptA_rhoSix`, `QubitPPTExtension.ptA_rhoSix_posSemidef` |
| `lem:kernel` | `QubitPPTExtension.tv`, `QubitPPTExtension.quad_two`, `QubitPPTExtension.diag_rel`, `QubitPPTExtension.kernel_diag_rel` |
| `prop:six` | `QubitPPTExtension.swapBB`, `QubitPPTExtension.trThird`, `QubitPPTExtension.BSymExtendible`, `QubitPPTExtension.rhoSix_not_bSymExtendible`, `QubitPPTExtension.exists_ppt_not_bSymExtendible_six` |
| `prop:pad` | `QubitPPTExtension.embB`, `QubitPPTExtension.padB`, `QubitPPTExtension.compB`, `QubitPPTExtension.padB_apply_emb`, `QubitPPTExtension.padB_posSemidef`, `QubitPPTExtension.ptA_padB`, `QubitPPTExtension.apply_eq_zero_of_diag_eq_zero`, `QubitPPTExtension.bSymExtendible_of_padB`, `QubitPPTExtension.not_bSymExtendible_padB` |
| `lem:normal` | `QubitPPTExtension.hasSymmetricExtension_zero`, `QubitPPTExtension.exists_state_of_not_extendible` |
| proof of `thm:main` | `QubitPPTExtension.exists_ppt_not_bSymExtendible_of_six_le`, `QubitPPTExtension.partialTransposeA_eq_ptA`, `QubitPPTExtension.swapBB'_eq_swapBB`, `QubitPPTExtension.traceB'_eq_trThird`, `QubitPPTExtension.hasSymmetricExtension_iff`, `QubitPPTExtension.main` |
| remark "a form of the reduction criterion" (not used by the main theorem) | `QubitPPTExtension.sy`, `QubitPPTExtension.trA`, `QubitPPTExtension.red`, `QubitPPTExtension.ptA_eq`, `QubitPPTExtension.ptA_posSemidef_iff` |
| remark "the dual vector" (not used by the main theorem) | `QubitPPTExtension.dualC`, `QubitPPTExtension.mQ`, `QubitPPTExtension.tQ`, `QubitPPTExtension.dualCoeff`, `QubitPPTExtension.mQ_cast`, `QubitPPTExtension.tQ_cast`, `QubitPPTExtension.dualVector_certificate` |

`exists_ppt_not_bSymExtendible_six` and `exists_ppt_not_bSymExtendible_of_six_le` are the forms of the
statement for `n = 6` and for every `n ≥ 6` written with the definitions `ptA`, `swapBB`, `trThird`,
`BSymExtendible`; these have the same bodies as `partialTransposeA`, `swapBB'`, `traceB'`,
`HasSymmetricExtension` (equalities by `rfl` in `QubitPPTExtension/Main.lean`).

## Outside the Lean project

### Cited from the literature
* Definition of a symmetric extension and the correspondence between states with maximally mixed
  marginal that have a `(1, 2)`-symmetric extension and anti-degradable channels: Myhr and Lütkenhaus,
  [arXiv:0812.3667v1](https://arxiv.org/abs/0812.3667v1), Sec. I (remark of Section 1); Paddock and Chen, [arXiv:1712.03399v1](https://arxiv.org/abs/1712.03399v1), Definition 1
  and Lemma 3 (remarks of Sections 1 and 5).
* Definition of degradable and anti-degradable channels (a channel is anti-degradable if its conjugate
  channel is degradable): Wolf and Pérez-García, [arXiv:quant-ph/0607070v1](https://arxiv.org/abs/quant-ph/0607070v1), Phys. Rev. A 75, 012303
  (2007), Sec. II (remark of Section 1); [arXiv:0812.3667v1](https://arxiv.org/abs/0812.3667v1) refers to this work for the correspondence
  above.
* Two known classes of zero-capacity channels, symmetric channels and channels whose outputs have
  positive partial transpose, and positive capacity of some pairs from the two classes: Smith and Yard,
  [arXiv:0807.4935v2](https://arxiv.org/abs/0807.4935v2) (remark of Section 1).
* All separable states have the extensions of the hierarchy of Doherty, Parrilo and Spedalieri
  (symmetric extensions with positive partial transpose); the positive partial transpose criterion
  characterises separability on `ℂ² ⊗ ℂ²` and `ℂ² ⊗ ℂ³`, and there the hierarchy collapses to its first
  step: quant-ph/0308032v3 (remarks of Sections 1 and 5). The criterion of [Peres, Phys. Rev. Lett. 77](https://doi.org/10.1103/PhysRevLett.77.1413),
  1413 (1996), and the theorem of M., P. and R. Horodecki, [Phys. Lett. A 223, 1 (1996)](https://doi.org/10.1016/S0375-9601%2896%2900706-2) (Peres and
  Horodecki: cited, not read, as quoted in quant-ph/0308032v3).
* Numerical tests of extensions to two copies of the first factor (the qubit on `ℂ² ⊗ ℂ⁴`) with partial
  transpose conditions for PPT entangled states on `ℂ² ⊗ ℂ⁴` and `ℂ³ ⊗ ℂ³`: Doherty, Parrilo and
  Spedalieri, quant-ph/0112007v3 (remark "relatives").
* Numerical results that the Horodecki-Lewenstein family on `ℂ³ ⊗ ℂ³` has no `(2, 1)`- and no
  `(1, 2)`-symmetric extensions: Terhal, Doherty and Schwab, quant-ph/0210053v2, Table II (remark
  "relatives").
* The description of qubit-qudit states with positive partial transpose by Chen and Djoković,
  [arXiv:1210.0111v2](https://arxiv.org/abs/1210.0111v2), which suggested the form of the state (remark "the dual vector").

### Reading of the source
* No read source poses the question of the note (does every state on `ℂ² ⊗ ℂⁿ` with positive partial
  transpose have a symmetric extension to two copies of `ℂⁿ`?) in this form; the exact statement is
  ours (Section 1).
* The extensions of quant-ph/0112007v3 are on the first factor (the qubit on `ℂ² ⊗ ℂ⁴`) and carry
  partial transpose conditions (remark "relatives").
* The text of Wolf and Pérez-García, [arXiv:quant-ph/0607070v1](https://arxiv.org/abs/quant-ph/0607070v1), to which [arXiv:0812.3667v1](https://arxiv.org/abs/0812.3667v1) refers for
  the correspondence, does not mention symmetric extensions (remark "channels").
* The recorded predecessor search of 11 December 2026 (remark "predecessor search"), including the
  titles of the works citing quant-ph/0308032v3, [arXiv:0812.3667v1](https://arxiv.org/abs/0812.3667v1) and Chen et al. (Phys. Rev. A 90,
  032318 (2014)) listed by OpenCitations (11 December 2026): a state on `ℂ² ⊗ ℂⁿ` with positive partial
  transpose and no symmetric extension on `ℂⁿ`, for any `n`, was not found.

### Computation outside the kernel proof
* The location of the state by the conic solver Clarabel (remark "the dual vector").

### Scope
* The cases `n = 4` and `n = 5` are the next question (Section 5): does every `ρ ≥ 0` on `ℂ² ⊗ ℂⁿ`
  with `ρ^{T_A} ≥ 0` have a symmetric extension on `ℂⁿ`? By padding and normalisation
  (`bSymExtendible_of_padB`, `exists_state_of_not_extendible`) a negative answer at `n = 4` gives one
  at `n = 5`.
* `Statement` does not prescribe the qubit marginal `tr_B ρ`; the statement with `tr_B ρ = 1/2` is the
  channel form (remark "channels"), through the correspondence cited above.
