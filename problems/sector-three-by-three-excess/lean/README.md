# A three-by-three matrix above the two-by-two formula of a sector

This Lean project accompanies a note by SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `SectorThree.lean`. The main theorem is `SectorThree.main`, of type
`SectorThree.Statement`; the definitions and the statement are in `SectorThree/Statement.lean`.

## Formal scope

The statement is ours; no sentence of the sources read asks whether the `2 × 2` formula of Remark 5.16 of
[arXiv:2611.01503v2](https://arxiv.org/abs/2611.01503v2) is the constant of `3 × 3` matrices. For the sector `S = {z = 0} ∪ {|arg z| ≤ π/16}`: the function `phi`
of Remark 5.16 of [arXiv:2611.01503v2](https://arxiv.org/abs/2611.01503v2) is bounded on `y > 0`, and there are a `3 × 3` complex
matrix `A` with numerical range in `S`, polynomials `p, q` with `q ≠ 0` and `|p| ≤ |q|` on `S`, and
a vector `x ≠ 0` with `sup_y phi(π/16, y) · ‖x‖ < ‖p(A) q(A)⁻¹ x‖`. So the formula is not the
constant of `3 × 3` matrices at this angle.

The witness is a fixed certificate, found by a deterministic local search and rounded to two
decimals; no closed form is claimed. `A = B diag(1 + 0.1989 i, 1 - 0.1989 i, 1 - 0.1989 i) B`
with a Hermitian matrix `B` of Gaussian rationals, `f(z) = b₁(z⁸) b₂(z⁸)` with two Blaschke
factors of the right half plane (`g₁ = 2.44 - 1.91 i`, `g₂ = 0.31 - 0.24 i`), `x = q(A) w`.
The value is `1.5784`; the supremum of `phi` is at most `1.576` (`phi_le`), numerically
`1.57498`.

What the kernel evaluates (`decide +kernel`, no `native_decide`): the exact comparison of two
squared norms of Gaussian integer vectors (`key_ineq`), their positivity (`nrm_pos`), the
determinant of the scaled denominator (`det_Qz`) and the hermiticity of `B` (`Bz_herm`), all for
the fixed data.

Not claimed: the value of the `3 × 3` constant; any other angle; anything about the optimal
constant of the sector (the open question of the source); that the supremum of `phi` is the
constant of `2 × 2` matrices (Crouzeix 2004, cited, not read; as quoted by [arXiv:2611.01503v2](https://arxiv.org/abs/2611.01503v2), Remark 5.16). That matrices of some size exceed the formula follows already from Proposition 5.15 of [arXiv:2611.01503v2](https://arxiv.org/abs/2611.01503v2) together with our separate note on the `2 × 2` constant of a sector (an argument of the note, not checked in Lean); the content here is the size three with an explicit certificate. The form of the witness is that of Crouzeix 2016, Section 8 ([arXiv:1601.06159](https://arxiv.org/abs/1601.06159)).

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `SectorThree.main`, `SectorThree.Statement` |
| `lem:phi` | `SectorThree.phi_le`, `SectorThree.bound_ab`, `SectorThree.poly_nonneg`, `SectorThree.sin_pi_div_sixteen_le`, `SectorThree.sSup_phi_le`, `SectorThree.phi_bddAbove` |
| `lem:sector`, `lem:blaschke` | `SectorThree.mem_sector_of`, `SectorThree.re_pow_eight_nonneg`, `SectorThree.norm_sub_le_norm_add`, `SectorThree.add_conj_ne_zero` |
| Section 2, the data; `lem:sector`, `lem:blaschke` | `SectorThree.Ac`, `SectorThree.pA`, `SectorThree.qA`, `SectorThree.numRange_Ac`, `SectorThree.pq_bound`, `SectorThree.isUnit_qA`, `SectorThree.aeval_pA`, `SectorThree.aeval_qA` |
| proof of `thm:main`, exact data | `SectorThree.Bz`, `SectorThree.ez`, `SectorThree.Mz`, `SectorThree.Pz`, `SectorThree.Qz`, `SectorThree.wz`, `SectorThree.key_ineq`, `SectorThree.nrm_pos`, `SectorThree.det_Qz` |
| definitions checked | `SectorThree.numRange_one`, `SectorThree.I_not_mem_sector`, `SectorThree.l2_single`, `SectorThree.phi_pos` |
