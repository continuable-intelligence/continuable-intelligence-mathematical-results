# Circulant 6 x 6 copositive matrices with an all-ones diagonal lie in Parrilo's cone K_6^(2)

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `CirculantCopositiveSix.lean`. The main theorem is `CirculantCopositiveSix.main`, of type
`CirculantCopositiveSix.Statement`; the definitions and the statement are in `CirculantCopositiveSix/Statement.lean`.
The module `CirculantCopositiveSix/ArcMaster.lean` holds one polynomial identity proved by a single `ring`; it takes
about five and a half minutes and its `.olean` is about 625 MB (measured on 2026-12-10).

## Formal scope

`CirculantCopositiveSix.main : CirculantCopositiveSix.Statement` fixes the level at `r = 2`.
Every real `6 × 6` circulant matrix `M = Matrix.circulant v` with an all-ones diagonal and
`M ∈ copositive 6` lies in `parrilo 6 2`. Here `M i j = v (i - j)` with indices in `ℤ/6`.
Copositivity means symmetry and `xᵀ M x ≥ 0` for every `x ≥ 0`. Parrilo's cone `parrilo n r`
consists of the symmetric `M` such that `(∑ xᵢ²)^r · ∑ Mᵢⱼ xᵢ² xⱼ²` is a sum of squares of real polynomials.

This is Question 5.1 of M. Laurent and L. F. Vargas, [arXiv:2205.05381v1](https://arxiv.org/abs/2205.05381v1), Section 5, "Let M ∈ COP6 with an all-ones
diagonal. Does it hold that M ∈ ⋃_{r≥0} K6^(r)?", answered affirmatively for the circulant matrices among them.
The theorem `main_exists : ExistenceStatement` recovers that existential conclusion with witness `2`.
The restriction to circulant matrices is ours. The example `pairMatrix_not_circulant` shows that
it is a proper restriction. Level zero fails on this family (`Extras.not_forall_parrilo_zero`).

The Gram entries of the sum-of-squares certificate of the T-arc (`ArcPos.lean`, `ArcMaster.lean`) were found by a
numerical semidefinite computation, rounded and recomputed in exact rational arithmetic by computer algebra; the
kernel checks the identity and the positivity of every pivot, and that computation is not part of the proof.

`CirculantCopositiveSix/Extras.lean` gives the level-two theorem with explicit hypotheses
(`Extras.circulant_mem_parrilo_two`), the inclusion `K_n^(r) ⊆ COP_n` and the T-arc outside `K_6^(0)`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `CirculantCopositiveSix.main`, `CirculantCopositiveSix.Statement`, `CirculantCopositiveSix.main_exists`, `CirculantCopositiveSix.ExistenceStatement`, `CirculantCopositiveSix.Extras.circulant_mem_parrilo_two`, `CirculantCopositiveSix.copositive`, `CirculantCopositiveSix.parrilo`, `CirculantCopositiveSix.sqNorm`, `CirculantCopositiveSix.biquadratic` |
| `prop:levelzero` | `CirculantCopositiveSix.Extras.arcT_level_zero`, `CirculantCopositiveSix.Extras.not_forall_parrilo_zero`, `CirculantCopositiveSix.Extras.ttype_eq_arcT`, `CirculantCopositiveSix.NoSide.ttype`, `CirculantCopositiveSix.NoSide.ttype_not_mem_parrilo_zero`, `CirculantCopositiveSix.NoSide.eval_pt`, `CirculantCopositiveSix.NoSide.eval_single_zero`, `CirculantCopositiveSix.NoSide.isHomogeneous_of_sq_le`, `CirculantCopositiveSix.NoSide.parallelogram`, `CirculantCopositiveSix.NoSide.rel` |
| `prop:sanity` | `CirculantCopositiveSix.statement_witness`, `CirculantCopositiveSix.main_witness`, `CirculantCopositiveSix.ones_hyp`, `CirculantCopositiveSix.altMatrix_mem_copositive`, `CirculantCopositiveSix.altMatrix_zero`, `CirculantCopositiveSix.altMatrix_mem_parrilo`, `CirculantCopositiveSix.neg_not_copositive`, `CirculantCopositiveSix.pairMatrix`, `CirculantCopositiveSix.pairMatrix_hyp`, `CirculantCopositiveSix.pairMatrix_not_circulant` |
| `lem:family` | `CirculantCopositiveSix.circ6`, `CirculantCopositiveSix.circ6_eq`, `CirculantCopositiveSix.eq_family`, `CirculantCopositiveSix.isSymm_circ6`, `CirculantCopositiveSix.circ6_diag` |
| `lem:cone` | `CirculantCopositiveSix.Decomp.parrilo_add`, `CirculantCopositiveSix.Decomp.parrilo_smul`, `CirculantCopositiveSix.YesK0.parrilo_subset_succ`, `CirculantCopositiveSix.YesK0.parrilo_zero_subset`, `CirculantCopositiveSix.Extras.parrilo_subset_copositive` |
| `lem:K0` | `CirculantCopositiveSix.YesK0.lam0`, `CirculantCopositiveSix.YesK0.lam1`, `CirculantCopositiveSix.YesK0.lam2`, `CirculantCopositiveSix.YesK0.lam3`, `CirculantCopositiveSix.YesK0.fSum`, `CirculantCopositiveSix.YesK0.fAlt`, `CirculantCopositiveSix.YesK0.f1c`, `CirculantCopositiveSix.YesK0.f1s`, `CirculantCopositiveSix.YesK0.f2c`, `CirculantCopositiveSix.YesK0.f2s`, `CirculantCopositiveSix.YesK0.biquadratic_circ6_eq`, `CirculantCopositiveSix.YesK0.circ6_mem_parrilo_zero`, `CirculantCopositiveSix.YesK0.circ6_mem_parrilo` |
| `lem:arc` | `CirculantCopositiveSix.YesArc.arcT`, `CirculantCopositiveSix.YesArc.arc_lam`, `CirculantCopositiveSix.ArcSOS.q2`, `CirculantCopositiveSix.ArcSOS.q3`, `CirculantCopositiveSix.ArcSOS.q4`, `CirculantCopositiveSix.ArcSOS.isSumSq_q2`, `CirculantCopositiveSix.ArcSOS.isSumSq_q3`, `CirculantCopositiveSix.ArcSOS.isSumSq_q4`, `CirculantCopositiveSix.ArcSOS.rhsA`, `CirculantCopositiveSix.ArcSOS.master`, `CirculantCopositiveSix.ArcSOS.arc_identity`, `CirculantCopositiveSix.ArcSOS.isSumSq_G`, `CirculantCopositiveSix.ArcSOS.isSumSq_H`, `CirculantCopositiveSix.ArcSOS.isSumSq_K`, `CirculantCopositiveSix.ArcSOS.isSumSq_QI`, `CirculantCopositiveSix.ArcSOS.isSumSq_QII`, `CirculantCopositiveSix.ArcSOS.isSumSq_QR`, `CirculantCopositiveSix.ArcSOS.rhs_isSumSq`, `CirculantCopositiveSix.ArcSOS.arc_isSumSq`, `CirculantCopositiveSix.ArcSOS.arcT_mem_parrilo`, `CirculantCopositiveSix.Decomp.arcT_mem_parrilo_Icc` |
| `prop:family` | `CirculantCopositiveSix.Decomp.circ6_mem_parrilo_two`, `CirculantCopositiveSix.Decomp.quad_circ6`, `CirculantCopositiveSix.Decomp.test`, `CirculantCopositiveSix.Decomp.mem_parrilo_of_K0`, `CirculantCopositiveSix.Decomp.sAt`, `CirculantCopositiveSix.Decomp.wAt`, `CirculantCopositiveSix.Decomp.nAt`, `CirculantCopositiveSix.Decomp.distThree`, `CirculantCopositiveSix.Decomp.distThree_mem_parrilo`, `CirculantCopositiveSix.Decomp.combo`, `CirculantCopositiveSix.Decomp.circ6_decomp`, `CirculantCopositiveSix.Decomp.mem_parrilo_of_neg`, `CirculantCopositiveSix.altMatrix_apply` |

## Outside the Lean project

### Cited from the literature
* Question 5.1, the definitions (1.1) of `COP_n` and (1.3) of `K_n^(r)`, the inclusions (1.4)
  `K_n^(r) ⊆ K_n^(r+1) ⊆ COP_n`, the covering (1.5) of the interior of `COP_n` (through Reznick's theorem, cited,
  not read; as used there), and Section 5: the answer is positive for `n ≤ 4` (`K_n^(0) = COP_n`), for any `n ≥ 7`
  there are unit-diagonal matrices in `COP_n` outside every `K_n^(r)`, and Dickinson, Dür, Gijben and Hildebrand
  (cited, not read; as reported there) show that every `5 × 5` copositive matrix with an all-ones diagonal lies in
  `K_5^(1)` and that for every `M ∈ COP_n \ K_n^(0)` and every `r` some positive diagonal scaling of `M` lies
  outside `K_n^(r)`: M. Laurent and L. F. Vargas, [arXiv:2205.05381v1](https://arxiv.org/abs/2205.05381v1).
* Theorem 3.2, (3.3), Example 3.4 (unit-diagonal matrices in `COP_n` outside every `K_n^(r)` for `n ≥ 7`) and
  Question 3.5: M. Laurent and L. F. Vargas, [arXiv:2109.12876v1](https://arxiv.org/abs/2109.12876v1).
* The linear program in the entries, through the discrete Fourier transform, for the membership of the circulant
  matrices `J - t A_{C_n}` (`J` the all-ones matrix, `A_{C_n}` the adjacency matrix of the `n`-cycle, odd `n ≥ 5`)
  in `PSD + N` with circulant summands (proof of Proposition 7.11): A. Gulati, I. Nechita and S.-J. Park,
  [arXiv:2509.15201v4](https://arxiv.org/abs/2509.15201v4).
* The circulant completely positive and doubly nonnegative cones for `d = 6`, Theorem V.12 and the vector
  `a = (4, 3, 1, 0, 1, 3)`, "the only vector in ext DNN6 \ ext CP6": A. Gulati, I. Nechita and S. Singh,
  [arXiv:2501.04786v2](https://arxiv.org/abs/2501.04786v2).
* A claim, read as text and not used: Theorem 1.1 of Y. Shmalo, *Atoms with zeros generate the circulant completely
  positive cone*, Zenodo, [doi:10.5281/zenodo.24824049](https://doi.org/10.5281/zenodo.24824049), v1 (2026), which declares itself written by AI agents.

### Reuse

**Shared Lean code.** The [strictness project](../../copositive-hierarchy-strictness/) supplies `sqNorm`, `biquadratic`, `copositive`, `parrilo`, the sum-of-squares lemmas `isSumSq_sq` and `isSumSq_C`, and the proofs of `parrilo_subset_succ`, `isSumSq_eval`, `eval_biquadratic`, `eval_sqNorm` and `parrilo_subset_copositive`. The file `NoSide.lean` also uses its lemmas `coeff_of_sq_le`, `coeff_line`, `eval_line`, `isHomogeneous_of_sq_le` and `parallelogram` and its `Cone` section (`Exponent`, `Grid`, `form`, `isHomogeneous_form`, `coeff_form` and `exists_form`). The lemma `one_mem_parrilo` specialises `one_mem` to `n = 6`.

The [bordered Horn project](../../bordered-horn-copositive-six-parrilo/) reuses `biquadratic_add`, `biquadratic_smul`, `parrilo_add` and `parrilo_smul` from `Main`. Here the circulant certificate gives level two.
