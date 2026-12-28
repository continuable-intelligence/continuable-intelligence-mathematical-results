# Copositive bordered Horn matrices lie in Parrilo's cone K_6^(1)

This Lean project accompanies the research note by SOTA PROJECT.
## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The entry point is `BorderedHornSix.lean`. The main theorem is `BorderedHornSix.main`, of type
`BorderedHornSix.Statement`; the definitions and the statement are in `BorderedHornSix/Statement.lean`.

## Formal scope

`BorderedHornSix.main : BorderedHornSix.Statement` fixes the level at `r = 1`.
For every `b : Fin 5 → ℝ`, if the `6 × 6` matrix `borderedHorn b = [[H, b], [bᵀ, 1]]` lies in
`copositive 6` (symmetric and `xᵀ M x ≥ 0` for every `x ≥ 0`), it lies in `parrilo 6 1`.
Parrilo's cone `parrilo n r` consists of the symmetric `M` such that
`(∑ xᵢ²)^r · ∑ Mᵢⱼ xᵢ² xⱼ²` is a sum of squares of real polynomials. `H = horn` is the `5 × 5` Horn matrix as
displayed in M. Laurent and L. F. Vargas, [arXiv:2109.12876v1](https://arxiv.org/abs/2109.12876v1), Example 2.6 (entries `-1` at cyclic distance two).

This is Question 5.1 of M. Laurent and L. F. Vargas, [arXiv:2205.05381v1](https://arxiv.org/abs/2205.05381v1), Section 5, "Let M ∈ COP6 with an all-ones
diagonal. Does it hold that M ∈ ⋃_{r≥0} K6^(r)?", answered affirmatively for the matrices whose leading `5 × 5` block
is the Horn matrix. The restriction to this family is ours.
The declaration `main_explicit` gives the same level-one theorem with explicit hypotheses.
The corollary `main_exists : ExistenceStatement` recovers the existential conclusion with witness `1`.
On this family copositivity,
membership in `K_6^(1)` and the linear inequalities `-1 ≤ bⱼ`, `0 ≤ bⱼ + bⱼ₊₂` (indices mod 5) coincide
(`Extras.lean`).

The Gram matrices of the identity in `Vertex.lean` were read off a numerical semidefinite solve; the kernel checks the
identity by `ring`, and the solve is not part of the proof. The `decide` and `fin_cases` calls read fixed tables of
constant size (`Fin 5`, `Fin 6`); no family growing with a parameter is checked.

`BorderedHornSix/Extras.lean` contains the characterization by linear inequalities and the
result for simultaneous row and column permutations.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `BorderedHornSix.main`, `BorderedHornSix.main_explicit`, `BorderedHornSix.Statement`, `BorderedHornSix.main_exists`, `BorderedHornSix.ExistenceStatement`, `BorderedHornSix.borderedHorn`, `BorderedHornSix.horn`, `BorderedHornSix.copositive`, `BorderedHornSix.parrilo`, `BorderedHornSix.sqNorm`, `BorderedHornSix.biquadratic` |
| `thm:poly` | `BorderedHornSix.borderPoly`, `BorderedHornSix.copositive_iff_mem_borderPoly`, `BorderedHornSix.copositive_iff_mem_parrilo_one`, `BorderedHornSix.mem_parrilo_one_of_mem_borderPoly` |
| `cor:perm` | `BorderedHornSix.perm_mem_parrilo_one` |
| `prop:sanity` | `BorderedHornSix.borderedHorn_diag`, `BorderedHornSix.borderedHorn_castSucc`, `BorderedHornSix.borderedHorn_last`, `BorderedHornSix.borderedHorn_isSymm`, `BorderedHornSix.main_witness`, `BorderedHornSix.statement_witness`, `BorderedHornSix.vtx_copositive`, `BorderedHornSix.not_copositive_neg_two`, `BorderedHornSix.main_telescope_witness` |
| `lem:cone` | `BorderedHornSix.parrilo_add`, `BorderedHornSix.parrilo_smul`, `BorderedHornSix.biquadratic_add`, `BorderedHornSix.biquadratic_smul`, `BorderedHornSix.nonneg_mem_parrilo_one`, `BorderedHornSix.parrilo_subset_copositive`, `BorderedHornSix.parrilo_submatrix`, `BorderedHornSix.copositive_submatrix`, `BorderedHornSix.rename_sqNorm`, `BorderedHornSix.rename_biquadratic`, `BorderedHornSix.isSumSq_map` |
| `lem:rot` | `BorderedHornSix.horn_eq`, `BorderedHornSix.horn_add`, `BorderedHornSix.rot6`, `BorderedHornSix.rot6_last`, `BorderedHornSix.rot6_castSucc`, `BorderedHornSix.borderedHorn_rot`, `BorderedHornSix.borderedHorn_rot_mem_parrilo`, `BorderedHornSix.borderedHorn_rot_mem_copositive` |
| `prop:zero` | `BorderedHornSix.hornRow`, `BorderedHornSix.four_mul_sqNorm_mul_biquadratic_zero`, `BorderedHornSix.borderedHorn_zero_mem` |
| `prop:vtx` | `BorderedHornSix.vtx`, `BorderedHornSix.sqNorm_mul_biquadratic_vtx`, `BorderedHornSix.borderedHorn_vtx_mem`, `BorderedHornSix.vtx_rot_mem`, `BorderedHornSix.vtx_eq_horn_col` |
| `lem:graph` | `BorderedHornSix.vtxAdj`, `BorderedHornSix.vtxGraph`, `BorderedHornSix.borderedHorn_vtx_eq_graphMatrix`, `BorderedHornSix.vtxAdj_triple`, `BorderedHornSix.vtxGraph_indepSetFree_three`, `BorderedHornSix.vtxGraph_isNIndepSet_two`, `BorderedHornSix.vtxGraph_indepNum` |
| `lem:nec` | `BorderedHornSix.nec_zero`, `BorderedHornSix.nec` |
| `lem:dec` | `BorderedHornSix.borderPart`, `BorderedHornSix.borderPart_mem`, `BorderedHornSix.borderedHorn_decomp`, `BorderedHornSix.dec_min_zero` |

## Outside the Lean project

### Cited from the literature

* Question 5.1, the definitions (1.1) of `COP_n` and (1.3) of `K_n^(r)`, the inclusions (1.4) and the covering (1.5)
  of the interior of `COP_n` (through a theorem of Reznick, cited, not read; as used there), the inclusions (2.6) of
  the Lasserre-type cones in the cones `K_n^(r)`, Hildebrand's matrices `T(ψ)` (2.7) and the set `Ψ` (2.8), Theorem
  2.3 (`D T(ψ) D` lies in the union of the Lasserre-type cones for every positive diagonal `D` and every `ψ ∈ Ψ`),
  Theorem 4.7 (finitely many minimizers with `(Mu)ᵢ > 0` off the support of every minimizer `u` imply membership in a
  Lasserre-type cone contained in `⋃_r K_n^(r)`), and Section 5: the answer is positive for `n ≤ 4`, for `n ≥ 7` there
  are unit-diagonal matrices in `COP_n` outside every `K_n^(r)`, the theorem (Dickinson, Dür, Gijben and Hildebrand,
  cited, not read; as reported there) that every `5 × 5` copositive matrix with an all-ones diagonal lies in
  `K_5^(1)`, and the Horn matrix lies in `K_5^(1)` and in no Lasserre-type cone: M. Laurent and L. F. Vargas,
  [arXiv:2205.05381v1](https://arxiv.org/abs/2205.05381v1).
* The Horn matrix `H = M_C5 = 2(A_C5 + I) - J` displayed in Example 2.6, `H ∈ K_5^(1)` (Parrilo, cited, not read; as
  reported there) with its unique level-one certificate (2.7), `H ∉ K_5^(0)` (Example 3.4), Theorem 3.2 (the direct
  sum of a copositive matrix outside `K^(0)` and a copositive matrix whose form has a nonzero zero in the nonnegative
  orthant lies outside every `K^(r)`) and Example 3.4 (such sums with an all-ones diagonal for every `n ≥ 7`),
  Question 3.5, Example 3.6 (finitely many zeros on the simplex do not imply membership in `⋃_r K_n^(r)` in general),
  the equivalences (1.7), Lemma 4.7 and Example 4.8 (de Klerk and Pasechnik, cited, not read; as credited there: a
  graph `G` with `α(G) = 2` has `ϑ-rank(G) ≤ 1`, that is `M_G = 2(A_G + I) - J ∈ K^(1)`): M. Laurent and
  L. F. Vargas, [arXiv:2109.12876v1](https://arxiv.org/abs/2109.12876v1).
* Duplication of the last index keeps every level of the hierarchy, in both directions (Lemma 7, proved in Lean
  there): the note "Parrilo's hierarchy over the copositive cone is strict at every step" (SOTA PROJECT), quoted in
  the note's "Further questions" and in the paragraph after `lem:graph`, outside the Lean project.
* Every circulant `6 × 6` copositive matrix with an all-ones diagonal lies in `K_6^(2)` (Theorem 1): the note
  "Circulant 6 x 6 copositive matrices with an all-ones diagonal lie in Parrilo's cone K_6^(2)" (SOTA PROJECT), quoted
  in the note's introduction and "Further questions" only.
* Theorem 3.2 (Hoffman and Pereira, cited, not read; as stated there: a symmetric matrix with all-ones diagonal and
  off-diagonal entries in {-1, 0, 1} is copositive if and only if it satisfies the Hoffman-Pereira sign condition of
  Definition 3.1), Lemma 3.10 (such a matrix that satisfies the sign condition and has at most four zero entries in
  every row lies in `Q_n^(1)`), the inclusion `Q_n^(r) ⊆ K_n^(r)` (Section 1, p. 2), and Remark 3.9 (their argument
  giving such matrices outside every `K_n^(r)` for `n ≥ 7` does not resolve the case `n = 6`): J. Baek and
  L. F. Vargas, [arXiv:2609.01010v2](https://arxiv.org/abs/2609.01010v2).
* Claims, read as text and not used: Theorem 1.4 (i) (for a `5 × 5` matrix `M` and `E = [I_5 | e_5]`,
  `Eᵀ M E ∈ K_6^(r)` if and only if `M ∈ K_5^(r)`, for every `r`) and Theorem 1.4 (ii) (`diag(100 H, 1) ∉ K_6^(1)`) of
  H. Aguentil, *Paper 10*, Zenodo, [doi:10.5281/zenodo.25174131](https://doi.org/10.5281/zenodo.25174131) (2026).
* Theorem 4.3: an extreme copositive `6 × 6` matrix with an all-ones diagonal outside `K_6^(1)`, quoted in the note's
  introduction: R. Hildebrand and A. Afonin, [arXiv:2209.08039v1](https://arxiv.org/abs/2209.08039v1).

### Argued in the note

* By `lem:graph`, `borderedHorn vtx` is the matrix `2(A_G + I) - J` of a graph `G` with `α(G) = 2`, so the
  membership `borderedHorn_vtx_mem` is an instance of the theorem of de Klerk and Pasechnik quoted above. Since `vtx`
  is the column of `horn` with index 2 (`vtx_eq_horn_col`), `borderedHorn vtx` repeats the row and column 2 of `H`,
  and by the duplication lemma and permutation invariance (`parrilo_submatrix`) the membership is equivalent to
  `H ∈ K_5^(1)`.
* Theorem 3.2, Lemma 3.10 and the inclusion `Q_n^(1) ⊆ K_n^(1)` of Baek and Vargas together place in `K_n^(1)` every
  copositive matrix with all-ones diagonal, off-diagonal entries in {-1, 0, 1} and at most four zero entries in every
  row. This covers the copositive `borderedHorn b` with `b ∈ {-1, 0, 1}^5` other than `0` (rows 0 to 4 have at most
  one zero entry, row 5 as many as `b`), in particular `borderedHorn_vtx_mem`, but not `borderedHorn 0`, whose last
  row has five zero entries.
* The Lean proofs of `borderedHorn_zero_mem` and `borderedHorn_vtx_mem` are explicit sum-of-squares identities and
  use none of these results.

### Reuse

**Shared Lean code.** The [strictness project](../../copositive-hierarchy-strictness/) supplies `sqNorm`, `biquadratic`, `copositive`, `parrilo`, `horn` and the lemmas `isSumSq_sq`, `isSumSq_C`, `isSumSq_sqNorm`, `isSumSq_eval`, `eval_biquadratic`, `eval_sqNorm` and `parrilo_subset_copositive` in `Cone`. The module `ConvexCone` reuses `biquadratic_add`, `biquadratic_smul`, `parrilo_add` and `parrilo_smul` from the [circulant project](../../circulant-copositive-six-parrilo/). The theorem `main_explicit` gives level one for copositive bordered Horn matrices.
