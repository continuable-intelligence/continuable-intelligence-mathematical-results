# Cones between sums of squares and nonnegative forms in any number of variables: elimination and the extension criterion

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is
pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`. The entry point is
`ConeFiltrations.lean`; the definitions and the statement are in `ConeFiltrations/Statement.lean`.

## Formal scope

Forms are real forms in a finite set `σ` of variables. For a set `M` of exponents of degree `d`,
`realPoints M` is the set of the real common zeros of the homogeneous complex polynomials that vanish
on the points whose coordinates in `M` are the values of the monomials of `M` at a point of `ℂ^σ`, the
other coordinates being free; for `d ≥ 1` it is the set of the real points of the Zariski closure `W(M)`
of these points (`ConeFiltrations.realPoints_eq_zeroLocus`). `cone M` is the set of the forms of degree
`2 d` with a Gram matrix whose quadratic form is nonnegative on `realPoints M`. The construction follows
[arXiv:2411.06468v1](https://arxiv.org/abs/2411.06468v1), Sections 1 and 3.3, where it is made in projective space for initial segments of a
monomial order; for an arbitrary `M` the sets are ours.

`Statement`: for every finite `σ` and every `d`,

1. if `z ∈ realPoints M` and `ν ∉ M`, then `z + t e_ν ∈ realPoints M` for every real `t`;
2. a real quadratic form `Q` vanishes at every point `(x^α)_α`, `x ∈ ℂ^σ`, iff `gram Q = 0`;
3. `f ∈ cone M` iff `f = ∑ h_k ^ 2 + gram B` with forms `h_k` of degree `d` and a symmetric `B` with
   nonzero entries only in the rows and columns of `M` and nonnegative on `realPoints M`;
4. for a symmetric `A` and a set `M₂`: a symmetric `Q` vanishing at every point `(x^α)_α` with `A + Q`
   nonnegative on `realPoints M₂` exists iff `gram A = ∑ h_k ^ 2 + gram B` as in 3 for `M₂`.

The statement is ours. Clause 4 restates the existence question of Open Problem 5 of [arXiv:2411.06468v1](https://arxiv.org/abs/2411.06468v1) ("When does there exist ...")
for `W_2 = W(M_2)`: the existence of `q'` is equivalent to a decomposition of the Gram form of `q`; the question "When" is the next question. The hypothesis of Open
Problem 5 that `q` is locally PSD on `W_1(R)` is not used. The next questions: a dual (moment) form of the
criterion, Open Problem 6 for a general `W_0`, membership tests (Open Problem 1), and which inclusions of a filtration
are strict.

Parts of three files of this project are adapted from the Lean project of the companion note "Strict inclusions between
cones of ternary forms along a monomial order": the definitions of `Statement.lean` (with `Fin 3` replaced by `σ`), the
elimination of `Elimination.lean` (from `Fin 3` to a finite type `σ`, and over an arbitrary translation-closed set), and
the first, second and fourth checks of `Sanity.lean`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `ConeFiltrations.Statement`, `ConeFiltrations.main` |
| `lem:closure` | `ConeFiltrations.realPoints_eq_zeroLocus`, `ConeFiltrations.parametrized_smul_of_pos`, `ConeFiltrations.homogeneousComponent_vanish` |
| `lem:translate` | `ConeFiltrations.realPoints_add_single`, `ConeFiltrations.homogeneousComponent_vanish`, `ConeFiltrations.parametrized_smul` |
| `lem:quadric` | `ConeFiltrations.gram_eq_zero_iff` |
| `prop:eliminate` | `ConeFiltrations.eliminate`, `ConeFiltrations.exists_gram_sumSq`, `ConeFiltrations.mem_cone_iff` |
| `prop:extension` | `ConeFiltrations.extends_iff_mem_cone`, `ConeFiltrations.extends_iff` |
| Remark (formal verification), three variables | `ConeFiltrations.ternary_mem_cone_iff`, `ConeFiltrations.ternary_exists_decomposition`, `ConeFiltrations.ternary_extends_iff` |

Checks of the definitions: `ConeFiltrations.cone_nonneg`, `ConeFiltrations.cone_isHomogeneous`,
`ConeFiltrations.cone_empty`, `ConeFiltrations.realPoints_univ`, `ConeFiltrations.statement_witness`.

## Cited from the literature

- The kernel of the Gram map is the set of quadratic forms vanishing on `V(P^n)` (Goel, Hess and Kuhlmann, [arXiv:2411.06468v1](https://arxiv.org/abs/2411.06468v1), display (1.2)).
- Open Problems 5 and 6 of [arXiv:2411.06468v1](https://arxiv.org/abs/2411.06468v1), Section 3.3, quoted in the note.
- The two steps of the proof of Theorem 3.5 of [arXiv:2401.03813v1](https://arxiv.org/abs/2401.03813v1): a vanishing diagonal entry in a free coordinate forces its row to vanish, and the free coordinate `j(f)` is removed by completing the square.
