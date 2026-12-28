# Degeneracy and the graph complement conjecture for the parameter nu

This Lean project accompanies the note "Degeneracy and the graph complement conjecture for the parameter ν" by
SOTA PROJECT.

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The toolchain is pinned in
`lean-toolchain` and the dependencies in `lake-manifest.json`.

## Modules

* `GraphComplementNu.Basic`: matrices described by a graph, Strong Arnold Property, nullity
* `GraphComplementNu.Statement`: `ν(G)`, degeneracy, the three statements
* `GraphComplementNu.Sanity`: `ν` and `l` are maxima, equivalent forms of the degeneracy, models of the hypothesis
* `GraphComplementNu.Minor`: determinants of one-parameter families
* `GraphComplementNu.Greedy`: earlier non-neighbours and greedy orders
* `GraphComplementNu.Family`: the one-parameter family
* `GraphComplementNu.Assembly`: criterion for the Strong Arnold Property, extension to all vertices
* `GraphComplementNu.Order`: every graph has a greedy order, `l ≤ ν` as a statement about matrices
* `GraphComplementNu.Complement`: vectors for the complement of a degenerate graph
* `GraphComplementNu.Main`: the two bounds and the three theorems
* `GraphComplementNu.Bipartite`: bipartite graphs
* `GraphComplementNu.Extras`: consequences

## Formal scope

Of the results below, `ν ≥ l` comes from Hall's `δ ≤ ν` ([arXiv:2601.01211v1](https://arxiv.org/abs/2601.01211v1), Corollary 3.22) by minor monotonicity of
`ν` (Colin de Verdière, cited, not read, as recalled by Hall), `ν(G) ≥ n - 2 l(Gᶜ) - 1`
to Mitchell (ELA 39, 2023), and `StatementWeak` was derived from these two theorems by Holden (manuscript of 14 September
2026, OpenProblemsInNLA, SP-10, Section 6). The same collection has `StatementClass` for regular graphs and for degrees
differing by at most one, and the first bound for bipartite graphs, with the minimum semidefinite rank in place of `n - ν`.
`StatementTwo` is a conditional line of [arXiv:2505.24577v1](https://arxiv.org/abs/2505.24577v1). Here they are proved without premises.

The definitions are those of [arXiv:2505.24577v1](https://arxiv.org/abs/2505.24577v1), Section 1. `G` is any simple graph on a finite type, the empty type
included. `nu G` is the maximum nullity of the real positive semidefinite matrices described by `G` with the Strong
Arnold Property (`nu_isGreatest`), `degeneracy G` is `l(G)` (`le_degeneracy_iff_subgraph`). All inequalities between
natural numbers are written without subtraction; `inequality_forms` gives the real forms.

1. `StatementClass`: if `n ≤ l(G) + l(Gᶜ) + 2`, then `n ≤ ν(G) + ν(Gᶜ) + 2`.
2. `StatementTwo`: `n ≤ ν(G) + ν(Gᶜ) + 1 + min (l(G)) (l(Gᶜ))`.
3. `StatementWeak`: `2 n ≤ 3 (ν(G) + ν(Gᶜ)) + 2`.

The only hypothesis is the one of the first statement; `class_witness` shows that it can be satisfied. The intended axiom bound for all declarations allows only
`propext`, `Classical.choice` and `Quot.sound`.

| Note | Lean declarations |
| --- | --- |
| `thm:main` (A), (B), (C) | `GraphComplementNu.main_class`, `GraphComplementNu.main_two`, `GraphComplementNu.main_weak` |
| `thm:bip` | `GraphComplementNu.card_le_nu_compl_of_bipartite`, `GraphComplementNu.bipartite_class`, `GraphComplementNu.biregular_class` |
| `cor:conseq` (a) | `GraphComplementNu.gcc_of_degrees` |
| `cor:conseq` (b) | `GraphComplementNu.rank_sum_le`, `GraphComplementNu.sqrt_bound` |
| `cor:conseq` (c) | `GraphComplementNu.exception_bounds` |
| `thm:deg` | `GraphComplementNu.degeneracy_le_nu` |
| `thm:mitchell` | `GraphComplementNu.card_le_nu_add` |
| `lem:sap` | `GraphNullity.strongArnold_of_rank` |
| `lem:seq` | `GraphNullity.exists_general` |
| `lem:minor` | `GraphNullity.prod_isLittleO` (the claim), `GraphNullity.det_isEquivalent` (i), `GraphNullity.det_isLittleO` (ii) |
| `lem:family` | `GraphNullity.exists_family`, `GraphNullity.eventually_ne_of_adj` (1), `GraphNullity.minor_isEquivalent` (2), `GraphNullity.exists_vectors` |
| `prop:extend` | `GraphComplementNu.card_le_nu_of_greedy_part` |
| `cor:greedy` | `GraphComplementNu.card_le_nu_of_greedy` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, `S(G)`, Strong Arnold Property, nullity | `GraphNullity.Describes`, `GraphNullity.StrongArnold`, `GraphNullity.nullity` |
| Section 1, `ν(G)` | `GraphComplementNu.nu`, `GraphComplementNu.nu_isGreatest`, `GraphComplementNu.le_nu` |
| Section 1, `l(G)` | `GraphComplementNu.degeneracy`, `GraphComplementNu.degeneracy_isGreatest`, `GraphComplementNu.le_degeneracy_iff_subgraph` |
| Section 2, `W_j` and `k(j)` | `GraphNullity.W`, `GraphNullity.kap` |
| Section 3, the order | `GraphNullity.exists_degenerate_order` |
| Section 3, the choice of a vector | `GraphNullity.exists_mem_avoiding` |
| Section 3, the Gram matrix | `GraphNullity.exists_strongArnold_of_vectors` |
| Section 4, greedy orders and their existence | `GraphNullity.Greedy`, `GraphNullity.exists_greedy` |
| Section 4, positions in a list | `GraphNullity.kap_le_index` |
| Section 4, the weights `M_u` | `GraphNullity.exists_weights`, `GraphNullity.weights_comp` |
| Section 4, the recursion step | `GraphNullity.exists_next` |
| Section 5, the matrix `A` | `GraphNullity.exists_strongArnold_sum` |

In Lean the vertices of `Fin n` are numbered from `0`, and Proposition 10 is stated for the vertex set `O ⊕ Fin n`.

Not used in the note: `GraphComplementNu.degeneracy_le_iff_order`, `GraphComplementNu.not_strongArnold_zero`,
`GraphComplementNu.inequality_forms`.

## Outside the Lean project

### Cited from the literature
* The sources of the two inequalities (remark "sources"): Hall's Theorem 3.20 and Corollary 3.22 (`δ ≤ ν`), the
  conjecture `δ ≤ ν` of Barioli et al. (2013; cited, not read, as quoted by Hall, Section 3.1.2), `ν ≥ κ` (Lovász, Saks
  and Schrijver, and van der Holst; cited, not read), minor monotonicity of `ν` (Colin de Verdière; cited, not read, as
  recalled by Hall, Section 3.1.2 and Remark 3.25), the Lean proofs of OpenProblemsInNLA SP-11 and SP-12 (cited, not
  read: code not opened; no code used), Mitchell's Theorem 1, the technique of Sinkovic and van der Holst (cited, not
  read); the bounds of Barioli, Fallat, Gupta and Li (Theorem 2.3, which rests on a theorem of Mader, cited, not read,
  as quoted there; Propositions 3.10 and 3.11) and the origin of the question of the smallest constant (2006 AIM
  workshop, Question 2 of Barioli et al. (2012); cited, not read, as quoted by Barioli, Fallat, Gupta and Li).
* Holden's manuscript of 14 September 2026 and its enclosures (remark "Holden's manuscript"): the
  derivation in its Section 6, the `mr₊` forms, the remark that `4/3` cannot be improved from these
  inequalities alone, the bound `⌊1 + √(2n² - 2n + 1)⌋`, the classes `Δ - δ ≤ 1`, the condition
  `h(G) + h(Gᶜ) ≤ n - 3`, and its Theorems 2.1 and 4.1.
* The known classes (remark "known classes"): the join (Barioli et al. (2012), read in the abstract), tree-width at
  most `3` (Sinkovic and van der Holst; cited, not read, as recalled in Barrett, Fallat, Hall and Hogben), trees with a
  path on four vertices, the other meaning of `b_ν` with `4/3 ≤ b_ν ≤ √2` in Barrett, Fallat, Hall and Hogben,
  Mitchell's grids, the chordal and unicyclic graphs (Jansrang and Narayan; cited, not read, as quoted in
  OpenProblemsInNLA SP-10), `b₊ = 3/2` for bipartite graphs (Narayan and Sharawi; cited, not read, as quoted by Barioli,
  Fallat, Gupta and Li), the range of `l + l(Gᶜ)` (Theorem 3.7 of Barioli, Fallat, Gupta and Li), the upper end of that
  range (Chartrand and Mitchem; cited, not read), degenerate graphs (Lick and White; cited, not read).
* Paths give `b_ν ≥ 1` (Barioli, Fallat, Gupta and Li, Section 1), and the conjecture `μ(G) + μ(Gᶜ) ≥ n - 2` of
  Kotlov, Lovász and Vempala (cited, not read; last remark).

### Reading of the source

The [SP-10 materials of 14 September 2026](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/c00e35a4109ac6ac30690c31f0b5c4865f69664d/references/holden-further-2026-09-14/SP-10) include Holden’s `SP10_partial_results.zip`. Its degeneracy lemma gives `ν(G) ≥ l(G)`. Summing for a complementary pair gives the argument for Theorem 1(A) and Corollary 3(a). The minimum positive semidefinite rank `mr₊` there allows matrices without the Strong Arnold Property. Here `mr_ν = n − ν` requires it, so only `mr₊ ≤ mr_ν` follows from the definitions.

* The correspondence of the proofs here with Hall's (greedy order, criterion for SAP, Propositions 5.10 and
  5.12, the role of his Unique Monomial Lemma, Theorem 3.20 with Proposition 3.14 and Corollary 3.21), and that
  (B) is a line of the proof of Proposition 3.10 of Barioli, Fallat, Gupta and Li (remark "sources").
* What Holden's manuscript states and what is added here, and that the case `min(l, l(Gᶜ)) ≤ 1` of (B) was
  known (remarks "Holden's manuscript" and "known classes"); that Mitchell's article of 2011 was not
  available.

### Scope
* The graph complement conjecture for all graphs, for `ν` or for the minimum ranks, is the next question.
* The smallest constant `b_ν`, and the sharpness of `4/3`, are further questions.
* The parameters `μ` and `ξ` lie outside the statements, which concern `ν`.

### Argued in the note
* Theorem 4 from Hall's Corollary 3.22 (`δ ≤ ν`) and minor monotonicity of `ν`, applied to an induced subgraph `G[U]`
  with `δ(G[U]) = l(G)`; the same one-line derivation is in `SP10_partial_results.zip` enclosed in Holden's manuscript
  (remark "sources"); Lean proves Theorem 4 directly.
* That (A), and Propositions 3.10 and 3.11 of Barioli, Fallat, Gupta and Li, hold without condition once Hall's
  `δ ≤ ν` stands in place of their `δ`-conjecture (remark "sources").
* The first claim of Theorem 2 also follows from Hall's Corollary 3.21 for the order used in its proof
  (remark "Holden's manuscript"); Lean proves Theorem 2 directly.
