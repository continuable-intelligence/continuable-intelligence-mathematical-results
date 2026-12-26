# The tree cover number and the positive semidefinite maximum nullity of graphs of large degeneracy

This Lean project accompanies the note "The tree cover number and the positive semidefinite maximum
nullity of graphs of large degeneracy" by SOTA PROJECT. The question is from
F. Barioli, S. M. Fallat, L. H. Mitchell and S. K. Narayan, Electronic Journal of Linear Algebra 22
(2011), Section 4; the definitions follow C. Bozeman, [arXiv:1810.09728v3](https://arxiv.org/abs/1810.09728v3).

## Build

Install [Elan](https://github.com/leanprover/elan) and run from this directory.

```sh
lake exe cache get
lake build
```

The first run needs network access for the toolchain, the dependencies and the cache. The
toolchain is pinned in `lean-toolchain` and the dependencies in `lake-manifest.json`.

The entry point is `TreeCoverDegeneracy.lean`.

| Module | Content |
| --- | --- |
| `TreeCoverDegeneracy.Basic` | matrices described by a graph, Strong Arnold Property, nullity |
| `TreeCoverDegeneracy.Statement` | tree covers, `T(G)`, `M₊(G)`, the statement for connected graphs |
| `TreeCoverDegeneracy.Sanity` | the tree cover number is a minimum and the nullity a maximum, trees, partitions, models of the hypotheses |
| `TreeCoverDegeneracy.Cover` | connected graphs are covered by at most `⌈n/2⌉` induced trees |
| `TreeCoverDegeneracy.Minor` | determinants with a dominating diagonal |
| `TreeCoverDegeneracy.Greedy`, `TreeCoverDegeneracy.Family` | greedy orders, the one-parameter family |
| `TreeCoverDegeneracy.Assembly`, `TreeCoverDegeneracy.Order` | the matrix of a set of large inner degrees |
| `TreeCoverDegeneracy.Main` | the theorem for connected graphs |
| `TreeCoverDegeneracy.Disconnected` | the theorem for all graphs |

## Formal scope

`TreeCoverDegeneracy.main_all` is the theorem of the note: for every finite simple graph `G` on `n`
vertices, if some nonempty finite set `S` of vertices is such that every vertex of `S` has at least
`⌈n/2⌉` neighbours in `S`, then `T(G) ≤ M₊(G)`. `TreeCoverDegeneracy.main` proves `Statement`, the
same for connected graphs. `⌈n/2⌉` is `(Fintype.card V + 1) / 2`. `M₊` is taken over real matrices.

| Note | Lean declarations |
| --- | --- |
| `thm:main` | `TreeCoverDegeneracy.main_all`; for connected graphs `TreeCoverDegeneracy.main` |
| `lem:remove` | `TreeCoverDegeneracy.exists_tree_removal` |
| `prop:cover` | `TreeCoverDegeneracy.exists_cover`, `TreeCoverDegeneracy.treeCoverNumber_le_half`, `TreeCoverDegeneracy.two_mul_treeCoverNumber_le` |
| `lem:greedy` | `GraphNullity.exists_greedy`, `GraphNullity.kap_le_index` |
| `lem:minor` | `GraphNullity.prod_isLittleO`, `GraphNullity.det_isEquivalent`, `GraphNullity.det_isLittleO` |
| `lem:family` | `GraphNullity.exists_family`, `GraphNullity.eventually_ne_of_adj` |
| `prop:degeneracy` | `GraphNullity.exists_strongArnold`, `TreeCoverDegeneracy.le_maxPsdNullity_of_degeneracy` |
| `lem:component` | `TreeCoverDegeneracy.maxPsdNullity_component_le` |

Definitions and further facts used in the text:

| Note | Lean declarations |
| --- | --- |
| Section 1, matrices of a graph, nullity, `M₊` | `GraphNullity.Describes`, `GraphNullity.nullity`, `TreeCoverDegeneracy.maxPsdNullity`, `TreeCoverDegeneracy.maxPsdNullity_isGreatest` |
| Section 1, tree covers and `T` | `TreeCoverDegeneracy.IsTreeCover`, `TreeCoverDegeneracy.treeCoverNumber`, `TreeCoverDegeneracy.treeCoverNumber_isLeast` |
| Section 1, degeneracy | `TreeCoverDegeneracy.DegeneracyAtLeast`, `TreeCoverDegeneracy.degeneracyAtLeast_iff_minDegree`, `TreeCoverDegeneracy.degeneracyAtLeast_of_minDegree` |
| Section 2, sets closed under parents, stars | `TreeCoverDegeneracy.exists_parent`, `TreeCoverDegeneracy.connected_of_parent`, `TreeCoverDegeneracy.isTree_induce_star` |
| Section 3, earlier non-neighbours, greedy orders, the weights | `GraphNullity.W`, `GraphNullity.kap`, `GraphNullity.Greedy`, `GraphNullity.exists_weights`, `GraphNullity.weights_comp` |
| Section 3, one step of the recursion, one value of the parameter | `GraphNullity.exists_next`, `GraphNullity.exists_vectors` |
| Section 3, the block matrix | `GraphNullity.exists_strongArnold_sum` |
| Lean verification, the Strong Arnold Property of the matrix | `GraphNullity.StrongArnold`, `GraphNullity.strongArnold_of_rank`, `GraphNullity.exists_strongArnold` |

`TreeCoverDegeneracy.statement_witness`, `TreeCoverDegeneracy.complete_satisfies`,
`TreeCoverDegeneracy.exists_disconnected` and `TreeCoverDegeneracy.main_all_witness` are models of
the hypotheses; `exists_disconnected` is a triangle with an isolated vertex.

## Outside the Lean project

### Cited from the literature
* The remark "sources" (Section 1): `T(G) ≤ ⌈n/2⌉` for connected `G` (Bozeman, Theorem 2.2, by deleting induced
  stars); `δ ≤ greedegree ≤ ν` (Hall, Corollary 3.21 and Proposition 3.14), his greedy order (Definition 3.16), his
  Propositions 5.10 and 5.12 and his Unique Monomial Lemma 5.14; `l ≤ ν` derived from Hall's theorem in Lemma 3.1
  of `SP10_partial_results.zip`, enclosed in Holden's manuscript of 14 September 2026; Conjecture 1.5 of Barioli, Fallat,
  Gupta and Li; `2δ - n + 1 ≤ ν` (Mitchell, Theorem 4); the Lean proof of `δ ≤ ν` and of the addition of one vertex in
  OpenProblemsInNLA, SP-11 and SP-12 (cited, not read: its code was not opened for the proofs given here).
* The remark "known classes" (Section 1): `T = M₊` for outerplanar multigraphs and the inequality for chordal multigraphs,
  a class of bipartite graphs and joins (Barioli, Fallat, Mitchell and Narayan, Theorem 3.4, Propositions 4.2-4.4);
  multigraphs of tree-width at most two (Ekstrand et al., Theorem 3.3); the classes of Bozeman (Theorem 2.5,
  Proposition 2.8, Theorem 2.9) and of Domagalski and Narayan; the nullity of complements (Mitchell, Theorem 1).
* Bozeman's conjecture `T(G) ≤ ⌈n/3⌉` for connected triangle-free graphs (Conjecture 3.3), in the remark of Section 5.
* The Strong Arnold Property in `ν` and the minor monotonicity of `ν` (Colin de Verdière; cited, not read, as quoted
  in Hall), in the remark "sources".
* The origin of the conjecture `δ ≤ l ≤ ν` (Barioli et al. 2013; cited, not read, as quoted in Barioli, Fallat, Gupta
  and Li), in the remark "sources".
* `κ ≤ M₊` (Lovász, Saks and Schrijver; cited, not read) and degenerate graphs (Lick and White; cited, not read), in the
  remark "sources"; the nullity of complements (Sinkovic and van der Holst; cited, not read), in the remark "known
  classes".

### Reading of the source
* The quotation of Barioli, Fallat, Mitchell and Narayan (Section 4): the conjecture is stated there for multigraphs;
  the note, like Bozeman, treats simple graphs and real matrices.
* In the remark "sources": the proof here of `l ≤ M₊` keeps Hall's greedy order, Lemma 4 (second claim) is his
  Propositions 5.10 and 5.12, Lemma 5 has the place of his Lemma 5.14, and his diagrams are replaced by one explicit
  family of vectors.

### Scope
* Graphs with `l(G) < ⌈n/2⌉` and multigraphs that are not simple are the next questions (Section 5).
* The sharpness of the threshold `⌈n/2⌉`, values of `T` and `M₊` beyond the inequality, and the relation of the class
  of Theorem 1 to the known classes of the remark "known classes" are further questions.

### Argued in the note
* In the remark "sources": for connected `G` the theorem is a consequence of Bozeman's `T(G) ≤ ⌈n/2⌉` and of
  `⌈n/2⌉ ≤ l ≤ ν ≤ M₊` from Hall's theorem.
* In the remark "sources": `l ≤ ν` follows from `δ ≤ ν` because `ν` is minor monotone, and each of the earlier bounds
  `κ ≤ M₊` and `2δ - n + 1 ≤ ν` settles the conjecture on a smaller class in the same way.
