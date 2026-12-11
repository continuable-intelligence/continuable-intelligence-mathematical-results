# Routes of at most three moves on bipartite independent-set polytopes

We settle the case of threshold three on bipartite graphs of the question of Cardinal, Mann, A. Suzuki, T. Suzuki, Tamura and Zhou whether their algorithmic result on shortest reconfiguration sequences of independent sets extends to bipartite graphs: for two independent sets of a finite bipartite graph we give an exact criterion for distance at most three on the independent set polytope, made of an interval test and two kinds of tests that inspect one set for each pair of vertices, and an explicit procedure that evaluates it with at most $`46|V|^4`$ declared rounds. The source writes in Section 6: "Third, it is worth investigating whether our algorithmic result can be extended to broader graph classes, such as bipartite graphs and distance-hereditary graphs." The threshold three is our choice; the threshold as part of the input and every fixed threshold above three are the next cases. The problem comes from a list of open problems drawn from the research literature. [Source paper, §6](https://arxiv.org/abs/2604.24132v2)

## Result

Let $`G=(V,E)`$ be a finite simple graph. Two independent sets $`I,J`$ are adjacent if the graph induced by $`I\triangle J`$ is connected (and so nonempty); by a theorem of Chvátal (cited, not read; as stated in Theorem 1 of the source), this is adjacency of vertices of the independent set polytope. The distance of $`I`$ and $`J`$ is the least number of such moves between them.

Let $`G`$ be bipartite with classes $`V\setminus R`$ and $`R`$. A set $`X`$ is upper if it contains the neighbours in $`R`$ of each of its members outside $`R`$. The map $`I\mapsto I\triangle R`$ carries independent sets to upper sets and keeps symmetric differences. For upper $`P,Q`$ put $`A=Q\setminus P`$, $`B=P\setminus Q`$, and for anchors $`u,w\in V`$ put $`b=(B\cup\{u,w\})\setminus A`$.

- **Interval test** $`\mathrm{Int}(P,Q)`$: $`P\subseteq Q`$, and for some $`u,w\in A`$ any two vertices of $`A`$ not joined in $`G[A]`$ to $`u`$ or $`w`$ are joined in $`G[A]`$.
- **Roof test**: for some anchors $`u,w`$, a set $`X`$ disjoint from $`P\cup Q`$ with $`P\cup Q\cup X`$ upper, $`u,w\in A\cup X`$ with every vertex of $`A\cup X`$ joined in $`G[A\cup X]`$ to $`u`$ or $`w`$, $`G[B\cup X]`$ connected and $`b\ne\emptyset`$.
- **Zigzag test**: for some anchors $`u,w`$, a set $`X`$ disjoint from $`P\triangle Q`$ satisfying the four clauses (Z1)–(Z4) of the note, with the up part $`C_{A\cup(X\setminus P)}(u)`$, the down part $`C_{A\cup(X\cap P)}(w)`$ and a core that must induce a connected graph.

**Theorem 1.** With $`P=I\triangle R`$ and $`Q=J\triangle R`$, the distance of $`I`$ and $`J`$ is at most three if and only if $`P=Q`$, or $`\mathrm{Int}(P,Q)`$, or $`\mathrm{Int}(Q,P)`$, or one of the four roof tests $`\mathrm{Roof}_{G,R}(P,Q)`$, $`\mathrm{Roof}_{G,R}(Q,P)`$, $`\mathrm{Roof}_{G,R^c}(P^c,Q^c)`$, $`\mathrm{Roof}_{G,R^c}(Q^c,P^c)`$, or one of the two zigzag tests $`\mathrm{Zig}_{G,R}(P,Q)`$, $`\mathrm{Zig}_{G,R}(Q,P)`$ holds.

**Theorem 2.** For every finite graph, every $`R`$, upper $`P,Q`$ and anchors $`u,w`$, the roof-feasible sets are closed under union, and if there is one, the result of $`|V|`$ deletion rounds from $`V\setminus(P\cup Q)`$ is the greatest of them and is unchanged by one more round; the same holds for zigzag. Bipartiteness is not used.

**Theorem 3.** The procedure answers "true" if and only if the distance is at most three, and its declared number of rounds is at most $`46|V|^4`$.

A round stands for one pass over the pairs of vertices; the count is a definition beside the answer, it does not count the work inside a round, set operations or storage, and the procedure returns no sequence. The criterion holds exactly when the two indicator vectors are joined by a walk of at most three edges of the polytope.

## How the proof works

- **Lazy steps.** In upper coordinates, two upper sets are adjacent exactly when one contains the other and their difference induces a connected graph, because no edge joins $`P\setminus Q`$ to $`Q\setminus P`$. So a route of at most three moves is a word of three steps up (U) or down (D), with repetitions allowed.
- **Eight words, three tests.** Reading a route backwards reverses the word and swaps U and D; passing to complements with $`R^c`$ in place of $`R`$ swaps U and D only. The words UUU and DDD give the interval tests, UUD, UDD, DDU and DUU the four roof tests, UDU and DUD the two zigzag tests. In each case the intermediate upper sets are rebuilt from one set $`X`$ and two anchors.
- **Greatest feasible sets.** A deletion round keeps the vertices of $`X`$ that the clauses still allow; it is monotone and only deletes. Every feasible set is fixed by the round, a fixed set containing a feasible one is feasible, so the union of two feasible sets is feasible and the fixed point reached from the largest candidate contains them all. The clause $`b\ne\emptyset`$ cannot be dropped: on a path of three vertices with an isolated fourth vertex, $`\{0\}`$ and $`\{2\}`$ satisfy the other clauses and their union does not.
- **Counting rounds.** A growth inside $`X`$ needs at most $`|V|`$ rounds; adding the counts over two interval, four roof and two zigzag tests and all pairs of anchors gives $`22n^4+16n^3+8n^2\le46n^4`$.

On the path $`0,1,2,3,4`$ with $`R=\{1,3\}`$, the sets $`\{0,4\}`$ and $`\{2\}`$ are at distance exactly three, through $`\{4\}`$ and $`\emptyset`$; the weight $`[0\in I]-[2\in I]+[4\in I]`$ drops by at most one per move and falls from $`2`$ to $`-1`$. Their upper sets $`\{0,1,3,4\}`$ and $`\{1,2,3\}`$ are incomparable, and the route has the word DDU. For $`P=\{1\}`$ and $`Q=\{3\}`$ with $`u=w=3`$, the set $`X=\{2\}`$ is roof-feasible: $`P\cup Q\cup X=\{1,2,3\}`$ is upper, $`A\cup X=\{2,3\}`$ and $`B\cup X=\{1,2\}`$ are connected, and $`b=\{1\}`$.

## Formal verification

Lean proves the criterion, the union closure and greatest feasible sets, the correctness of the procedure with the bound $`46|V|^4`$ on its declared rounds, the isomorphism of the graph of independent sets with the graph of exposed edges of the real polytope, and every lemma and proposition of the note; the examples on the five-vertex path and on the path with an isolated vertex are checked on these fixed graphs by evaluation. Outside Lean lie the results quoted from the literature: the theorems and observations of Cardinal and coauthors (chain graphs in time $`O(n^2)`$, NP-completeness of length two on planar graphs of bounded degree, distances on paths and cycles), the results of Lee on chain and order polytopes, the diameter bound of Aliniaeifard and coauthors, and distance at most two from the authors' earlier result, proved in its own Lean project. Cited, not read: Stanley's transfer, through the authors' earlier result and Remark 13 of Lee; the edge criterion of Ikebe and Tamura and of Hibi and Li, as reported by Lee; and Chvátal's theorem, as Theorem 1 of the source. Our reading of the sources: that the source states the complexity on bipartite and distance-hereditary graphs as open; that its Theorem 30 also gives the distances of the examples on paths; that its Observation 27 is the comparability of adjacent upper sets in these coordinates; and that the coordinates, the interval test with one anchor, the deletion operator and the treatment of the polytope come from the authors' earlier result on distance at most two, length three being the part added here.

[Criterion for distance at most three](lean/BipartiteThreeMoves/Main.lean#L141 "BipartiteThreeMoves.main") · [Greatest feasible sets and union closure](lean/BipartiteThreeMoves/Greatest.lean#L284 "BipartiteThreeMoves.greatest") · [The procedure and its 46|V|⁴ rounds](lean/BipartiteThreeMoves/Decision.lean#L232 "BipartiteThreeMoves.decision") · [The polytope form](lean/BipartiteThreeMoves/Polytope.lean#L571 "BipartiteThreeMoves.Polytope.criterion_polytope")

[Guide](GUIDE.pdf) · [Research note](bipartite-three-moves.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BipartiteThreeMoves`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
