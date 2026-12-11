# Distances between partitions whose difference graph has no opposite arcs

We settle the case of pairs of vertices whose clustering difference graph has no two opposite arcs, with the constant $`c=0`$, of the conjecture of Borgwardt, Dvořák, Frederickson, Nix and Yoo on partition polytopes: two such vertices are at distance at most $`\lceil4\Delta/3\rceil\le\lceil4\kappa_1/3\rceil`$, where $`\Delta`$ is the largest out-degree of the difference graph and $`\kappa_1`$ the largest cluster size. Their Conjecture 1.3 reads: "There exists a constant $`c`$ such that for any positive integers $`n`$ and $`\kappa_1\ge\cdots\ge\kappa_n`$, the partition polytope $`\mathrm{PP}(\kappa_1,\ldots,\kappa_n)`$ has diameter at most $`\lceil4\kappa_1/3\rceil+c`$." [Source paper, §1, Conjecture 1.3](https://arxiv.org/abs/2507.12748v2). The class of pairs is our choice and is not singled out in the source; the bounds concern distances of pairs, not the diameter of a polytope, and the conjecture itself is the next question. For all pairs we obtain $`\lceil4R/3\rceil+\lceil3h/2\rceil`$, where $`h`$ counts the $`2`$-cycles at a cluster in a largest pairing of opposite arcs.

## Result

An $`(m,n)`$-partition is a map $`p:[m]\to[n]`$ from items to clusters; its shape is the vector of cluster sizes $`(|p^{-1}(1)|,\ldots,|p^{-1}(n)|)`$, and $`\kappa_1`$ is its largest entry. The partition polytope $`\mathrm{PP}(\kappa)`$ is the set of real $`n\times m`$ matrices $`y\ge0`$ with row sums $`\kappa_i`$ and column sums $`1`$; its vertices are the incidence matrices $`M_p`$ of the partitions of shape $`\kappa`$. The distance of two partitions of the same shape is the distance of $`M_p`$ and $`M_{p'}`$ in the graph of the polytope. The clustering difference graph $`\mathrm{CDG}(p,p')`$ has the clusters as vertices and an arc $`p(j)\to p'(j)`$ for every item $`j`$ with $`p(j)\ne p'(j)`$; loops are not counted. Two arcs $`a\to b`$ and $`b\to a`$ with $`a\ne b`$ are opposite. Let $`d(v)`$ be the out-degree of the cluster $`v`$ and $`\Delta=\max_vd(v)\le\kappa_1`$.

**Theorem 1.** Let $`p,p'`$ be partitions of the same shape. If $`\mathrm{CDG}(p,p')`$ has no two opposite arcs, then the distance of $`p`$ and $`p'`$ is at most $`\lceil4\Delta/3\rceil`$, in particular at most $`\lceil4\kappa_1/3\rceil`$.

There is no condition on the number of clusters or on their sizes. For arbitrary pairs let $`N(a,b)`$ be the number of arcs $`a\to b`$ and

```math
h(v)=\sum_{b\ne v}\min\bigl(N(v,b),N(b,v)\bigr),\qquad h=\max_v h(v),\qquad R=\max_v\bigl(d(v)-h(v)\bigr)\le\kappa_1 .
```

A pairing is a set of pairwise disjoint pairs of opposite arcs; every largest pairing has exactly $`h(v)`$ pairs at every $`v`$, and $`h=0`$ exactly for the pairs of Theorem 1.

**Theorem 2.** For all $`p,p'`$ of the same shape the distance is at most $`\lceil4R/3\rceil+\lceil3h/2\rceil`$, in particular at most $`\lceil4\kappa_1/3\rceil+\lceil3h/2\rceil`$.

A permutation $`\pi`$ of the items is $`p`$-balanced if $`p`$ is injective on the items it moves. Layers for $`p`$ are $`p`$-balanced permutations with pairwise disjoint supports; they have distinct representatives if one can choose an item in every nontrivial cycle of every layer so that the chosen items lie in pairwise distinct clusters.

**Theorem 3.** If the layers $`\pi_1,\pi_2,\pi_3`$ for $`p`$ have distinct representatives, then the distance of $`p`$ and $`p\pi_3\pi_2\pi_1`$ is at most $`4`$. Cycles of length two are allowed.

The bounds are statements on pairs: every partition with two nonempty clusters has a partner of the same shape whose difference graph has two opposite arcs, so Theorem 1 says nothing about the diameter.

## How the proof works

- **Edges are cyclic exchanges.** The partitions of shape $`\kappa`$ are the vertices of $`\mathrm{PP}(\kappa)`$, and $`[M_p,M_q]`$ is an edge exactly when $`q=p\tau`$ for a $`p`$-balanced permutation $`\tau`$ that is one nontrivial cycle (Klee and Witzgall, cited, not read, as reported in the source; proved here in full). A product of $`t`$ balanced cycles is therefore reached in $`t`$ steps.
- **Peeling a layer.** Out-degrees equal in-degrees in $`\mathrm{CDG}(p,p')`$. After padding with loops, Hall's theorem gives a bijection of the clusters along arcs, and hence a $`p`$-balanced $`\pi`$ that sends one item of every cluster of largest out-degree to its target cluster, and the largest out-degree of the remaining pair drops by one. Without opposite arcs the cycles of $`\pi`$ have length at least three, and the property survives. Repeating this gives layers with disjoint supports.
- **One layer in two steps, linked layers in fewer than two each.** Choose one representative in every cycle of a layer $`\pi`$ and a cycle $`\tau`$ through the representatives; then $`\sigma=\tau^{-1}\pi`$ is one cycle on the support of $`\pi`$ and $`\pi=\tau\sigma`$. When an item of a cycle of one layer sits in the cluster of a representative of another layer just before that cycle's own representative (a link), a transposition inside one cluster merges the two cycles through representatives into one: two linked layers take $`3`$ steps, three layers with two links take $`4`$.
- **Representatives and links.** Three layers whose cycles have length at least three have distinct representatives, by Hall's theorem. Either some choice of representatives has two links into two further layers, giving $`4`$ steps; or two layers do not meet and are merged into one balanced layer; or a short argument shows that only three cycles $`C,D,F`$, one in each layer, meet across layers, and the product splits as $`FDA`$ with $`A`$ balanced, giving $`2+1+1`$ steps.
- **Counting.** For largest out-degree $`k=3q,3q+1,3q+2`$, rounds of three layers in four steps and a last round of one or two layers in two or three steps give $`4q,4q+2,4q+3=\lceil4k/3\rceil`$ steps.
- **All pairs.** Choosing $`\min(N(a,b),N(b,a))`$ arcs in each direction and moving the other items first gives an intermediate $`q`$: $`\mathrm{CDG}(p,q)`$ has no opposite arcs and out-degrees $`d(v)-h(v)`$, and $`\mathrm{CDG}(q,p')`$ has out-degrees $`h(v)`$. Theorem 1 and the bound $`\lceil3\Delta/2\rceil`$ for all pairs (two layers in three steps, the argument of Theorem 1.1 of the source in out-degrees) give Theorem 2.

On six items and six clusters of size one, let $`\mathrm{CDG}(p,p')`$ be two disjoint $`3`$-cycles. Then $`\Delta=\kappa_1=1`$, Theorem 1 gives distance at most $`\lceil4/3\rceil=2`$, and one exchange does not suffice, because the difference graph of one exchange is a single cycle; the distance is exactly $`2`$. The bound $`\lceil4\kappa_1/3\rceil`$ is attained for $`\kappa_1=1`$; its sharpness for $`\kappa_1\ge2`$ is a further question.

## Formal verification

Lean proves Theorems 1, 2 and 3 for all numbers of items and clusters, the description of the polytope, its vertices and its edges, every lemma and the corollary of the note, the scope statement and the example on six items, the facts on pairings of opposite arcs, and the arithmetic of the comparisons with the known bounds. The known bounds themselves are cited: Theorem 1.1 and Lemmas 3.3 and 3.4 of the source, the sum of the two largest out-degrees of Borgwardt and Viss, and the statements of two unreviewed texts on the conjecture; the bound $`\kappa_1+\kappa_2`$ of Borgwardt is cited, not read (after its abstract and the source), and the diameter of Birkhoff polytopes (Balinski and Russakoff) and the edge description of Klee and Witzgall are cited, not read, as reported in the source. By our reading of the source, several steps follow its lemmas; that $`c=0`$ is impossible in the conjecture is argued in the note from Lemma 3.4 of the source.

[Distance at most ⌈4κ₁/3⌉ without opposite arcs](lean/PartitionPolytope/Main.lean#L116 "PartitionPolytope.main") · [The same with the largest out-degree](lean/PartitionPolytope/Main.lean#L108 "PartitionPolytope.main_outDegree") · [All pairs](lean/PartitionPolytope/Extras.lean#L209 "PartitionPolytope.main_rest") · [Three layers in four exchanges](lean/PartitionPolytope/Layers.lean#L247 "PartitionPolytope.reach_of_representatives")

[Guide](GUIDE.pdf) · [Research note](partition-polytope-distances.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `PartitionPolytope`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
