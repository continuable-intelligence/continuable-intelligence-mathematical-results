# The diameter of partition polytopes: coefficient 4/3 up to an arbitrarily small excess

We prove a precise form, stated by us, of the conjecture of Borgwardt, Dvořák, Frederickson, Nix and Yoo on the diameter of partition polytopes, with the coefficient $`4/3`$ up to an arbitrarily small excess: for every $`\varepsilon\gt 0`$ there is a constant $`c(\varepsilon)`$ such that every partition polytope whose largest cluster has size $`\kappa_1`$ has diameter at most $`(4/3+\varepsilon)\kappa_1+c(\varepsilon)`$, for every number of clusters and all cluster sizes. Their Conjecture 1.3 reads: "There exists a constant $`c`$ such that for any positive integers $`n`$ and $`\kappa_1\ge\cdots\ge\kappa_n`$, the partition polytope $`\mathrm{PP}(\kappa_1,\ldots,\kappa_n)`$ has diameter at most $`\lceil4\kappa_1/3\rceil+c`$." [Source paper, §1, Conjecture 1.3](https://arxiv.org/abs/2507.12748v2). The authors prove the bound $`\kappa_1+\lceil\kappa_2/2\rceil`$, at most $`\lceil3\kappa_1/2\rceil`$, after the bound $`\kappa_1+\kappa_2`$ of Borgwardt (2013; cited, not read, after its abstract and the source). Their Lemma 3.3 gives the lower bound $`\lceil4\kappa_1/3\rceil`$ for equal sizes and an even number $`n\ge4`$ of clusters, so no coefficient below $`4/3`$ is possible for all $`n`$ and sizes. The conjecture itself, the coefficient exactly $`4/3`$ with an absolute constant, is the next question.

## Result

The partition polytope $`\mathrm{PP}(\kappa_1,\ldots,\kappa_n)`$ consists of the real $`n\times m`$ matrices $`y\ge0`$ with row sums $`\kappa_i`$ and column sums $`1`$. Its vertices are the incidence matrices of the maps $`p:[m]\to[n]`$ that put $`\kappa_i`$ of the $`m`$ items into cluster $`i`$, and two vertices are joined by an edge exactly when one arises from the other by a cyclic exchange: items in pairwise distinct clusters move one step along a cycle of clusters. Sizes may be zero and need not be ordered; $`\kappa_1`$ denotes the largest size. For two partitions $`p,p'`$ of the same shape, $`\Delta(p,p')\le\kappa_1`$ is the largest out-degree of the clustering difference graph, which has an arc $`p(j)\to p'(j)`$ for every item $`j`$ with $`p(j)\ne p'(j)`$.

**Theorem 1.** For every $`\varepsilon\gt 0`$ there is a constant $`c`$ such that every partition polytope has diameter at most $`(4/3+\varepsilon)\kappa_1+c`$.

**Theorem 2.** For every $`\varepsilon\gt 0`$ there is a constant $`c`$ such that the distance of $`p`$ and $`p'`$ is at most $`(4/3+\varepsilon)\Delta(p,p')+c`$ for all $`p,p'`$ of the same shape.

The constants depend on $`\varepsilon`$ only, not on $`m`$, $`n`$ or the sizes. Theorem 2 is stronger pair by pair, and the two sentences are equivalent. Consequences: $`12\,\mathrm{dist}\le17\kappa_1+c`$ for one absolute $`c`$, and for every $`\varepsilon\gt 0`$ the diameter is at most $`(4/3+\varepsilon)\kappa_1`$ once $`\kappa_1`$ is large enough. For $`\varepsilon\ge1/6`$ Theorem 1 already follows from the bound $`\lceil3\kappa_1/2\rceil`$; its content lies in $`\varepsilon\lt1/6`$.

## How the proof works

- **Layers.** Hall's theorem splits the arcs of the difference graph into $`\Delta`$ layers, each a permutation of the clusters. One layer takes two exchanges, two layers three (a link inside one cluster merges their cycles), so $`\lceil3\Delta/2\rceil`$ always suffices.
- **Long cycles are cheap.** Write each layer as one exchange times a correction on one representative of each of its cycles. The corrections of $`s`$ layers can be collected: if every cluster holds at most $`L`$ representatives, all $`s`$ layers take at most $`s+(3L+1)/2`$ exchanges. If the cycles have length at least $`g`$ and $`s\le gL`$, Hall's theorem with capacities finds such representatives; so a difference graph without directed cycles shorter than $`g`$ costs $`\Delta+\lceil3L/2\rceil`$.
- **Many clusters: rerouting a block.** For $`n\gt 4(b+4)(2b+9)^{b+2}`$ clusters of size at least $`4b+4`$, a block of $`3b`$ layers is moved in four phases, through host clusters chosen with binary labels and an intermediate-value argument, so that every phase has out-degree at most $`b+2`$ and no short cycles. The block costs $`4b+16`$ exchanges, which gives $`3b\,\mathrm{dist}\le(\Delta+3b)(4b+16)`$.
- **Few clusters: identical layers.** Among more than $`n!\cdot3\cdot2^n`$ layers on $`n`$ clusters some permutation $`F`$ repeats $`3\cdot2^n`$ times. For a permutation without fixed points of $`N`$ clusters with at least two cycles, $`3\cdot2^{N-1}`$ copies are routed in $`2^{N+1}`$ exchanges, in two halves; so $`3\,\mathrm{dist}\le4\Delta+n!\cdot3\cdot2^n+2`$.
- **Small clusters.** Clusters smaller than $`\tau=\lfloor\varepsilon\Delta/8\rfloor`$ are packed into bins of total size between $`\tau`$ and $`\Delta+\tau`$; the bins are moved as large clusters, and what remains inside the bins has out-degree at most $`\tau`$. Choosing $`b\gt16/(3\varepsilon)`$ and combining the three cases gives Theorem 2, and the description of the edges gives Theorem 1.

Substituting $`N=4`$ clusters and $`F=(0\,1)(2\,3)`$, the identical-layer routing moves $`24`$ copies of $`F`$ in $`32`$ exchanges, ratio $`4/3`$, where two layers at a time would need $`36`$. The excess $`\varepsilon`$ enters at two places: a block of $`3b`$ layers costs $`4b+16`$ exchanges, and the bins cost a number of exchanges proportional to $`\tau`$.

## Formal verification

Lean proves Theorems 1 and 2 with real extreme points and edges of the polytopes in the first and walks of cyclic exchanges in the second, their equivalence, the two corollaries, the three intermediate theorems with their explicit constants, and every lemma and proposition of the note, including the identical-layer routing and the host lemma. Cited from the source are its Theorem 1.1, its Proposition 2.1 and Lemmas 2.2, 2.5 and 3.1, and the lower bounds of its Lemmas 3.3 and 3.4; also cited are the statements of two unreviewed texts on the conjecture and the bound for pairs without opposite arcs from our earlier note. The bound of Borgwardt (2013), the Birkhoff polytopes of Balinski and Russakoff and the edge description of Klee and Witzgall are cited, not read, as reported in the source. The attribution of the steps of the proof to the source, and of the idea of routing identical layers in two halves to the second unreviewed text, is our reading of these texts; the comparisons of the bounds and the consequences drawn from the cited lower bounds are argued in the note.

[Diameter at most (4/3+ε)κ₁+c(ε)](lean/PartitionDiameter/Diameter.lean#L55 "PartitionPolytope.main_diameter") · [Pairs: (4/3+ε)Δ+c(ε)](lean/PartitionDiameter/Full.lean#L67 "PartitionPolytope.main_asymptotic") · [Many large clusters](lean/PartitionDiameter/Heavy.lean#L34 "PartitionPolytope.main_heavy_explicit") · [A bounded number of clusters](lean/PartitionDiameter/Bounded.lean#L153 "PartitionPolytope.exists_within_bounded")

[Guide](GUIDE.pdf) · [Research note](partition-polytope-diameter.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `PartitionDiameter`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
