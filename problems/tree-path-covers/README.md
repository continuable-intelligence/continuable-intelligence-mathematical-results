# A polynomial number of slides for k-path vertex covers of trees

We settle the case of D. A. Hoang's first question in which only the length of the routes is asked: between any two reachable $`k`$-path vertex covers of a tree with $`n`$ vertices there is a route of at most $`6n^4`$ token slides, for every $`k\ge2`$, with one constant and one exponent for all $`k`$. Hoang asks in Section 6 of his paper: "It remains open whether TS-sequences of polynomial length between reachable $`k`$-PVCs of trees can be found in polynomial time for every fixed $`k\geq 3`$." Our theorem gives the existence of such routes and no algorithm or running time; the problem comes from a list of open problems drawn from the research literature. [Source paper, §6](https://arxiv.org/abs/2610.31261v1)

## Result

Let $`k\ge2`$. A $`k`$-path vertex cover ($`k`$-PVC) of a graph is a set of vertices that meets every path on $`k`$ vertices; its vertices carry tokens. A slide replaces a $`k`$-PVC $`S`$ by a $`k`$-PVC $`S-u+v`$ along an edge $`uv`$ with $`u\in S`$, $`v\notin S`$. A route (a TS-sequence) is a sequence of $`k`$-PVCs in which consecutive members differ by a slide, and $`Y`$ is reachable from $`X`$ if a route leads from $`X`$ to $`Y`$.

**Theorem 1.** Let $`k\ge2`$, let $`T`$ be a tree with $`n`$ vertices, and let $`X,Y`$ be $`k`$-PVCs of $`T`$ with $`Y`$ reachable from $`X`$. Then a route from $`X`$ to $`Y`$ of length at most $`6n^4`$ exists.

**Theorem 2.** Let $`k\ge2`$, $`m\ge1`$ and $`n=2mk`$. The path with $`n`$ vertices has $`k`$-PVCs $`X,Y`$ with $`Y`$ reachable from $`X`$ such that every route from $`X`$ to $`Y`$ has length at least $`k(k-1)m^2\ge n^2/8`$; hence no bound $`Cn^e`$ with $`e\lt 2`$ holds on these paths.

**Corollary.** For each fixed $`k\ge2`$, the least natural $`d`$ such that some constant $`C`$ bounds by $`Cn^d`$ the length of a shortest route between any reachable pair of $`k`$-PVCs of any tree with $`n`$ vertices exists and is $`2`$, $`3`$ or $`4`$.

Reachability is a hypothesis: the characterization of reachable pairs in Hoang's paper is neither used nor proved. A companion note of the same authors, with its own Lean project, proves the bound $`18n^3`$ for every $`k\ge2`$ and cubic lower bounds for every $`k\ge3`$; from it the note concludes that the number of the corollary is $`3`$ for every fixed $`k\ge3`$ and that the second sentence of Hoang's Section 6, on $`O(n^2)`$ slides, is answered in the negative.

## How the proof works

- **Covers of a rooted tree.** Root the tree. A set is a cover exactly when it covers every child subtree and, if the root is empty, the longest empty downward paths from the roots of the children have lengths that fit: each at most $`k-2`$ and any two together at most $`k-2`$. With the root occupied, the children can be reconfigured independently.
- **Needs and canonical states.** A recursion over the children defines two numbers for every rooted subtree $`t`$: $`\tau(t)`$, which bounds the empty downward path at its root in a canonical state, and the need of $`t`$, the sum of the needs of the children plus the number $`d`$ of children, taken in decreasing order of $`\tau`$, that must be skipped before $`\tau`$ fits on the rest. A fixed filling order of the children turns every number $`q`$ of tokens with $`\mathrm{need}(t)\le q\le|t|`$ into a canonical cover $`K_q(t)`$ with $`q`$ tokens.
- **Moves between canonical states.** A token is inserted into or removed from a canonical state at the root in at most $`|t|`$ slides, and a state whose children are canonical with a wrong but free vector is normalized by single exchanges of one token between two children, in at most $`|t|^2`$ slides. Moving the root along one edge costs at most $`2|t|^2`$ slides, and along a path at most $`2|t|^3`$.
- **States in which every vertex can be vacated.** Such a state has at least the need of every subtree. Some token $`r`$ can stay in place while every other vertex is vacated; rooting at $`r`$, making the children canonical by induction, normalizing and moving the root back gives at most $`3|t|^4`$ slides to $`K_q(t)`$, because $`3s^4-3(s-1)^4-s^2-2s^3=(s-1)(10s^2-9s+3)\ge0`$.
- **Assembly.** If every vertex can be vacated, $`X`$ and $`Y`$ meet at $`K_q(t)`$ within $`6n^4`$ slides. Otherwise a vertex stays occupied on every route, and induction over the branches at it gives $`\sum6|c|^4\le6(n-1)^4`$.

For an example with $`k=3`$, take the tree with a vertex $`v`$, two leaves $`\ell_1,\ell_2`$ at $`v`$ and a path $`v\,u\,u'`$, rooted at $`v`$. The branch at $`u`$ has $`\tau=2`$, the leaves have $`\tau=1`$, no two of these values sum to at most $`1`$, so $`d=2`$ and the need of the tree is $`2`$. The filling order is $`u,\ell_1,\ell_2,u`$, and the canonical states are $`\{v,u\}`$, $`\{v,u,\ell_1\}`$, $`\{v,u,\ell_1,\ell_2\}`$ and all five vertices. The cover $`\{v,\ell_1\}`$ is normalized to $`\{v,u\}`$ by the two slides $`v\to u`$ and $`\ell_1\to v`$.

## Formal verification

Lean proves Theorem 1 for every finite tree, in the explicit form with $`6n^4`$ and in the form with a constant and an exponent chosen before $`k`$ and the tree, the lower bound of Theorem 2 on Mathlib's path graph with the statement that no exponent below $`2`$ works, the corollary, and every numbered lemma and proposition of the note. Cited from the literature, outside Lean: Theorems 1.1 and 1.2 of Hoang, with his reachability algorithm, the route length $`8n^2\,3^{\lceil n/2\rceil}`$ and his characterization of reachable pairs by the rigid tokens; what the proof takes from his paper (the rigid tokens, the slide test of his Lemma 2.1, Sections 2.4, 3.2 and 4.1 to 4.4, and his attribution of the procedure of Section 4.4 to Demaine et al.); Theorem 2 and Section 3.4 of Demaine et al.; the distance formula on paths of Hoang, Suzuki and Yagita; the routes of Hoang (2023) on caterpillars; the bound $`3n^2`$ on spiders of an earlier note of the same authors; and the two companion notes, each with its own Lean project, on the bound $`18n^3`$ with cubic lower bounds and on a program that decides reachability and returns such routes. Reading of the source: that Hoang does not claim that his algorithm must use exponentially many slides; that Theorem 2 is the count of Hoang, Suzuki and Yagita for one explicit pair; that Theorem 1 does not contain the bound on spiders; and how the lemmas of the note relate to the sections of Hoang's paper named above. Argued in the note: that the number of the corollary is $`2`$ for $`k=2`$, from the bounds of Demaine et al.; and, with the companion note, that it is $`3`$ for every fixed $`k\ge3`$ and that the second sentence of Hoang's Section 6 is answered in the negative. The proof claims no running time.

Code reuse: the modules `TreePathCovers/{Packed,Main}` copy or adapt modules of [`tree-slides-not-quadratic`](../tree-slides-not-quadratic/README.md) (`TreeSlides`); `TreePathCovers/Line.lean` shares its counting proof block (`cnt`) with `SpiderPathCovers/Leg.lean` of [`spider-path-covers`](../spider-path-covers/README.md).

[At most 6n⁴ slides on every tree](lean/TreePathCovers/Main.lean#L354 "TreePathCovers.mainExplicit") · [A polynomial bound with one constant and exponent](lean/TreePathCovers/Main.lean#L352 "TreePathCovers.main") · [The least exponent is 2, 3 or 4](lean/TreePathCovers/Fixed.lean#L45 "TreePathCovers.least_exponent")

[Guide](GUIDE.pdf) · [Research note](tree-path-covers.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TreePathCovers`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
