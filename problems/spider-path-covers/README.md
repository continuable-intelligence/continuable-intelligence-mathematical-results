# A quadratic number of slides for k-path vertex covers of spiders

We settle the case of spiders, the trees with at most one vertex of degree at least three, of the question of D. A. Hoang whether $`O(n^2)`$ token slides suffice between reachable $`k`$-path vertex covers of trees with $`n`$ vertices: on spiders $`3n^2`$ slides suffice, for every $`k\ge2`$ with the same constant. Paths with $`2mk`$ vertices carry reachable pairs that need $`k(k-1)m^2\ge n^2/8`$ slides, so the exponent $`2`$ cannot be lowered for any fixed $`k`$. The problem comes from a list of open problems drawn from the research literature; Hoang writes in Section 6 of his paper: "It remains open whether $`O(n^2)`$ slides suffice for every fixed $`k\geq 3`$." The class of spiders is our choice and is not singled out in the source; on all trees the answer is negative, as a companion result shows. [Source paper, §6](https://arxiv.org/abs/2610.31261v1)

## Result

Let $`k\ge2`$. A $`k`$-path vertex cover ($`k`$-PVC) of a graph is a set of vertices that meets every path on $`k`$ vertices; its vertices carry tokens. A slide replaces a $`k`$-PVC $`S`$ by a $`k`$-PVC $`S-u+v`$ along an edge $`uv`$ with $`u\in S`$, $`v\notin S`$. A route is a sequence of $`k`$-PVCs in which consecutive members differ by a slide, and $`Y`$ is reachable from $`X`$ if a route leads from $`X`$ to $`Y`$. A spider is a tree with at most one vertex of degree at least three; paths are spiders.

**Theorem 1.** Let $`k\ge2`$, let $`T`$ be a spider with $`n`$ vertices, and let $`X,Y`$ be $`k`$-PVCs of $`T`$ with $`Y`$ reachable from $`X`$. Then a route from $`X`$ to $`Y`$ of length at most $`3n^2`$ exists.

**Theorem 2.** Let $`k\ge2`$ and $`m\ge1`$. On the path with $`2mk`$ vertices there are $`k`$-PVCs $`X,Y`$ such that $`Y`$ is reachable from $`X`$ and every route from $`X`$ to $`Y`$ has length at least $`k(k-1)m^2`$.

With $`n=2mk`$ this is $`\frac{k-1}{4k}n^2\ge n^2/8`$, and no bound $`Cn^e`$ with real $`C`$ and $`e\lt 2`$ holds on these paths. The constant $`3`$ does not depend on $`k`$; Theorem 1 asserts that a route exists and claims no running time, and nothing is claimed for path orders that are not multiples of $`2k`$.

## How the proof works

- **Coordinates.** A spider is a subdivided star: a centre $`c`$ and legs with positions $`1,\dots,L_a`$. A set is a $`k`$-PVC exactly when on every leg each $`k`$ consecutive positions hold a token and, if $`c`$ is empty, the empty prefixes of the legs are short: each at most $`k-2`$ and any two together at most $`k-2`$. Moving a token of a leg one position toward the centre keeps a $`k`$-PVC as soon as the leg stays valid; such a move is a step.
- **One leg.** If $`A\le B`$ means that $`B`$ has at least as many tokens as $`A`$ in every prefix, a valid set $`A`$ is carried to a valid $`B\ge A`$ of the same size by exactly $`\sum_x(F_B(x)-F_A(x))`$ steps, where $`F`$ counts tokens in a prefix. The packed set $`P_t`$, with $`F_{P_t}(x)=\min(x,\,t-\lfloor(L-x)/k\rfloor)`$, lies above every valid set with $`t`$ tokens, so any leg packs in at most $`L^2`$ steps.
- **Empty centre.** With all legs packed and $`c`$ empty, the state is a cover exactly when the vector $`t`$ of token numbers is good, a condition on the legs that sit at their minimum $`\lfloor L_a/k\rfloor`$. A token passes from leg $`a`$ to leg $`b`$ through the centre in at most $`n+1`$ slides, and an exchange lemma shows that two good vectors with the same sum are joined through good vectors, one token at a time.
- **Assembly.** If the centre stays occupied along the given route, the numbers on the legs never change and packing joins $`X`$ and $`Y`$. Otherwise the first set with an empty centre gives a good vector, and the same holds from $`Y`$. The count is $`2(M^2+M+1)+M(M+2)\le3(M+1)^2=3n^2`$, where $`M=n-1`$.
- **The lower bound.** On the path $`1,\dots,2mk`$ take the multiples of $`k`$, $`Q`$, the non-multiples $`R`$ in the first half, $`X=Q\cup R`$ and $`Y=Q\cup(R+mk)`$. Both are covers of the same size, so they pack to the same state, and every slide changes the sum of the occupied positions by one, which differ by $`mk\cdot m(k-1)`$.

For $`k=3`$ and $`m=1`$ the path has $`6`$ vertices, $`X=\{1,2,3,6\}`$ and $`Y=\{3,4,5,6\}`$; their position sums are $`12`$ and $`18`$, so every route needs at least $`6=k(k-1)m^2`$ slides, while Theorem 1 allows $`3\cdot36=108`$.

## Formal verification

Lean proves Theorem 1 for every finite tree in which any two vertices of degree at least three coincide, in the explicit form with the constant $`3`$ and in the form with an existential constant chosen before $`k`$ and the tree, Theorem 2 on Mathlib's path graph, the bound $`n^2/8`$ on spiders, the statement that no exponent below $`2`$ works, and every lemma and proposition of the note. The note's remark on known results lies outside Lean: Hoang's reachability algorithm and route length on trees, the case $`k=2`$ of Demaine et al. and of Hoang, Khorramian and Uehara, and the distance formula of Hoang, Suzuki and Yagita on paths, which contains Theorem 1 on paths and gives Theorem 2 for this pair. The covering criterion comes from the authors' earlier note on subdivided stars, and its condition at the centre is a case of Hoang's slide criterion.

[At most 3n² slides on every spider](lean/SpiderPathCovers/Tree.lean#L338 "SpiderPathCovers.mainExplicit") · [One quadratic constant for all k](lean/SpiderPathCovers/Tree.lean#L349 "SpiderPathCovers.main") · [k(k−1)m² slides on the path with 2mk vertices](lean/SpiderPathCovers/Lower.lean#L157 "SpiderPathCovers.mainLower") · [No exponent below two](lean/SpiderPathCovers/Paths.lean#L82 "SpiderPathCovers.exponent")

[Guide](GUIDE.pdf) · [Research note](spider-path-covers.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SpiderPathCovers`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
