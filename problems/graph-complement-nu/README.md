# Degeneracy and the graph complement conjecture for the parameter ν

For the positive semidefinite Colin de Verdière parameter $`\nu`$, we prove $`\nu(G)+\nu(G^c)\ge n-2`$ when the degeneracies satisfy $`l(G)+l(G^c)\ge n-2`$, and for bipartite graphs with constant degree on each part. The degeneracy argument already appears in the materials accompanying [S. Holden’s SP-10 manuscript of 14 September 2026](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/c00e35a4109ac6ac30690c31f0b5c4865f69664d/references/holden-further-2026-09-14/SP-10). Our Lean development gives the $`\nu`$ formulation, an explicit construction with the Strong Arnold Property and the bipartite classes of Theorem 2.

Barioli, Fallat, Gupta and Li ask for the general bound. Their Conjecture 1.3 reads "For any graph $`G`$, $`\nu(G)+\nu(G^c)\ge|G|-2`$", and their Conjecture 1.4(iii) asks for a constant $`b_\nu\lt2`$ with $`\mathrm{mr}_\nu(G)+\mathrm{mr}_\nu(G^c)\le b_\nu|G|+2`$, adding that "a natural subsequent problem is to determine the smallest possible values of such constants" [Source paper, §1, Conjectures 1.3 and 1.4](https://arxiv.org/abs/2505.24577v1). For every graph $`\nu(G)+\nu(G^c)\ge\frac23(n-1)`$, a bound that Holden derived informally from theorems of Hall and Mitchell; so $`b_\nu=4/3`$ is admissible. Lean checks all of this together with the two theorems it rests on: $`\nu\ge l`$, which the note derives from Hall's $`\delta\le\nu`$ by minor monotonicity of $`\nu`$, and $`\nu(G)\ge n-2l(G^c)-1`$ (Mitchell). The conjecture for the remaining graphs and the smallest $`b_\nu`$ are the next questions.

**How the bounds transfer.** In the supplement `SP10_partial_results.zip`, Holden derives $`\nu(G)\ge l(G)`$ from Hall’s theorem and minor monotonicity. Adding the two inequalities for $`G`$ and $`G^c`$ gives Theorem 1(A) immediately. If the degrees differ by at most one, the minimum degrees sum to at least $`n-2`$, giving Corollary 3(a). Holden’s rank estimates there use $`\mathrm{mr}_+`$ without the Strong Arnold condition. The identity $`\mathrm{mr}_\nu=n-\nu`$ concerns the rank with that condition. The argument transfers through the bound on $`\nu`$ itself.

## Result

Graphs are finite and simple, $`n`$ is the number of vertices and $`G^c`$ the complement. $`\mathcal S(G)`$ is the set of real symmetric matrices $`A`$ with $`a_{ij}\ne0`$ exactly when $`ij`$ is an edge, for $`i\ne j`$. $`A`$ has the Strong Arnold Property if $`X=0`$ is the only real symmetric matrix with $`AX=0`$, $`A\circ X=0`$ and $`I\circ X=0`$ ($`\circ`$ the entrywise product). $`\nu(G)`$ is the largest nullity of a positive semidefinite $`A\in\mathcal S(G)`$ with this property, $`\mathrm{mr}_\nu(G)=n-\nu(G)`$, and the degeneracy $`l(G)`$ is the largest minimum degree of a subgraph. Write $`l=l(G)`$, $`l^c=l(G^c)`$.

**Theorem 1.** For every graph $`G`$ on $`n`$ vertices: (A) if $`l+l^c\ge n-2`$, then $`\nu(G)+\nu(G^c)\ge n-2`$; (B) $`\nu(G)+\nu(G^c)\ge n-1-\min(l,l^c)`$; (C) $`3(\nu(G)+\nu(G^c))\ge2(n-1)`$ (Holden, from the theorems of Hall and Mitchell).

**Theorem 2.** Let $`G`$ be bipartite with parts $`P,Q`$ and degrees at most $`D`$ in $`Q`$. Then $`\nu(G^c)\ge n-D-1`$. Hence $`\nu(G)+\nu(G^c)\ge n-2`$ if $`D\le l(G)+1`$, and also if the degrees are constant on $`P`$ and constant on $`Q`$.

**Corollary 3.** (a) If all degrees lie in $`\{d,d+1\}`$, in particular for regular graphs, $`\nu(G)+\nu(G^c)\ge n-2`$. (b) For every graph $`\mathrm{mr}_\nu(G)+\mathrm{mr}_\nu(G^c)\le\frac43n+\frac23`$ and $`\nu(G)+\nu(G^c)\ge(2-\sqrt2)n-1`$. (c) A graph with $`\nu(G)+\nu(G^c)\lt n-2`$ has $`n\ge7`$, $`l+l^c\le n-3`$, $`l,l^c\ge2`$, $`\nu(G)\le2l-2`$ and $`\nu(G^c)\le2l^c-2`$.

## How the proof works

- **Two inequalities.** Everything rests on Theorem 4, $`\nu(G)\ge l(G)`$, and Theorem 5, $`\nu(G)\ge n-2l(G^c)-1`$ (Mitchell). With $`s=\nu(G)+\nu(G^c)`$, Theorem 4 for $`G`$ and $`G^c`$ gives $`s\ge l+l^c`$, which is (A); Theorem 5 for one graph and Theorem 4 for the other give (B); and $`s\ge2\min(l,l^c)`$ added to twice (B) gives (C). Theorem 4 follows from Hall's Corollary 3.22, $`\delta\le\nu`$ ([arXiv:2601.01211v1](https://arxiv.org/abs/2601.01211v1)), applied to an induced subgraph $`G[U]`$ with $`\delta(G[U])=l(G)`$, since $`\nu`$ is minor monotone (Colin de Verdière, cited, not read, as recalled by Hall); the note makes this one-line derivation itself, and the same derivation is in `SP10_partial_results.zip` enclosed in Holden's manuscript. Lean proves Theorem 4 directly, by the construction below.
- **A criterion for the Strong Arnold Property.** If vertices carry ranks and, for every $`j`$, no nonzero kernel vector of $`A`$ is supported on the non-neighbours of $`j`$ of rank at most that of $`j`$, then $`A`$ has the property: look at a nonzero column of a witness $`X`$ of largest rank.
- **Mitchell's bound.** Order the vertices so that each has at most $`D=l(G^c)`$ earlier non-neighbours, and choose vectors in $`\mathbb R^{2D+1}`$ one by one, orthogonal exactly to the earlier non-neighbours, avoiding finitely many proper subspaces, so that any $`D+1`$ of them are independent. Their Gram matrix has nullity at least $`n-2D-1`$ and, by the criterion, the Strong Arnold Property.
- **The bound $`\nu\ge l`$, along Hall's greedy order.** In a greedy order every vertex of a set $`U`$ with $`\delta(G[U])=l`$ has fewer than $`d=|U|-l`$ earlier non-neighbours. A one-parameter family of vectors with coordinates $`\varepsilon^{bM_u}`$ for fast-decreasing integers $`M_u`$, completed by solving a linear system, is orthogonal exactly where required; a determinant estimate with a dominant diagonal term keeps it bounded and keeps adjacent vertices non-orthogonal. A block matrix with the Laplacian of the rest of the graph extends it to all of $`G`$ with nullity at least $`l`$, and the criterion gives the Strong Arnold Property.
- **Bipartite graphs.** In $`G^c`$, order $`P`$ first and then $`Q`$ by increasing degree in $`G`$: earlier non-neighbours in $`G^c`$ are earlier neighbours in $`G`$, so the order is greedy with at most $`D`$ of them, and the extension gives $`\nu(G^c)\ge n-D-1`$.

For the $`6`$-cycle with parts $`P=\{1,3,5\}`$ and $`Q=\{2,4,6\}`$, the order $`1,3,5,2,4,6`$ of the complement has $`0,0,0,2,2,2`$ earlier non-neighbours; substituting $`n=6`$ and $`D=2`$ in Theorem 2 gives $`\nu(C_6^c)\ge3`$, and with $`\nu(C_6)\ge l(C_6)=2`$ the sum is at least $`5\ge n-2`$.

## Formal verification

Lean proves Theorems 1 and 2, Corollary 3, Theorem 4 ($`\nu\ge l`$) and Mitchell's Theorem 5, the criterion for the Strong Arnold Property, the determinant estimates, the family of vectors and the extension to all vertices, with $`\nu`$ defined as the maximum nullity of the positive semidefinite real matrices with the Strong Arnold Property. Outside Lean, cited from works read: Hall's Theorem 3.20 and Corollaries 3.21 and 3.22, Mitchell's Theorem 1, the bounds and Conjectures 1.3–1.5 of Barioli, Fallat, Gupta and Li, Holden's manuscript of 14 September 2026 with its two enclosures (the derivation of (C) in its Section 6, the degeneracy argument for (A) and the $`\mathrm{mr}_+`$ forms of (A) and Corollary 3(a), its Theorems 2.1 and 4.1), and the other meaning of $`b_\nu`$ in Barrett, Fallat, Hall and Hogben. Cited, not read, with the channel the note names: minor monotonicity of $`\nu`$ (Colin de Verdière, as recalled by Hall), $`\nu\ge\kappa`$ (Lovász, Saks and Schrijver; van der Holst), and the known classes of the conjecture listed in the note. Argued in the note: the derivation of Theorem 4 from Hall's Corollary 3.22 above; that (A), and Propositions 3.10 and 3.11 of Barioli, Fallat, Gupta and Li, hold without condition once Hall's $`\delta\le\nu`$ stands in place of their $`\delta`$-conjecture; and that the first claim of Theorem 2 also follows from Hall's Corollary 3.21. What the note adds is the class of (A) written for $`\nu`$, the construction with the Strong Arnold Property by an explicit family, the bipartite classes of Theorem 2, and the kernel-checked proofs.

[GCC for ν when l(G)+l(Gᶜ) ≥ n−2](lean/GraphComplementNu/Main.lean#L55 "GraphComplementNu.main_class") · [The bound 2(n−1)/3](lean/GraphComplementNu/Main.lean#L70 "GraphComplementNu.main_weak") · [The bound with min(l, lᶜ)](lean/GraphComplementNu/Main.lean#L61 "GraphComplementNu.main_two") · [Bipartite graphs with constant degrees on the parts](lean/GraphComplementNu/Bipartite.lean#L104 "GraphComplementNu.biregular_class")

[Guide](GUIDE.pdf) · [Research note](graph-complement-nu.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `GraphComplementNu`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
