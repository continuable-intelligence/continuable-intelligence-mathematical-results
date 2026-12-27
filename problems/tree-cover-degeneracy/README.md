# The tree cover number and the positive semidefinite maximum nullity of graphs of large degeneracy

We settle the case of simple graphs on $`n`$ vertices with degeneracy at least $`\lceil n/2\rceil`$, with real matrices, of the conjecture of Barioli, Fallat, Mitchell and Narayan that $`T(G)\le M_+(G)`$: for every such graph, connected or not, the tree cover number is at most the positive semidefinite maximum nullity. They write in Section 4 of their paper in the Electronic Journal of Linear Algebra 22 (2011): "So we ask the natural question as to whether there exists a graph for which $`T\gt M_+`$? At present, we know of no such graph, and as a result, we conjecture that $`M_+(G)\ge T(G)`$, for any multigraph $`G`$." [Source paper, §4](https://doi.org/10.13001/1081-3810.1424) Bozeman studies the conjecture for simple graphs and real matrices, as we do [Related setting, Bozeman, §1](https://arxiv.org/abs/1810.09728v3). For connected graphs the theorem is a consequence of Bozeman's bound $`T(G)\le\lceil n/2\rceil`$ and of Hall's Delta Theorem; the note gives its own proof of the second inequality and removes connectedness. Multigraphs that are not simple, and graphs of smaller degeneracy, are not covered.

## Result

Graphs are finite and simple, with vertex set $`V`$, $`|V|=n`$. $`\mathcal S_+(G)`$ is the set of real positive semidefinite matrices $`A`$ indexed by $`V`$ with $`a_{ij}\ne0`$ exactly when $`ij`$ is an edge, for $`i\ne j`$; the diagonal is free. $`M_+(G)`$ is the largest nullity of a matrix in $`\mathcal S_+(G)`$. A tree cover is a family of pairwise disjoint vertex sets, each inducing a tree (one vertex is a tree), that covers $`V`$, and $`T(G)`$ is the least size of a tree cover. The degeneracy $`l(G)`$ is the largest minimum degree of an induced subgraph on a nonempty vertex set; $`l(G)\ge k`$ means that some nonempty $`S`$ has every vertex with at least $`k`$ neighbours in $`S`$.

**Theorem 1.** If $`G`$ is a graph on $`n`$ vertices and $`l(G)\ge\lceil n/2\rceil`$, then $`T(G)\le M_+(G)`$.

In particular the inequality holds when the minimum degree is at least $`\lceil n/2\rceil\ge1`$. For connected $`G`$ the proof is the chain $`T(G)\le\lceil n/2\rceil\le l(G)\le M_+(G)`$; with $`\kappa`$ connected components, $`2T(G)\le n+\kappa`$, which for $`\kappa=1`$ gives $`T(G)\le\lceil n/2\rceil\le M_+(G)`$ and for $`\kappa\ge2`$ gives $`2T(G)\le n+\kappa\le n+2\kappa-2\le2M_+(G)`$.

## How the proof works

- **Removing a tree.** In a connected graph with at least two vertices take a breadth-first tree from a root $`r`$, a deepest vertex $`x`$ and its parent $`y`$. Either two children of $`y`$ are adjacent, or $`y`$ with all its children is an induced star; in both cases the removed set $`P`$ has at least two vertices, induces a tree, and leaves a connected rest (or nothing).
- **Half as many trees.** Induction gives $`2T(G)\le n+1`$ for connected $`G`$, that is $`T(G)\le\lceil n/2\rceil`$, and $`2T(G)\le n+\kappa`$ with $`\kappa`$ components.
- **Degeneracy is at most $`M_+`$.** Let $`S`$ realize $`l=l(G)`$, $`m=|S|`$, $`d=m-l`$. In a greedy order of $`G[S]`$ every vertex has fewer than $`d`$ earlier non-neighbours. Vectors $`\varphi_u(\varepsilon)\in\mathbb R^d`$ are built one by one: the last coordinates are powers $`\varepsilon^{bM_u}`$ with fast-decreasing exponents $`M_u`$, and the first ones solve a linear system that makes $`\varphi_u`$ orthogonal, up to a prescribed term $`-\varepsilon^E\eta`$, to the earlier non-neighbours. A determinant estimate with a dominant diagonal term keeps the solution bounded and shows that adjacent vertices are not orthogonal for small $`\varepsilon`$.
- **The matrix.** With $`B=I+L`$ for the Laplacian $`L`$ of the rest of the graph and $`C`$ the adjacency between $`S`$ and the rest, the block matrix with blocks $`B`$, $`\sqrt\tau C^{\mathsf T}`$, $`\sqrt\tau C`$, $`\tau CB^{-1}C^{\mathsf T}+\Phi\Phi^{\mathsf T}`$ ($`\tau=\varepsilon^E`$) has the pattern of $`G`$, Schur complement $`\Phi\Phi^{\mathsf T}\succeq0`$, and nullity at least $`m-d=l`$.
- **Components.** Adding the Laplacian of the other components block-diagonally gives $`M_+(G)\ge M_+(G[K])+\kappa-1`$, which closes the disconnected case.

On the $`4`$-cycle $`1,2,3,4`$ we have $`n=4`$ and $`l=2=\lceil4/2\rceil`$. Removing the induced edges $`\{2,3\}`$ and then $`\{1,4\}`$ gives $`T\le2`$. The order $`1,2,3,4`$ is greedy, with earlier non-neighbours $`W_3=\{1\}`$ and $`W_4=\{2\}`$; substituting $`M=(125,25,5,1)`$ in the construction gives $`\varphi_1=(1,\varepsilon^{125})`$, $`\varphi_2=(1,\varepsilon^{25})`$, $`\varphi_3=(-\varepsilon^{130},\varepsilon^5)`$, $`\varphi_4=(-\varepsilon^{26},\varepsilon)`$, and the Gram matrix $`\Phi\Phi^{\mathsf T}`$ is in $`\mathcal S_+(C_4)`$ with nullity $`2`$.

## Formal verification

Lean proves Theorem 1 for every finite simple graph, connected or not, and separately the connected statement, together with the tree removal, the cover bound $`2T(G)\le n+\kappa`$, the greedy order, the determinant estimates, the family of vectors, the bound $`l(G)\le M_+(G)`$ and the component lemma; the matrix it builds is shown in addition to have the Strong Arnold Property. Outside Lean are the remarks on the literature: Bozeman's Theorem 2.2 ($`T\le\lceil n/2\rceil`$ for connected graphs), Hall's Delta Theorem with its greedy order, Holden's derivation of $`l\le\nu`$, the conjecture of Barioli, Fallat, Gupta and Li, the bounds of Lovász, Saks and Schrijver (cited, not read) and of Mitchell, and the classes for which the inequality was known.

[T(G) ≤ M₊(G) for degeneracy at least ⌈n/2⌉](lean/TreeCoverDegeneracy/Disconnected.lean#L163 "TreeCoverDegeneracy.main_all") · [Connected graphs](lean/TreeCoverDegeneracy/Main.lean#L42 "TreeCoverDegeneracy.main") · [Degeneracy at most M₊](lean/TreeCoverDegeneracy/Main.lean#L29 "TreeCoverDegeneracy.le_maxPsdNullity_of_degeneracy") · [Covers by half as many trees](lean/TreeCoverDegeneracy/Disconnected.lean#L19 "TreeCoverDegeneracy.two_mul_treeCoverNumber_le")

[Guide](GUIDE.pdf) · [Research note](tree-cover-degeneracy.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TreeCoverDegeneracy`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
