# Leaders that control a weighted Laplacian for all positive weights

We prove, in a precise form stated by us, that a set of leader vertices controls the weighted Laplacian of a finite graph for all positive edge weights exactly when it meets every signed fort, and we give connected graphs on $`3(k+1)`$ vertices in which three leaders suffice while the zero forcing number is $`k+3`$. The problem comes from a list of open problems drawn from the research literature; we found no source that asks for this characterization, and the formulation is ours. Monshizadeh, Zhang and Camlibel characterize controllability for all symmetric matrices with a given graph and an arbitrary diagonal by zero forcing, and note that the converse does not hold in general for Laplacian-type classes. [Related setting: zero forcing and controllability of systems on graphs](https://arxiv.org/abs/1403.4868)

## Result

For a finite simple graph $`G`$ on $`V`$ and weights $`w_e\gt 0`$ on its edges, the weighted Laplacian is $`(L_wx)_v=\sum_{u\sim v}w_{uv}(x_v-x_u)`$. For $`S\subseteq V`$ let $`B_S`$ have the columns $`e_s`$, $`s\in S`$. A set $`S`$ controls all weights if $`(L_w,B_S)`$ is controllable, that is $`[B_S,L_wB_S,\dots,L_w^{n-1}B_S]`$ has rank $`n`$, for all positive weights $`w`$. A signed fort is a nonzero $`\sigma\in\{0,+,-\}^V`$ in which every vertex with $`\sigma_v=0`$ either has only zero neighbours or has a neighbour of each sign.

**Theorem 1.** For every graph $`G`$ and every set $`S`$ of its vertices, $`S`$ controls all weights if and only if every signed fort $`\sigma`$ of $`G`$ has a vertex $`s\in S`$ with $`\sigma_s\ne0`$.

No connectedness is assumed and $`S`$ may be empty. Every zero forcing set controls all weights; in a forest the sets that control all weights are exactly the zero forcing sets. Moreover $`S`$ controls all weights exactly when $`(A,B_S)`$ is controllable for every symmetric $`A`$ with negative entries on the edges, zeros at the other off-diagonal places and an arbitrary diagonal.

**Theorem 3.** Let $`H_k`$ have the vertices $`\{0,\dots,k\}\times\{0,1,2\}`$, with $`(i,c)\sim(j,c')`$ when $`|i-j|\le1`$ and $`c\ne c'`$. Every layer is a triangle, and consecutive layers are joined by a complete bipartite graph without a perfect matching. For every $`k\ge1`$, $`H_k`$ is connected, the least number of vertices that control all weights is $`3`$, and the zero forcing number is $`k+3`$.

## How the proof works

- **Eigenvector test.** For symmetric $`A`$, $`(A,B)`$ is controllable exactly when no eigenvector of $`A`$ vanishes on the leaders.
- **Sufficiency.** If $`L_wx=\mu x`$ and $`x_v=0`$, then $`0=(L_wx)_v`$ is a combination of the neighbouring $`x_u`$ with negative coefficients. So these are all zero or have both signs, and the signs of an eigenvector form a signed fort.
- **Necessity.** Given a signed fort $`\sigma`$, weights are built so that some eigenvector has exactly its zero pattern. Unit flows go across edges between opposite signs and split flows toward zero vertices, which balance the zero vertices. A small-eigenvalue solution of $`E+Ly=\mu y`$ for the Laplacian $`L`$ of the same-sign edges, with $`y\gt 0`$ where needed, then gives the eigenvector $`x=\sigma y`$.
- **The layer graphs.** A signed fort that vanishes on layer $`0`$ vanishes layer by layer: at $`(i,c)`$ the two vertices $`(i+1,c')`$, $`c'\ne c`$, are both zero or of opposite signs, and three signs cannot be pairwise opposite. Two leaders never suffice, because every vertex has at least three neighbours. A zero forcing set meets every layer and, by its first force, contains three vertices of one layer or two of each of two adjacent layers, which gives $`k+3`$. Layer $`0`$ together with one vertex of each further layer attains this.

For example, in the path $`1-2-3-4`$ the signs $`(+,0,-,-)`$ form a signed fort that vanishes at vertex $`2`$, so vertex $`2`$ alone does not control all weights. In $`H_2`$ the three vertices of layer $`0`$ control all weights, while every zero forcing set has at least $`5`$ vertices.

## Formal verification

Lean proves Theorems 1 and 3, the two propositions (zero forcing, forests, the one-sign class, and the path and crown examples) and all lemmas. Theorem 1 is stated for every finite type of vertices and every simple graph. The remarks of the note cite the literature. Sufficiency in Theorem 1 is essentially in Goldberg and Berman, who adapt zero forcing to sign patterns, and in Mousavi, Haeri and Mesbahi. From their results it follows at once, as the note observes, that the three vertices of layer $`0`$ control all weights of $`H_k`$. Goldberg and Berman also prove that for trees the signed and the classical zero forcing number agree (their Theorem 7.1), from which the note obtains the agreement of Proposition 2(b) for trees; they also give the octahedron numbers $`3`$ and $`4`$, and an unbounded difference for hypercubes. The zero forcing direction is due to Monshizadeh, Zhang and Camlibel. A search dated 24 November 2026 did not find necessity for symmetric weighted Laplacians, nor graphs with a bounded number of leaders and unbounded zero forcing number.

[Leaders control all weights iff they meet all signed forts](lean/LaplacianSignedForts/Necessity.lean#L284 "LaplacianSignedForts.main") · [Three leaders against zero forcing number k + 3](lean/LaplacianSignedForts/Layers.lean#L267 "LaplacianSignedForts.gap_main") · [The one-sign matrix class](lean/LaplacianSignedForts/Extras.lean#L24 "LaplacianSignedForts.controlsAllWeights_iff_oneSign") · [Weights for a given signed fort](lean/LaplacianSignedForts/Necessity.lean#L234 "LaplacianSignedForts.exists_weights_of_isSignedFort")

[Guide](GUIDE.pdf) · [Research note](laplacian-signed-forts.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `LaplacianSignedForts`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
