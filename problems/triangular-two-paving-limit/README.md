# The two-paving supremum for nonzero strictly upper triangular complex matrices tends to one

Our theorem answers the first question of item 3 of Remark 1.4.6 of Weiss and Zarikian exactly as they posed it: the suprema of the two-paving parameter $`\beta_2`$ over the nonzero strictly upper triangular complex matrices of order $`n`$ tend to one. Weiss and Zarikian ask "Is $`\lim_{n\to\infty}\beta_2(\mathbb M^0_n(\mathbb C)_\triangle)=1`$? Table 1.4.3 suggests an affirmative answer. In that case, is there an $`n\in\mathbb N`$ and $`A\in\mathbb M^0_n(\mathbb C)_\triangle`$ such that $`\beta_2(A)=1`$?" [Source paper, Remark 1.4.6](https://doi.org/10.7153/oam-04-17), where $`\mathbb M^0_n(\mathbb C)_\triangle`$ is the set of strictly upper triangular matrices. The answer to the first sentence is yes; the second sentence, attainment, is answered (no) by the companion result *Two-paving of triangular matrices with zero diagonal: no matrix has parameter one*. The matrices are built from three copies of a unitary matrix whose proper square submatrices are all nearly singular; such unitary matrices exist by Haar measure, and neither explicit matrices nor a rate are given. The first question was not found answered in the sources read (search of 24 November 2026); the sequel of Schmidt, Weiss and Zarikian (2011) was not read.

## Result

Matrices are complex, with operator norms on Euclidean spaces. For a set $`S`$ of indices, $`A_S`$ is the principal submatrix with rows and columns in $`S`$, and $`S^c`$ is the complement. For $`A\ne0`$ of order $`n`$,

```math
\beta_2(A)=\min_S\frac{\max(\|A_S\|,\|A_{S^c}\|)}{\|A\|},
```

the minimum over all sets $`S`$ of indices, so $`0\le\beta_2(A)\le1`$. This is the parameter of Weiss and Zarikian for partitions into two blocks; their blocks are nonempty, and the empty block allowed here only adds the value one to the minimum. Let $`s_n`$ be the supremum of $`\beta_2(A)`$ over the nonzero strictly upper triangular matrices of order $`n`$, and $`s_n=0`$ for $`n\le1`$.

**Theorem 1.** $`\lim_{n\to\infty}s_n=1`$.

For a unitary $`u`$ of order $`m`$, sets $`P,R\subseteq\{1,\dots,m\}`$ and $`\delta\gt 0`$, the block $`u[R,P]`$ is *$`\delta`$-good* if $`\|(ux)_R\|\ge\delta\|x\|`$ for every $`x`$ supported in $`P`$; here $`x_R`$ keeps the entries of $`x`$ in $`R`$.

**Theorem 2.** Let $`0\lt \delta\le1`$. For every sufficiently large $`m`$ there is a unitary $`u`$ of order $`m`$ such that $`u[R,P]`$ is not $`\delta`$-good for any $`P,R`$ with the same number $`k`$ of elements, $`1\le k\le m-1`$.

Weiss and Zarikian give $`s_3=2/(1+\sqrt5)`$ and $`s_4=1/\sqrt2`$ (Propositions 4.2.1, 4.2.2) and intervals with upper end $`1`$ for $`n=5,\dots,11`$ (Table 1.4.3). The proof gives $`\sqrt{1-\delta^2}\le s_n\le1`$ for all $`n\ge6m`$, with $`m`$ from Theorem 2.

## How the proof works

- **Three blocks.** Place a unitary $`u`$ of order $`m`$ three times in a matrix $`A`$ of order $`n\ge6m`$: block $`t`$ maps the coordinates $`x(t,\cdot)`$ to the coordinates $`y(t,\cdot)`$, with $`y(t,l)\lt x(t,p)`$ always, so $`A`$ is strictly upper triangular and $`\|A\|\le1`$. The positions are chosen so that the range of block $`0`$ meets the domains of blocks $`1`$ and $`2`$, and the range of block $`1`$ meets the domain of block $`2`$.
- **A dichotomy for each block.** If no proper square block of $`u`$ is $`\delta`$-good, then for every $`t`$ and $`S`$ either $`\max(\|A_S\|,\|A_{S^c}\|)\ge\sqrt{1-\delta^2}`$, or the domain and the range of block $`t`$ lie on opposite sides of $`S`$. A dimension count handles $`|P|+|Q|\ne m`$, and the missing goodness of $`u[Q^c,P]`$ gives a vector with $`\|(uw)_Q\|\ge\sqrt{1-\delta^2}\|w\|`$.
- **Three blocks cannot all be split.** If all three were split by $`S`$, the range of block $`0`$ in $`S`$ would force the domains of blocks $`1`$ and $`2`$ into $`S`$, the range of block $`1`$ into $`S^c`$, which meets the domain of block $`2`$. So $`\beta_2(A)\ge\sqrt{1-\delta^2}`$.
- **Unitary matrices with nearly singular blocks.** For one pair $`P,R`$, the set of unitaries with a $`\delta`$-good block has Haar measure at most $`\bigl(4n(J)e^{-\delta^2D/16}\bigr)^J`$ of the total. The bound comes from frames built by $`J`$ successive sign sums, a subgaussian count of sign vectors, a finite net of each $`J`$-dimensional space, and left invariance of Haar measure. A union bound over the pairs with $`k\le m/2`$, and a complement lemma for $`k\gt m/2`$, leave a unitary with no good block for large $`m`$.

For $`m=2`$ (our example) every proper square block is one entry, the Hadamard matrix $`\frac1{\sqrt2}\bigl(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\bigr)`$ has no $`\delta`$-good block for $`\delta\gt 1/\sqrt2`$, and the construction gives a strictly upper triangular matrix of order $`12`$ with $`\beta_2\ge1/\sqrt2`$.

## Formal verification

Lean proves Theorem 1 as stated, with $`s_n`$ the supremum of $`\beta_2`$ over the nonzero strictly upper triangular matrices of order $`n`$ and the limit along the natural numbers, and Theorem 2, the three-block construction, the dichotomy, the Haar-measure bound with the frames, nets and sign counts, the complement lemma and the union bound. The definitions of $`\beta_2`$ and the compression and their basic lemmas are adapted from the companion package on zero-diagonal Hermitian matrices. The quotation of Weiss and Zarikian, their values for $`n=3,4`$, the result of Casazza, Edidin, Kalra and Paulsen for Hermitian matrices with zero diagonal (not read; as recorded by Weiss and Zarikian, Theorem 1.3.1), and the search record lie outside Lean.

[The suprema tend to one](lean/TriangularLimit/Main.lean#L131 "TriangularLimit.main") · [Unitary matrices without good blocks](lean/TriangularLimit/Exist.lean#L139 "TriangularLimit.exists_unitary") · [A triangular matrix with parameter at least sqrt(1 - δ²)](lean/TriangularLimit/Main.lean#L92 "TriangularLimit.exists_matrix") · [Three blocks cannot all be split](lean/TriangularLimit/Blocks.lean#L312 "TriangularLimit.le_max_compress")

[Guide](GUIDE.pdf) · [Research note](triangular-two-paving-limit.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TriangularLimit`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
