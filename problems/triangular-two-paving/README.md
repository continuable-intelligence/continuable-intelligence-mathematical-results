# Two-paving of triangular matrices with zero diagonal: no matrix has parameter one

Our theorem answers the attainment question in item 3 of Remark 1.4.6 of Weiss and Zarikian exactly as they posed it: there are no $`n`$ and no nonzero strictly triangular complex matrix $`A`$ of order $`n`$ with two-paving parameter $`\beta_2(A)=1`$, because for every such matrix the indices split into two sets on which both principal submatrices have smaller operator norm than $`A`$. Weiss and Zarikian ask "Is $`\lim_{n\to\infty}\beta_2(M^0_n(\mathbb C)_\triangle)=1`$? … In that case, is there an $`n\in\mathbb N`$ and $`A\in M^0_n(\mathbb C)_\triangle`$ such that $`\beta_2(A)=1`$?" [Source paper, Remark 1.4.6](https://doi.org/10.7153/oam-04-17), where $`M^0_n(\mathbb C)_\triangle`$ is the set of strictly upper-triangular matrices. The answer to the second sentence is no whatever the answer to the first, and this theorem concerns the second sentence only. In addition, for every order the parameters are bounded by a constant below one. The second sentence was not found answered in the sources read (search of 24 November 2026); the sequel of Schmidt, Weiss and Zarikian (2011) was not read.

## Result

Matrices are complex, of order $`n`$, with operator norms on Euclidean spaces. For a set $`S`$ of indices, $`A_S`$ is the principal submatrix with rows and columns in $`S`$, and $`S^c`$ is the complement. For $`A\ne0`$,

```math
\beta_2(A)=\min_S\frac{\max(\|A_S\|,\|A_{S^c}\|)}{\|A\|},
```

the minimum over all sets $`S`$ of indices. This is the parameter of Weiss and Zarikian for partitions into two blocks. A matrix is of the class if it is strictly upper triangular or strictly lower triangular.

**Theorem.** (a) For every nonzero matrix $`A`$ of the class there is a set $`S`$ of indices with $`\|A_S\|\lt \|A\|`$ and $`\|A_{S^c}\|\lt \|A\|`$. (b) There are no $`n`$ and nonzero matrix $`A`$ of the class of order $`n`$ with $`\beta_2(A)=1`$. (c) For every $`n`$ there is $`c_n\lt 1`$ with $`\beta_2(A)\le c_n`$ for all nonzero matrices $`A`$ of the class of order $`n`$.

The constant $`c_n`$ in (c) is not explicit. A zero diagonal alone is not enough: the cyclic shift of order three, with ones at the places $`(2,1)`$, $`(3,2)`$, $`(1,3)`$, has $`\beta_2=1`$, since any two-set partition puts two of its three indices together and the compression to them contains an entry one. More generally, (a) holds whenever the indices carry a height $`h`$ with $`h(j)\lt h(i)`$ for every nonzero entry $`A_{ij}`$.

## How the proof works

- **Where the norm is attained.** If $`\|A_S\|=\|A\|`$, then some unit vector $`x`$ supported in $`S`$ has $`Ax`$ supported in $`S`$ and $`\|Ax\|=\|A\|`$, and then $`A^*Ax=\|A\|^2x`$. So it suffices to find $`S`$ such that no nonzero $`x`$ in the top eigenspace $`V`$ of $`A^*A`$ has $`x`$ and $`Ax`$ both supported in $`S`$, or both in $`S^c`$.
- **A colouring theorem for subspaces.** Over any field with $`2\ne0`$: if $`A`$ is strictly lower triangular and $`V`$ is a subspace on which $`Ax=0`$ forces $`x=0`$, then such a set $`S`$ exists. The top eigenspace satisfies this, because $`Ax=0`$ there gives $`\|A\|^2x=0`$.
- **Pivots.** Reduce $`V`$ to echelon form with pivots $`p(1)\lt \dots\lt p(m)`$. The vectors $`Ay_i`$ of the echelon basis are independent, so some rows $`\rho(1),\dots,\rho(m)`$ give a matrix $`G`$ with $`\det G\ne0`$, and triangularity forces $`G_{ri}=0`$ whenever $`\rho(r)\le p(i)`$.
- **A mean over signs.** For signs $`\varepsilon_i=\pm1`$, the average over all $`2^n`$ sign vectors of $`\prod_i\varepsilon_{p(i)}\det\bigl(G_{ri}(\varepsilon_{p(i)}-\varepsilon_{\rho(r)})\bigr)`$ equals $`\det G\ne0`$, because each product $`\prod_i(1-\varepsilon_{p(i)}\varepsilon_{\tau(i)})`$ with $`\tau(i)\gt p(i)`$ averages to one. So some sign vector gives a nonzero determinant; put $`S=\{i:\varepsilon_i=1\}`$.
- **Why the colouring works.** If $`x\in V`$ and $`Ax`$ are both supported in $`S`$ (or both in $`S^c`$), the coefficients $`c_i=x_{p(i)}`$ solve the system with that nonzero determinant, so $`x=0`$.
- **The bound below one.** The class of order $`n`$ and norm one is compact, $`\beta_2`$ is continuous there as a minimum of finitely many continuous functions and below one by (a), so it has a maximum $`c_n\lt 1`$; $`\beta_2`$ is unchanged by scaling.

For the strictly lower-triangular shift of order three, with $`A_{21}=A_{32}=1`$ (an example chosen here), the top eigenspace of $`A^*A=\mathrm{diag}(1,1,0)`$ is spanned by $`e_1,e_2`$, the pivots are $`1,2`$, the rows $`2,3`$ give $`G=1`$, and the determinant $`(\varepsilon_1-\varepsilon_2)(\varepsilon_2-\varepsilon_3)`$ is nonzero for $`\varepsilon=(1,-1,1)`$. Then $`S=\{1,3\}`$, and both compressions are zero, so $`\beta_2(A)=0`$.

## Formal verification

Lean proves the theorem in all three parts, with the colouring theorem over every field with $`2\ne0`$, the mean over signs, the sign lemma, the echelon and row lemmas, the lemma on where the norm is attained, the cyclic shift with $`\beta_2=1`$, the version with a height function, and the basic properties of $`\beta_2`$; indices start from zero in Lean. The quotation of Weiss and Zarikian, their values of $`\beta_2`$ for orders three and four, and the equivalence of paving for all and for triangular matrices of Casazza and Tremain and of Paulsen and Raghupathi are quoted from these papers and are not formalized.

[No nonzero triangular matrix has parameter one](lean/TriangularPaving/Main.lean#L251 "TriangularPaving.main") · [A paving that lowers both norms](lean/TriangularPaving/Main.lean#L162 "TriangularPaving.exists_paving") · [The colouring theorem for subspaces](lean/TriangularPaving/Coloring.lean#L109 "TriangularPaving.exists_coloring") · [The cyclic shift has parameter one](lean/TriangularPaving/Sanity.lean#L220 "TriangularPaving.beta₂_cyclicShift")

[Guide](GUIDE.pdf) · [Research note](triangular-two-paving.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TriangularPaving`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
