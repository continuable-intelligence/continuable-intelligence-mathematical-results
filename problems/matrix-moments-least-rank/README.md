# The least total rank of a representing matrix measure on two crossing lines

We prove a precise form, stated by us, of the least-rank question for matrix-valued moments on the curve $`xy=0`$: for $`q\times q`$ moments of degree $`2k`$ whose moment matrix $`M`$ is positive semidefinite and recursive along both axes, which are exactly the data with a finitely atomic representing measure, the least sum of the ranks of the masses is $`\mathrm{rank}\,M+e`$, where the excess $`e`$ is an explicit combination of kernel dimensions of two pairs of block Hankel matrices and of ranks of the moment form between these kernels. The problem comes from a list of open problems drawn from the research literature. Zalar and Zobovič state the aim "to apply the resulting theory to bivariate matricial truncated moment problems on suitable algebraic curves, thereby extending results known in the scalar setting" [Related setting, Section 1](https://arxiv.org/abs/2608.28227v1); no sentence asking for the least total rank on $`xy=0`$ was read, and the statement is ours. It extends the positive definite case, proved in the result of this collection on the matrix moment problem on two crossing lines, to every solvable moment matrix.

## Result

The data are complex $`q\times q`$ matrices $`S_0`$, $`a_j`$, $`b_j`$, $`1\le j\le 2k`$, with the moment matrix $`M`$ in the block rows and columns $`1,x,\dots,x^k,y,\dots,y^k`$ ($`S_0`$ at $`(1,1)`$, $`a_{i+j}`$ at $`(x^i,x^j)`$, $`b_{i+j}`$ at $`(y^i,y^j)`$, zero at $`(x^i,y^j)`$ for $`i,j\ge1`$). A representation places positive semidefinite masses $`A_l`$ at real points $`(t_l,0)`$ and $`B_l`$ at $`(0,r_l)`$ with total mass $`S_0`$ and moments $`a_j=\sum t_l^jA_l`$, $`b_j=\sum r_l^jB_l`$; its total rank is $`\sum\mathrm{rank}\,A_l+\sum\mathrm{rank}\,B_l`$.

Put $`\mathcal A=(a_{i+j+1})_{0\le i,j\lt k}`$, $`\mathcal P=(a_{i+j+2})_{0\le i,j\lt k}`$, and $`\mathcal B`$, $`\mathcal Q`$ the same with $`b`$; $`N_x=\ker\mathcal A`$, $`L_x=N_x\cap\ker\mathcal P`$, $`N_y=\ker\mathcal B`$, $`L_y=N_y\cap\ker\mathcal Q`$. For $`g\in\mathbb C^{kq}`$ let $`g(x)=\sum_{i\lt k}g_ix^i`$ and $`g(y)`$ likewise. For subspaces $`U,U'`$ let $`\rho(U,U')`$ be the rank of the form $`(g,g')\mapsto g(x)^*Mg'(y)`$ on $`U\times U'`$. Let $`n_x`$ be $`\dim N_x`$ minus the dimension of the $`g\in N_x`$ for which $`g(x)+w\in\ker M`$ for some polynomial $`w`$ in $`y`$ without constant term, $`n_y`$ likewise, and $`r=\mathrm{rank}\,M-\mathrm{rank}\,\mathcal P-\mathrm{rank}\,\mathcal Q`$. Then

```math
e=\max\bigl\{0,\ n_x+n_y+\rho(L_x,L_y)-\rho(N_x,L_y)-\rho(L_x,N_y)-r\bigr\}.
```

**Theorem 1.** For all $`q`$ and $`k`$: if $`M`$ is positive semidefinite and recursive along both axes, the least total rank of a representation is $`\mathrm{rank}\,M+e`$, and it is attained.

**Proposition 2.** A representation exists if and only if $`M`$ is positive semidefinite and recursive along both axes.

**Corollary 3.** If $`M`$ is positive definite, the least total rank is $`(2k+1)q+\max\{0,\dim\ker\mathcal A+\dim\ker\mathcal B-q\}`$.

**Proposition 4.** For $`q=2`$, $`k=1`$, $`S_0=\bigl(\begin{smallmatrix}5&3\\3&3\end{smallmatrix}\bigr)`$, $`a_1=b_1=0`$, $`a_2=\bigl(\begin{smallmatrix}2&0\\0&0\end{smallmatrix}\bigr)`$, $`b_2=\bigl(\begin{smallmatrix}2&2\\2&2\end{smallmatrix}\bigr)`$, the matrix $`M`$ has rank $`4`$, $`e=0`$, and the least total rank is $`4`$; a measure of total rank $`4`$ has the masses $`e_1e_1^*`$ at $`x=\pm1`$ and $`\tfrac32ff^*`$ at $`y=\pm\sqrt{2/3}`$, $`f=e_1+e_2`$.

## How the proof works

- **A Gram picture.** Write $`M`$ as the Gram matrix of vectors $`c_p`$ (row $`1`$), $`X_{i,p}`$ ($`x^i`$), $`Y_{i,p}`$ ($`y^i`$), and let $`R`$ be the orthogonal complement of the span of all $`X`$ and $`Y`$. Then $`\dim R=r`$. The rests in $`R`$ of $`\sum_pg_{0,p}c_p`$ for $`g`$ in $`N_x`$, $`L_x`$, $`N_y`$, $`L_y`$ give four subspaces $`N'_x\supseteq L'_x`$, $`N'_y\supseteq L'_y`$ of $`R`$, and $`n_x`$, $`n_y`$ and the three numbers $`\rho`$ are their dimensions and the ranks of the inner product between them.
- **Two flags in one space.** For subspaces $`L_1\le N_1`$, $`L_2\le N_2`$ of an inner product space $`V`$, with $`e`$ written through them: (a) orthogonal subspaces $`K\perp W`$ with $`K\cap N_1\le L_1`$ and $`W\cap N_2\le L_2`$ satisfy $`\dim K+\dim W+e\le\dim V`$, and (b) some pair attains this bound; (c) hence there are $`S,T`$ with $`S^*S+T^*T=1`$, such that $`Sx=0`$ with $`x\in N_1`$ implies $`x\in L_1`$ and $`Tx=0`$ with $`x\in N_2`$ implies $`x\in L_2`$, and $`\mathrm{rank}\,S+\mathrm{rank}\,T\le\dim V+e`$.
- **Upper bound.** Split the rests of the $`c_p`$ between the axes by $`S`$ and $`T`$. The condition on $`S`$, together with recursiveness of $`M`$, makes the split data on the $`x`$-axis recursive, and the one-axis problem with ranks gives total rank $`\mathrm{rank}\,\mathcal P+\mathrm{rank}\,S`$; the same with $`T`$ on the $`y`$-axis. The sum is at most $`\mathrm{rank}\,\mathcal P+\mathrm{rank}\,\mathcal Q+r+e=\mathrm{rank}\,M+e`$.
- **Lower bound.** For a representation, $`M=H_A+H_B`$ with the moment matrices of the masses on the two axes. In the column space of $`M`$ the images of $`\ker H_A`$ and $`\ker H_B`$ are orthogonal, and $`\mathrm{rank}\,H_A=\mathrm{rank}\,M-\dim K_A`$, likewise for $`B`$. The part of $`K_A`$ in $`R`$ meets $`N'_x`$ only in $`L'_x`$, because the moment matrix of a measure on one line is recursive; part (a) of the flag lemma gives $`\mathrm{rank}\,H_A+\mathrm{rank}\,H_B\ge\mathrm{rank}\,M+e`$.

In Proposition 4 the moment matrix is singular. Substituting into the definitions: $`N_x=N_y=\mathbb C^2`$, $`L_x=\mathrm{span}\,e_2`$, $`L_y=\mathrm{span}(e_1-e_2)`$, $`r=4-1-1=2`$; for $`k=1`$ one has $`g(x)=g_0`$, the first block row of $`M(g_0+w)`$ is $`S_0g_0`$, which vanishes only for $`g_0=0`$, so $`n_x=n_y=2`$; and the form is $`g_0^*S_0g'_0`$, so $`\rho(L_x,L_y)=0`$ and $`\rho(N_x,L_y)=\rho(L_x,N_y)=1`$; hence $`e=\max\{0,2+2+0-1-1-2\}=0`$.

## Formal verification

Lean proves Theorem 1 for all $`q`$ and $`k`$, including zero, with the excess defined literally as above through kernels of the block Hankel matrices, the moment form and the subspaces of the definition of $`n_x`$, $`n_y`$ (truncated subtraction agrees with integer subtraction except in the outer maximum with zero). It proves the flag lemma, the identification of the numbers in the Gram picture, both bounds, Proposition 2, Corollary 3 and Proposition 4. The linked main theorem and singular-value theorem are existential statements; the explicit masses in Proposition 4 are constructed in the proof of `exists_four`, not carried as data by those types. The definitions of the moment matrix, of recursiveness and of the total rank, and parts of the one-axis construction, the subspace lemmas and the rank inequalities, are copied and adapted from the Lean project of the result on the matrix moment problem on two crossing lines. Cited from the literature, outside Lean: the scalar case $`q=1`$, where the total rank is the number of atoms, treated by Curto and Fialkow (Theorem 3.1) and by Bhardwaj and Zalar (Remark 6.3); and the existence criterion and the least total rank for positive definite moment matrices from the earlier result on two crossing lines, proved in its own Lean project. Cited, not read: Theorem 2.7.6 of Bakonyi and Woerdeman, as quoted by Zalar and Zobovič (Theorem 2.12). Reading of the source: the quoted aim of Zalar and Zobovič, and that no sentence read asks for the least total rank on $`xy=0`$; the search of 24 November 2026, in which no result on the least total rank for $`q\ge2`$ was found and the paper of Kimsey and Trachana was not accessible. Argued in the note: the comparison of Theorem 1 for $`q=1`$ with the scalar results, not made in Lean, and the specialization of Theorem 1 to positive definite $`M`$ ($`L_x=L_y=0`$, $`r=q`$), which gives Corollary 3.

[Least total rank for every solvable moment matrix](lean/CrossRank/Main.lean#L10 "CrossRank.main") · [Existence criterion](lean/CrossRank/Solvable.lean#L84 "CrossRank.represented_iff") · [The positive definite case](lean/CrossRank/Sanity.lean#L87 "CrossRank.least_of_posDef") · [A singular example with least total rank four](lean/CrossRank/Sanity.lean#L279 "CrossRank.least_singular") · [Explicit rank-four witness measure](lean/CrossRank/Sanity.lean#L168 "CrossRank.exists_four")

[Guide](GUIDE.pdf) · [Research note](matrix-moments-least-rank.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CrossRank`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
