# The matrix truncated moment problem on two crossing lines

Which lists of complex $`q\times q`$ matrix moments of degree $`2k`$ come from finitely many positive semidefinite masses on the two axes $`xy=0`$? We prove an existence criterion for every size and degree. For positive definite moment matrices we also determine the minimum total rank.

Zalar and Zobovič state the aim "to apply the resulting theory to bivariate matricial truncated moment problems on suitable algebraic curves, thereby extending results known in the scalar setting" [Related setting, Section 1](https://arxiv.org/abs/2608.28227v1). We formulate the problem for the two axes. Curto and Fialkow treat the [scalar case, Theorems 1.1 and 3.1](https://arxiv.org/abs/math/0507069v1) for $`k\ge2`$.

## Result

Let $`S_0`$, $`a_j`$, $`b_j`$ ($`1\le j\le2k`$) be complex $`q\times q`$ matrices: the total mass and the moments of $`x^j`$ and of $`y^j`$. The moment matrix $`M`$ has block rows and columns $`1,x,\dots,x^k,y,\dots,y^k`$, the block $`S_0`$ at $`(1,1)`$, $`a_{i+j}`$ at $`(x^i,x^j)`$, $`b_{i+j}`$ at $`(y^i,y^j)`$, and $`0`$ at $`(x^i,y^j)`$ for $`i,j\ge1`$. A representation is a finite family of positive semidefinite masses $`A_l`$ at points $`(t_l,0)`$ and $`B_l`$ at $`(0,r_l)`$ with

```math
\sum_l A_l+\sum_l B_l=S_0,\qquad \sum_l t_l^jA_l=a_j,\qquad \sum_l r_l^jB_l=b_j\quad(1\le j\le 2k),
```

and its total rank is $`\sum\mathrm{rank}\,A_l+\sum\mathrm{rank}\,B_l`$. A vector polynomial $`f=(u;v_1,\dots,v_k;w_1,\dots,w_k)`$ with $`v_k=0`$ has $`xf=(0;u,v_1,\dots,v_{k-1};0)`$, the $`y`$-terms vanishing because $`xy=0`$; $`M`$ is *recursive along the $`x`$-axis* if $`Mf=0`$ and $`v_k=0`$ imply $`M(xf)=0`$, and likewise along the $`y`$-axis.

**Theorem 1.** For all $`q`$ and $`k`$, a representation exists if and only if $`M`$ is positive semidefinite and recursive along both axes.

**Theorem 2.** Let $`M`$ be positive definite, $`\mathcal A=(a_{i+j+1})_{0\le i,j\lt k}`$ and $`\mathcal B=(b_{i+j+1})_{0\le i,j\lt k}`$. The least total rank of a representation is

```math
(2k+1)q+\max\{0,\ \dim\ker\mathcal A+\dim\ker\mathcal B-q\},
```

and it is attained. For $`q=k=1`$, $`S_0=2`$, $`a_1=b_1=0`$, $`a_2=b_2=1`$ the least total rank is $`4`$ while $`\mathrm{rank}\,M=3`$; for $`S_0=1`$, $`a_1=0`$, $`a_2=b_1=b_2=1`$ the matrix $`M`$ is positive semidefinite and there is no representation.

**Singular matrices.** Theorem 1 of the [companion paper](../matrix-moments-least-rank/), published in the same release on 11 December 2026, gives the attained minimum $`\mathrm{rank}\,M+e`$ for every positive semidefinite $`M`$ recursive along both axes. This covers all solvable data, including singular matrices. The excess $`e`$ is computed from block Hankel kernels and their pairings. In the companion's Proposition 4 the matrix is singular of rank four and $`e=0`$.

## How the proof works

- **One line.** If vectors $`Y_{i,p}`$ have the Gram matrix $`(H_{i+j})`$ and the shift $`Y_{i,p}\mapsto Y_{i+1,p}`$ ($`i\lt k`$) is well defined on their span, then it is symmetric there and extends to a symmetric operator $`S`$ of the whole finite-dimensional space ($`K+K^*-PK`$ with $`K=TP`$); an orthonormal eigenbasis of $`S`$ gives rank-one masses with the moments $`H_j`$.
- **Necessity.** A representation writes $`M=\sum E_l^*A_lE_l+\sum F_l^*B_lF_l`$ with the evaluations at the points, so $`M\ge0`$, and $`Mf=0`$ kills every mass on its evaluations, which survive multiplication by $`x`$.
- **Splitting the mass.** Write $`M=N^*N`$ with columns $`c_p`$, $`X_{i,p}`$, $`Z_{i,p}`$; the spans $`E_x`$ of the $`X`$ and $`E_y`$ of the $`Z`$ are orthogonal. Split $`c_p=\alpha_p+\beta_p+\rho_p`$ into parts in $`E_x`$, in $`E_y`$ and orthogonal to both. Giving the $`x`$-axis the vectors $`\alpha_p+\rho_p/\sqrt2`$ and the $`y`$-axis $`\beta_p+\rho_p/\sqrt2`$, recursiveness makes each shift well defined, and the one-line step gives the masses; the two total masses add up to $`S_0`$. This follows the idea of the second proof of Bhardwaj and Zalar for $`q=1`$, which splits the Schur complement into two Hankel matrices.
- **The least rank, upper bound.** Instead of $`1/\sqrt2`$, split the orthogonal part $`\rho`$ by operators $`S,T`$ with $`S^*S+T^*T=1`$ that are injective on the subspaces coming from $`\ker\mathcal A`$ and $`\ker\mathcal B`$ and have $`\mathrm{rank}\,S+\mathrm{rank}\,T\le\max\{q,\dim\ker\mathcal A+\dim\ker\mathcal B\}`$; two subspaces of equal dimension have a common complement, which builds them.
- **The least rank, lower bound.** The moment matrix $`H`$ of the masses on the $`x`$-axis is injective on a space of dimension $`kq+\dim\ker\mathcal A`$, since the moments containing $`x`$ do not depend on the representation and the block Hankel matrix $`(a_{i+j})_{1\le i,j\le k}`$ is positive definite. With the same on the $`y`$-axis and $`\mathrm{rank}\,M=(2k+1)q`$ this gives the formula.

## Formal verification

Lean proves both theorems for all sizes $`q`$ and degrees $`2k`$, including zero, with the moment matrix, the representations and the recursiveness defined literally as above (positive semidefinite complex masses at real points of the axes, points not necessarily distinct, the least total rank stated with `IsLeast`). It proves every lemma and proposition of the note and the two examples. Outside Lean are the remarks: the quoted aim of Zalar and Zobovič; the solution for $`q=1`$, $`k\ge2`$ by Curto and Fialkow and the second proof of Bhardwaj and Zalar, whose splitting the proof follows; the one-line matrix problem of Bakonyi and Woerdeman (cited, not read; as quoted by Zalar and Zobovič, Theorem 2.12); the note's argument that for $`q=1`$ Theorem 2 gives $`2k+1`$ or $`2k+2`$ atoms, the latter exactly when both Hankel matrices are singular, which by our reading is Remark 6.3 of Bhardwaj and Zalar; and the record that no criterion for general $`q`$ on $`xy=0`$ was found in a search of 24 November 2026.

For the singular case see the separate [CrossRank.Statement](../matrix-moments-least-rank/lean/CrossRank/Statement.lean) and [CrossRank.main](../matrix-moments-least-rank/lean/CrossRank/Main.lean). Theorem 2 here assumes positive definiteness.

[Existence criterion on the two axes](lean/CrossMoments/Main.lean#L382 "CrossMoments.main") · [Least total rank for a positive definite moment matrix](lean/CrossMoments/RankMain.lean#L10 "CrossMoments.main_rank") · [The example with least total rank four](lean/CrossMoments/Sanity.lean#L69 "CrossMoments.least_four") · [The example without a representation](lean/CrossMoments/Sanity.lean#L142 "CrossMoments.not_represented")

[Guide](GUIDE.pdf) · [Research note](matrix-moments-crossed-lines.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CrossMoments`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
