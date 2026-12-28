# The least depolarising robustness of block-diagonal pairs of orthonormal bases

We settle the case of block-diagonal pairs of the conjecture of Designolle, Farkas and Kaniewski on the most incompatible pairs of rank-one projective measurements: in every dimension $`d`$, every pair of orthonormal bases of $`\mathbb C^d`$ whose overlap matrix becomes block diagonal with blocks of size at most three after a permutation of the rows and one of the columns has incompatibility depolarising robustness at least $`\eta_d=\tfrac12\bigl(1+\tfrac{\sqrt2}{d+\sqrt2}\bigr)`$, and for $`d\ge2`$ the pair qMUB belongs to this class and has exactly this robustness. The problem comes from a list of open problems drawn from the research literature. Designolle, Farkas and Kaniewski compute $`\eta_d`$ for the pair qMUB, a pair of qubit mutually unbiased bases on a plane completed by a common basis of its complement, find it numerically to be the most incompatible of their constructions that split the space into orthogonal subspaces, and conjecture that "this pair is among the most incompatible pairs of rank-one projective measurements under $`\eta^{\mathrm d}`$ for all dimensions" [Source paper, Section IV.C.2](https://arxiv.org/abs/1906.00448v5). For $`d\ge4`$ the pairs outside the class are not covered by this theorem.

## Result

For orthonormal bases $`a=(a_i)`$, $`b=(b_j)`$ of $`\mathbb C^d`$ let $`A_i=|a_i\rangle\langle a_i|`$, $`B_j=|b_j\rangle\langle b_j|`$ and $`u_{ij}=\langle a_i,b_j\rangle`$. Two families of matrices are jointly measurable if they are the marginals $`\sum_jG_{ij}`$, $`\sum_iG_{ij}`$ of positive semidefinite matrices $`G_{ij}`$. The robustness $`\eta^{\mathrm d}_{a,b}`$ is the supremum of the $`\eta\in[0,1]`$ for which the families $`\eta A_i+\frac{1-\eta}d\mathbf 1`$ and $`\eta B_j+\frac{1-\eta}d\mathbf 1`$ are jointly measurable. The pair belongs to the class $`\mathcal B(d)`$ if there are permutations $`\sigma,\tau`$ and a nondecreasing labelling $`\ell`$ of $`\{1,\dots,d\}`$, taking each value at most three times, with $`\langle a_{\sigma(i)},b_{\tau(j)}\rangle=0`$ whenever $`\ell(i)\ne\ell(j)`$. For $`d\ge2`$ it is a pair qMUB if

```math
(u_{ij})=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}\oplus\mathbf 1_{d-2}.
```

**Theorem.** (a) For every $`d`$ and every pair $`(a,b)\in\mathcal B(d)`$ the pair depolarised with $`\eta=\eta_d`$ is jointly measurable, and $`\eta^{\mathrm d}_{a,b}\ge\eta_d`$. (b) For every $`d\ge2`$ every pair qMUB of $`\mathbb C^d`$ belongs to $`\mathcal B(d)`$, and $`\eta^{\mathrm d}_{a,b}=\eta_d`$ for it. (c) For every $`d\ge2`$, $`\eta_d`$ is the least element of the set of the numbers $`\eta^{\mathrm d}_{a,b}`$ with $`(a,b)\in\mathcal B(d)`$.

For $`d\le3`$ every pair of orthonormal bases lies in $`\mathcal B(d)`$, so the case $`d=3`$ of the theorem is the theorem on all pairs of bases of $`\mathbb C^3`$, proved separately in this collection, which this proof uses. The class also contains every pair $`(a,a)`$, whose robustness is $`1\gt \eta_d`$.

## How the proof works

- **Corrections.** The cells $`C_{ij}=A_i+B_j+\sqrt2\{A_i,B_j\}`$ have row sums $`(d+2\sqrt2)A_i+\mathbf 1`$ and column sums $`(d+2\sqrt2)B_j+\mathbf 1`$. The depolarised pair is jointly measurable at $`\eta_d`$ if and only if there are Hermitian $`N_{ij}`$ with zero row and column sums such that every form $`x^*(C_{ij}+N_{ij})x`$ is nonnegative. The value $`\eta_d`$ does not occur in this condition; $`d`$ enters only as the size of the matrices.
- **Small blocks.** Every pair of bases of $`\mathbb C^m`$ with $`m\le3`$ has a correction: $`N=0`$ for $`m=1`$; for $`m=2`$, with $`y=|u_{11}|`$, the correction $`N_{pq}=(-1)^{p+q}\tau\mathbf 1`$ with $`\tau=(1-y)(\sqrt2y-1)`$, checked by a two-variable determinant; for $`m=3`$ the theorem on all pairs of bases of $`\mathbb C^3`$.
- **Direct sums.** A block of at most three indices with zero overlaps to the rest of its columns gives a pair of bases of $`\mathbb C^m`$; its correction, conjugated by the matrix of the vectors $`a_i`$ of the block, is a correction of the cells of the block in $`\mathbb C^d`$. The blocks do not interact, since the cells between different blocks have $`u_{ij}=0`$ and form $`|\alpha_i|^2+|\beta_j|^2`$.
- **Upper bound.** For a pair qMUB, $`A_k=B_k`$ for $`k\ge3`$ and $`P=A_1+A_2=B_1+B_2`$. With $`\lambda=1+1/\sqrt2`$, $`X_i=\frac\lambda2P-A_i`$ $`(i\le2)`$, $`X_k=(1-\frac\lambda2)P`$ $`(k\ge3)`$ and the same $`Y_j`$ for $`b`$, all $`X_i+Y_j`$ are positive semidefinite, and weak duality gives $`\eta\bigl((d-2)(2-\sqrt2)+2\bigr)\le\frac12\bigl(2\sqrt2+(d-2)(2-\sqrt2)\bigr)`$, that is, $`\eta\le\eta_d`$.

**An example in $`\mathbb C^4`$.** Substituting into these formulas: let $`a`$ be the standard basis and $`(u_{ij})=\begin{pmatrix}3/5&-4/5\\4/5&3/5\end{pmatrix}\oplus\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}`$. The first block has $`y=\tfrac35`$, $`z=\tfrac45`$ and $`\tau=\tfrac2{25}(3\sqrt2-5)\lt 0`$; the first of its four conditions holds with equality, and the smallest of the other three is $`2+\sqrt2-(1+\sqrt2)(y+z)=\tfrac15(3-2\sqrt2)\gt 0`$. The second block has $`y=1/\sqrt2`$, so $`\tau=0`$. So the pair is jointly measurable at $`\eta_4=\tfrac{3+\sqrt2}7`$. For the pair qMUB of $`\mathbb C^4`$ the dual point gives $`\eta(\lambda-2)+\frac{1-\eta}4\cdot2\ge0`$, that is, $`\eta\le1/(3-\sqrt2)=\eta_4`$.

## Formal verification

Lean proves the theorem in all three parts for every dimension, the facts on the class (every pair of $`\mathbb C^d`$ with $`d\le3`$ belongs to it, as does $`(a,a)`$ with robustness $`1`$; $`\eta_d\lt 1`$; a pair qMUB exists for every $`d\ge2`$), the equivalence of joint measurability at $`\eta_d`$ with the existence of a correction, the corrections of blocks of size at most three, the direct-sum construction and the upper bound for the pair qMUB. The case $`d=3`$ comes from the Lean project of the theorem on all pairs of bases of $`\mathbb C^3`$. Cited from the source and not formalised: the conjecture, the value (80) of the pair qMUB (which the theorem proves again), the theorem for $`d=2`$, and the numerical findings on direct sums. The remark on direct sums for the incompatibility monotones of Heinosaari, Kiukas and Reitzner (Proposition 1(b) of [their paper](https://arxiv.org/abs/1501.04554)) names a related mechanism for another measure.

**Shared Lean code.** This project uses 21 unchanged Lean files from the [dimension-three study](../qubit-mub-incompatibility/). Its joint-measurability theorem for every pair of bases in dimension three supplies the three-dimensional blocks. Combining blocks of size at most three gives the robustness bound here, sharp for this class in every dimension at least two.

[Block-diagonal pairs and the pair qMUB in every dimension](lean/QubitMubBlocks/Main.lean#L189 "QubitMubBlocks.main") · [Joint measurability at the conjectured value is a correction](lean/QubitMubBlocks/Correction.lean#L68 "QubitMubBlocks.hasCorrection_iff") · [Corrections of blocks of size two](lean/QubitMubBlocks/Correction.lean#L130 "QubitMubBlocks.hasCorrection_two") · [Upper bound for the pair qMUB](lean/QubitMubBlocks/Main.lean#L163 "QubitMubBlocks.le_of_jointlyMeasurable_isQMUB")

[Guide](GUIDE.pdf) · [Research note](qubit-mub-blocks.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `QubitMubBlocks`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
