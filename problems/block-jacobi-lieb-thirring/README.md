# The Hundertmark–Simon eigenvalue inequality for block Jacobi matrices, with the least constants on the line

We prove a precise form, stated by us, of the matrix-valued case of the Hundertmark–Simon eigenvalue inequality: for block Jacobi matrices with Hermitian diagonal blocks $`B_n`$ and off-diagonal blocks $`A_n`$ of any order $`q`$, the sum of $`(E_j^2-4)_+^{1/2}`$ over the eigenvalues is at most $`\sum_n\mathop{\mathrm{tr}}\nolimits |B_n|+4\sum_n\mathop{\mathrm{tr}}\nolimits (|A_n|-1)_+`$, for finite matrices and for every finite orthonormal family of eigenvectors on the whole line, and the constants $`1`$ and $`4`$ are the least possible on the line already for scalar entries. The problem comes from a list of open problems drawn from the research literature, which asks for sharp constants in discrete matrix analogues of Lieb–Thirring inequalities for Jacobi operators. For scalar entries the inequality was conjectured by Hundertmark and Simon and proved by Laptev, Loss and Schimmer; Damanik, Killip and Simon expect that such bounds extend "from the scalar to matrix case with optimal constants" and prove a block bound with the constants $`2\ell`$ and $`4\ell`$ for blocks of order $`\ell`$ [Related setting, §13](https://arxiv.org/abs/math/0702388v2). In the sources read (search of 24 November 2026) no block inequality with $`\mathop{\mathrm{tr}}\nolimits (|A_n|-1)_+`$ was found, neither proved nor asked.

## Result

Let $`A_n,B_n`$ be complex $`q\times q`$ matrices with $`B_n=B_n^*`$. Write $`|A|=(A^*A)^{1/2}`$ and $`x_+=\max(x,0)`$; so $`\mathop{\mathrm{tr}}\nolimits |B|`$ is the sum of the absolute values of the eigenvalues of $`B`$, $`\mathop{\mathrm{tr}}\nolimits B_\pm=\sum_i(\pm\lambda_i)_+`$, and $`\mathop{\mathrm{tr}}\nolimits (|A|-1)_+=\sum_i(s_i-1)_+`$ over the singular values $`s_i`$ of $`A`$. The finite block Jacobi matrix $`J_N`$ of order $`Nq`$ has the diagonal blocks $`B_0,\dots,B_{N-1}`$, the blocks $`A_0,\dots,A_{N-2}`$ above the diagonal and their adjoints below it. On the line,

```math
(Ju)(n)=A_{n-1}^*u(n-1)+B_nu(n)+A_nu(n+1),\qquad u\in\ell^2(\mathbb Z;\mathbb C^q),
```

and a pair $`(c_1,c_2)`$ is admissible for $`q`$ if $`\sum_{i=1}^k(E_i^2-4)_+^{1/2}\le c_1\sum_n\mathop{\mathrm{tr}}\nolimits |B_n|+c_2\sum_n\mathop{\mathrm{tr}}\nolimits (|A_n|-1)_+`$ whenever both series converge and $`u_1,\dots,u_k`$ is an orthonormal family in $`\ell^2(\mathbb Z;\mathbb C^q)`$ with $`(Ju_i)(n)=E_iu_i(n)`$ for all $`n`$, $`E_i`$ real.

**Theorem.** (a) For all $`N`$, $`q`$, all $`A_n`$ and all Hermitian $`B_n`$, with the sum over all eigenvalues $`E_j`$ of $`J_N`$ counted with multiplicity,

```math
\sum_j\bigl(E_j^2-4\bigr)_+^{1/2}\le\sum_{n=0}^{N-1}\mathop{\mathrm{tr}}\nolimits |B_n|+4\sum_{n=0}^{N-2}\mathop{\mathrm{tr}}\nolimits (|A_n|-1)_+ .
```

(b) The sum over $`E_j\gt 2`$ is at most $`\sum_n\mathop{\mathrm{tr}}\nolimits (B_n)_++2\sum_n\mathop{\mathrm{tr}}\nolimits (|A_n|-1)_+`$, and the sum over $`E_j\lt -2`$ is at most $`\sum_n\mathop{\mathrm{tr}}\nolimits (B_n)_-+2\sum_n\mathop{\mathrm{tr}}\nolimits (|A_n|-1)_+`$. (c) For every $`q`$ the pair $`(1,4)`$ is admissible. (d) If $`(c_1,c_2)`$ is admissible for $`q=1`$, then $`c_1\ge1`$ and $`c_2\ge4`$.

No condition on $`A_n`$ for large $`|n|`$ is needed in (c), the $`A_n`$ need not be invertible, and a block with all singular values at most one contributes nothing. For scalar entries (c) contains the inequality of Laptev, Loss and Schimmer. The least constant in place of $`4`$ for finite matrices with a fixed number of blocks is a further question.

## How the proof works

- **An identity for a contraction.** One polynomial identity in four vectors $`y,z,a,b`$ and a real $`\mu`$, $`\mu^2\ne1`$, shows that for a nilpotent $`S`$ whose adjoint is a contraction, $`M_\mu=(1-\mu S)^{-1}+(1-\mu S^*)^{-1}-1`$ is positive semidefinite for $`0\le\mu\le1`$ and, for $`0\lt \mu\lt 1`$ and all vectors $`x,y`$, satisfies $`(\tfrac1\mu-\mu)(2\mathop{\mathrm{Re}}\nolimits \langle x,y\rangle+2\mathop{\mathrm{Re}}\nolimits \langle S^*y,y\rangle-(\mu+\tfrac1\mu)\|y\|^2)\le\langle x,M_\mu x\rangle`$. In the scalar proof of Laptev, Loss and Schimmer this place is taken by a convex combination of sign conjugations and the operator convexity of the resolvent.
- **Graded kernels.** When $`S`$ raises a level by one, $`M_{\rho\nu}`$ is the entrywise product of $`M_\nu`$ with the kernel $`\rho^{|\ell(i)-\ell(j)|}`$, which is positive semidefinite for $`0\lt \rho\le1`$ by an explicit factorisation.
- **Sums above a level.** For a Hermitian $`T`$ put $`F_c(T)=\sum_i(\lambda_i-c)_+`$. By a variational formula and the Schur product theorem, an entrywise product with a positive semidefinite matrix of unit diagonal does not increase $`F_c`$.
- **The Birman–Schwinger matrix.** For $`T_\mu=W^*M_\mu W`$ the sums $`F_c(T_\mu)`$ increase with $`\mu`$, the trace is the squared Hilbert–Schmidt norm $`\|W\|_2^2`$, and if $`2\mathop{\mathrm{Re}}\nolimits \langle S^*y,y\rangle+\|W^*y\|^2\ge E\|y\|^2`$ on a $`k`$-dimensional space, with $`E=\mu+1/\mu\gt 2`$, then $`T_\mu`$ has at least $`k`$ eigenvalues at least $`1/\mu-\mu=(E^2-4)^{1/2}`$. Adding the eigenvalues in the order of increasing $`\mu`$ gives $`\sum_i(E_i^2-4)^{1/2}\le\|W\|_2^2`$.
- **Splitting the blocks.** Every $`A`$ is $`C+YZ^*`$ with $`\|C\|\le1`$ and $`\|Y\|_2^2=\|Z\|_2^2=\mathop{\mathrm{tr}}\nolimits (|A|-1)_+`$, and every Hermitian $`B`$ has $`K_\pm K_\pm^*\ge\pm B`$ with $`\|K_\pm\|_2^2=\mathop{\mathrm{tr}}\nolimits B_\pm`$. The contractions $`C_n`$ form $`S`$, and $`K_n,Y_n,Z_n`$ form $`W`$; this gives (b), and (a) is the sum of its two halves.
- **The line.** Finite windows of an orthonormal family of eigenvectors are almost orthonormal, the boundary terms vanish in the limit, and the finite bound applied to $`E_i-\eta`$ gives (c) as $`\eta\to0`$.
- **The least constants.** These are the operators of Examples 4.1 and 4.2 of Hundertmark and Simon. With $`A_n=1`$, $`B_0=1`$ and $`B_n=0`$ otherwise, the eigenvalue $`\sqrt5`$ with eigenvector $`\mu^{|n|}`$, $`1/\mu-\mu=1`$, gives $`c_1\ge1`$. With $`B_n=0`$, one strong bond $`A_0=a\gt 1`$ and $`A_n=1`$ otherwise, the eigenvalues $`\pm(a+1/a)`$ give $`2(a-1/a)\le c_2(a-1)`$, so $`c_2\ge2(1+1/a)\to4`$.

For instance, with $`a=2`$ (a value chosen here) the eigenvector is $`u(n)=2^n`$ for $`n\le0`$ and $`2^{1-n}`$ for $`n\ge1`$, the eigenvalues are $`\pm\tfrac52`$, the left side is $`2\cdot\tfrac32=3`$ and the right side is $`c_2\cdot1`$.

## Formal verification

Lean proves the theorem in all four parts, for blocks of every order: the finite inequality summed over all eigenvalues with multiplicity, its one-sided forms, the inequality on the whole line for every finite orthonormal family of eigenvectors with $`\ell^2(\mathbb Z;\mathbb C^q)`$ written as an $`\ell^2`$ space of Euclidean vectors, and the least constants for scalar entries. It also proves every lemma: the identity, the variational inequality, the graded kernels, the sums above a level, the Birman–Schwinger monotonicity, the core inequality, the splitting of blocks and the passage to the line. The Schur product theorem and the spectral theorem are taken from Mathlib. Cited from the literature, not formalized: the inequality (1.3), the conjecture, Lemma 5.1 and Examples 4.1 and 4.2 of Hundertmark and Simon; Theorem 1.1, the proof scheme and the family of Theorem 1.2 of Laptev, Loss and Schimmer; the sentence of Section 13 and Corollary 13.2 of Damanik, Killip and Simon; Theorem 1.2 of Schimmer. Cited, not read: the proofs of the monotonicity after Hundertmark, Laptev and Weidl and after Hundertmark, Lieb and Thomas, as reported by Laptev, Loss and Schimmer. Reading of the source: the comparison of the present proof with the scheme of Hundertmark and Simon and of Laptev, Loss and Schimmer; that the operator of Hundertmark and Simon, printed with $`a_nu(n)`$ in its last term, has $`a_nu(n+1)`$ there; the scope of the sentence of Damanik, Killip and Simon; and the search of 24 November 2026.

[The block inequality and the least constants](lean/BlockJacobi/Main.lean#L13 "BlockJacobi.main") · [Finite block Jacobi matrices](lean/BlockJacobi/Finite.lean#L154 "BlockJacobi.finiteBound") · [The whole line](lean/BlockJacobi/Line.lean#L403 "BlockJacobi.lineBound") · [The identity for a contraction](lean/BlockJacobi/Poisson.lean#L26 "BlockJacobi.defect_identity")

[Guide](GUIDE.pdf) · [Research note](block-jacobi-lieb-thirring.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BlockJacobi`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
