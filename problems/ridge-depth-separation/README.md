# Depth two and depth three on a ball of polynomial radius

Safran asked how small the support of the input distribution can be in an exponential separation of ReLU networks with unrestricted weights. We prove the polynomial-radius case for depths two and three. For every integer $`A\ge0`$ there is a constant $`C`$ such that in every dimension $`d\ge2`$ a globally $`1`$-Lipschitz function to $`[0,1]`$, computed by a network of depth three and width at most $`Cd^3`$, has mean squared error at least $`\frac1{24}`$ against every network of depth two and width at most $`A^d`$ under the uniform law on the ball of radius $`Cd^3`$. [Safran, Theorem 3.1 and the remark on compact support](https://arxiv.org/abs/2608.23877v2) gives a construction with radius exponential in $`d^3`$ and asks for polynomial or even constant radius. The compact-domain question goes back to Safran, Eldan and Shamir, Section 2.3.

**Later work.** [Zetong Zhu and Jiankang Ren, arXiv:2612.41251v1](https://arxiv.org/abs/2612.41251v1) (24 December 2026, Theorems 2.1 and 3.1) give sharp Euclidean support radii for exponential separation of these depths at sufficiently small fixed mean squared error, with globally $`1`$-Lipschitz targets in $`[0,1]`$. The smallest order allowing such a separation is $`\Theta(\sqrt d)`$ among product laws and $`\Theta(d)`$ among uniform cubes. Their Table 1 cites our 11 December result on the uniform ball. The coordinates under the uniform ball law are dependent for $`d\ge2`$, so these optimality statements do not determine the sharp radius for that law. Our $`Cd^3`$ theorem is independent of their work and makes no optimality claim.

## Result

A ReLU network of depth $`k`$ is $`A_k\circ\mathrm{relu}\circ A_{k-1}\circ\dots\circ\mathrm{relu}\circ A_1`$ with affine maps $`A_j`$ (arbitrary real weights and biases) and $`\mathrm{relu}(t)=\max(0,t)`$ in every coordinate; its width is the largest dimension of a hidden layer. Let $`\mu_R`$ be the uniform law on the ball $`\{x\in\mathbb R^d:|x|\le R\}`$.

**Theorem 1.** For every integer $`A\ge0`$ there is an integer $`C`$ such that for every $`d\ge2`$ there is a function $`f:\mathbb R^d\to[0,1]`$ that is $`1`$-Lipschitz on $`\mathbb R^d`$ and is computed on $`\mathbb R^d`$ by a ReLU network of depth three of width at most $`Cd^3`$, and for which, with $`R=Cd^3`$:

1. $`\int(N-f)^2\,d\mu_R\ge\frac1{24}`$ for every ReLU network $`N`$ of depth two of width at most $`A^d`$;
2. $`\int\bigl(\sum_{j=1}^rg_j(\langle w_j,x\rangle)-f(x)\bigr)^2d\mu_R(x)\ge\frac1{24}`$ for all $`r\le A^d`$, $`w_j\in\mathbb R^d`$ and $`g_j:\mathbb R\to\mathbb R`$ such that each $`x\mapsto g_j(\langle w_j,x\rangle)`$ is in $`L^2(\mu_R)`$.

**Corollary 2.** With $`A=2`$: there is $`C`$ such that for every $`d\ge2`$ there are a $`1`$-Lipschitz $`f:\mathbb R^d\to[0,1]`$ computed by a network of depth three of width at most $`Cd^4`$ and an absolutely continuous law $`D`$ with $`|x|\le Cd^3`$ almost surely, such that every network of depth two of width at most $`2^d/(2d)`$ has squared error at least $`\frac1{24}`$. This is the form of Safran's theorem for depths two and three, with the support radius $`Cd^3`$ in place of $`2^{C'd^3}`$.

**Theorem 3.** Let $`d\ge1`$, $`m,r\ge0`$ and $`N_{d,m}=\binom{m+d-1}{m}`$, the dimension of the homogeneous polynomials of degree $`m`$ in $`d`$ variables. If $`x\mapsto\varphi(|x|)`$ and every $`x\mapsto g_j(\langle w_j,x\rangle)`$ are in $`L^2(\mu_1)`$, then

```math
\int\Bigl(\varphi(|x|)-\sum_{j=1}^rg_j(\langle w_j,x\rangle)\Bigr)^2d\mu_1\ \ge\ \Bigl(1-\frac r{N_{d,m}}\Bigr)\inf_{\deg q\lt m}\int\bigl(\varphi(|x|)-q(|x|^2)\bigr)^2d\mu_1 .
```

The constant $`C`$ depends on $`A`$; the weights of the network of depth three are not bounded in the statement.

## How the proof works

- **Integration by parts on the ball (Lemmas 4, 5).** With $`I(q)=\int_{|x|\le1}q\,dx`$ and $`\rho=|x|^2`$, the polynomials $`T_nA=A(\partial)(1-\rho)^n`$, $`A`$ homogeneous of degree $`n`$, are orthogonal for different $`n`$, and $`I(T_nA\cdot T_nP)=\beta_nI(AP)`$. If $`A`$ is a multiple of a homogeneous $`Q`$ with $`Q(w)=0`$, then $`T_nA`$ is orthogonal to every polynomial ridge function $`g(\langle w,x\rangle)`$, because $`A(\partial)g(\langle w,x\rangle)=A(w)g^{(n)}(\langle w,x\rangle)`$.
- **A Christoffel-type polynomial (Lemma 6).** In the homogeneous polynomials of degree $`m`$, those vanishing at $`w_1,\dots,w_r`$ form a subspace of dimension $`s\ge N_{d,m}-r`$. The sum $`Q`$ of the squares of an orthonormal basis of it vanishes at every $`w_j`$ and satisfies $`0\le Q\le\kappa\rho^m`$, where $`\kappa\rho^m`$ is the same sum for the whole space (invariant under rotations) and $`\kappa I(\rho^m)=N_{d,m}`$.
- **Cauchy–Schwarz (Theorem 3).** For polynomial data, the test function $`H=\sum_kf_kT_{2k}(Q\rho^{k-m})`$ is orthogonal to all the ridge functions and to the radial polynomials of degree below $`m`$ in $`\rho`$, and $`I(HF)^2\le I(H^2)\,I(G^2)`$ for the error $`G`$ gives the factor $`s/N_{d,m}\ge1-r/N_{d,m}`$; density of polynomials gives the general case.
- **An oscillating radial target (Lemmas 7, 8).** Under $`\mu_1`$, $`|x|^d`$ is uniform on $`[0,1]`$, so $`h(x)=\frac12+\frac12\sin(2\pi M|x|^d)`$ is at squared distance at least $`\frac{M-m+1}{16M}`$ from every $`q(|x|^2)`$ with $`\deg q\lt m`$: such a $`q`$ crosses $`\frac12`$ at most $`m-1`$ times. A network of depth three and width $`O(d^3)`$ approximates $`h`$ with $`M=bd`$ to within $`\frac1{40}`$: the first layer interpolates $`u\mapsto u^2`$ coordinatewise, the second the profile.
- **Parameters (Theorem 1).** With $`m=16A^2d`$ and $`M=16m`$, $`N_{d,m}\ge16A^d`$, so $`r\le A^d`$ ridge functions keep a fraction $`\frac{15}{16}`$, and the distance to $`h`$ is at least $`\frac{15}{64}`$; the network is within $`\frac1{40}`$, and $`\frac{15}{64}-\frac1{40}=\frac{67}{320}\gt \frac1{\sqrt{24}}`$. Rescaling by $`R=Cd^3`$ makes $`f`$ $`1`$-Lipschitz and carries $`\mu_1`$ to $`\mu_R`$; a network of depth two of width $`n`$ is a sum of $`n`$ ridge functions.

For $`d=2`$, $`m=2`$ and $`M=4`$: $`N_{2,2}=3`$ (the monomials $`x_1^2,x_1x_2,x_2^2`$), every $`q(|x|^2)`$ with $`\deg q\lt 2`$ is at squared distance at least $`\frac3{64}`$ from $`\frac12+\frac12\sin(8\pi|x|^2)`$ on the unit disc, and so one ridge function is at squared distance at least $`\frac23\cdot\frac3{64}=\frac1{32}`$, two at least $`\frac1{64}`$.

## Formal verification

Lean proves Theorems 1 and 3, Corollary 2 and all lemmas, with networks of depth two and three over arbitrary real affine maps, the uniform law on the ball and the squared error as a Bochner integral, built from Mathlib. The literature comparisons, including the later work of Zhu and Ren, are outside Lean. Among the earlier results, Konovalov, Leviatan and Maiorov prove a ridge inequality on the unit ball with arbitrary square integrable profiles and constants depending on $`d`$; Eldan and Shamir separate depths two and three with unrestricted weights under a heavy-tailed law, and Daniely (cited via Safran) on a product of spheres with weights bounded exponentially; Bortolotto, Ganacim and Oliveira work under the Gaussian law with a bound on the norms of the profiles. Lean does not state a radius bounded by an absolute constant, depths other than two and three, one constant $`C`$ for all $`A`$, bounds on the weights of the network of depth three, or ridge functions that are not square integrable.

**Shared Lean code.** This paper and the [Gaussian ridge study](../gaussian-ridge-approximation/) share two Lean proof blocks. The oscillation estimates in `GaussianRidge/Oscillation` also appear in `RidgeDepthSeparation/Energy`, and the measurable-profile argument in `GaussianRidge/Profile` appears in `RidgeDepthSeparation/Density`.

[Theorem 1: depth two against depth three on the ball of radius Cd³](lean/RidgeDepthSeparation/Main.lean#L14 "RidgeDepthSeparation.main") · [Theorem 3: ridge sums against radial functions on the unit ball](lean/RidgeDepthSeparation/Main.lean#L17 "RidgeDepthSeparation.ridge_main") · [Corollary 2: the form of the source](lean/RidgeDepthSeparation/Sanity.lean#L80 "RidgeDepthSeparation.Statement.source_form") · [Lemma 6: the Christoffel-type polynomial](lean/RidgeDepthSeparation/Christoffel.lean#L177 "RidgeDepthSeparation.exists_christoffel")

[Guide](GUIDE.pdf) · [Research note](ridge-depth-separation.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `RidgeDepthSeparation`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
