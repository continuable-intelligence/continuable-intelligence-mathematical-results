# Sums of ridge functions and radial functions under the Gaussian measure

We prove a precise form, stated by us, of lower bounds for the approximation of a radial function by sums of ridge functions under the standard Gaussian measure of $`\mathbb R^d`$, with no bound on the norms of the profiles: the squared error of any sum of $`r`$ square integrable ridge functions is at least $`1-rK_{2m}`$ times the squared distance to the polynomials of degree less than $`2m`$, where $`K_{2m}`$ is the moment of order $`2m`$ of a coordinate on the unit sphere. Bortolotto, Ganacim and Oliveira prove bounds of this kind under a bound $`M`$ on the $`L^2`$ norms of the profiles, in their Theorems 1.1 and 1.3 [Source paper, §1](https://arxiv.org/abs/2610.28800v1). We read no source that asks for bounds without $`M`$, and their paper contains no open question. For the target $`\sin(4\pi\sqrt d\,|x|^2)`$ we obtain a universal constant error for every sum of at most $`2^{d-3}`$ ridge functions, where their Theorem 1.3(i) gives $`r\ge\frac c{4M}2^{d/4}`$.

## Result

Let $`\gamma_d`$ be the standard Gaussian measure on $`\mathbb R^d`$, $`d\ge1`$. A ridge function is $`x\mapsto g(\langle w,x\rangle)`$ with $`w\in\mathbb R^d`$ and $`g:\mathbb R\to\mathbb R`$. Put

```math
K_{2m}=\prod_{i=0}^{m-1}\frac{2i+1}{d+2i},\qquad D_n(F)=\inf_{P\in\Pi_n}\int(F-P)^2\,d\gamma_d,
```

where $`\Pi_n`$ is the space of real polynomials in $`d`$ variables of total degree less than $`n`$ ($`\Pi_0=\{0\}`$). $`K_{2m}`$ is the mean of $`\langle v,\cdot\rangle^{2m}`$ over the unit sphere, $`|v|=1`$.

**Theorem 1.** Let $`d\ge1`$ and $`m,r\ge0`$. Let $`F(x)=\varphi(|x|)`$ be in $`L^2(\gamma_d)`$, and let $`w_1,\dots,w_r\in\mathbb R^d`$ and $`g_1,\dots,g_r:\mathbb R\to\mathbb R`$ be such that every $`x\mapsto g_j(\langle w_j,x\rangle)`$ is in $`L^2(\gamma_d)`$. Then

```math
\int\Bigl(F(x)-\sum_{j=1}^rg_j(\langle w_j,x\rangle)\Bigr)^2d\gamma_d(x)\ \ge\ (1-rK_{2m})\,D_{2m}(F).
```

**Theorem 2.** Under the same hypotheses the series $`\sum_{m\ge0}\max(0,1-rK_{2m})\,(D_{2m}(F)-D_{2m+2}(F))`$ converges and is at most the same integral.

**Corollary 3.** Let $`e`$ be that integral. (a) If $`D_{2m}(F)\gt 0`$ and $`e\le\frac12D_{2m}(F)`$, then $`r\ge1/(2K_{2m})`$. (b) If $`D_d(F)\gt 0`$ and $`e\le\frac12D_d(F)`$, then $`r\ge2^{d-2}`$.

**Theorem 4.** There are $`c\gt 0`$ and $`d_0`$ such that for all $`d\ge d_0`$, all $`r`$ with $`8r\le2^d`$, all $`w_j`$ and all $`g_j`$ with every $`g_j(\langle w_j,\cdot\rangle)\in L^2(\gamma_d)`$,

```math
\int\Bigl(\sin(4\pi\sqrt d\,|x|^2)-\sum_{j=1}^rg_j(\langle w_j,x\rangle)\Bigr)^2d\gamma_d(x)\ \ge\ c.
```

**Corollary 5.** The same holds, with $`8(r+1)\le2^d`$, for $`\beta+\sum_{j=1}^ra_j\max(0,\langle w_j,x\rangle+b_j)`$ with arbitrary real $`a_j,b_j,\beta`$: a constant plus $`r`$ ReLU units with arbitrary weights.

The proofs give $`c=\frac9{2048}`$ and $`d_0=8`$. Compared with Theorem 1.1 of the source, Corollary 3(a) gives the larger bound exactly when $`M\ge\frac12A\sqrt{K_{2m}}`$; for smaller $`M`$ the bound of the source is larger.

## How the proof works

- **One direction at a time (Lemmas 7 to 9).** With the monic Hermite polynomials $`H_n`$, $`\mathbb E[g(\langle v,x\rangle)H_n(\langle u,x\rangle)]=\langle u,v\rangle^n\,\mathbb E[g(\langle v,x\rangle)H_n(\langle v,x\rangle)]`$ for unit $`u,v`$: a ridge function sees another direction only through the power $`\langle u,v\rangle^n`$. The radial polynomial $`G_m(|x|^2)`$, obtained from $`H_{2m}(s)=\sum_kh_ks^{2k}`$ by replacing $`s^{2k}`$ with its spherical mean $`K_{2k}|x|^{2k}`$, has $`\mathbb E[G_m^2]=K_{2m}(2m)!`$ and pairs with every ridge function through the factor $`K_{2m}`$.
- **Trace against rank (Lemma 10).** For a positive semidefinite $`r\times r`$ matrix $`B`$ with unit diagonal and $`a\in\mathbb R^r`$, $`(\sum_ia_i)^2\le r\sum_{i,j}a_ia_jB_{ij}^2`$; this is Corollary 2 of Vybíral. Applied to $`B_{ij}=\langle v_i,v_j\rangle^m`$ it shows that the $`r`$ functions $`H_{2m}(\langle v_j,x\rangle)`$ capture at most the fraction $`rK_{2m}`$ of $`G_m`$, whatever the directions.
- **Bessel's inequality (Lemmas 11, 12).** The part of $`G_m`$ orthogonal to all $`H_{2m}(\langle v_j,x\rangle)`$ is orthogonal to every function $`g(\langle v_j,x\rangle)`$ of the $`r`$ directions, and these parts for different $`m`$ are orthogonal. Bessel's inequality for the error gives Theorem 2, without any norm of the $`g_j`$.
- **Distance to polynomials (Lemma 13).** $`D_n(F)`$ is attained by radial polynomials $`q(|x|^2)`$ with $`\deg q\lt \lceil n/2\rceil`$, its decrements are bounded by the energy of $`F`$ on $`G_m`$, and $`D_n(F)\to0`$ because polynomials are dense in $`L^2`$ of the law of $`|x|^2`$, which has exponential moments. Since $`K_{2k}`$ decreases in $`k`$, Theorem 1 follows.
- **The oscillating target (Lemmas 14 to 16).** $`K_{2\lceil d/2\rceil}\le2^{1-d}`$. The density of $`|x|^2`$ is at least $`\frac3{32\sqrt d}`$ on an interval after $`d-2`$ that holds $`2d-5`$ periods of the sine, and a polynomial in $`|x|^2`$ of degree less than $`\lceil d/2\rceil`$ has at most $`d/2`$ zeros there, so at least $`d/2`$ periods contain none of them and cost a fixed error each: $`D_d(F)\ge\frac3{512}`$ for $`d\ge8`$. With $`8r\le2^d`$, $`rK_d\le\frac14`$, and Theorem 1 gives $`\frac34\cdot\frac3{512}`$.

For $`d=8`$ the bound reads: $`K_8=\frac18\cdot\frac3{10}\cdot\frac5{12}\cdot\frac7{14}=\frac1{128}=2^{1-8}`$, so $`r=32`$ ridge functions give $`rK_8=\frac14`$, and every sum of $`32`$ square integrable ridge functions has squared error at least $`\frac34\cdot\frac3{512}=\frac9{2048}`$ for the target $`\sin(8\pi\sqrt2\,|x|^2)`$.

## Formal verification

Lean proves Theorems 1, 2 and 4, Corollaries 3 and 5 and all lemmas, for every square integrable profile and every direction (also $`w=0`$), with the Gaussian measure, the Hermite polynomials and the sphere moments built from Mathlib. Three facts of the comparison are also proved: when $`\frac1{2K}\ge\frac A{4M\sqrt K}`$, the form $`r\ge\frac c{4M}2^{d/4}`$ of Theorem 4 for $`M\ge2c\,2^{-3d/4}`$, and $`K_d=2^{1-d}`$ for even $`d`$. Outside Lean are the quoted Theorems 1.1 and 1.3 of Bortolotto, Ganacim and Oliveira and their bound $`K_d\le2^{-d/2}`$, Corollary 2 of Vybíral, Theorem 4 of Konovalov, Leviatan and Maiorov on the ball, and the plane case of Donoho and Johnstone. The note argues that $`A^2=D_{n_0}(F)`$ in Theorem 1.1, through the Hermite projections, and draws from it the comparison: which bound is larger in each range of $`M`$, and that the passage from $`2^{d/4}`$ to $`2^{d-3}`$ comes from the moment $`K_d=2^{1-d}`$ and from the trace-against-rank lemma. The upper half of Theorem 1.3, a network of depth three, is not part of this project.

**Shared Lean code.** This paper and the [depth-separation study](../ridge-depth-separation/) share two Lean proof blocks. The oscillation estimates in `GaussianRidge/Oscillation` also appear in `RidgeDepthSeparation/Energy`, and the measurable-profile argument in `GaussianRidge/Profile` appears in `RidgeDepthSeparation/Density`.

[Theorem 1: radial targets against ridge sums](lean/GaussianRidge/Ridge.lean#L48 "GaussianRidge.main") · [Theorem 2: chaos by chaos](lean/GaussianRidge/Ridge.lean#L39 "GaussianRidge.chaos_main") · [Corollary 3: widths](lean/GaussianRidge/Ridge.lean#L81 "GaussianRidge.width_main") · [Theorem 4: the oscillating target](lean/GaussianRidge/Sine.lean#L178 "GaussianRidge.sine_main")

[Guide](GUIDE.pdf) · [Research note](gaussian-ridge-approximation.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `GaussianRidge`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
