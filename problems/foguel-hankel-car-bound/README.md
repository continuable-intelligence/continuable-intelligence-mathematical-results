# The similarity constant of CAR-valued Foguel–Hankel operators

We give a Lean proof of explicit similarity bounds for the Foguel–Hankel operators $`R=\left[\begin{smallmatrix}S^*&Y\\0&S\end{smallmatrix}\right]`$, $`Y=[\alpha_{i+j}C_{i+j}]`$, of Davidson and Paulsen. For length $`L`$, suppose $`\alpha_k=0`$ unless $`k+1\lt L`$. If $`\|\sum b_kC_k\|\le\|b\|_2`$ and $`B^2=\sum(k+1)^2|\alpha_k|^2`$ is finite, then $`R`$ is similar to a contraction with constant at most $`2B+\sqrt{1+4B^2}`$. For matrices satisfying the canonical anticommutation relations on a finite set $`K`$ and $`\alpha`$ supported on $`K`$, every such similarity costs at least $`B/2`$.

Pisier writes of Bourgain's bound $`Kc^4\ln(N+1)`$ for the similarity of polynomially bounded $`N\times N`$ matrices that "It is unclear how sharp this estimate is asymptotically" [Related setting, Section 4](https://arxiv.org/abs/math/9602207v1). That question concerns all polynomially bounded matrices, lies beyond this class and is not answered here.

For infinite CAR families the similarity criterion is known. [Badea and Beckermann, §107.5, Example 6](https://arxiv.org/abs/1302.0546v1) give the condition $`B\lt\infty`$ and cite [É. Ricard, *On a Question of Davidson and Paulsen*, J. Funct. Anal. 192 (2002), 283–294](https://doi.org/10.1006/jfan.2001.3899) among the sources. C. Badea credits Ricard with answering the similarity question in Zbl 1014.47006. [Chalmoukis and Stylogiannis, Theorem 4.1](https://arxiv.org/abs/2005.01660v2) state Ricard’s related result on scalar Hankel multipliers.

The literature search of 24 November 2026 did not locate an explicit upper constant in the texts consulted. On 28 December 2026 we checked [Ricard’s 2001 thesis, §3.1.2, pp. 70–72](https://www.imj-prg.fr/theses/pdf/eric_ricard.pdf#page=70). Proposition 3.1.3 gives a weighted Hankel norm bound of $`\sqrt{2B_2}`$ with the CAR anticommutator $`2\delta_{ij}I`$. Dividing those generators by $`\sqrt2`$ gives our normalization and the bound $`\sqrt{B_2}=B`$. Ricard’s argument also gives $`B`$ for every $`\ell^2`$-contractive family, as explained below. We claim no priority for the class of families, the weighted Hankel estimate, the similarity bounds or the dyadic estimates. Davidson and Paulsen’s proof already gives the factor $`1/2`$ in the lower bound.

## Result

Let $`0\le L\le\infty`$ and $`H`$ a complex Hilbert space, $`\ell^2_L(H)`$ the square summable families $`(x_i)_{0\le i\lt L}`$, $`S`$ and $`S^*`$ the forward and backward shifts. For operators $`C_k`$ on $`H`$ and $`\alpha_k\in\mathbb C`$, the Foguel–Hankel operator of length $`L`$ is the bounded operator of $`\ell^2_L(H)\oplus\ell^2_L(H)`$ with

```math
R(v,w)=(S^*v+Yw,\;Sw),\qquad (Yw)_i=\sum_{0\le j\lt L}\alpha_{i+j}C_{i+j}w_j .
```

The family is $`\ell^2`$-contractive if $`\|\sum_{k\in s}b_kC_k\|^2\le\sum_{k\in s}|b_k|^2`$ for finite $`s`$ (condition (1.5) of Pisier). Matrices $`c_k`$ are CAR matrices on a finite $`K\subset\mathbb N`$ if $`c_kc_l+c_lc_k=0`$, $`c_kc_l^*+c_l^*c_k=\delta_{kl}1`$ for $`k,l\in K`$ and $`c_k=0`$ otherwise. $`T`$ has the similarity constant $`\kappa`$ if $`\|V^{-1}TV\|\le1`$ for an invertible $`V`$ with $`\|V\|\|V^{-1}\|\le\kappa`$. Put $`B=(\sum_{k\ge0}(k+1)^2|\alpha_k|^2)^{1/2}`$; $`A\le1`$ means $`(k+1)^2\sum_{i\ge k}|\alpha_i|^2\le1`$ for all $`k`$; $`\alpha`$ fits $`L`$ if $`\alpha_k=0`$ unless $`k+1\lt L`$.

**Theorem.** (a) Let $`C`$ be $`\ell^2`$-contractive, $`\alpha`$ fit $`L`$ and $`B`$ be finite. Then the Foguel–Hankel operator $`R`$ of length $`L`$ exists, is unique, and has the similarity constant $`2B+\sqrt{1+4B^2}`$.
(b) CAR matrices on $`K`$ form an $`\ell^2`$-contractive family. If $`\alpha`$ fits $`L`$ and $`\alpha_k=0`$ for $`k\notin K`$, every similarity constant of the Foguel–Hankel operator is at least $`B/2`$.
(c) For every finite $`K`$ there are CAR matrices on $`K`$ of order $`2^{|K|}`$.
(d) Let $`K\subseteq\{0,\dots,2^m-1\}`$ and $`L\gt2^m`$. If $`\alpha_k=0`$ for $`k\notin K`$ and $`A\le1`$, the operator has the similarity constant $`1+8\sqrt{m+1}`$. If $`K`$ contains all $`2^j-1`$, $`0\le j\le m`$, some such $`\alpha`$ makes every similarity constant at least $`\frac{\sqrt3}4\sqrt{m+1}`$.

For $`K=\{2^j-1\}`$ and $`L=2^m+1`$ the space has dimension $`N=(2^m+1)2^{m+2}`$, so both bounds of (d) grow like $`\sqrt{m+1}`$, of the order $`\sqrt{\log N}`$. For $`B\le2`$ the bound $`B/2`$ is weaker than the trivial bound $`1`$.

## How the proof works

- **Hankel blocks.** For an $`\ell^2`$-contractive family, $`\sum_{i\lt n}\|\sum_{j\lt n}\beta_{i+j}C_{i+j}x_j\|^2\le\sum_{k\lt2n}|\beta_k|^2\sum\|x_j\|^2`$: evaluate the symbol $`\sum\beta_kC_kw^k`$ at the roots of unity of order $`2n`$ and use orthogonality of characters.
- **The weighted Hankel operator.** Splitting the columns into dyadic blocks $`2^b\le(j+1)^2\lt2^{b+1}`$ and combining the block bounds by Cauchy–Schwarz gives an operator $`G`$, $`(Gx)_i=\sum_jj\,\alpha_{i+j-1}C_{i+j-1}x_j`$, with $`\|G\|\le2B`$, and $`S^*G+Y=GS`$ when $`\alpha`$ fits $`L`$.
- **The similarity.** With $`q=\sqrt{1+4B^2}`$, $`V=\left[\begin{smallmatrix}1&q^{-1}G\\0&q^{-1}\end{smallmatrix}\right]`$ conjugates $`R`$ to $`S^*\oplus S`$, a contraction, and $`\|V\|\|V^{-1}\|\le2B+q`$.
- **The lower bound.** Von Neumann's inequality for matrix polynomials holds up to the similarity constant $`\kappa`$. Testing the polynomial $`\sum_k(k+1)\bar\alpha_k\bar c_kz^{k+1}`$, of norm at most $`B`$ on the circle, against $`R^{k+1}`$ on the first basis vectors gives $`\frac d2B^2\le\kappa Bd`$, using $`\langle(\delta_0w,0),R^{k+1}(0,\delta_0v)\rangle=(k+1)\alpha_k\langle w,C_kv\rangle`$ and $`\sum_{r,s}|(c_k)_{rs}|^2=d/2`$.
- **CAR matrices and the dyadic choice.** CAR matrices of order $`2^{|K|}`$ are built inductively. If $`A\le1`$ and $`\alpha_k=0`$ for $`k\ge2^m`$, then $`B^2\le4(m+1)`$; the choice $`\alpha_{2^j-1}=\frac{\sqrt3}2\,2^{-j}`$ has $`A\le1`$ and $`B^2=\frac34(m+1)`$.

For $`m=2`$ (our substitution): $`K=\{0,1,3\}`$, $`\alpha=(\frac{\sqrt3}2,\frac{\sqrt3}4,0,\frac{\sqrt3}8)`$, $`B^2=\frac34+\frac34+\frac34=\frac94`$, so the similarity constant is at most $`3+\sqrt{10}\approx6.16`$ and at least $`\frac34`$; with $`8\times8`$ CAR matrices and $`L=5`$ the space has dimension $`80`$.

## Formal verification

Lean proves both theorems with all parts, the proposition on dimensions and the trivial bound, and all lemmas: the Hankel bound, the kernel lemma, the intertwining, the similarity, the Toeplitz form, von Neumann's inequality for matrix polynomials up to a similarity, the CAR lemmas, the powers of $`R`$ and the dyadic estimates. Cited from the literature and not formalized: Pisier's sentence of 1996 and his Theorem 4.5; Theorem 3.1 of Davidson and Paulsen with the constant $`\frac12`$ in their proof, their Remarks 3.2, 3.6 and 4.12 and the similarity of their p. 163; Badea's Corollary 5.6; Theorems 2.2 and 2.3 of Badea and Paulsen; the criterion for finite $`B`$ in Badea and Beckermann, Clouâtre and Badea (2005). We use Ricard’s thesis for the weighted estimate and Chalmoukis and Stylogiannis for the scalar multiplier result. Bourgain’s factorization lemma is cited through Davidson and Paulsen, p. 163. Both Pisier and the paper of Davidson and Paulsen give the $`\ell^2`$-contractivity of the infinite CAR family. Lean proves it for CAR matrices on a finite set.

**Comparing constants.** With $`B_2=\sum_{k\ge0}(k+1)^2|\alpha_k|^2`$, we have $`\sqrt{B_2}=B`$. The sum called $`B`$ in Davidson and Paulsen’s Theorem 3.1 starts at $`k=1`$, giving $`B^2-|\alpha_0|^2`$. In their lower-bound proof, $`k^2|\alpha_{k-1}|^2`$ for $`k\ge1`$ includes the zeroth coefficient. The weighted matrix $`W_{ij}=(j+1)\alpha_{i+j}C_{i+j}`$ starts at $`i,j=0`$. The first column of $`G`$ is zero and $`G_{i,j+1}=W_{ij}`$ whenever both columns are present. Our dyadic argument gives the norm bound $`2B`$, which leads to the similarity bound $`2B+\sqrt{1+4B^2}`$.

**Ricard’s argument outside Lean.** The remark on p. 72 mentions $`\max(\ell^2)`$. Its displayed scalar bound lacks the square inside the sum, so we explain the extension directly. In a finite section let $`H_r`$ be the Hankel matrix with coefficients $`\alpha_k C_k`$ retained only for $`(k+1)^2\ge r`$, $`r\ge1`$. The unweighted Hankel bound above gives $`\sum_r\|H_r\|^2\le B^2`$ by counting each coefficient $`(k+1)^2`$ times. Put $`(x_r)_j=x_j/(j+1)`$ for $`r\le(j+1)^2`$ and zero otherwise. Then $`\sum_r\|x_r\|^2=\|x\|^2`$ and $`Wx=\sum_r H_rx_r`$ since $`i+j\ge j`$. Cauchy–Schwarz gives $`\|W\|\le B`$ uniformly, hence also in the infinite limit. The column shift gives $`\|G\|\le B`$. For coefficients fitting $`L`$, Lemma 7 of the note then gives the similarity bound $`B+\sqrt{1+B^2}`$. The Lean proof uses the dyadic estimate above.

[Main theorem: the four parts](lean/FoguelHankel/Main.lean#L11 "FoguelHankel.main") · [The upper bound 2B + √(1+4B²)](lean/FoguelHankel/Upper.lean#L376 "FoguelHankel.upper") · [The lower bound B/2](lean/FoguelHankel/Lower.lean#L165 "FoguelHankel.lower") · [The weighted Hankel bound](lean/FoguelHankel/Gamma.lean#L48 "FoguelHankel.gamma_le")

[Guide](GUIDE.pdf) · [Research note](foguel-hankel-car-bound.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `FoguelHankel`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
