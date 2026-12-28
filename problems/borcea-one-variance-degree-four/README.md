# Borcea's mean deviation conjecture in degree four

How far can a zero of a polynomial be from its nearest critical point? [Khavinson, Pereira, Putinar, Saff and Shimorin, Conjecture 1](https://arxiv.org/abs/1010.5167v2) ask whether this distance is at most the $`p`$-variance of the roots for every real $`p\ge1`$. We choose to study every root of a complex quartic and, at $`p=1`$, the extreme roots of a polynomial of any degree $`n\ge2`$ with only real roots.

## Our contribution

We give an independent Lean proof for **every complex quartic**. For each root $`a`$ there is a zero $`\zeta`$ of the derivative with $`\lvert a-\zeta\rvert\le\sigma_1(F)`$. Our proof reduces the geometry of four roots to two cases and certifies the key inequalities with exact rational sums of squares. The power mean inequality then gives the bound for every real $`p\ge1`$.

[Schubr, Theorem 1.3](https://zenodo.org/records/25109672) gives the stronger circular-deviation bound for quartics. [Sendov, Shen and Yuan](https://github.com/Mengxu3/BorceaLean), [Li](https://doi.org/10.5281/zenodo.25252843) and [Teng Zhang](https://hexagonmath.org/2612.04066v1) report the mean-deviation bound in every degree $`n\ge2`$. Zhang's preprint “Borcea's variance conjecture for complex polynomials” (hexagon:2612.04066v1, dated 15 December 2026, posted 18 December 2026) deduces the bound for every $`1\le r\le\infty`$ in Theorem 1.4 and gives a different proof of the circular-deviation bound in degree four (Proposition 1.5 and Section 3.2). The accompanying proof is independent of those developments.

## Result

Let $`F(z)=l\prod_{k=1}^n(z-z_k)`$ be a complex polynomial of degree $`n`$, its zeros counted with multiplicity, and let $`p\in(0,\infty)`$. Khavinson, Pereira, Putinar, Saff and Shimorin (Definition 2.1) define the $`p`$-variance of the zeros

```math
\sigma_p(F)=\min_{c\in\mathbb C}\Bigl(\frac1n\sum_{k=1}^n|z_k-c|^p\Bigr)^{1/p},
```

so that $`\sigma_1(F)`$ is the least mean distance of the zeros from a centre. With $`h(F,F')=\max_{F(z)=0}\min_{F'(w)=0}|z-w|`$ they state: "Conjecture 1 (Borcea variance conjectures). Let $`F`$ be a polynomial of degree at least two and let $`p\in[1,\infty)`$. Then $`h(F,F')\le\sigma_p(F)`$." In his earlier paper on 2-variance, Zhang writes it zero by zero, for every zero $`a`$ a critical point $`\zeta`$ with $`|a-\zeta|\le\sigma_p(P)`$, and adds: "Since $`\sigma_p(P)`$ is nondecreasing in $`p`$, the case $`p=1`$ is the strongest form of Conjecture 1.1."

**Theorem 1 (degree four).** Let $`F\in\mathbb C[z]`$ have degree $`4`$. For every zero $`a`$ of $`F`$ there is a zero $`\zeta`$ of $`F'`$ with $`|a-\zeta|\le\sigma_1(F)`$.

**Corollary 1 (every $`p\ge1`$).** Let $`F\in\mathbb C[z]`$ have degree $`4`$ and let $`p\in[1,\infty)`$. For every zero $`a`$ of $`F`$ there is a zero $`\zeta`$ of $`F'`$ with $`|a-\zeta|\le\sigma_p(F)`$.

**Theorem 2 (real zeros, extreme zero).** Let $`F\in\mathbb C[z]`$ have degree $`n\ge2`$ and only real zeros, and let $`a`$ be its smallest or its largest zero. Then some zero $`\zeta`$ of $`F'`$ satisfies $`|a-\zeta|\le\sigma_1(F)`$.

The power mean inequality gives $`\sigma_1(F)\le\sigma_p(F)`$. The bound in Theorem 1 is sharp for $`F=z(z-1)^3`$, as the example below shows.

[Zhang's earlier Theorem 1.2](https://arxiv.org/abs/2610.02035v1) gives the bound for $`p=2`$ in every degree $`n\ge2`$. In [Theorem 1.4 of the December preprint](https://hexagonmath.org/2612.04066v1), each zero has a critical point within $`\sigma_1(F)`$ in every such degree. The same critical point works for all $`1\le r\le\infty`$ by monotonicity of the power means, with $`\sigma_\infty`$ the radius of the smallest enclosing disk. [Yi Taifeng](https://github.com/TaifengYi/borcea-variance) reports the bound for every degree at $`p\ge17/10`$ and for polynomials with at most three distinct roots at $`p\ge1`$. Section 1 of the paper compares the results in detail.

## How the proof works

Write $`m_F(c)=\frac1n\sum_{z}|z-c|`$ over the zeros, so that $`\sigma_1(F)=\inf_c m_F(c)`$.

- **Three tools.** A multiple zero is a critical point. If pairs $`(z_i,w_i)`$ form a sub-multiset of the zeros, then $`\sum_i|z_i-w_i|\le n\,\sigma_1(F)`$, by the triangle inequality through any centre. If $`F'(w)=0\ne F(w)`$ and every zero is at distance at least $`\rho`$ from $`w`$, then $`\rho\le\sigma_1(F)`$, since $`\sum_z\frac{c-z}{w-z}=n`$ for every centre $`c`$ (the proof of Proposition 4.1 of Khavinson, Pereira, Putinar, Saff and Shimorin); so a nearest zero of a critical point satisfies the bound.
- **Walsh's coincidence theorem in degrees two and three.** For a quartic with zeros $`a,x,y,z`$, let $`e_1,e_2,e_3`$ be the elementary symmetric functions of $`x-a,y-a,z-a`$ and

```math
\Phi(k)=12k_1k_2k_3-3e_1(k_1k_2+k_1k_3+k_2k_3)+2e_2(k_1+k_2+k_3)-3e_3 .
```

  If $`\Phi(h_1-a,h_2-a,h_3-a)=0`$ and $`|h_i-a|\le R`$ for $`i=1,2,3`$, some critical point $`\zeta`$ has $`|a-\zeta|\le R`$. The proof uses the convexity in $`u`$ of $`\lambda(w,u)=(R^2-|w|^2)|u|^2+2\,\mathrm{Re}(wu)`$, where $`\lambda(w,(w-r)^{-1})\lt1`$ exactly when $`|r|\gt R`$, and Laguerre's step from the cubic to its quadratic polar derivative. Every test below is an explicit triple $`(h_1,h_2,h_3)`$ with $`\Phi=0`$.
- **Closed forms of the mean deviation.** For a quartic with zeros $`a,b,c,d`$: if the segments $`[a,c]`$ and $`[b,d]`$ meet, then $`\sigma_1(F)=(|a-c|+|b-d|)/4`$; if $`a\notin\{b,c,d\}`$ lies in the closed triangle of $`b,c,d`$, then $`\sigma_1(F)=m_F(a)`$. In the second case $`F'(a)`$ gives a critical point with $`4|a-\zeta|^3\le|a-b||a-c||a-d|`$, and the inequality of arithmetic and geometric means concludes.
- **Reduction to two inequalities.** For the zero patterns $`a,b,b,b`$ and $`a,b,c,c`$ the critical points are explicit ($`(3a+b)/4`$, and the polar form of the quadratic factor of $`F'`$ vanishes at $`a+\frac{c-a}4+\alpha(b-c)`$ and $`a+\frac{c-a}4+\bar\alpha(b-c)`$ with $`\alpha=(1+2\sqrt2\,i)/12`$). Four distinct points of the plane are affinely dependent, so two segments pairing them meet or one point lies in the closed triangle of the other three. Theorem 1 is therefore equivalent to $`\mathrm{K4c}\wedge\mathrm{K4t}`$: $`\mathrm{K4c}`$ says that for pairwise distinct zeros $`a,b,c,d`$ with $`[a,c]\cap[b,d]\ne\emptyset`$ some critical point has $`4|a-\zeta|\le|a-c|+|b-d|`$, and $`\mathrm{K4t}`$ says that for pairwise distinct zeros $`a,p,q,s`$ with $`p`$ in the closed triangle of $`a,q,s`$ some critical point has $`4|a-\zeta|\le|a-p|+|q-p|+|s-p|`$.
- **The triangle case.** Put $`X=p-a`$, $`u=q-p`$, $`v=s-p`$, $`N=|u|+|v|`$, $`T=|X|+N`$ and

```math
\begin{aligned}
A&=-3(2X+u+v),\qquad B=18X^2+20X(u+v)+16uv,\qquad C=9X^2(u+v)+24Xuv,\\
P&=27X^3+57X^2u+27X^2v+70Xuv+Xv^2-7uv^2+9v^3,\qquad Q=9X^2+10Xu+6Xv+v^2+6uv .
\end{aligned}
```

  Three triples give three tests: $`8|a-x|^2\le T^2`$ for a zero $`x\ne a`$; a root $`J`$ of $`AJ^2+BJ-C`$ with $`|J|\le N`$, which exists when $`4N\le|X|`$; and $`|P|\le3T|Q|`$. When $`|u|\le|v|`$ and $`N\le|X|\lt4N`$, the third test holds by the identity, at $`X=1`$ and on the torus $`u=|u|x`$, $`v=|v|y`$ with $`|x|=|y|=1`$,

```math
9T^2|Q|^2-|P|^2=\sum_{h=0}^{9}w_h\,m^*G_hm,\qquad m=(1,v,v^2,v^3,u,uv,uv^2,uv^3),
```

  where each weight $`w_h`$ is a product of three of $`|u|`$, $`|v|-|u|`$, $`4N-1`$, $`1-N`$ and each $`G_h`$ is a rational symmetric $`8\times8`$ matrix of the form $`\tilde L\tilde D\tilde L^{\mathsf T}+E`$ with $`\tilde D\ge0`$ and $`E`$ diagonally dominant with nonnegative diagonal. When $`|X|\lt N`$ and the test $`8|a-x|^2\le T^2`$ fails at all three zeros, an identity with $`26`$ such terms gives $`|A|^2N^4+|C|^2\le N^2(|B|^2+|B^2+4AC|)/2`$, and a root test for quadratics supplies the root $`J`$ of the second test.
- **The convex case.** The map $`z\mapsto(z-a)/(c-a)`$ sends $`a,c`$ to $`0,1`$ and the meeting point to $`s\in[0,1]`$, with $`b=s-ty`$, $`d=s+(1-t)y`$, $`t\in[0,1]`$; the goal is a critical point $`w`$ with $`4|w|\le1+|y|`$. Let $`\rho`$ be the largest distance from $`s`$ to $`1,b,d`$. The product $`4w_1w_2w_3=bd`$ of the critical points settles the configurations with $`16|b||d|\le(1+|y|)^3`$, and Laguerre's theorem those in which some critical point lies outside the disk $`D(s,\rho)`$, since then $`4w\in D(s,\rho)`$ for that critical point; the second moment of the critical points about $`s`$ and their product detect such a point. The second moment does so in particular when $`s\ge\frac7{10}`$ and $`|y|\le\frac15`$, and when $`|y|\ge\frac15`$ and $`5|y|\lt6s-4`$. On the two remaining pieces, $`|y|\le\frac15,\ s\le\frac7{10}`$ and $`|y|\ge\frac15,\ 6s-4\le5|y|`$, a triple $`(H,k,k)`$ with $`H=\frac3{16}`$, respectively $`H=\frac14`$, reduces $`\Phi=0`$ to a quadratic in $`k`$ with a root of modulus less than $`(1+|y|)/4`$. The inequality behind this root test is, on each piece, an identity with $`14`$ terms $`g_b\,m_b^{\mathsf T}G_bm_b`$, where $`g_b`$ are constraints of the piece and $`m_b`$ vectors of monomials of degree at most three in six real coordinates, plus multiples of the two equations of the normal form.
- **Certificates.** The $`10`$, $`26`$ and $`14+14`$ Gram matrices were found with a numerical semidefinite solver as a guide, rounded to rationals and completed by exact rational linear algebra; generator scripts write them into the Lean modules. The scripts do not enter the proof: the kernel checks every identity.
- **Real zeros.** If the smallest zero $`a`$ is simple, let $`a+g`$ be the next zero and $`\varphi(x)=\sum_k(x-z_k)^{-1}`$ on the real line. At $`x=a+g/2`$ the terms of $`a`$ and $`a+g`$ cancel and the others are at most $`0`$; at $`x=a+g/(n+1)`$, $`\varphi\ge\frac{n+1}{gn}\gt0`$. A zero of $`\varphi`$, hence of $`F'`$, lies between, $`a`$ is its nearest zero, and the nearest-zero tool applies; the largest zero follows by $`z\mapsto-z`$.

At $`F=z(z-1)^3`$ the zeros are $`0,1,1,1`$ and $`F'=(z-1)^2(4z-1)`$. The centre $`c=1`$ gives $`m_F(1)=\tfrac14`$, and the pairing bound with the pair $`(0,1)`$ gives $`\sigma_1(F)\ge\tfrac14`$, so $`\sigma_1(F)=\tfrac14`$; the zero $`0`$ lies at distance $`\tfrac14`$ from the critical point $`\tfrac14`$ and at distance $`1`$ from the critical point $`1`$, so the bound of Theorem 1 holds with equality at $`a=0`$.

## Formal verification

Lean uses the roots with multiplicity and defines $`\sigma_p`$ by an infimum over complex centres. It checks the polynomial identities with exact rational coefficients. The numerical solver that suggested the Gram matrices plays no role in checking them.

Lean proves every numbered statement in the paper. The intended axiom bound allows only `propext`, `Classical.choice` and `Quot.sound`. The [formalization notes](lean/README.md) give the full correspondence.

| Statement | What it says | Lean declaration |
| --- | --- | --- |
| Theorem 1 | Mean-deviation bound for quartics | [`Pieces.lean:101`](lean/BorceaDegreeFour/Pieces.lean#L101 "BorceaDegreeFour.main") `main` |
| Corollary 1 | The bound for every real p ≥ 1 | [`AllP.lean:63`](lean/BorceaDegreeFour/AllP.lean#L63 "BorceaDegreeFour.main_all_p") `main_all_p` |
| Theorem 2 | Extreme roots of real-rooted polynomials | [`RealExtreme.lean:225`](lean/BorceaDegreeFour/RealExtreme.lean#L225 "BorceaDegreeFour.main_real_extreme") `main_real_extreme` |
| Proposition 11 | First polynomial inequality in the triangle case | [`IneqI.lean:1032`](lean/BorceaDegreeFour/IneqI.lean#L1032 "BorceaDegreeFour.ineqI") `ineqI` |
| Proposition 12 | Second polynomial inequality in the triangle case | [`TrackerCert.lean:3843`](lean/BorceaDegreeFour/TrackerCert.lean#L3843 "BorceaDegreeFour.ineqIIp") `ineqIIp` |
| Theorem 13 | The triangle case | [`TrackerCert.lean:3846`](lean/BorceaDegreeFour/TrackerCert.lean#L3846 "BorceaDegreeFour.k4t") `k4t` |
| Proposition 18 | Two certified regions in the convex case | [`Pieces.lean:29`](lean/BorceaDegreeFour/Pieces.lean#L29 "BorceaDegreeFour.cornerSplit") `cornerSplit` |
| Example | Equality for z(z − 1)³ | [`Equality.lean:57`](lean/BorceaDegreeFour/Equality.lean#L57 "BorceaDegreeFour.equality_witness") `equality_witness` |

[Guide](GUIDE.pdf) · [Research note](borcea-one-variance-degree-four.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BorceaDegreeFour`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
