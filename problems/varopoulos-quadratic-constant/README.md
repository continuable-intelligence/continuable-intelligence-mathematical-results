# The quadratic von Neumann constant of triples of real Varopoulos operators

We prove a precise form, stated by us, of the value of the constant $`C_2(\boldsymbol\delta_3)`$ of Gupta and Ray: the least $`c`$ with $`\|p(T_{x_1},T_{x_2},T_{x_3})\|\le c\,\|p\|`$ for all Varopoulos operators of real vectors of norm at most one and all homogeneous quadratic polynomials $`p`$ in three variables is $`c_*=\sqrt{(35+13\sqrt{13})/54}=1.2313\dots`$, it is already attained on $`4\times4`$ matrices, and the same number is the polarization constant $`c(2,\ell_\infty^3(\mathbb C))`$. Gupta and Ray define the constant and prove $`1.2\le C_2(\boldsymbol\delta_3)\le\frac{3\sqrt3}4`$ [Related setting, Section 3.1 and Theorem 3.5](https://arxiv.org/abs/1611.06726v3). The problem comes from a list of open problems drawn from the research literature; we found no sentence in the sources read that asks for the value. The number, the extremal polynomial and the extremal triple, hence the lower bound, are in [Grinshpan, Kaliuzhnyi-Verbovetskyi and Woerdeman, Remark 6.2](https://arxiv.org/abs/1208.2288v1), where the number is printed without proof as a maximum over a one-parameter family; the upper bound is added here. The constant $`C(3,2)`$ of all commuting triples of contractions is not determined.

## Result

For $`x\in\mathbb R^m`$ the Varopoulos operator is

```math
T_x=\begin{bmatrix}0&x^{\mathsf T}&0\\0&0&x\\0&0&0\end{bmatrix}\quad\text{on }\mathbb C\oplus\mathbb C^m\oplus\mathbb C .
```

Let $`p(z)=\sum_{j,k=1}^3a_{jk}z_jz_k`$ with $`a_{jk}=a_{kj}\in\mathbb C`$, $`\|p\|`$ the maximum of $`|p|`$ on the closed polydisc $`\overline{\mathbb D}{}^3`$, $`B(z,w)=\sum a_{jk}z_jw_k`$, and $`p(T)=\sum a_{jk}T_jT_k`$. Since $`T_xT_y=\langle x,y\rangle F`$ with $`F`$ the corner matrix unit, the operators commute, $`\|T_x\|=|x|`$, and $`\|p(T_{x_1},T_{x_2},T_{x_3})\|=|\sum_{j,k}a_{jk}\langle x_j,x_k\rangle|`$.

**Theorem.** (a) The least $`c`$ with $`\|p(T_{x_1},T_{x_2},T_{x_3})\|\le c\,\|p\|`$ for all $`m`$, all $`x_j\in\mathbb R^m`$ with $`|x_j|\le1`$ and all $`p`$ is $`c_*`$. (b) The least such $`c`$ for $`m=2`$ alone, that is, for $`4\times4`$ matrices, is $`c_*`$. (c) The least $`c`$ with $`|B(z,w)|\le c\,\|p\|`$ for all $`z,w\in\overline{\mathbb D}{}^3`$ and all $`p`$ is $`c_*`$. The maximum of $`\|p(T_{x_1},T_{x_2},T_{x_3})\|`$ over the data of (a) with $`\|p\|\le1`$ exists and equals $`c_*`$.

With Remark 3.4 of Gupta and Ray, (a) gives $`C_2(\boldsymbol\delta_3)=c_*`$, and (c) is the polarization constant $`c(2,\ell_\infty^3(\mathbb C))`$ of Dimant, Galicer and Rodríguez. Remark 3.6 of version 3 of Gupta and Ray reports from unpublished work the bound $`C_2(\boldsymbol\delta_3)\ge1.2323`$; this is incompatible with (a), since $`c_*\lt1.2314`$, and version 2 prints $`1.2313`$ at the same place.

## How the proof works

- **Reduction to Gram matrices.** By the formula for $`\|p(T)\|`$, (a) is the bound $`|\sum a_{jk}\langle x_j,x_k\rangle|\le c_*\|p\|`$ for vectors of norm at most one in a real inner product space. After normalizing, the matrix $`S`$ with unit diagonal and entries $`\langle u_j,u_k\rangle`$ is positive semidefinite, and it is written as $`S(e)`$, with diagonal $`1`$ and entries $`1-e_j-e_k`$, where $`\det S\ge0`$ becomes $`(E-2)(e_1e_2+e_1e_3+e_2e_3)\le e_1e_2e_3`$, $`E=e_1+e_2+e_3`$. Sign changes of the variables allow $`e_i\ge0`$.
- **Three pairs of points of the torus.** If $`|p|\le M`$ on the torus, then $`|p[\mathop{\mathrm{Re}}\nolimits (zz^{\mathsf T})]|\le M`$. For $`\kappa(1+\cos\sigma)=1`$ and $`v\sin\sigma=1-\kappa E\cos\sigma`$, three explicit points of the torus write $`S(e)`$ as $`\sum_iw_i\mathop{\mathrm{Re}}\nolimits (z^{(i)}z^{(i)\mathsf T})`$ with $`w_i=\sqrt{\kappa^2e_i^2+v^2}`$, so $`|p[S(e)]|\le M\sum_iw_i`$.
- **Three cases.** If $`E\le2`$, $`S(e)`$ is a convex combination of matrices $`\epsilon\epsilon^{\mathsf T}`$ with sign vectors, so the bound is $`M`$. If $`2\le E\le\frac{11}5`$, the choice $`v=0`$ gives $`(E-1)M\le\frac65M\le c_*M`$. If $`E\ge\frac{11}5`$, the determinant condition forces $`\sum1/e_i\le1/(E-2)`$ and $`E\le\frac94`$, and with constants in $`\sqrt{13}`$ a tangent-line estimate of each $`w_i`$ reduces the claim to $`\frac1{27}(y-\frac14)((52+20\sqrt{13})y-4(2\sqrt{13}-5))\le0`$ for $`y=E-2\in[\frac15,\frac14]`$.
- **Polarization.** For $`z,w`$ on the torus, $`B(z,w)`$ is a value $`p'[S]`$ for the Gram matrix of three unit vectors of $`\mathbb C=\mathbb R^2`$, which gives (c).
- **Sharpness.** With $`\alpha=\frac{1+\sqrt{13}}6`$ and $`p_\alpha(z)=\alpha\sum z_j^2-2\sum_{j\lt k}z_jz_k`$, an identity in the elementary symmetric functions and the discriminant gives $`\|p_\alpha\|\le M_\alpha=\sqrt{(49+79\sqrt{13})/18}`$, while the $`120`$-degree frame in $`\mathbb R^2`$ gives $`\|p_\alpha(T)\|=3\alpha+3=c_*M_\alpha`$.

In numbers (substitution into these formulas): $`\alpha\approx0.7676`$, $`3\alpha+3\approx5.3028`$, $`M_\alpha\approx4.3066`$, and the ratio is $`c_*\approx1.23132`$, above the lower bound $`1.2`$ of Gupta and Ray and well below their upper bound $`\frac{3\sqrt3}4\approx1.299`$.

## Formal verification

Lean proves the three parts of the theorem and its last sentence, the Gram bound, the three-pairs lemma, the harmonic lemma, the three cases, the sharp estimate, the bound $`\frac54`$ and the discriminant identity with the norm of the extremal polynomial; there $`\|p\|`$ is replaced by an arbitrary bound of $`|p|`$ on the closed polydisc. Not claimed: other triples of operators (pairs $`T_{x,y}`$, complex vectors, general commuting contractions), the constant $`C(3,2)`$, polynomials that are not homogeneous of degree two, more than three variables, and the remarks on the literature.

The three least-constant claims are the conjuncts of `Statement`. The last sentence requires a maximum, proved separately in `isGreatest_norm`.

[Least constants in (a)–(c)](lean/VaropoulosConstant/Main.lean#L13 "VaropoulosConstant.main") · [Attainment for polynomials of norm at most one](lean/VaropoulosConstant/Sanity.lean#L93 "VaropoulosConstant.isGreatest_norm") · [The bound for Gram matrices](lean/VaropoulosConstant/Upper.lean#L105 "VaropoulosConstant.gram_bound") · [Three pairs of points of the torus](lean/VaropoulosConstant/Core.lean#L65 "VaropoulosConstant.three_pairs") · [The norm of the extremal polynomial](lean/VaropoulosConstant/Sharp.lean#L94 "VaropoulosConstant.extremal_boundedBy")

[Guide](GUIDE.pdf) · [Research note](varopoulos-quadratic-constant.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `VaropoulosConstant`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
