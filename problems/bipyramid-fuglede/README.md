# The exact Fuglede constant of the eigenvalues 0, ±1, ±i√3 and of their fractional linear images

We prove a precise form, stated by us, of the question for the least Fuglede constant of one five-point spectrum: for normal matrices $`A`$ of every order with eigenvalues among $`S=\{0,1,-1,i\sqrt3,-i\sqrt3\}`$, the least $`c`$ with $`\|A^*X-XA^*\|\le c\|AX-XA\|`$ for all $`X`$ is $`t=\tfrac{1+\sqrt{33}}4`$, order five already needs it, and the same number is the least constant for every image of $`S`$ under a fractional linear map $`z\mapsto(a'z+b)/(\gamma z+\delta)`$ with $`a'\delta-b\gamma\ne0`$ that is finite on $`S`$, and for the complex conjugate of such an image. The problem comes from a list of open problems drawn from the research literature, which asks for sharp finite-dimensional ratios of these two norms; the question for this set is ours. Through Theorem 3.3.2 of Aleksandrov and Peller the least constant for a spectrum $`F`$ is the norm of a Schur multiplier on matrices with zero diagonal [Related setting, §3.1 and Theorem 3.3.2](https://arxiv.org/abs/1611.01593v1). Our five-eigenvalue result gave $`t\le c_5\le2`$ for all five-point spectra, with the lower bound coming from this $`S`$; the searches recorded for the note (24 and 26 November 2026) found no value of the constant of $`S`$.

## Result

Matrices carry the operator norm and $`A^*`$ is the conjugate transpose. For $`S'\subset\mathbb C`$ and an order $`n`$ let $`\mathcal K(S',n)`$ be the set of real $`c`$ such that

```math
\|A^*X-XA^*\|\le c\,\|AX-XA\|
```

for all normal matrices $`A`$ of order $`n`$ with spectrum in $`S'`$ (multiplicities arbitrary, points may be missing) and all matrices $`X`$ of order $`n`$.

**Theorem.** Let $`t=\tfrac{1+\sqrt{33}}4`$. (a) $`t\in\mathcal K(S,n)`$ for every $`n`$, and every $`c`$ lying in $`\mathcal K(S,n)`$ for all $`n`$ satisfies $`c\ge t`$. (b) Every $`c\in\mathcal K(S,5)`$ satisfies $`c\ge t`$. (c) If $`a'\delta-b\gamma\ne0`$ and $`\gamma z+\delta\ne0`$ for $`z\in S`$, then the least $`c`$ lying in $`\mathcal K(T(S),n)`$ for all $`n`$ is $`t`$, and so is the least $`c`$ lying in $`\mathcal K(\overline{T(S)},n)`$ for all $`n`$, where $`T(z)=(a'z+b)/(\gamma z+\delta)`$.

The number satisfies $`2t^2=t+4`$ and $`\tfrac32\lt t\lt 2`$, so this set needs more than the four-point constant $`\tfrac32`$. The map $`z\mapsto(1-z)/(1+z)`$ sends $`0,1,\omega,\omega^2`$, with $`\omega=\tfrac{-1+i\sqrt3}2`$, to $`1,0,-i\sqrt3,i\sqrt3`$, and its value $`-1`$ at $`\infty`$ completes $`S`$: up to this map, $`S`$ is the set of the five vertices $`0,\infty,1,\omega,\omega^2`$ of a triangular bipyramid. The theorem concerns $`S`$, its finite images and their conjugates; the set $`\{0,\infty,1,\omega,\omega^2\}`$ itself is not a set of eigenvalues. Whether $`c_5=t`$, that is, whether every five-point set has least constant at most $`t`$, is the next question.

## How the proof works

- **Commutators as a Schur multiplier.** With the spectral projections $`P_i`$ of $`A`$ at the points $`a_i`$, $`P_i(AX-XA)P_j=(a_i-a_j)P_iXP_j`$. So if $`M_{ij}(a_i-a_j)=\overline{a_i}-\overline{a_j}`$ for all $`i,j`$, then $`A^*X-XA^*=\sum_{i,j}M_{ij}P_i(AX-XA)P_j`$, in any unital C*-algebra.
- **A block Haagerup bound.** If $`M_{ij}=\sum_kd_ku_{ik}v_{jk}`$ with weights $`d_k\ge0`$, $`\sum_kd_k|u_{ik}|^2\le\alpha^2`$ and $`\sum_kd_k|v_{jk}|^2\le\beta^2`$ for all $`i,j`$, then $`\|\sum_{i,j}M_{ij}P_iZP_j\|\le\alpha\beta\|Z\|`$ for every complete family of orthogonal projections on a Hilbert space; the proof writes the sum as $`\sum_kd_kU_kZV_k`$ with diagonal $`U_k,V_k`$ and applies the Cauchy–Schwarz inequality twice.
- **The certificate.** For $`a=(0,1,-1,i\sqrt3,-i\sqrt3)`$ the note gives explicit weights $`d=(1,1,\tfrac{t-1}3,\tfrac{5-2t}{12},\tfrac{5-2t}{12})`$ and $`5\times5`$ matrices $`u,v`$ with entries in $`t`$ and $`\omega`$, such that $`\sum_kd_ku_{ik}v_{jk}`$ is the required multiplier, every row of $`u`$ has weighted square norm $`t^2`$, and every row of $`v`$ has weighted square norm $`1`$. These are 35 polynomial identities modulo $`2t^2-t-4`$ and $`\omega^2+\omega+1`$. The bound gives $`\|A^*X-XA^*\|\le t\|AX-XA\|`$ in every order.
- **The lower bound.** For $`A_5=\mathrm{diag}(0,1,-1,i\sqrt3,-i\sqrt3)`$ the explicit $`X`$ of our five-eigenvalue result makes $`A_5X-XA_5`$ a matrix with $`Y^*Y=4\cdot1`$ and $`A_5^*X-XA_5^*`$ a matrix with the eigenvalue $`-\tfrac{1+\sqrt{33}}2`$, so the ratio is at least $`t`$ in order five.
- **The orbit.** The constants of a set do not change under a nondegenerate fractional linear map finite on it, nor under conjugation (our five-eigenvalue result), which gives (c).

The certificate was found by complementary slackness against the lower-bound pair of $`A_5`$; the proof uses only the identities, which hold exactly. For example, at $`(i,j)=(0,3)`$, $`\sum_kd_ku_{0k}v_{3k}=-\tfrac12-\tfrac{4-t}6-\tfrac{t-1}6=-1`$, and indeed $`-1\cdot(0-i\sqrt3)=\overline0-\overline{i\sqrt3}`$; for the row $`u_1=(0,1,0,0,t+2)`$, $`1+\tfrac{5-2t}{12}(t+2)^2=1+\tfrac{t+2}2=t^2`$.

## Formal verification

Lean proves the theorem in all three parts, the checks of $`t`$, of $`S`$, of the map $`(1-z)/(1+z)`$ and of an example map $`1/(z-2)`$, the explicit ratio at least $`t`$ in order five, the block Haagerup bound on every Hilbert space, the spectral form of the commutator in a unital C*-algebra, and all identities of the certificate. The lower-bound matrices and the fractional linear and conjugation invariance are copied, file by file, from the Lean project of our five-eigenvalue result, and the spectral lemma adapts that of our four-point result to any finite index set. The definition of commutator Lipschitz functions and Theorem 3.3.2 of Aleksandrov and Peller, their inequality between the Schur multiplier norm and the Haagerup tensor norm (§2.3), and the theorem of Kamowitz are quoted, not formalized; the block bound proved here is a finite form of that inequality, and Lean uses neither the inequality of Aleksandrov and Peller nor its converse. The theorem is stated for matrices, not for operators on a Hilbert space.

[The exact constant of S and of its images](lean/BipyramidFuglede/Main.lean#L66 "BipyramidFuglede.main") · [The certificate identities](lean/BipyramidFuglede/Upper.lean#L26 "BipyramidFuglede.mult_eq") · [The block Haagerup bound](lean/BipyramidFuglede/Haagerup.lean#L60 "BipyramidFuglede.norm_block_sum_le") · [The upper bound t in every order](lean/BipyramidFuglede/Upper.lean#L175 "BipyramidFuglede.t_mem")

[Guide](GUIDE.pdf) · [Research note](bipyramid-fuglede.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BipyramidFuglede`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
