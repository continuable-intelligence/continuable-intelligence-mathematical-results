# The Fuglede inequality for normal matrices with at most four eigenvalues

We prove a precise form, stated by us, of the quantitative Fuglede–Putnam question for normal matrices with few eigenvalues: for every normal matrix $`A`$ of any order with at most four distinct eigenvalues and every matrix $`X`$ of that order, $`\|A^*X-XA^*\|\le\tfrac32\|AX-XA\|`$ in the operator norm, the constant $`\tfrac32`$ is the least one already for order four, and for four given distinct eigenvalues the least constant is the sum of the sines of the half-angles of the triangle whose sides are the three products of opposite distances. The problem comes from a list of open problems drawn from the research literature, which asks for sharp finite-dimensional ratios of these two norms; the question of the least constant for four points is ours. Aleksandrov and Peller call the least such constant over the normal operators with spectrum in a closed set $`F`$ the commutator Lipschitz constant of $`\bar z`$ on $`F`$ [Related setting, §3.1](https://arxiv.org/abs/1611.01593v1); by a theorem of Kamowitz (1967), if the two norms agree for all $`X`$ then the spectrum lies on a circle or a line; the note argues the converse and, since three points always lie on a circle or a line, concludes that four eigenvalues is the smallest case in which the constant exceeds one. In a search of 24 November 2026 neither the value for four points nor the number $`\tfrac32`$ was found.

## Result

Matrices carry the operator norm of the Euclidean spaces and $`A^*`$ is the conjugate transpose. A seminorm $`\nu`$ on the matrices of order $`n`$ is unitarily invariant if $`\nu(UX)=\nu(X)=\nu(XU)`$ for all $`X`$ and all unitary $`U`$. For four distinct points $`a_0,a_1,a_2,a_3\in\mathbb C`$ put

```math
s_0=(a_0-a_1)(a_2-a_3),\qquad s_1=(a_0-a_2)(a_3-a_1),\qquad s_2=(a_0-a_3)(a_1-a_2).
```

These numbers are nonzero and $`s_0+s_1+s_2=0`$, so they are the sides of a triangle, possibly degenerate, whose side lengths are the three products of opposite distances (the Ptolemy triangle). Let $`\theta_k\in[0,\pi]`$ be the angle between $`s_k`$ and $`-s_{k+1}`$ (indices modulo three) and

```math
\Sigma(a)=\sin\tfrac{\theta_0}2+\sin\tfrac{\theta_1}2+\sin\tfrac{\theta_2}2 .
```

**Theorem.** (a) The least $`c`$ with $`\|A^*X-XA^*\|\le c\|AX-XA\|`$ for all $`n`$, all normal $`A`$ of order $`n`$ with at most four distinct eigenvalues and all $`X`$ of order $`n`$ is $`\tfrac32`$; it is also the least $`c`$ for $`n=4`$ alone. (b) For distinct $`a_0,\dots,a_3`$, the least $`c`$ for all $`n`$, all normal $`A`$ of order $`n`$ with eigenvalues in $`\{a_0,\dots,a_3\}`$ and all $`X`$ is $`\Sigma(a)`$, and it is also the least $`c`$ for the single matrix $`A=\mathrm{diag}(a_0,\dots,a_3)`$ and all $`X`$ of order four. (c) If $`\nu`$ is a unitarily invariant seminorm on the matrices of order $`n`$ and $`A,B`$ are normal matrices of order $`n`$ with at most four distinct eigenvalues together, then $`\nu(A^*X-XB^*)\le\tfrac32\,\nu(AX-XB)`$ for all $`X`$. (d) If $`A,B`$ are bounded normal operators on a complex Hilbert space and the union of their spectra has at most four points, then $`\|A^*X-XB^*\|\le\tfrac32\|AX-XB\|`$ for all bounded $`X`$.

Parts (c) and (d) are upper bounds. Further, $`1\le\Sigma(a)\le\tfrac32`$; $`\Sigma(a)=1`$ exactly when the cross-ratio $`(a_0-a_1)(a_2-a_3)/((a_0-a_2)(a_3-a_1))`$ is real, for example for $`1,i,-1,-i`$; and $`\Sigma(a)=\tfrac32`$ exactly when $`|s_0|=|s_1|=|s_2|`$, for example for $`0,1,\omega,\omega^2`$ with $`\omega=(-1+i\sqrt3)/2`$. Normality cannot be dropped: for the $`2\times2`$ matrix $`A=X`$ with the single nonzero entry $`1`$ in the upper right corner, $`AX=XA`$ while $`A^*X\ne XA^*`$.

## How the proof works

- **Square roots of the sides.** The unit vectors $`\overline{s_k}/|s_k|`$ with positive weights $`|s_k|`$ sum to zero. Their square roots $`u,v,w`$ can be chosen pairwise at an obtuse or right angle: $`\mathrm{Re}(u\bar v),\mathrm{Re}(v\bar w),\mathrm{Re}(w\bar u)\le0`$.
- **Half-angles.** From $`u^2+v^2=2\,\mathrm{Re}(u\bar v)\,uv`$ one reads $`\sin\frac{\theta_0}2=-\mathrm{Re}(u\bar v)`$, and similarly for the other two, so $`\Sigma(a)=\tfrac12(3-|u+v+w|^2)\le\tfrac32`$; the obtuse choice gives $`\Sigma(a)\ge1`$.
- **A gauge.** There are unimodular $`d_0,\dots,d_3`$ with $`\overline{a_i-a_j}=(a_i-a_j)\,d_id_jM_{ij}`$, where $`M`$ has zero diagonal and the entries $`u^2,v^2,w^2`$ placed in the pattern of the Klein four-group (the entry for $`\{i,j\}`$ is $`u^2`$ on $`\{0,1\},\{2,3\}`$, $`v^2`$ on $`\{0,2\},\{1,3\}`$, $`w^2`$ on $`\{0,3\},\{1,2\}`$).
- **Three unitary terms.** Expanding $`M`$ over the three sign characters $`(1,1,-1,-1)`$, $`(1,-1,1,-1)`$, $`(1,-1,-1,1)`$ of the Klein group gives coefficients $`c_k`$ with $`|c_1|+|c_2|+|c_3|=\Sigma(a)`$. With the spectral projections of $`A`$ and $`B`$ this becomes $`A^*X-XB^*=\sum_kc_kU_k(AX-XB)V_k`$ with unitary $`U_k,V_k`$, in any unital C*-algebra. The triangle inequality and unitary invariance give the bound $`\Sigma(a)\le\tfrac32`$ in (b), (c) and (d).
- **The lower bound.** With a symmetric unitary Hadamard matrix $`H`$, the matrix $`K`$ of the same Klein pattern with entries $`-\tfrac{y+z}2,-\tfrac{z+x}2,-\tfrac{x+y}2`$ equals $`H\,\mathrm{diag}(-(x+y+z),x,y,z)\,H`$, so it has norm at most one when $`|x|,|y|,|z|,|x+y+z|\le1`$. The choice $`x=\overline{vw}`$, $`y=\overline{wu}`$, $`z=\overline{uv}`$ and the gauge give an $`X`$ with $`\|AX-XA\|\le1`$ for which every row of $`A^*X-XA^*`$ sums to $`\Sigma(a)`$, so $`(1,1,1,1)`$ is an eigenvector with eigenvalue $`\Sigma(a)`$.
- **The extremes.** $`\Sigma(a)=\tfrac32`$ forces $`u+v+w=0`$ and then equal side lengths; $`\Sigma(a)=1`$ forces one of $`u\bar v,v\bar w,w\bar u`$ to be $`-1`$, which is the reality of the cross-ratio.

For the eigenvalues $`0,1,\omega,\omega^2`$ the three sides have length $`\sqrt3`$ and the Ptolemy triangle is equilateral, so $`\Sigma=3\sin\frac\pi6=\tfrac32`$. The note gives an explicit extremal matrix: $`X_{ij}=3(a_i-a_j)`$ when $`i=0`$ or $`j=0`$ and $`X_{ij}=a_i-a_j`$ otherwise. Then $`\|AX-XA\|=6`$, while every off-diagonal entry of $`A^*X-XA^*`$ equals $`3`$, every row sums to $`9`$, and $`\|A^*X-XA^*\|=9=\tfrac32\cdot6`$.

## Formal verification

Lean proves the whole theorem: the least constant $`\tfrac32`$ for all orders and for order four, the least constant $`\Sigma(a)`$ for every four distinct points and for their diagonal matrix, the bound in every unitarily invariant seminorm for pairs, and the bound for pairs of bounded normal operators on an arbitrary complex Hilbert space. It also proves the values $`1\le\Sigma(a)\le\tfrac32`$ with both equality cases, the explicit extremal matrix with norms $`6`$ and $`9`$, the representation by three unitary terms in a unital C*-algebra, every lemma of the argument, and the necessity of normality. Cited from the literature, not formalized: the theorem of Kamowitz and his sentence on four points on a circle or a line; Proposition 1 and Lemma 5 of Moore and Weiss; the definition of commutator Lipschitz functions and Theorems 3.1.10 and 3.3.2 of Aleksandrov and Peller, and Corollary 4.2 and Theorem 4.8 of their 2011 paper; Proposition 5.5(i) of Kissin and Shulman; the theorem of Weiss on the Hilbert–Schmidt norm; Corollary 4.3 of Johnson and Williams. Reading of the source: that the earlier bound $`2`$ for four points is Lemma 7.4 of Aleksandrov applied to three of them and the fourth, and that the bound $`2`$ for diagonal matrices of order four is contained in the proof of Theorem 2 of Holbrook, Johnston and Schoch; the parts of the sources read; and the search of 24 November 2026. Argued in the note: the converse of Kamowitz's theorem, and hence that four is the least number of eigenvalues for which the two norms can differ.

[The least constants 3/2 and Σ(a)](lean/FourPointFuglede/Main.lean#L38 "FourPointFuglede.main") · [Upper bound through three unitary terms](lean/FourPointFuglede/Upper.lean#L211 "FourPointFuglede.norm_le") · [A matrix attaining Σ(a)](lean/FourPointFuglede/Lower.lean#L80 "FourPointFuglede.exists_extremal") · [The extremal pair with norms 6 and 9](lean/FourPointFuglede/Extras.lean#L239 "FourPointFuglede.extremal_commutators")

[Guide](GUIDE.pdf) · [Research note](four-point-fuglede.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `FourPointFuglede`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
