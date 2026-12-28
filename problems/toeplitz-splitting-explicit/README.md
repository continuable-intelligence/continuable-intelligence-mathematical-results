# Splitting of the singular values of banded Toeplitz matrices with explicit constants

We prove a precise form, stated by us, of the splitting of the singular values of banded Toeplitz matrices with explicit constants valid for every order $`n`$. For a symbol $`b(z)=z^\kappa c(z)`$ whose factor $`c`$ has values on the unit circle with convex hull at distance $`d\gt 0`$ from the origin, all but the last $`|\kappa|`$ singular values of $`T_n(b)`$ are at least $`d`$. The last $`|\kappa|`$ singular values are at most an explicit constant times an explicit exponential in $`n`$. The splitting phenomenon of Roch and Silbermann (cited, not read, as reported by Böttcher and Grudsky and by Böttcher) and the exponential decay of Böttcher and Grudsky are known, the latter with a constant that is not given. Beyond the triangular case of Reichel and Trefethen and the case $`\kappa=0`$, we found no explicit constant in the sources read, and no question asking for one. Perturbations within the same band were studied by Böttcher, Grudsky and Kozak [Related work](https://doi.org/10.1007/978-3-0348-8199-9_7).

## Result

Let $`c(z)=\sum_mc_mz^m`$ be a Laurent polynomial, $`T_n(c)=(c_{i-j})_{i,j=0}^{n-1}`$, $`\|c\|_r=\sup_{|z|=r}|c(z)|`$, and $`d_r(c)=\mathop{\mathrm{dist}}\nolimits (0,\mathop{\mathrm{conv}}\nolimits \{c(z):|z|=r\})`$. Order the singular values $`\sigma_0\ge\sigma_1\ge\cdots`$, put $`\sigma_i=0`$ for $`i\ge n`$, and let $`q_n(\gamma)=e^{-|\gamma|(n+1-|\kappa|)}`$. For $`\kappa\in\mathbb Z`$, $`b=z^\kappa c`$ and every $`n\ge0`$:

- (i) $`\sigma_i(T_n(b))\ge d_1(c)`$ if $`i+|\kappa|\lt n`$.
- (ii) For every real $`\gamma`$ with $`\kappa\gamma\le0`$ and $`d_{e^\gamma}(c)\gt0`$, $`\sigma_i(T_n(b))\le\frac{\|c\|_1^2}{d_{e^\gamma}(c)}q_n(\gamma)`$ if $`n\le i+|\kappa|`$.
- (iii) Suppose $`d=d_1(c)\gt0`$ and let $`s\ge0`$ be an integer with $`c_m=0`$ for $`|m|\gt s`$. Write $`S(c)=\sum_{m\ne0}|c_m|`$. Set $`\gamma_0=0`$ if $`s=0`$ or $`S(c)=0`$. Otherwise set $`\gamma_0=\frac1s\log\bigl(1+\frac d{2S(c)}\bigr)`$. Then $`\sigma_i(T_n(b))\le\frac{2\|c\|_1^2}d\,q_n(\gamma_0)`$ if $`n\le i+|\kappa|`$.
- (iv) For every matrix $`E`$ both bounds hold for $`T_n(b)+E`$ up to $`\|E\|`$.
- (v) For a Laurent polynomial $`e`$, put $`A=T_n(b)+T_n(e)`$. If $`i+|\kappa|\lt n`$, then $`\sigma_i(A)\ge d_1(c)-\|e\|_1`$. For every real $`\gamma`$ with $`\kappa\gamma\le0`$ and $`D_\gamma=d_{e^\gamma}(c)-e^{-\kappa\gamma}\|e\|_{e^\gamma}\gt0`$, we have $`\sigma_i(A)\le\frac{(\|c\|_1+\|e\|_1)^2}{D_\gamma}\,q_n(\gamma)`$ if $`n\le i+|\kappa|`$. For fixed $`\gamma\ne0`$ satisfying these conditions, this upper bound decays exponentially in $`n`$.

The condition $`d_1(c)\gt 0`$ makes $`b`$ a symbol of winding number $`\kappa`$ about the origin. For nonzero $`\kappa`$ the theorem bounds the smallest singular values from above only. No sharpness of the constants or exponents is claimed.

## How the proof works

- **The symbol bounds every finite section.** Averaging over $`L`$-th roots of unity, $`L`$ larger than the band plus $`n`$, writes $`x^*T_N(c)x/\|x\|^2`$ as a convex combination of values $`c(w)`$. So $`d_1(c)\|x\|\le\|T_N(c)x\|\le\|c\|_1\|x\|`$.
- **Singular values from subspaces.** A lower bound on a subspace of dimension greater than $`i`$ bounds $`\sigma_i`$ from below. An upper bound on a subspace of dimension at least $`N-i`$ bounds it from above. Weyl's inequality handles $`E`$.
- **Negative index.** For $`b=z^{-k}c`$, $`T_n(b)`$ consists of the lower rows of $`T_{n+k}(c)`$ restricted to the first $`n`$ coordinates. Vectors whose first $`k`$ rows vanish give (i).
- **Exponential smallness.** For $`r\ge1`$ with $`d_r(c)\gt0`$, put $`\theta=\|c\|_1 r^{-(n+1-k)}/d_r(c)`$. If $`\theta\ge1`$, the norm bound $`\|T_n(b)\|\le\|c\|_1`$ suffices. Otherwise, let $`W`$ consist of the vectors $`y=(y',y'')\in\mathbb C^n\times\mathbb C^k`$ for which the lower $`n`$ rows of $`T_{n+k}(c)y`$ vanish. Rescaling coordinates by $`r^j`$ gives $`\|y''\|\le\theta\|y\|`$. Since $`\theta\lt1`$, projection onto $`y'`$ is injective on $`W`$. On its image, of dimension at least $`k`$, we have $`\|T_n(b)y'\|\le\|c\|_1\theta\|y'\|`$.
- **Positive index and admissible exponents.** Reversing rows and columns replaces $`c(z)`$ by $`c(1/z)`$ and $`\kappa`$ by $`-\kappa`$. A perturbation of the circle by $`e^{\gamma}`$ moves the values of $`c`$ by at most $`\sum_{m\ne0}|c_m|(e^{s|\gamma|}-1)`$, which gives (iii).

For $`c=1+z/2`$ and $`b=z^{-1}c`$, the matrix $`T_n(b)`$ is upper bidiagonal with $`\tfrac12`$ on the diagonal and $`1`$ above it, and $`d_r(c)=1-\tfrac r2`$ for $`0\lt r\lt2`$. For $`n\ge1`$, all singular values but the smallest are at least $`\tfrac12`$, and the smallest is at most $`9\,(2/3)^n`$, from (iii) with $`\gamma_0=\log\frac32`$.

## Formal verification

Lean proves all five parts of the theorem for every Laurent polynomial $`c`$, every $`\kappa`$ and every order $`n`$, with the symbol bound, the subspace lemmas, the lemmas of the negative-index case, the reversal and the admissible exponents. It also proves the reading of the hypotheses: a half-plane criterion for $`d_r(c)`$, a continuous logarithm on the circle, and positivity of $`d_r(c)`$ near $`r=1`$. The bidiagonal example and a satisfiability witness for the hypotheses of (v) are checked as well. Outside Lean, cited from the literature: Theorem 1.1 and the exponent of a zero-free annulus of Böttcher and Grudsky, Theorem 1.3 of Böttcher, Theorem 2.2 of Reichel and Trefethen, Theorem 8.1 of Böttcher, Grudsky and Silbermann, and the abstract of Böttcher, Grudsky and Kozak. Cited, not read: the splitting of Roch and Silbermann, as reported by Böttcher and Grudsky and by Böttcher, and the theorem of Brown and Halmos. Our reading of the sources: that the case of distance zero of Theorem 8.1 of Böttcher, Grudsky and Silbermann is the theorem of Brown and Halmos, and that beyond the triangular case and $`\kappa=0`$ no explicit constant, and no question asking for one, was found (search of 24 November 2026). The exponent of (ii) and the exponent of a zero-free annulus are not compared.

[Splitting with explicit constants](lean/ToeplitzSplitting/Main.lean#L254 "ToeplitzSplitting.main") · [Lower bound by the symbol](lean/ToeplitzSplitting/Main.lean#L72 "ToeplitzSplitting.gap_le_sv") · [Exponentially small last singular values](lean/ToeplitzSplitting/Main.lean#L104 "ToeplitzSplitting.sv_le") · [Small Toeplitz perturbations](lean/ToeplitzSplitting/Main.lean#L228 "ToeplitzSplitting.sv_add_toeplitz_le")

[Guide](GUIDE.pdf) · [Research note](toeplitz-splitting-explicit.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ToeplitzSplitting`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
