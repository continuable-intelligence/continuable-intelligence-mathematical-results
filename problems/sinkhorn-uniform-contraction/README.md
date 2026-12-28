# The sharp local contraction of Sinkhorn's algorithm for uniform marginals

We determine the largest local contraction factor $`t`$ of one Sinkhorn half-step at the fixed point for uniform marginals in Hilbert's projective metric. We consider positive $`n\times n`$ kernels with every row and column sum equal to one and cross ratios at most $`\kappa`$, where $`n\ge2`$ and $`\kappa\ge1`$. For this cap, the maximum equals Birkhoff's bound $`T=(\sqrt\kappa-1)/(\sqrt\kappa+1)`$ if $`n`$ is even or $`(n-1)^2\le\kappa(n-3)^2`$. Otherwise a quadratic determines $`t`$, and $`t\lt T`$ when $`\kappa\gt1`$. At $`\kappa=1`$, $`t=T=0`$.

Lean proves the strict comparison on the entire quadratic branch for $`\kappa\gt1`$. For even $`n`$ and for $`n=3`$, $`t`$ is also the largest second singular value.

Birkhoff's theorem, as stated by [Peyré and Cuturi, Theorem 4.1 and Remark 4.15](https://arxiv.org/abs/1803.00567v4), gives the bound $`T=\tanh(\tfrac14\log\kappa)`$ for every pair of positive vectors. Their remark relates the local linear rate of a full cycle to the second eigenvalue of the Jacobian.

## Result

A kernel is an $`n\times n`$ matrix $`P`$ with positive entries; its cross ratios are $`P_{ik}P_{jl}/(P_{il}P_{jk})`$. Consider kernels with row and column sums one and all cross ratios at most $`\kappa\ge1`$. For them the potentials $`0`$ are a fixed point of Sinkhorn's algorithm with uniform marginals, and a half-step in logarithmic variables is $`F(f)_i=-\log\sum_jP_{ij}e^{f_j}`$. Hilbert's metric between positive vectors is the oscillation $`\mathop{\mathrm{osc}}\nolimits v=\max v-\min v`$ of their logarithms. The local factor of $`P`$ is the infimum of the $`c\ge0`$ with $`\mathop{\mathrm{osc}}\nolimits F(f)\le c\mathop{\mathrm{osc}}\nolimits f`$ for all $`f`$ near $`0`$, and the second singular value of $`P`$ is its norm on the vectors with sum zero. Put $`T=(\sqrt\kappa-1)/(\sqrt\kappa+1)`$.

**Theorem.** Let $`n\ge2`$ and $`\kappa\ge1`$. If $`n`$ is even or $`(n-1)^2\le\kappa(n-3)^2`$, let $`t=T`$; otherwise let $`t`$ be the number with $`0\le t`$, $`t(n-2)\lt 1`$ and

```math
\kappa\,(n-1-2t)\,(n+1-2(n-1)t)=(n-1)(1+2t)(n+1+2t);
```

it exists and is unique. Then $`t`$ is the largest local factor of a kernel with row and column sums one and cross ratios at most $`\kappa`$. If $`n`$ is even or $`n=3`$, $`t`$ is also the largest second singular value of such a kernel.

The largest local factor is attained for every $`n\ge2`$. The same $`t`$ bounds the second singular value from above for every such kernel. The exact maximum of the second singular value for odd $`n\ge5`$ with $`\kappa\gt1`$ is a separate question, as are non-uniform marginals and global rates.

**Comparison with Birkhoff's bound.** At $`\kappa=1`$, $`t=0`$ satisfies the defining conditions in either branch, so uniqueness gives $`t=T=0`$. For $`\kappa\gt1`$ the only case to check is the quadratic branch. Here $`n`$ is odd, $`n\ge3`$ and $`(n-1)^2\gt\kappa(n-3)^2`$. The equation excludes $`t=0`$ and the root condition gives $`0\lt t\lt 1/(n-2)\le1`$.

Write $`B=(n-1-2t)(n+1-2(n-1)t)`$. The equation gives $`\kappa B=(n-1)(1+2t)(n+1+2t)\gt0`$, hence $`B\gt0`$. Subtracting $`B`$ from both sides gives $`(\kappa-1)B=4n^2t`$. Thus

```math
\begin{aligned}
B\big[\kappa(1-t)^2-(1+t)^2\big]
&=(\kappa-1)B(1-t)^2-4tB\\
&=4t\big[n^2(1-t)^2-B\big]\\
&=4t\big[1-(n-2)t\big]^2\gt0.
\end{aligned}
```

Multiplying by $`n^2/B`$ gives the identity used in `quadratic_lt_birkhoff`. It also follows by expanding the defining equation directly.

```math
n^2\big[\kappa(1-t)^2-(1+t)^2\big]
=(\kappa-1)\big[1-(n-2)t\big]^2\gt0.
```

Since $`1-t\gt0`$ and $`1+t\gt0`$, taking positive square roots gives $`\sqrt\kappa(1-t)\gt1+t`$. Rearranging yields $`(\sqrt\kappa+1)t\lt\sqrt\kappa-1`$, so $`t\lt T`$.

For $`n=3`$ the quadratic branch always applies. Its equation $`(1+2t)(2+t)=2\kappa(1-t)^2`$ gives $`\kappa(1-t)^2-(1+t)^2=t/2`$ directly. At the threshold $`(n-1)^2=\kappa(n-3)^2`$ the first branch applies and $`t=T`$.

## How the proof works

- **Ergodic coefficient.** If the rows of $`P`$ sum to one and $`\sum_{k\in S}(P_{ik}-P_{jk})\le t`$ for all rows $`i,j`$ and column sets $`S`$, then $`\mathop{\mathrm{osc}}\nolimits (Pv)\le t\mathop{\mathrm{osc}}\nolimits v`$.
- **Odds of column sets.** For a nonempty proper column set $`S`$ the row sums $`g_r=\sum_{k\in S}P_{rk}`$ satisfy $`g_i(1-g_j)\le\kappa g_j(1-g_i)`$, obtained by summing the cross-ratio inequalities, lie in $`(0,1)`$, and add up to the integer $`|S|`$.
- **The largest difference.** The odds bound gives $`d=\max g-\min g\le T`$. On the quadratic branch replace $`g`$ by $`1-g`$ if necessary so the sum is at most $`(n-1)/2`$. Thus $`n\min g+d\le(n-1)/2`$. The branch condition gives $`(n-3)\sqrt\kappa\lt n-1`$, or equivalently $`T\lt1/(n-2)`$, so $`\min g\le(n-1-2d)/(2n)\le(1-d)/2`$. Substituting this bound for the minimum in the odds estimate gives $`4n^2d\le(\kappa-1)(n-1-2d)(n+1-2(n-1)d)`$. The left side increases and the right side is nonincreasing on this interval. Equality at $`t`$ gives $`d\le t`$.
- **Local factor and singular value.** For $`g=e^{f-\min f}`$, $`\mathop{\mathrm{osc}}\nolimits F(f)\le t(e^{\mathop{\mathrm{osc}}\nolimits f}-1)`$, so the local factor is at most $`t`$, with equality when some column set attains $`t`$. Applied to $`P`$ and $`P^{\mathsf T}`$, the ergodic bound forces every eigenvalue of $`P^{\mathsf T}P-\frac1nJ`$ to be at most $`t^2`$.
- **Extremal kernels.** For a vector $`g`$ with entries in $`(0,1)`$, the odds condition and integer sum $`0\lt q\lt n`$, the kernel with $`P_{ij}=g_i/q`$ for $`j\le q`$ and $`(1-g_i)/(n-q)`$ otherwise has row and column sums one and cross ratios at most $`\kappa`$; choosing $`g`$ with two entries $`t`$ apart (and, for the singular value, $`Pv=tv`$) attains the bounds.

For $`n=3`$ and $`\kappa=4`$, $`T=1/3`$, while the quadratic $`2t^2-7t+2=0`$ gives $`t=(7-\sqrt{33})/4\approx0.3139`$, attained by the kernel with rows $`(a,\frac{1-a}2,\frac{1-a}2)`$, $`(b,\frac{1-b}2,\frac{1-b}2)`$ twice, $`a=(1+2t)/3`$, $`b=(1-t)/3`$, which has $`Pv=tv`$ for $`v=(2,-1,-1)`$ (our substitution into the construction of the note).

## Formal verification

Lean verifies Theorem 1 and Lemmas 2–6, including the constructions attaining the local bound. For every $`n\ge2`$ and $`\kappa\ge1`$, the second singular value is at most $`t`$. Lean verifies attainment of this bound for even $`n`$ and for $`n=3`$. At $`\kappa=1`$, `isFactor_one` and uniqueness give $`t=T=0`$. For $`\kappa\gt1`$, `quadratic_lt_birkhoff` proves $`t\lt T`$ for every odd $`n\ge3`$ with $`\kappa(n-3)^2\lt(n-1)^2`$. The theorem `three_lt_birkhoff` gives the dimension-three case directly.

Cited from the literature, not formalized: Birkhoff's factor for every $`n`$ and every pair of positive vectors in the form of Theorem 4.1 of Peyré and Cuturi (read; Birkhoff's paper cited, not read), and their Remark 4.15 on the local rate of a full cycle; and the description of the oscillation seminorm as the infinitesimal Hilbert metric with Dobrushin's coefficient as its operator norm (Gaubert and Qu, of whom only the abstract was read). Cited, not read: Sinkhorn's theorem that every positive kernel has a scaling with row and column sums one, as reported by Peyré and Cuturi (Section 4.2). Reading of the source: we did not find the sharp value in the literature (search of 26 November 2026). The note also states that for uniform marginals the second eigenvalue of the Jacobian of Remark 4.15 is the square of the second singular value of the scaled kernel.

[Sharp-factor theorem statement](lean/SinkhornUniform/Statement.lean#L51 "SinkhornUniform.Statement") · [Piecewise definition of the factor](lean/SinkhornUniform/Statement.lean#L43 "SinkhornUniform.IsFactor") · [Zero factor at unit cap](lean/SinkhornUniform/Sanity.lean#L31 "SinkhornUniform.isFactor_one") · [Strict comparison on the quadratic branch above unit cap](lean/SinkhornUniform/Sanity.lean#L61 "SinkhornUniform.quadratic_lt_birkhoff") · [Strict comparison in dimension three above unit cap](lean/SinkhornUniform/Sanity.lean#L38 "SinkhornUniform.three_lt_birkhoff") · [Sharp half-step factor and singular value in the stated dimensions](lean/SinkhornUniform/Final.lean#L185 "SinkhornUniform.main") · [Upper bound by the odds of column sets](lean/SinkhornUniform/Odds.lean#L80 "SinkhornUniform.sub_le_factor") · [Local factor from the ergodic coefficient](lean/SinkhornUniform/Local.lean#L83 "SinkhornUniform.localFactor_le") · [Extremal kernel for the local factor](lean/SinkhornUniform/Final.lean#L14 "SinkhornUniform.exists_kernel") · [Second singular value bound in every dimension](lean/SinkhornUniform/Main.lean#L156 "SinkhornUniform.secondValue_le_factor") · [Attainment for even dimensions and dimension three](lean/SinkhornUniform/Final.lean#L115 "SinkhornUniform.exists_kernel_second")

[Guide](GUIDE.pdf) · [Research note](sinkhorn-uniform-contraction.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SinkhornUniform`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
