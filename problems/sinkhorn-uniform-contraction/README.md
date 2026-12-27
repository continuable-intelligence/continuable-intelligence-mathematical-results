# The sharp local contraction of Sinkhorn's algorithm for uniform marginals

We determine, in a precise form that we state, the sharp local contraction of a half-step of Sinkhorn's algorithm with uniform marginals in Hilbert's projective metric: over all $`n\times n`$ kernels with row and column sums one and cross ratios at most $`\kappa`$, the largest local factor at the fixed point is Birkhoff's constant $`\tanh(\tfrac14\log\kappa)=(\sqrt\kappa-1)/(\sqrt\kappa+1)`$ (Birkhoff's paper cited, not read) for even $`n`$ and for odd $`n`$ with $`(n-1)^2\le\kappa(n-3)^2`$, and otherwise the root of an explicit quadratic equation, which is strictly smaller for $`\kappa\gt1`$ (both are $`0`$ at $`\kappa=1`$). The strict comparison for general odd $`n\ge5`$ is not proved in Lean or in the note. The problem comes from a list of open problems drawn from the research literature; Birkhoff's theorem, in the form stated by Peyré and Cuturi, gives the factor $`(\sqrt\kappa-1)/(\sqrt\kappa+1)`$ for every $`n`$ and every pair of positive vectors, and the local linear rate of a full cycle is the second eigenvalue of the Jacobian [Related setting, Theorem 4.1 and Remark 4.15](https://arxiv.org/abs/1803.00567v4). For even $`n`$ and for $`n=3`$ the same number is the largest second singular value of such a kernel.

## Result

A kernel is an $`n\times n`$ matrix $`P`$ with positive entries; its cross ratios are $`P_{ik}P_{jl}/(P_{il}P_{jk})`$. Consider kernels with row and column sums one and all cross ratios at most $`\kappa\ge1`$. For them the potentials $`0`$ are a fixed point of Sinkhorn's algorithm with uniform marginals, and a half-step in logarithmic variables is $`F(f)_i=-\log\sum_jP_{ij}e^{f_j}`$. Hilbert's metric between positive vectors is the oscillation $`\mathop{\mathrm{osc}}\nolimits v=\max v-\min v`$ of their logarithms. The local factor of $`P`$ is the infimum of the $`c\ge0`$ with $`\mathop{\mathrm{osc}}\nolimits F(f)\le c\mathop{\mathrm{osc}}\nolimits f`$ for all $`f`$ near $`0`$, and the second singular value of $`P`$ is its norm on the vectors with sum zero. Put $`T=(\sqrt\kappa-1)/(\sqrt\kappa+1)`$.

**Theorem.** Let $`n\ge2`$ and $`\kappa\ge1`$. If $`n`$ is even or $`(n-1)^2\le\kappa(n-3)^2`$, let $`t=T`$; otherwise let $`t`$ be the number with $`0\le t`$, $`t(n-2)\lt 1`$ and

```math
\kappa\,(n-1-2t)\,(n+1-2(n-1)t)=(n-1)(1+2t)(n+1+2t);
```

it exists and is unique. Then $`t`$ is the largest local factor of a kernel with row and column sums one and cross ratios at most $`\kappa`$. If $`n`$ is even or $`n=3`$, $`t`$ is also the largest second singular value of such a kernel.

Largest means attained: some kernel of the class has local factor exactly $`t`$, and none has more. For $`n=3`$ the equation is $`(1+2t)(2+t)=2\kappa(1-t)^2`$, and there $`t\lt T`$ for every $`\kappa\gt 1`$. The largest second singular value for odd $`n\ge5`$, non-uniform marginals and global rates are outside the theorem.

## How the proof works

- **Ergodic coefficient.** If the rows of $`P`$ sum to one and $`\sum_{k\in S}(P_{ik}-P_{jk})\le t`$ for all rows $`i,j`$ and column sets $`S`$, then $`\mathop{\mathrm{osc}}\nolimits (Pv)\le t\mathop{\mathrm{osc}}\nolimits v`$.
- **Odds of column sets.** For a column set $`S`$ the row sums $`g_r=\sum_{k\in S}P_{rk}`$ satisfy $`g_i(1-g_j)\le\kappa g_j(1-g_i)`$, obtained by summing the cross-ratio inequalities, lie in $`(0,1)`$, and add up to the integer $`|S|`$.
- **The largest difference.** Under these conditions $`g_i-g_j\le T`$ always. For odd $`n`$ the integer sum is the obstruction: with the sum at most $`(n-1)/2`$, the smallest value is at most $`(n-1-2d)/(2n)`$ when $`d=g_i-g_j`$, which bounds $`d`$ by the root of the quadratic, and the case $`d(n-2)\gt 1`$ is excluded when $`(n-1)^2\gt \kappa(n-3)^2`$.
- **Local factor and singular value.** For $`g=e^{f-\min f}`$, $`\mathop{\mathrm{osc}}\nolimits F(f)\le t(e^{\mathop{\mathrm{osc}}\nolimits f}-1)`$, so the local factor is at most $`t`$, with equality when some column set attains $`t`$. Applied to $`P`$ and $`P^{\mathsf T}`$, the ergodic bound forces every eigenvalue of $`P^{\mathsf T}P-\frac1nJ`$ to be at most $`t^2`$.
- **Extremal kernels.** For a vector $`g`$ with the odds condition and sum $`q`$, the kernel with $`P_{ij}=g_i/q`$ for $`j\le q`$ and $`(1-g_i)/(n-q)`$ otherwise has row and column sums one and cross ratios at most $`\kappa`$; choosing $`g`$ with two entries $`t`$ apart (and, for the singular value, $`Pv=tv`$) attains the bounds.

For $`n=3`$ and $`\kappa=4`$: $`T=1/3`$, while the quadratic $`2t^2-7t+2=0`$ gives $`t=(7-\sqrt{33})/4\approx0.3139`$, attained by the kernel with rows $`(a,\frac{1-a}2,\frac{1-a}2)`$, $`(b,\frac{1-b}2,\frac{1-b}2)`$ twice, $`a=(1+2t)/3`$, $`b=(1-t)/3`$, which has $`Pv=tv`$ for $`v=(2,-1,-1)`$ (our substitution into the construction of the note).

## Formal verification

Lean verifies the theorem as stated: for every $`n\ge2`$ and $`\kappa\ge1`$, existence and uniqueness of $`t`$, that $`t`$ is the greatest local factor over the class, and, for even $`n`$ and $`n=3`$, the greatest second singular value; it verifies every lemma, the extremal kernels and $`t\lt T`$ for $`n=3`$ and $`\kappa\gt1`$; the strict comparison $`t\lt T`$ for general odd $`n\ge5`$ is not proved in Lean or in the note. Cited from the literature, not formalized: Birkhoff's factor for every $`n`$ and every pair of positive vectors in the form of Theorem 4.1 of Peyré and Cuturi (read; Birkhoff's paper cited, not read), and their Remark 4.15 on the local rate of a full cycle; and the description of the oscillation seminorm as the infinitesimal Hilbert metric with Dobrushin's coefficient as its operator norm (Gaubert and Qu, of whom only the abstract was read). Cited, not read: Sinkhorn's theorem that every positive kernel has a scaling with row and column sums one, as reported by Peyré and Cuturi (Section 4.2). Reading of the source: we did not find the sharp value in the literature (search of 26 November 2026). Argued in the note: for uniform marginals the second eigenvalue of the Jacobian of Remark 4.15 is the square of the second singular value of the scaled kernel.

[Sharp local factor and second singular value](lean/SinkhornUniform/Final.lean#L185 "SinkhornUniform.main") · [Upper bound by the odds of column sets](lean/SinkhornUniform/Odds.lean#L80 "SinkhornUniform.sub_le_factor") · [Local factor from the ergodic coefficient](lean/SinkhornUniform/Local.lean#L83 "SinkhornUniform.localFactor_le") · [The extremal kernels](lean/SinkhornUniform/Final.lean#L14 "SinkhornUniform.exists_kernel")

[Guide](GUIDE.pdf) · [Research note](sinkhorn-uniform-contraction.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SinkhornUniform`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
