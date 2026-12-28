# Degree of a polynomial barrier against the safety margin

We ask how much polynomial degree is needed to separate a trajectory of the planar field $`(-x,-\lambda y)`$ from a vertical dilation of one of its arcs. Fix $`0\lt a\lt1`$ and an irrational $`\lambda\gt0`$ that is not a Liouville number. For $`0\lt\delta\le1/3`$, any polynomial separating the trajectory through $`(1,1)`$ from the unsafe arc $`y=(1+\delta)x^\lambda`$ over $`[a,1]`$ has degree at least $`c\sqrt{\log(1/\delta)/\log\log(1/\delta)}`$. We construct an exponential barrier of rate $`\lambda`$ and degree at most $`C\log(1/\delta)`$. The constants depend on $`\lambda`$ and $`a`$.

**Related work.** Yuxiang Zhao, Tianqi Zhao and Ting Gan bound polynomial barrier degree under additive disturbances ([arXiv:2612.07542v1](https://arxiv.org/abs/2612.07542v1), 4 December 2026, Theorem 1). For fixed structural bounds and safety at disturbance radius $`\varepsilon`$, they give an $`O(1/\varepsilon)`$ degree bound for certificates at radius $`\varepsilon/2`$, with matching worst-case examples in discrete and continuous time. Their converse Lyapunov study ([arXiv:2612.03890v1](https://arxiv.org/abs/2612.03890v1), 2 December 2026, Theorem 2) gives exponential worst-case degree in the Lipschitz-to-decay ratio for strict polynomial Lyapunov functions on a ball in two specified regimes of dimension and field degree, for fixed overshoot greater than one.

Our formulation of 11 December 2026 keeps the vector field fixed and varies the unsafe arc. Here $`\delta`$ measures vertical dilation. There is no disturbance, and the lower bound needs only a sign condition on the two curves. [Ahmadi and Parrilo](https://arxiv.org/abs/1308.6833v1) use an irrational exponent in a related Lyapunov argument.

## Result

Let $`\lambda\gt 0`$, $`0\lt a\lt 1`$ and $`\delta\gt 0`$. The field $`f(x,y)=(-x,-\lambda y)`$ has the trajectory $`(e^{-t},e^{-\lambda t})`$, $`t\ge0`$, from $`(1,1)`$, which is the curve $`y=x^\lambda`$, $`0\lt x\le1`$. Let

```math
U_\delta=\{(x,(1+\delta)x^\lambda):a\le x\le1\},\qquad X=[0,1]\times[0,2].
```

A function $`B`$ separates with margin $`\delta`$ if $`B\le0`$ on the trajectory and $`B\gt 0`$ on $`U_\delta`$. A polynomial $`B`$ is an exponential barrier of rate $`\mu`$ if $`B(1,1)\le0`$, $`B\gt 0`$ on $`U_\delta`$ and $`\nabla B\cdot f\le-\mu B`$ on $`X`$; every exponential barrier separates. The degree is the total degree.

**Theorem 1.** Let $`\lambda\gt 0`$ be irrational and not a Liouville number and $`0\lt a\lt 1`$. There are $`c,C\gt 0`$ such that for all $`0\lt \delta\le\frac13`$ some exponential barrier of rate $`\lambda`$ has degree at most $`C\log(1/\delta)`$, and every polynomial $`B`$ that separates satisfies

```math
\deg B\ \ge\ c\,\sqrt{\frac{\log(1/\delta)}{\log\log(1/\delta)}} .
```

**Theorem 2.** If $`V`$ is a finite-dimensional space of functions continuous on $`X`$ in which every element vanishing on the arc $`\{(x,x^\lambda):a\le x\le1\}`$ vanishes on $`X`$, then no element of $`V`$ separates for all small $`\delta`$. Some element of the span of $`1`$, $`y`$, $`x^\lambda`$ separates for every $`\delta`$.

**Theorem 3.** The number $`\lambda`$ is irrational if and only if, for every $`d`$, no polynomial of degree at most $`d`$ separates once $`\delta`$ is small enough. If $`\lambda=p/q`$, then $`y^q-(1+\delta/2)^qx^p`$ is an exponential barrier of rate $`p`$ for every $`\delta\gt 0`$.

The bounds of Theorem 1 hold in particular for every irrational algebraic $`\lambda\in(0,1)`$. The lower bound concerns every polynomial that separates, so it applies to exponential barriers of every rate.

## How the proof works

- **Along the curves.** On $`y=s\,x^\lambda`$ a polynomial $`B=\sum b_{ij}x^iy^j`$ becomes $`\sum b_{ij}s^jx^{i+\lambda j}`$, a sum of powers of $`x`$ with exponents $`i+\lambda j`$.
- **Separated exponents.** For irrational, non-Liouville $`\lambda`$ there are $`\kappa,\nu`$ with $`|i-\lambda j|\ge\kappa j^{-\nu}`$. So the at most $`(d+1)^2`$ exponents of a polynomial of degree $`d`$ are at most $`(1+\lambda)d`$ and pairwise at distance at least $`\kappa(d+1)^{-\nu}`$.
- **Coefficients from values.** If $`|\sum_kb_kz_k^n|\le M`$ for $`0\le n\lt D`$ at points $`z_k\in[-1,1]`$ at mutual distance at least $`\gamma`$, then every $`|b_k|\le(2/\gamma)^{D-1}M`$. Sampling at $`x_n=e^{-n\tau}`$ turns the separation $`B(x,x^\lambda)\le0\lt B(x,(1+\delta)x^\lambda)`$ into $`\delta\ge\exp(-C(d+1)^2\log(d+2))`$, and taking logarithms gives the lower bound.
- **The upper bound.** For $`0\lt \lambda\lt 1`$ let $`p_n`$ be the Taylor polynomial of $`x^\lambda`$ at $`1`$. Then $`x\,p_n'-\lambda p_n=-(n+1)w_n(1-x)^n\le0`$ with nonnegative weights $`w_n`$, and $`p_n\le(1+(1-a)^n/a^2)x^\lambda`$ on $`[a,1]`$. So $`B=y-p_n(x)`$ is an exponential barrier of rate $`\lambda`$ once $`(1-a)^n/a^2\lt \delta`$, of degree $`O(\log(1/\delta))`$. For $`\lambda=m+b`$ one uses $`y-x^mp_n(x)`$.
- **Compactness.** Theorem 2 follows from a limit of normalized separating functions, which must vanish on the arc. Theorem 3 combines the coefficient estimate for irrational $`\lambda`$ with the explicit rational barrier.

For $`a=\tfrac12`$ and $`\delta=\tfrac13`$ the condition $`(1-a)^n/a^2=4\cdot2^{-n}\lt \tfrac13`$ holds from $`n=4`$ on. So $`y-p_4(x)`$ is an exponential barrier of degree $`4`$ for every $`\lambda\in(0,1)`$, with $`x^\lambda\le p_4(x)\le\tfrac54x^\lambda\lt \tfrac43x^\lambda`$ on $`[\tfrac12,1]`$. At $`\delta=10^{-3}`$ the same construction needs $`n=12`$.

## Formal verification

Lean proves Theorems 1–3, the proposition on the margin, all lemmas, the statement on algebraic $`\lambda`$, and the facts that the trajectory solves the equation and that barriers separate. Its main form of Theorem 1 takes $`0\lt \lambda\lt 1`$, and a further theorem gives the general case. The upper bound is proved for every positive non-integer $`\lambda`$. The literature comparisons are outside the formal proof. The compactness mechanism of Theorem 2 is that of Ahmadi and Parrilo for polynomial Lyapunov functions. Exponential barriers are those of Kong, He, Song, Hung and Gu. Coman and Poletsky estimate polynomials along exponential curves in the complex disc, with Diophantine exponents; this is the analogue of the estimate behind the lower bound, and barriers and margins do not occur there.

[Both bounds on the least degree, 0 < λ < 1](lean/BarrierDegreeMargin/Main.lean#L16 "BarrierDegreeMargin.main") · [Every irrational non-Liouville λ](lean/BarrierDegreeMargin/General.lean#L143 "BarrierDegreeMargin.bounds_all") · [Finite-dimensional classes fail](lean/BarrierDegreeMargin/Main.lean#L32 "BarrierDegreeMargin.main_class") · [Unbounded degree exactly for irrational λ](lean/BarrierDegreeMargin/Main.lean#L37 "BarrierDegreeMargin.main_irrational")

[Guide](GUIDE.pdf) · [Research note](barrier-degree-margin.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BarrierDegreeMargin`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
