# A logarithmic lower bound for the balanced Nyman–Beurling energy under a positivity constraint

We prove a precise form, stated by us, of the comparison asked for the positive balanced Nyman–Beurling energy: over finite signed Borel measures $`\alpha`$ on $`[1,N]`$ with $`\int a^{-1}\,d\alpha(a)=1`$ and $`q_\alpha(t)=1-\int\{t/a\}\,d\alpha(a)\ge0`$ for $`t\ge1`$, the infimum $`d_N^{+,2}`$ of $`\int_1^\infty q_\alpha(t)^2t^{-2}\,dt`$ satisfies $`\liminf_{N\to\infty}(\log N)\,d_N^{+,2}\ge4QS^2/(2S^2-Q)`$, a constant strictly above the coefficient $`2Q`$ that we prove for the same class without the sign condition, where $`S=2\sum m_\rho^2/|\rho|^2`$ and $`Q=\sum m_\rho^2/|\rho|^4`$ run over the zeros $`\rho=\tfrac12+i\tau`$, $`\tau\gt 0`$, of $`\zeta`$ with their multiplicities $`m_\rho`$, and no hypothesis on zeros off the critical line is used. The motivating question asks for this lower limit unconditionally and whether it strictly exceeds Burnol's unrestricted bound $`2+\gamma-\log(4\pi)`$; that bound comes from [Burnol, Theorem 1.3](https://arxiv.org/pdf/math/0103058v2#page=4) ([Adv. Math. 170 (2002), 56–70](https://doi.org/10.1006/aima.2001.2066)), and the value $`2+\gamma-\log(4\pi)`$ is its form under the Riemann hypothesis with simple zeros, as [Bettin, Conrey and Farmer, §1](https://arxiv.org/abs/1211.5191v1) state it. That constant belongs to Burnol's normalization, with the target $`\mathbf 1_{(0,1)}`$ and no balance condition; for the balanced class of the question the unrestricted bound is $`2Q`$, and our comparison is with $`2Q`$. The underlying approximation criterion is that of Nyman and Beurling (cited, not read, as quoted by Burnol).

## Result

Write $`\{x\}=x-\lfloor x\rfloor`$ and let $`N`$ be real. A finite signed Borel measure $`\alpha`$ on $`[1,N]`$ is *balanced* if $`\int a^{-1}\,d\alpha(a)=1`$, and *admissible* if moreover $`q_\alpha(t)\ge0`$ for all $`t\ge1`$. Put

```math
E(\alpha)=\int_1^\infty\frac{q_\alpha(t)^2}{t^2}\,dt,\qquad d_N^{+,2}=\inf_{\alpha\ \text{admissible}}E(\alpha),\qquad d_N^{2}=\inf_{\alpha\ \text{balanced}}E(\alpha),
```

with $`\inf\emptyset=+\infty`$, and $`L_+=\liminf_{N\to\infty}(\log N)\,d_N^{+,2}`$, $`L=\liminf_{N\to\infty}(\log N)\,d_N^{2}`$ in $`[0,\infty]`$. Let $`\rho=\tfrac12+i\tau`$, $`\tau\gt 0`$, run over the zeros of $`\zeta`$ on the critical line, each once, with analytic order $`m_\rho`$ and $`b_\rho=(\tfrac14+\tau^2)^{-1}=|\rho|^{-2}`$, and

```math
S=2\sum_\rho m_\rho^2b_\rho,\qquad Q=\sum_\rho m_\rho^2b_\rho^2 .
```

**Theorem 1 (the coefficient $`4QS^2/(2S^2-Q)`$ under positivity).** (a) The series $`\sum_\rho m_\rho^2b_\rho`$ converges. (b) $`L\ge2Q`$. (c) $`L_+\ge4QS^2/(2S^2-Q)`$. (d) $`2Q\lt 4QS^2/(2S^2-Q)`$.

Only zeros on the critical line enter, and nothing is assumed about the location of the other zeros. The constant of (c) equals $`2Q/(1-Q/(2S^2))`$, and $`0\lt Q\le S^2/4`$; substituting $`Q\le S^2/4`$, the factor $`(1-Q/(2S^2))^{-1}`$ lies in $`(1,8/7]`$. In the critical-line form of Burnol's bound, the sum over both signs of the ordinate is $`\sum_{\Re\rho=1/2} m_\rho^2/|\rho|^2=S`$. The zeros in a conjugate pair have the same order and modulus, so the sum restricted to $`\tau\gt 0`$ is $`S/2`$. The balanced bound $`2Q`$ comes from a change of target. In the balanced class the energy is the squared distance from $`\mathbf 1_{(0,1)}+x^{-1}\mathbf 1_{x\gt 1}`$ to the dilations, and at a critical zero this target pairs to $`1/\rho+1/(1-\rho)=1/(\rho(1-\rho))=b_\rho`$, a positive real number, in place of $`1/\rho`$.

**Proposition 2 (the classes are not empty).** For $`N\ge1`$ the Dirac measure $`\delta_1`$ is admissible, with $`q_{\delta_1}(t)=1-\{t\}`$, so $`d_N^{+,2}\le E(\delta_1)\lt \infty`$; for $`N\lt 1`$ the admissible class is empty and $`d_N^{+,2}=+\infty`$; for every $`N`$, $`d_N^2\le d_N^{+,2}`$.

Further questions are the value of $`L_+`$ and its comparison with $`2+\gamma-\log(4\pi)`$; the bound $`L_+\ge2Q+Q^2/S_1^2`$ with $`S_1=\sum_\rho m_\rho b_\rho`$; and the equality $`L=2Q`$, whose counterpart in Burnol's normalization Bettin, Conrey and Farmer prove under the Riemann hypothesis and a moment hypothesis on $`1/|\zeta'(\rho)|^2`$.

## How the proof works

Use the coordinate $`y=\log t`$ and the unitary map $`Uf(y)=e^{-y/2}f(e^{-y})`$ of $`L^2(0,\infty)`$ onto $`L^2(\mathbb R)`$. Put $`\tilde\chi=e^{-y/2}\mathbf 1_{y\gt 0}`$, $`\tilde\eta=e^{y/2}\mathbf 1_{y\lt 0}`$, $`r_a(y)=e^{-y/2}\{e^y/a\}`$ for $`a\ge1`$, and $`P(v)=\langle\tilde\chi+\tilde\eta,v\rangle`$.

- **Dual inequality (Lemma 3).** For balanced $`\alpha`$, $`E(\alpha)=\|G_\alpha\|^2`$ with $`G_\alpha=\tilde\chi+\tilde\eta-\int r_a\,d\alpha(a)`$: for $`y\lt 0`$ the balance gives $`\int r_a\,d\alpha=\tilde\eta`$, and for $`y\gt 0`$ the identity is the definition of $`q_\alpha`$. If a real $`v`$ is orthogonal to every $`r_a`$, $`a\in[1,N]`$, then $`\langle G_\alpha,v\rangle=P(v)`$ and Cauchy–Schwarz gives $`P(v)^2\le E(\alpha)\|v\|^2`$. If $`\alpha`$ is admissible and $`P(v)\gt 0`$, then $`G_\alpha\ge0`$ gives $`\langle G_\alpha,v\rangle\le\langle G_\alpha,v_+\rangle`$, so $`P(v)^2\le E(\alpha)\|v_+\|^2`$: positivity lets the test pay only for its positive part.
- **Tests built from zeros (Lemma 4).** For a finite set $`F`$ of critical zeros, arithmetic jet tests at the zeros of $`F`$, of order below $`m_\rho`$, give a real vector $`v_T`$ orthogonal to the dilation $`U\{\theta/x\}`$ for every real $`\theta\in[e^{-T},1]`$, hence to every $`r_a`$, $`a\in[1,N]`$, once $`T\ge\log N`$. As $`T\to\infty`$, $`P(v_T)\to Q_F=\sum_{\rho\in F}m_\rho^2b_\rho^2`$, and $`\|v_T-w_T\|=o(\sqrt T)`$ for the window $`w_T(y)=\mathbf 1_{(0,T]}(y)\sum_{\rho\in F}b_\rho K_{m_\rho-1}(y/T)\cos(\tau y)`$, where $`K_n`$ is a polynomial kernel of degree at most $`n`$ with $`K_n(0)=(n+1)^2`$.
- **Windows (Lemma 5).** For $`W_T(x)=\sum_j\beta_jK_{n_j}(x)\cos(\tau_jTx)`$ on $`[0,1]`$ with distinct $`\tau_j\gt 0`$: $`\int_0^1W_T^2\to\tfrac12\sum_j\beta_j^2(n_j+1)^2`$ and $`\int_0^1W_T\to0`$ (Riemann–Lebesgue); $`|K_n|\le(n+1)^2`$ on $`[0,1]`$; and a continuous $`g`$ with $`|g|\le M`$, $`A=\int_0^1g^2`$, $`B=\int_0^1g`$, satisfies $`\int_0^1g_+^2\le A-\bigl(\max(0,(A/M-B)/2)\bigr)^2`$, because $`\int|g|\ge A/M`$, $`\int g_-=\tfrac12(\int|g|-B)`$ and $`\int g_-^2\ge(\int g_-)^2`$.
- **Zeros (Lemma 6).** Every critical zero has $`\tau\gt 2`$ and finite positive order; both series converge, a critical zero exists, $`Q\gt 0`$, and $`Q\le M^2`$ with $`M=S/2`$, since $`b_\rho\le m_\rho^2b_\rho\le M`$.
- **Finite sets of zeros (Proposition 7).** With $`T=\log N`$, $`\|w_T\|^2/T\to Q_F/2`$, and by Lemma 5 with the bound $`M`$, $`\limsup\|(v_T)_+\|^2/T\le Q_F/2-(Q_F/(4M))^2`$. The dual inequality gives $`L\ge2Q_F`$ and $`L_+\ge Q_F^2/\bigl(Q_F/2-(Q_F/(4M))^2\bigr)`$.
- **Limit.** Along the finite subsets, $`Q_F\to Q`$; the function $`x\mapsto x^2/(x/2-(x/(4M))^2)`$ is continuous at $`Q`$ with value $`4QS^2/(2S^2-Q)`$, and (d) follows from $`0\lt Q\le M^2`$.

For one simple zero, $`F=\{\rho\}`$ and $`m_\rho=1`$, the kernel $`K_0`$ is the constant $`1`$ and the window profile is $`g(x)=b_\rho\cos(\tau Tx)`$. Lemma 5 gives $`\int_0^1g^2\to b_\rho^2/2`$, $`\int_0^1g\to0`$ and $`|g|\le b_\rho`$; substituting $`M=b_\rho`$ in Lemma 5(c), the positive part carries at most $`b_\rho^2/2-(b_\rho/4)^2=\tfrac7{16}b_\rho^2`$ in the limit, against $`\tfrac12b_\rho^2`$ for the whole profile. Proposition 7 uses the single bound $`M=S/2`$ for all finite sets at once, and that is why the gain factor of Theorem 1 is $`(1-Q/(2S^2))^{-1}`$.

## Formal verification

Lean proves Theorem 1 as the conjunction of its four claims, Proposition 2, the dual inequality, the tests, the window lemmas, the lemma on zeros and Proposition 7. A finite signed measure is a pair of finite Borel measures on $`\mathbb R`$ vanishing off $`[1,N]`$; energies and infima take values in $`[0,\infty]`$, and the lower limits are over real $`N`$. The zeros are those of mathlib's `riemannZeta` with real part $`\tfrac12`$ and positive imaginary part, with the analytic order as multiplicity. The arithmetic jet tests with their target and wave limits, the endpoint kernel, the summability of squared multiplicities, the exclusion of low ordinates and the existence of a zero on the critical line are adapted from an earlier unpublished Lean formalization by SOTA PROJECT on reciprocal-integer approximation with a nonnegative residual; its shift identity on the integer grid is extended to every real dilation $`\theta\in(0,1]`$.

Earlier results outside the Lean project include Burnol's lower bound for the distance from $`\mathbf 1_{(0,1]}`$ to the span of $`t\mapsto\{\theta/t\}`$, $`\lambda\le\theta\le1`$ (Theorem 1.3); the bound with multiplicity one of Báez-Duarte, Balazard, Landreau and Saias (cited, not read, as quoted in Burnol, Theorem 1.2); Bettin, Conrey and Farmer's statement of Burnol's bound for the Nyman–Beurling–Báez-Duarte distance, the identity $`\sum m(\rho)/|\rho|^2=2+\gamma-\log4\pi`$ under the Riemann hypothesis, and their asymptotic under the Riemann hypothesis and a moment hypothesis. From earlier unpublished work by SOTA PROJECT on balanced approximation: the identity of $`E(\alpha)`$ as a squared distance and the bound $`\liminf(\log K)\,e(K)\ge S_{\rm cont}`$ for the balanced class with support in $`[1,K]`$, which proves Theorem 1(b) and $`Q\gt 0`$ on paper, and the convergence of $`\sum m_\rho^2/|\rho|^2`$, which proves Theorem 1(a) on paper (our part there is the Lean proof); the energy floor $`E(\alpha)\ge(2\mathop{\mathrm{Re}}\nolimits\rho-1)/|\rho(1-\rho)|^2`$ for balanced measures on $`[1,\infty)`$ with nonnegative residual when a zero $`\rho`$ lies right of the critical line; and a finite-set estimate for the logarithmic energy coefficient when the negative mass of the measure is bounded. Earlier unpublished work by SOTA PROJECT on reciprocal-integer approximation proves, for the reciprocal-integer grid with free balance and positivity on the whole half-line, $`L_+\ge2S-Q\gt S`$ (Theorem A). The dual inequality, the jet tests and the zero sums follow that proof. Our readings of the sources: the admissible measures at each support cutoff also belong to the class of balanced measures on the half-line with nonnegative residual; $`e(K)`$ is $`d_K^2`$ and $`S_{\rm cont}=2Q`$; the constant $`2+\gamma-\log(4\pi)`$ belongs to the normalization of Burnol and of Bettin, Conrey and Farmer. We did not find the positive balanced bound with a support cutoff in the earlier unpublished work or in the literature we consulted.

[Theorem 1: the four claims, including the coefficient 4QS²/(2S²−Q) under positivity](lean/BalancedNymanPositive/Main.lean#L224 "BalancedNymanPositive.main") · [Finite sets of zeros: 2Q_F and the positive-part bound](lean/BalancedNymanPositive/Main.lean#L138 "BalancedNymanPositive.finite_bounds") · [Dual inequality with the positive part of the test](lean/BalancedNymanPositive/Dual.lean#L347 "BalancedNymanPositive.dual_pos") · [Positive-part energy of a bounded profile](lean/BalancedNymanPositive/Window.lean#L205 "BalancedNymanPositive.pos_sq_le_gain")

[Guide](GUIDE.pdf) · [Research note](balanced-nyman-positive-gain.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BalancedNymanPositive`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
