# A lower bound on the second-order gap of Witsenhausen's problem at cheap control

This note of 4 December 2026 gives an upper bound on the exponent in Zhu's question on Witsenhausen's counterexample. For prior variance $`\sigma^2`$ with $`\sigma>1/2`$, the gap $`\sigma^2-J^\star(k)/k^2`$ is at least $`k^{\theta_3(\sigma)+\varepsilon}`$ for each $`\varepsilon>0`$ and all sufficiently small $`k`$, where $`\theta_3(\sigma)=32\sigma^2/(4\sigma^2-1)^2`$. The exponent is therefore at most $`\min(2,\theta_3(\sigma))`$. This improves the affine exponent $`2`$ exactly when $`\sigma>(1+\sqrt2)/2`$. [Zhu's conclusion](https://arxiv.org/abs/2609.18992) also asks how the number of levels depends on $`k`$.

**Later claim.** David Ganz, [Optimal strategies and exact costs in Witsenhausen's counterexample](https://hexagonmath.org/2612.02440v1) (Hexagon 2612.02440v1, 15 December 2026), Theorem 8.1, claims an asymptotic for the improvement over the best affine controller at fixed $`\sigma>1/2`$. The preprint is unrefereed. Hexagon labels the text primarily AI-generated and reports no part checked and understood by a human. We have not independently verified the proof.

Ganz uses the full weight $`w=k^2`$. With $`L=\sqrt{2\ln(1/w)}`$, $`b=4\sigma/(4\sigma^2-1)`$ and $`\lambda=b+1/(2\sigma)`$, the claimed improvement has order $`w^{1+b^2}L^{-1-b\lambda}`$. Dividing by $`w`$ gives an additional term of order $`k^{\theta_3(\sigma)}L^{-1-b\lambda}`$ since $`2b^2=\theta_3(\sigma)`$. The affine part of the gap is asymptotic to $`\sigma^2 k^2`$ (see [the note, p. 2](witsenhausen-cheap-control-rate.pdf#page=2)). Together the two terms would give the matching exponent $`\min(2,\theta_3(\sigma))`$. The first transitions described by Ganz leave the full level count undetermined. This comparison is outside Lean.

## Result

Let $`X_0\sim\mathcal N(0,\sigma^2)`$ with $`\sigma>0`$ and $`N\sim\mathcal N(0,1)`$ be independent, and $`k>0`$. For measurable $`f,g:\mathbb R\to\mathbb R`$ the cost of the two-stage problem, with first input $`f(X_0)-X_0`$ and second-stage estimate $`g`$ of $`f(X_0)`$ from $`f(X_0)+N`$, is

```math
J(f,g)=k^2\,\mathbb E\big[(f(X_0)-X_0)^2\big]+\mathbb E\big[(f(X_0)-g(f(X_0)+N))^2\big]\in[0,\infty].
```

Let $`J^\star(k)=\inf_{f,g}J(f,g)`$ and $`G^\star(k)=\sigma^2-J^\star(k)/k^2`$. Zhu proved $`J^\star(k)=\sigma^2k^2+o(k^2)`$, so $`G^\star(k)\to0`$ as $`k\downarrow0`$.

**Theorem.** (i) For every $`\sigma>0`$ and $`k>0`$, $`J^\star(k)<\infty`$ and $`G^\star(k)\ge\sigma^2k^2/(1+k^2)`$. (ii) For every $`\sigma>1/2`$ and $`\varepsilon>0`$ there is $`k_0>0`$ with $`G^\star(k)\ge k^{\theta_3(\sigma)+\varepsilon}`$ for $`0<k<k_0`$. Hence $`\limsup_{k\downarrow0}\ln G^\star(k)/\ln k\le2`$ for $`\sigma>0`$, and $`\le\min(2,\theta_3(\sigma))`$ for $`\sigma>1/2`$.

Part (i) is the bound of Wu and Verdú, with the same affine controller. "Rate" is read as the power exponent $`\lim\ln G^\star/\ln k`$; the theorem bounds it from above, and $`\theta_3(\sigma)<2`$ exactly when $`\sigma>(1+\sqrt2)/2`$.

## The three-level construction

- **Affine controllers.** With $`f(x)=cx`$ and $`g=0`$ the cost is $`(k^2(c-1)^2+c^2)\sigma^2`$. The choice $`c=k^2/(1+k^2)`$ gives $`J^\star(k)\le\sigma^2k^2/(1+k^2)`$, which is part (i).
- **Three levels.** Let $`f_a`$ send $`x`$ to $`a`$, $`0`$ or $`-a`$ according as $`x\ge a/2`$, $`|x|<a/2`$ or $`x\le-a/2`$. Let $`g`$ decode with the thresholds $`\pm z_0`$, $`0\le z_0\le a`$. Pointwise, the first-stage error saves at least $`2a`$ against $`x^2`$ whenever $`|x|\ge a/2+1`$. Write $`E=\{|N|\ge z_0\}`$ and $`F=\{|x|\ge a/2,\ |N|\ge a-z_0\}`$. The squared second-stage error satisfies $`(f_a(x)-g(f_a(x)+N))^2\le a^2\mathbf{1}_E+4a^2\mathbf{1}_F`$. Both terms contribute to the bound on $`E\cap F`$.
- **Gaussian tails.** With $`\Pr(\mathcal N(0,s^2)\ge y)\ge e^{-(y+s)^2/(2s^2)}/3`$ and $`\Pr(|\mathcal N(0,s^2)|\ge y)\le2e^{-y^2/(2s^2)}`$ one gets

```math
G^\star(k)\ \ge\ \frac{2a}3\,e^{-(a/2+1+\sigma)^2/(2\sigma^2)}-\frac{2a^2e^{-z_0^2/2}+16a^2e^{-a^2/(8\sigma^2)-(a-z_0)^2/2}}{k^2}.
```

- **Two scales.** Put $`k=e^{-r^2}`$, $`a=Ar`$ with $`A`$ slightly above $`16\sigma^2/(4\sigma^2-1)`$, and $`z_0=a(4\sigma^2+1)/(8\sigma^2)`$. The gain term decays like $`e^{-A^2r^2/(8\sigma^2)}`$, while the loss term divided by $`k^2`$ decays faster. This gives $`G^\star(k)\ge k^{\theta_3+\varepsilon}`$ for all small $`k`$.

For $`\sigma=2`$: $`\theta_3(2)=128/225\approx0.57`$, the threshold is $`a=Ar`$ with $`A`$ above $`64/15`$, and $`z_0=17a/32`$. So the gap is at least $`k^{0.57+\varepsilon}`$ for small $`k`$, against $`k^2`$ from affine controllers.

## Formal verification

Lean proves both parts of the theorem, the exponent bounds, the crossover $`\theta_3(\sigma)<2\iff\sigma>(1+\sqrt2)/2`$ and every lemma and the proposition of the note. Here $`J`$ is a lower Lebesgue integral and $`J^\star`$ the infimum over measurable $`f,g`$. Zhu's leading-order result $`J^\star(k)=\sigma^2k^2+o(k^2)`$ and the bound of Wu and Verdú are cited, not formalized; the reading of Zhu's question and the attribution of part (i) to Wu and Verdú are ours. The exponent $`\theta_3`$ comes from the three-level construction of the note and is not taken from Zhu.

[Both parts of the theorem](lean/WitsenhausenRate/Main.lean#L92 "WitsenhausenRate.main") · [Exponent at most min(2, θ₃)](lean/WitsenhausenRate/Exponent.lean#L50 "WitsenhausenRate.exponent_min") · [The crossover at (1+√2)/2](lean/WitsenhausenRate/Exponent.lean#L59 "WitsenhausenRate.theta3_lt_two_iff") · [Cost bound of the three-level pair](lean/WitsenhausenRate/Three.lean#L101 "WitsenhausenRate.gap_three")

[Guide](GUIDE.pdf) · [Research note](witsenhausen-cheap-control-rate.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `WitsenhausenRate`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
