# Gaps and distribution of dense Golomb rulers

How large can a gap be in a dense Golomb ruler, and how far can a mark lie from the position predicted by even spacing? Carter, O'Bryant and Tao ask in [Conjecture 4.1](https://arxiv.org/abs/2610.36207v2) whether one can replace $`\sqrt8`$ by $`2`$ in the leading coefficients of Theorems 2.4 and 2.5. For positions this change occurs inside an outer square root.

I. O. Bado obtained the largest-gap bound with additive error $`2`$ and the conjectured positional coefficient for each fixed strong WT-triple, as reported in §1.2 of P. Cintioli's [On the Distribution of Dense Golomb Rulers](https://arxiv.org/abs/2612.00687v1). Cintioli proved the uniform form in Corollary 1.7. His first version appeared on 1 December 2026, before this record was published on 4 December 2026. The [third version](https://arxiv.org/abs/2612.00687v3) is dated 16 December 2026. For fixed $`\gamma,b`$, the same positional error constant and threshold work for every strong WT-triple and every $`0<\delta\le 1/2`$.

We give an independent proof in Lean for each fixed strong WT-triple. Our statements allow the constants to depend on the triple. They apply without a size threshold.

## Result

For an integer $`\gamma\ge1`$, a finite set $`A`$ of integers is a $`\gamma`$-Golomb ruler if every $`d\ne0`$ has at most $`\gamma`$ representations $`d=a-a'`$ with $`a,a'\in A`$; for $`\gamma=1`$ this is a Sidon set. A strong WT-triple $`(\upsilon,\alpha,\beta)`$ (Definition 2.1 of the source) consists of positive numbers for which there are $`\sigma\ge2\upsilon`$ and random nonnegative functions $`w`$ on $`[0,\upsilon]`$ and $`t`$ on $`[-\upsilon,\sigma]`$ with $`t=1`$ on $`(0,\sigma-\upsilon)`$, $`\int w=1`$, $`\mathbb E\|t\|_2^2\le\sigma+\alpha`$, $`\mathbb E\|w\|_2^2\le\beta`$ and $`\mathbb E[(w*t)(x)]\ge1`$ for $`0<x<\sigma`$. Fix $`\gamma`$, a strong WT-triple and a real $`b`$.

**Theorem 1.** There is $`C`$ such that for every $`\gamma`$-Golomb ruler $`A=\{a_1<\dots<a_k\}`$ with $`a_k-a_1\le(k^2-bk^{3/2})/\gamma`$,

```math
\max_{1\le i<k}(a_{i+1}-a_i)\le\bigl(2\sqrt{\beta(\alpha+\upsilon)}-b\bigr)\frac{k^{3/2}}{\gamma}+C .
```

**Theorem 2.** Let $`0<\delta\le\frac12`$. There is $`C`$, depending also on $`\delta`$, such that for every $`\gamma`$-Golomb ruler $`A=\{0=a_1<\dots<a_k\}`$ with $`a_k\le(k^2-bk^{3/2})/\gamma`$ and every $`\ell`$ with $`1\le\ell\le k`$ and $`\min\{\ell,k-\ell\}\le\delta(k+1)`$,

```math
\Bigl|a_\ell-\frac{\ell}{k}a_k\Bigr|<k^{7/4}\,\frac{\sqrt{\delta(1-\delta)}}{\gamma}\sqrt{2\sqrt{\alpha\beta}-b}+Ck^{3/2},
```

where the last root is $`0`$ if $`b>2\sqrt{\alpha\beta}`$.

Conjecture 4.1 allows a gap error of $`O_{\gamma,b}(k)`$. The original Theorem 2.5 has additive error $`2`$ above a threshold with the larger leading coefficient. Here the error in Theorem 1 is constant for every size. For Sidon sets and the triple $`(1,1,1)`$ (with $`w=1_{[0,1]}`$, $`t=1_{[-1,2]}`$) the gaps are at most $`(2\sqrt2-b)k^{3/2}+O(1)`$.

## How the proof works

- **One Cauchy–Schwarz inequality.** For $`k\ge\gamma`$ and width $`h>0`$, cut a random window $`w`$ into cells $`c_d(z)=\int_{dh}^{(d+1)h}w(x-z)\,dx`$. A $`\gamma`$-Golomb ruler has $`\int(\sum_{a\in A}c_a)^2\le(k-\gamma)h^2\|w\|_2^2+\gamma h`$, because each nonzero difference occurs at most $`\gamma`$ times. If a nonnegative random table $`T`$ and nonnegative weights $`m(a)`$ satisfy $`\mathbb E[(w*T)(x)]\ge m(a)`$ on the cell of each $`a`$, Cauchy–Schwarz gives $`h(\sum m(a))^2\le((k-\gamma)h\beta+\gamma)\,\mathbb E\|T\|_2^2`$.
- **A table for two intervals.** Split the ruler at a largest gap into intervals $`[0,N_1)`$ and $`[N_2,N)`$ after translating the first mark to zero. The square of the maximum of the two tables is at most the sum of their squares. The excess cost is at most $`\alpha+\upsilon`$ if at least one interval has length at least $`\sigma/h`$. Use $`\mu=\sqrt{\beta(\alpha+\upsilon)}`$ and $`h=\gamma\mu/(\beta k^{3/2})`$. If both intervals are shorter, the estimate with excess $`2\upsilon`$ bounds $`k`$. This case and $`k<\gamma`$ are covered by the additive constant.
- **A lifted table for the distribution.** Raising the table by a factor $`1+\theta`$ to the left of $`a_\ell`$ weights the first $`\ell`$ elements more; optimizing $`\theta`$ bounds the deficit $`\frac{\ell}{k}a_k-a_\ell`$, and the same for the reflected ruler $`a_k-A`$ bounds the excess: Theorem 2.

The whole proof applies the Cauchy–Schwarz inequality once, with one random table for the union of two intervals.

## Formal verification

Lean proves Theorems 1 and 2 and Lemmas 3–9. The proofs use jointly measurable random functions on a probability space and lower Lebesgue integrals. Finite random pairs are a special case. Lean indexes the marks from $`0`$ and also verifies the strong WT-triple $`(1,1,1)`$.

The comparisons with Bado (2026, cited through Cintioli, §1.2, reference 1) and Cintioli ([arXiv:2612.00687v1](https://arxiv.org/abs/2612.00687v1), Corollary 1.7) are outside Lean. Carter, O'Bryant and Tao give a triple with $`2\sqrt{\alpha\beta}<1.88607`$ and a diameter bound. The note explains why these exclude large rulers under our diameter hypothesis for $`b\ge1.88607`$ and derives the Sidon gap estimate with error $`O(k)`$ from Riblet's work. It cites Cilleruelo's earlier bounds and reports his Corollary 6 and the distribution result of Erdős and Freud through Carter, O'Bryant and Tao.

[The largest gap](lean/GolombRuler/Main.lean#L398 "GolombRuler.main_gap") · [Uniform distribution](lean/GolombRuler/Main.lean#L361 "GolombRuler.main_distribution") · [The basic inequality](lean/GolombRuler/Kernel.lean#L245 "GolombRuler.basic") · [Two intervals, one table](lean/GolombRuler/Finite.lean#L67 "GolombRuler.two_tables")

[Guide](GUIDE.pdf) · [Research note](golomb-ruler-distribution.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `GolombRuler`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
