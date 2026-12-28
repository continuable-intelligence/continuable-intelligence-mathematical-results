# Intervals whose harmonic sum and a unit fraction add up to one

We give a continued-fraction proof of two bounds for the value-one case of a finiteness question of Erdős and Graham. Among the intervals $`[a,b]`$ of positive integers with $`1/a+\dots+1/b+1/k=1`$ for some integer $`k\ge1`$, only finitely many have $`\gcd(2a-1,2b+1)\le G`$, for every $`G`$, and the number of all of them with $`b\le X`$ is $`O\bigl(\sqrt{\log X/\log\log X}\bigr)`$. Erdős and Graham (1980, p. 34) wrote that they could not even show that $`\sum_{m=a}^b 1/m+1/n`$ is an integer only finitely often; this is the case of [Erdős Problem 288](https://www.erdosproblems.com/288) in which one interval has a single element. Both bounds are formalized in Lean. An earlier [Left to Solve note](https://lefttosolve.com/p/Erdos288.erdos_288.variants.i2_card_eq_1) by chenran818 on 2 December 2026 already sketched both conclusions.

This work appeared on 11 December 2026. Its proofs are independent of the later results of [Qikai Gao and Ao Yuan](https://github.com/AOZHIER/erdos-288-log-bounds). Their [v0.3.0](https://doi.org/10.5281/zenodo.25532621) of 22 December proves singleton finiteness in Lean for every integer target. Their [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and [v0.5.0](https://doi.org/10.5281/zenodo.25630013) of 25 December give a computer-assisted classification of six triples, with $`b<10{,}000{,}000`$ in v0.5.0. Exactly three intervals give the value one, $`[2,2]`$, $`[2,3]`$ and $`[3,6]`$. The general two-interval problem remains open.

## Result

Let $`\mathcal S`$ be the set of pairs $`(a,b)`$ with $`1\le a\le b`$ such that

```math
\sum_{m=a}^{b}\frac1m+\frac1k=1\qquad\text{for some integer }k\ge1 .
```

For example $`(3,6)\in\mathcal S`$ with $`k=20`$.

**Theorem 1.** For every $`G`$ there are only finitely many $`(a,b)\in\mathcal S`$ with $`\gcd(2a-1,2b+1)\le G`$.

**Theorem 2.** There is a constant $`C`$ such that for every integer $`X\ge3`$ the number of $`(a,b)\in\mathcal S`$ with $`b\le X`$ is at most $`C\sqrt{\log X/\log\log X}`$.

Theorem 2 of our [companion study of two continued fractions](../harmonic-interval-second-floor/) improves this counting bound to $`O(\log\log X)`$ for the same intervals, without a restriction on the greatest common divisor. Both studies appeared on 11 December 2026. The later classification by Gao and Yuan gives exactly three such intervals for every $`X\ge6`$.

The quantities behind both theorems are

```math
M=a+b,\quad N=b-a+1,\quad p=2b+1,\quad q=2a-1,\quad z=\coth\tfrac12=\frac{e+1}{e-1},\quad \varepsilon(a,b)=N(Nz-M),
```

with $`(e-1)\,\varepsilon(a,b)=N(p-qe)`$ and $`d=\gcd(M,N)=\gcd(p,q)`$.

## Why the greatest common divisor controls the solutions

- **The continued fraction of $`\coth\frac12`$.** Its partial quotients are $`2,6,10,14,\dots`$, that is $`4n+2`$; the integrals $`I_n=\frac1{n!}\int_0^1(x(1-x))^ne^x\,dx`$ satisfy $`I_{n-1}=(4n+2)I_n+I_{n+1}`$. Hence the convergent $`r`$ of index $`n`$ has $`4^nn!\le\mathop{\mathrm{den}}\nolimits (r)`$ and $`1/(4n+8)\le\mathop{\mathrm{den}}\nolimits (r)^2|z-r|\le1/(4n+6)`$, and by Legendre's theorem only convergents come closer than $`1/(2\mathop{\mathrm{den}}\nolimits (r)^2)`$.
- **$`k`$ is huge.** A prime $`P\le N`$ with $`P\gt c\cdot c!`$ and $`b\lt (c+1)P`$ divides $`k`$, because the multiples of $`P`$ in the interval leave a $`P`$-adic unit over $`P`$ that only $`1/k`$ can cancel. Bertrand primes then give, for $`a`$ beyond an explicit constant, $`N\lt 2k`$, $`2a\le b\le4a`$ and $`b^3\lt 512k`$.
- **The error tends to $`\frac16\sinh1`$.** Comparing the harmonic sum with $`\log(p/q)`$ shows that $`p/q`$ is very close to $`e`$, and then $`\frac1{64}\le\varepsilon(a,b)\lt \frac12`$ and $`|\varepsilon(a,b)-\frac16\sinh1|\le4000/a`$.
- **The error is $`d^2`$ times the quality of a convergent.** With $`r=M/N`$ one has $`\varepsilon(a,b)=d^2\mathop{\mathrm{den}}\nolimits (r)^2|z-r|`$. If $`d\le G`$, the quality lies between $`1/(64G^2)`$ and $`\frac12`$, so $`r`$ is a convergent of bounded index and the solution is bounded: Theorem 1. In general $`(4n+6)\varepsilon\le d^2\le(4n+8)\varepsilon`$, two large solutions with the same $`d`$ coincide, and $`n!\le X`$ leaves $`O(\sqrt n)`$ values of $`d`$: Theorem 2.

For the convergent $`132/61`$ of $`z`$ (index $`n=2`$) the quality $`61^2\,|z-132/61|`$ is about $`0.0707`$, inside $`[1/16,1/14]`$; a large solution attached to it would need $`d^2`$ between $`14\varepsilon`$ and $`16\varepsilon`$ with $`\varepsilon`$ near $`\frac16\sinh1\approx0.196`$.

## Formal verification

Lean proves both theorems as stated, with the sum over the interval taken in the rationals and $`X`$ an integer, and all the lemmas: the continued fraction of $`\coth\frac12`$, the quality bounds, the divisibility of $`k`$, the size bounds, the error bounds with explicit constants, and the counting argument. It also checks the pair $`(3,6)`$. The quotations of Erdős and Graham and of the problem page, Lemma 1 and Theorem 1 of [Lim and Steinerberger](https://arxiv.org/abs/2405.11354v3), and the lower bound claimed in [Steinerberger’s first version](https://arxiv.org/abs/2405.11354v1) are cited and lie outside Lean, as does our reading of the first version’s argument as treating the case of greatest common divisor one.

Earlier informal [Left to Solve notes](https://lefttosolve.com/p/Erdos288.erdos_288.variants.i2_card_eq_1) are also relevant. On 1 December 2026 JohannesDav gave a uniform midpoint expansion and counting arguments for arbitrary integer targets. On 2 December at 13:16 UTC chenran818 used the continued fraction of $`e`$ to sketch bounded-gcd finiteness and the same $`O(\sqrt{\log X/\log\log X})`$ estimate for value one. We make no priority claim for these conclusions. Our Lean proof uses the continued fraction of $`\coth(1/2)`$.

[Gao and Yuan](https://github.com/AOZHIER/erdos-288-log-bounds) presented a proof of finiteness in [v0.2.0-preprint, 19 December 2026](https://doi.org/10.5281/zenodo.25405572) and formalized it as `singleton_finite_harmonic` in [v0.3.0, 22 December 2026](https://doi.org/10.5281/zenodo.25532621). There are finitely many triples $`(x,b,c)`$ with $`0\le x<b`$, $`c\ge1`$ and $`H_b-H_x+1/c\in\mathbb Z`$. Their [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and [v0.5.0](https://doi.org/10.5281/zenodo.25630013) of 25 December 2026 list exactly $`(0,1,1),(0,2,2),(1,2,2),(0,3,6),(1,3,6),(2,6,20)`$. Theorems 1.3 and 1.4 of v0.5.0 give $`b<10{,}000{,}000`$ and the classification. Setting $`x=a-1`$ and $`c=k`$ leaves $`[2,2]`$ with $`k=2`$, $`[2,3]`$ with $`k=6`$ and $`[3,6]`$ with $`k=20`$ for value one. These external results are outside our Lean proof.

[Finiteness for a bounded greatest common divisor](lean/HarmonicInterval/Main.lean#L90 "HarmonicInterval.main") · [The counting bound](lean/HarmonicInterval/Extras.lean#L249 "HarmonicInterval.count_main") · [Quality of the convergents of coth(1/2)](lean/HarmonicInterval/Sharp.lean#L304 "HarmonicInterval.quality_bounds") · [Bounds on the error](lean/HarmonicInterval/Asymptotic.lean#L349 "HarmonicInterval.err_bounds")

[Guide](GUIDE.pdf) · [Research note](harmonic-interval-unit-fraction.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicInterval`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
