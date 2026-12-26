# Intervals whose harmonic sum and a unit fraction add up to one

We prove a precise form, stated by us, of the value-one case of a finiteness question of Erdős and Graham: among the intervals $`[a,b]`$ of positive integers with $`1/a+\dots+1/b+1/k=1`$ for some integer $`k\ge1`$, only finitely many have $`\gcd(2a-1,2b+1)\le G`$, for every $`G`$, and the number of all of them with $`b\le X`$ is $`O\bigl(\sqrt{\log X/\log\log X}\bigr)`$. The problem comes from a list of open problems drawn from the research literature. Erdős and Graham (1980, p. 34) wrote that they could not even show that $`\sum_{m=a}^b 1/m+1/n`$ is an integer only finitely often; this is the case of [Erdős Problem 288](https://www.erdosproblems.com/288) in which one interval has a single element. The bound on the greatest common divisor and the counting form are ours. A later complete classification by Qikai Gao and Ao Yuan (v0.3.0, 22 December 2026, [Zenodo 10.5281/zenodo.25532621](https://doi.org/10.5281/zenodo.25532621), Lean singleton finiteness; v0.4.0/v0.5.0, 25 December 2026, [Zenodo 10.5281/zenodo.25630013](https://doi.org/10.5281/zenodo.25630013)) proves that every solution has $`b<10{,}000{,}000`$ and that the value-one solutions are exactly $`[2,2]`$, $`[2,3]`$ and $`[3,6]`$. The finiteness question is therefore settled; the bound on the greatest common divisor and the counting form above remain valid but are superseded by that finite list.

## Result

Let $`\mathcal S`$ be the set of pairs $`(a,b)`$ with $`1\le a\le b`$ such that

```math
\sum_{m=a}^{b}\frac1m+\frac1k=1\qquad\text{for some integer }k\ge1 .
```

For example $`(3,6)\in\mathcal S`$ with $`k=20`$.

**Theorem 1.** For every $`G`$ there are only finitely many $`(a,b)\in\mathcal S`$ with $`\gcd(2a-1,2b+1)\le G`$.

**Theorem 2.** There is a constant $`C`$ such that for every integer $`X\ge3`$ the number of $`(a,b)\in\mathcal S`$ with $`b\le X`$ is at most $`C\sqrt{\log X/\log\log X}`$.

The upper bound in Theorem 2 is replaced by the second-floor result in the companion record [Harmonic intervals and the continued fraction of sinh(1)/6](../harmonic-interval-second-floor/), whose Theorem 2 gives the bound $`C\log\log X`$.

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

Lean proves both theorems as stated, with the sum over the interval taken in the rationals and $`X`$ an integer, and all the lemmas: the continued fraction of $`\coth\frac12`$, the quality bounds, the divisibility of $`k`$, the size bounds, the error bounds with explicit constants, and the counting argument. It also checks the pair $`(3,6)`$. The quotations of Erdős and Graham and of the problem page, Lemma 1 and Theorem 1 of Lim and Steinerberger, and the lower bound claimed in the first version of their paper are cited and lie outside Lean, as does our reading that its argument treats the case of greatest common divisor one.

[Finiteness for a bounded greatest common divisor](lean/HarmonicInterval/Main.lean#L90 "HarmonicInterval.main") · [The counting bound](lean/HarmonicInterval/Extras.lean#L249 "HarmonicInterval.count_main") · [Quality of the convergents of coth(1/2)](lean/HarmonicInterval/Sharp.lean#L304 "HarmonicInterval.quality_bounds") · [Bounds on the error](lean/HarmonicInterval/Asymptotic.lean#L349 "HarmonicInterval.err_bounds")

[Guide](GUIDE.pdf) · [Research note](harmonic-interval-unit-fraction.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicInterval`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
