# Harmonic intervals and the continued fraction of sinh(1)/6

We prove a precise form, stated by us, of the value-one case of a finiteness question of Erdős and Graham: for all but finitely many intervals $`[a,b]`$ of positive integers with $`1/a+\dots+1/b+1/k=1`$ for some integer $`k\ge1`$, the ratio $`(a+b)/(b-a+1)`$ is the convergent of some index $`n`$ of $`\coth\frac12`$ and $`d^2/(4n+6)`$, with $`d=\gcd(2a-1,2b+1)`$, is a convergent of $`\frac16\sinh1`$; the number of these intervals with $`b\le X`$ is $`O(\log\log X)`$. Erdős and Graham (1980, p. 34) wrote that they could not even show that a harmonic sum over an interval plus $`1/n`$ is an integer only finitely often, the case of [Erdős Problem 288](https://www.erdosproblems.com/288) in which one interval has a single element. Our proof of the necessary condition and counting bound uses continued fractions.

This work appeared on 11 December 2026. Its proofs are independent of the later results of [Qikai Gao and Ao Yuan](https://github.com/AOZHIER/erdos-288-log-bounds). Their [v0.3.0](https://doi.org/10.5281/zenodo.25532621) of 22 December proves singleton finiteness in Lean for every integer target. Their [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and [v0.5.0](https://doi.org/10.5281/zenodo.25630013) of 25 December give a computer-assisted classification of six triples, with $`b<10{,}000{,}000`$ in v0.5.0. Exactly three intervals give the value one, $`[2,2]`$, $`[2,3]`$ and $`[3,6]`$. The general two-interval problem remains open.

## Result

Let $`\mathcal S`$ be the set of pairs $`(a,b)`$ with $`1\le a\le b`$ and $`\sum_{m=a}^b1/m+1/k=1`$ for some integer $`k\ge1`$; for example $`(3,6)\in\mathcal S`$ with $`k=20`$. Convergents are numbered from $`0`$, and $`s=\frac16\sinh1`$.

**Theorem 1.** For all but finitely many $`(a,b)\in\mathcal S`$ there is $`n`$ such that $`(a+b)/(b-a+1)`$ is the convergent of index $`n`$ of $`\coth\frac12`$ and $`d^2/(4n+6)`$ with $`d=\gcd(2a-1,2b+1)`$ is a convergent of $`s`$.

**Theorem 2.** There is a constant $`C`$ such that for every integer $`X\ge3`$ the number of $`(a,b)\in\mathcal S`$ with $`b\le X`$ is at most $`C\log\log X`$.

Our [companion study](../harmonic-interval-unit-fraction/) of 11 December 2026 proves finiteness under each fixed bound $`d\le G`$ and gives the counting bound $`O(\sqrt{\log X/\log\log X})`$ without that restriction. Theorem 2 improves the latter bound to $`O(\log\log X)`$.

Lim and Steinerberger state, to the first order, that $`d^2/(2k+3)`$ is close to $`\frac13\sinh1`$ for infinitely many pairs of integers (their Lemma 8). In our reading, they use this to build intervals with sum close to $`1`$. Theorem 1 gives a second-order condition that every large solution must meet.

[Gao and Yuan](https://github.com/AOZHIER/erdos-288-log-bounds) presented a proof of finiteness in [v0.2.0-preprint, 19 December 2026](https://doi.org/10.5281/zenodo.25405572) and formalized it as `singleton_finite_harmonic` in [v0.3.0, 22 December 2026](https://doi.org/10.5281/zenodo.25532621). There are finitely many triples $`(x,b,c)`$ with $`0\le x<b`$, $`c\ge1`$ and $`H_b-H_x+1/c\in\mathbb Z`$. Their [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and [v0.5.0](https://doi.org/10.5281/zenodo.25630013) of 25 December 2026 list exactly $`(0,1,1),(0,2,2),(1,2,2),(0,3,6),(1,3,6),(2,6,20)`$. Theorems 1.3 and 1.4 of v0.5.0 give $`b<10{,}000{,}000`$ and the classification. Setting $`x=a-1`$ and $`c=k`$ leaves $`[2,2]`$ with $`k=2`$, $`[2,3]`$ with $`k=6`$ and $`[3,6]`$ with $`k=20`$ for value one. These external results are outside our Lean proof.

## The two floors of approximation

- **First floor.** With $`M=a+b`$, $`N=b-a+1`$ and $`z=\coth\frac12=[2;6,10,14,\dots]`$, the error $`\varepsilon=N(Nz-M)`$ of a solution with large $`a`$ satisfies $`|\varepsilon-s|\le4000/a`$, and $`\varepsilon=d^2\mathop{\mathrm{den}}\nolimits (r)^2|z-r|`$ for $`r=M/N`$. Hence $`r`$ is a convergent of $`z`$ by Legendre's theorem, of some index $`n`$ with $`4^n\le N`$.
- **The quality to second order.** For the convergent of index $`n\ge1`$ and $`\mu=4n+6`$, $`\mathop{\mathrm{den}}\nolimits (r)^2|z-r|=1/(\mu+f)`$ with $`\frac1{\mu+5}+\frac1{\mu-3}\le f\le\frac1{\mu+4}+\frac1{\mu-4}`$, read off from the next complete quotient and the ratio of consecutive denominators.
- **Second floor.** Then $`d^2=\varepsilon(\mu+f)`$, and $`\Delta=d^2/\mu-s`$ satisfies $`2s-4s/\mu\le\mu^2\Delta\le2s+2s/\mu`$, because $`\varepsilon-s`$ is exponentially small in $`n`$. So $`0\lt \Delta\lt 1/(2\mu^2)`$, and the fraction $`d^2/\mu`$, whose denominator is at most $`\mu`$, is a convergent of $`s`$: Theorem 1.
- **Counting.** Two large solutions with the same fraction $`d^2/\mu`$ would have $`\mu'\ge\mu+4`$ if their indices differed, and the bounds on $`\mu^2\Delta`$ exclude that; so a large solution is fixed by the index $`j`$ of its convergent of $`s`$. A convergent at distance at least $`\delta`$ has $`F_{j+1}^2\delta\le1`$ with $`F`$ the Fibonacci numbers, and $`\Delta\ge1/(9\mu^2)`$ gives $`F_{j+1}\le3\mu`$. Since $`n\le\log X`$, $`j=O(\log\log X)`$: Theorem 2.

The continued fraction of $`s=0.19586\ldots`$ begins $`[0;5,9,2,10,\dots]`$, with convergents $`1/5`$, $`9/46`$, $`19/97`$, $`199/1016`$; since $`\Delta\gt 0`$, only convergents above $`s`$, such as $`1/5`$ and $`19/97`$, can occur, and one at distance $`\delta`$ from $`s`$ fits only $`\mu`$ near $`\sqrt{2s/\delta}`$.

## Formal verification

Lean proves both theorems as stated, with the convergents taken from mathlib's continued fractions of the real numbers $`\cosh\frac12/\sinh\frac12`$ and $`\frac16\sinh1`$, the sum in the rationals and $`X`$ an integer, together with every lemma: the continued fraction of $`\coth\frac12`$, the first- and second-order quality, the divisibility and size bounds, the error bounds with explicit constants, the bounds on $`\Delta`$ and the Fibonacci bound. Part of this code is copied from the Lean project of the earlier note. The quotations of Erdős and Graham and of the problem page, and Lemmas 1, 4 and 8 of Lim and Steinerberger, are cited and lie outside Lean. Extracting an explicit $`C`$ from this continued-fraction argument is a separate question. Using the external classification, $`C=3/\log\log 3`$ suffices since the count is at most three and $`\log\log X\ge\log\log 3>0`$.

[Convergent conditions for all but finitely many solutions](lean/HarmonicSecondFloor/Main.lean#L9 "HarmonicSecondFloor.main_convergent") · [The bound C log log X](lean/HarmonicSecondFloor/Main.lean#L101 "HarmonicSecondFloor.main") · [Second-order quality of the convergents](lean/HarmonicSecondFloor/Quality.lean#L29 "HarmonicSecondFloor.quality_exact") · [Bounds on the second-floor error](lean/HarmonicSecondFloor/Attached.lean#L73 "HarmonicSecondFloor.delta_bounds")

[Guide](GUIDE.pdf) · [Research note](harmonic-interval-second-floor.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicSecondFloor`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
