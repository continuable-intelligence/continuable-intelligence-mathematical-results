# Harmonic intervals with a unit fraction in a large range

We prove a precise form, stated by us, of the value-one case of a finiteness question of Erdős and Graham in an explicit range: the intervals $`[a,b]`$ of positive integers with $`\log b\le10^{1000}`$ for which $`1/a+\dots+1/b+1/k=1`$ for some integer $`k\ge1`$ are exactly $`[2,2]`$, $`[2,3]`$ and $`[3,6]`$. The problem comes from a list of open problems drawn from the research literature. Erdős and Graham (1980, p. 34) wrote that they could not even show that a harmonic sum over an interval plus $`1/n`$ is an integer only finitely often, the case of [Erdős Problem 288](https://www.erdosproblems.com/288) in which one interval has a single element. The value one and the range are ours. A later complete classification by Qikai Gao and Ao Yuan (v0.3.0, 22 December 2026, [Zenodo 10.5281/zenodo.25532621](https://doi.org/10.5281/zenodo.25532621); v0.4.0/v0.5.0, 25 December 2026, [Zenodo 10.5281/zenodo.25630013](https://doi.org/10.5281/zenodo.25630013)) proves that every solution has $`b<10{,}000{,}000`$ and that the value-one solutions are exactly $`[2,2]`$, $`[2,3]`$ and $`[3,6]`$; this settles the unrestricted question and makes the $`\log b\gt 10^{1000}`$ branch empty. The present explicit-range theorem remains valid but is subsumed by that classification.

## Result

Let $`\mathcal S`$ be the set of pairs $`(a,b)`$ with $`1\le a\le b`$ and $`\sum_{m=a}^b1/m+1/k=1`$ for some integer $`k\ge1`$.

**Theorem 1.** If $`(a,b)\in\mathcal S`$, then $`(a,b)`$ is $`(2,2)`$, $`(2,3)`$ or $`(3,6)`$, or $`\log b\gt 10^{1000}`$.

**Theorem 2.** The pairs $`(2,2)`$, $`(2,3)`$ and $`(3,6)`$ are in $`\mathcal S`$, with $`k=2`$, $`6`$ and $`20`$.

A public repository of D. Canter lists, for every integer value, the solutions with $`b\le20000`$, found by computer, and those with $`a\gt b/2`$; for the value one it has the same three pairs. Theorem 1 extends the range to $`\log b\le10^{1000}`$. It builds on an earlier note of the same authors, which shows that all but finitely many elements of $`\mathcal S`$ lead to a convergent of $`\frac16\sinh1`$; here every constant of that argument is explicit.

## How the range is reached

- **Small left ends.** For $`a\lt 38`$ only the three pairs occur. Powers of $`2`$ and primes with a single multiple in $`[a,b]`$ must divide $`k`$, which settles $`b\lt 2a`$ by hand. For $`2a\le b`$ the right end is forced to be the largest $`b`$ with $`\sum_{m=a}^b1/m\lt 1`$, and the remaining gap is evaluated at the fixed points $`a=3,\dots,37`$, a certificate of fixed size; it is a unit fraction only for $`a=3`$.
- **First continued fraction.** With $`M=a+b`$, $`N=b-a+1`$, $`d=\gcd(2a-1,2b+1)`$ and $`z=\coth\frac12=[2;6,10,\dots]`$, the error $`\varepsilon=N(Nz-M)`$ is below $`\frac14`$ in absolute value for $`a\ge38`$, so $`M/N`$ is a convergent of $`z`$, of index $`n`$, with $`(4n+6)|\varepsilon|\le d^2\lt n+2`$. Small indices are excluded one by one: $`n\le2`$ gives $`a=36`$; for even $`n=4,6`$ no odd $`d`$ fits; for $`8\le n\lt 24`$ only $`d=3`$ fits, and then $`9/\varepsilon\in(45.9,46)`$ clashes with $`4n+6\equiv6\pmod8`$. So $`n\ge24`$ and $`a\ge8192`$.
- **Second continued fraction.** Reading the quality of the convergents of $`z`$ to second order, $`d^2/(4n+6)`$ is a convergent of $`s=\frac16\sinh1`$ lying in the window $`2s-4s/\mu\le\mu^2(d^2/\mu-s)\le2s+2s/\mu`$, $`\mu=4n+6`$.
- **A certificate for the window.** With $`E=6\cdot841!`$ and $`L=\sum_{k=0}^{420}841!/(2k+1)!`$ one has $`L\lt sE\lt L+1`$. The Euclidean algorithm on $`E`$ and $`L`$ gives every convergent of $`s`$ with denominator below $`4\cdot10^{1001}`$, and for each convergent above $`s`$ an integer bracket shows that no multiple of it meets the window. The $`1883`$ steps are evaluated by the kernel of Lean, and the evaluating function is proved correct. Hence $`3(4n+6)\ge4\cdot10^{1001}`$, and $`4^n\le N\le b`$ gives $`\log b\gt 10^{1000}`$.

## Formal verification

Lean proves both theorems as stated, with the sum in the rationals and the bound $`10^{1000}\lt \log b`$ in the reals, and every lemma: the divisibility and size bounds, the case of small left ends, the error bounds with explicit constants, the first and second continued fraction, the window and the certificate. The two certificates, the values for $`a=3,\dots,37`$ and the Euclidean algorithm for $`\frac16\sinh1`$, are evaluated by the kernel with `decide +kernel`, and the functions they evaluate are proved correct. The quotations of Erdős and Graham and of the problem page, the results of the earlier note, and the lists of Canter's repository are cited and lie outside Lean.

[The three pairs, or log b > 10^1000](lean/HarmonicRegion/Main.lean#L389 "HarmonicRegion.main") · [The three pairs are solutions](lean/HarmonicRegion/Sanity.lean#L8 "HarmonicRegion.converse") · [The window for a solution](lean/HarmonicRegion/Main.lean#L287 "HarmonicRegion.window_of_solution") · [The kernel certificate for sinh(1)/6](lean/HarmonicRegion/Computation.lean#L7 "HarmonicRegion.cert_holds")

[Guide](GUIDE.pdf) · [Research note](harmonic-interval-region.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicRegion`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
