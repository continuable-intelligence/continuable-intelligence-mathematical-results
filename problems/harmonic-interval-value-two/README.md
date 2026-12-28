# Finitely many intervals with bounded gcd(2a − 1, 2b + 1) whose harmonic sum and a unit fraction add up to two

For every $`G`$, only finitely many intervals $`[a,b]`$ of positive integers with $`\gcd(2a-1,2b+1)\le G`$ satisfy $`\sum_{m=a}^b1/m+1/k=2`$ for some integer $`k\ge1`$. Our proof of 11 December 2026 uses continued fractions. Erdős and Graham (1980, p. 34) asked about all integer totals with no gcd bound. This is the singleton case of [Erdős Problem 288](https://www.erdosproblems.com/288), recorded as `erdos_288.variants.i2_card_eq_1` in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

Yuan and Gao later proved singleton finiteness in Lean 4 ([v0.3.0](https://doi.org/10.5281/zenodo.25532621), 22 December 2026). Their separate classification of 25 December ([v0.4.0](https://doi.org/10.5281/zenodo.25619559), [v0.5.0](https://doi.org/10.5281/zenodo.25630013) with $`b\lt10{,}000{,}000`$) gives exactly $`[1,1]`$, $`[1,2]`$ and $`[1,3]`$ at total $`2`$ without a gcd bound. The proof here is independent of these results.

## Result

Let $`\mathcal S_2`$ be the set of pairs $`(a,b)`$ with $`1\le a\le b`$ such that

```math
\sum_{m=a}^{b}\frac1m+\frac1k=2\qquad\text{for some integer }k\ge1 .
```

For example $`(1,3)\in\mathcal S_2`$ with $`k=6`$, since $`1+\frac12+\frac13+\frac16=2`$, and $`(1,1)\in\mathcal S_2`$ with $`k=1`$.

**Theorem 1.** For every $`G`$ there are only finitely many $`(a,b)\in\mathcal S_2`$ with $`\gcd(2a-1,2b+1)\le G`$.

**Corollary 2.** (a) For $`1\le a\le b`$ the number $`\gcd(2a-1,2b+1)`$ divides the length $`b-a+1`$. (b) For every $`R`$ only finitely many $`(a,b)\in\mathcal S_2`$ have $`b-a+1=R`$. (c) For every $`R\ge1`$ there is an interval $`[a,b]`$, $`1\le a\le b`$, of length $`R`$ with $`\gcd(2a-1,2b+1)=1`$.

**Proposition 3.** If $`(a,b)\in\mathcal S_2`$ and $`b\lt 2a`$, then $`a=b=1`$.

By (a), the intervals of length $`R`$ satisfy the bound $`G=R`$, so Theorem 1 gives (b). By (c), the bound $`G=1`$ already admits intervals of every length.

The quantities behind the proof are

```math
M=a+b,\quad N=b-a+1,\quad p=M+N=2b+1,\quad q=M-N=2a-1,\quad z=\coth1=\frac{e^2+1}{e^2-1},\quad \varepsilon(a,b)=N(Nz-M),
```

with $`(e^2-1)\,\varepsilon(a,b)=N(p-qe^2)`$.

## How the proof works

- **The continued fraction of $`\coth1`$.** With $`J_k=\int_0^1(x(1-x))^ke^{2x}\,dx`$, $`K_0=e^2+1`$ and $`K_{n+1}=2^{n+1}J_n/n!`$, integration by parts gives $`K_n=(2n+1)K_{n+1}+K_{n+2}`$ with $`K_n\gt K_{n+1}\gt 0`$, and $`z=K_0/K_1`$. The complete quotients $`x_n=K_n/K_{n+1}`$ have $`\lfloor x_n\rfloor=2n+1`$, so $`z=[1;3,5,7,\dots]`$.
- **Convergents in lattice form.** The numerators and denominators $`P_n,Q_n`$ of the convergents satisfy $`(P_{n+1}Q_n-P_nQ_{n+1})^2=1`$, so every integer pair is $`u(P_n,Q_n)+v(P_{n+1},Q_{n+1})`$ with integers $`u,v`$; the distance of such a pair from the line of slope $`z`$ is $`\frac{K_{n+2}}{K_1}|u\,z_n-v|`$ with $`z_n=K_{n+1}/K_{n+2}`$, and $`Q_{n+1}|Q_{n+1}z-P_{n+1}|\le1/(2n+3)`$.
- **A window of approximation quality up to $`\frac23`$.** For every $`\delta\gt 0`$ there is $`D`$ such that every rational $`\rho`$ with $`\delta\le\mathop{\mathrm{den}}\nolimits(\rho)^2|z-\rho|\lt\frac23`$ has $`\mathop{\mathrm{den}}\nolimits(\rho)\le D`$. In the decomposition above, a pair with $`u\ne0`$ has quality at least $`\frac23`$ by a case analysis on the signs of $`u`$ and $`v`$; a pair with $`u=0`$ is a convergent, whose quality at most $`1/(2n+3)`$ bounds its index once it is at least $`\delta`$. This step replaces Legendre's criterion, whose constant $`\frac12`$ is too small here.
- **$`k`$ is large.** If a prime $`P`$ has $`c\cdot c!\lt P`$, $`b\lt(c+1)P`$ and $`P+a\le b+1`$, then $`P\mid k`$: the multiples of $`P`$ in $`[a,b]`$ contribute $`\frac1P\sum_{j\in J}\frac1j`$ with $`J\subset\{1,\dots,c\}`$ nonempty, a number of $`P`$-adic norm $`P`$, which only $`1/k`$ can cancel. Three Bertrand primes in $`(b/16,b/2]`$ then give $`b^3\lt512k`$ when $`2a\le b`$ and $`b\ge16\cdot15\cdot15!+16`$.
- **The interval is long.** Comparing the harmonic sum with $`\log(p/q)`$ by telescoping gives $`1\le\log(p/q)\le\frac{13}6`$, hence $`2a\le b`$ for $`a\ge3`$ and $`b\le9a`$.
- **The error lies in a fixed window.** For $`a\ge A_0=16\cdot15\cdot15!+8192`$ the two previous steps give $`\frac1{64}\le\varepsilon(a,b)\lt\frac23`$, using $`7.389056\lt e^2\lt7.389057`$.
- **Assembly.** With $`r=M/N`$ and $`d=\gcd(M,N)`$ one has $`\varepsilon(a,b)=d^2\mathop{\mathrm{den}}\nolimits(r)^2|z-r|`$, and $`d`$ divides $`p`$ and $`q`$, so $`d\le G`$. The window with $`\delta=1/(64(G^2+1))`$ bounds $`\mathop{\mathrm{den}}\nolimits(r)`$, hence $`N\le GD'`$ for an integer $`D'\ge D`$, while $`2a\le b`$ gives $`N\gt a`$. So $`a\le A_0+2GD'+2`$ and $`b\le9a`$.

Proposition 3 comes from the size step alone: $`a\ge3`$ forces $`2a\le b`$, so a pair with $`b\lt 2a`$ has $`a\le2`$ and $`b\le3`$. Of $`[1,1]`$, $`[2,2]`$, $`[2,3]`$ only $`[1,1]`$ lies in $`\mathcal S_2`$, since $`\frac12+\frac1k\le\frac32`$ and $`\frac56+\frac1k\le\frac{11}6`$.

## Formal verification

Lean proves Theorem 1 as the statement that for every natural $`G`$ the set of pairs $`(a,b)`$ with $`1\le a\le b`$, $`\gcd(2a-1,2b+1)\le G`$ and $`\sum_{m=a}^b\frac1m+\frac1k=2`$ in the rationals for some $`k\ge1`$ is finite. The intended axiom bound allows only `propext`, `Classical.choice` and `Quot.sound`. Lean proves every numbered statement of the note: Corollary 2 and Proposition 3, the continued fraction of $`\coth1`$ through the integrals $`J_k`$ and the floors of the complete quotients, the determinant, decomposition and quality bounds of the convergents, the window of quality up to $`\frac23`$, the $`P`$-adic divisibility of $`k`$ and the bound $`b^3\lt512k`$, the logarithmic and size bounds, and the bounds on $`\varepsilon(a,b)`$, all with explicit constants; it also checks the examples $`(1,1)`$ and $`(1,3)`$. The $`P`$-adic step, the logarithmic bounds, the assembly and the integrals for the continued fraction are adapted from earlier formalizations by the authors, among them the one for the value one.

**Shared Lean code.** The [counting study](../harmonic-interval-value-two-count/) includes all nine Lean files of this project unchanged. Here finiteness holds for each fixed bound on the gcd. The companion bounds the number of intervals below an endpoint cutoff without a gcd restriction.

Cited from the literature and outside the Lean project: the question of Erdős and Graham; the problem page; the formal variant of formal-conjectures; Lemma 1 of Section 2.3 of Lim and Steinerberger, which for every real $`x\gt 0`$ shows, by Legendre's criterion, that $`e^xn-\frac{1+e^x}2+\frac yn=m\in\mathbb N`$ forces $`|y|\ge\frac18`$ or that $`\frac{2m+1}{2n-1}`$ is a convergent of $`e^x`$, and which they use for $`x\lt\log\frac{3+\sqrt{13}}2\approx1.1947`$; Cohn's short proof of the continued fraction of $`e`$ by integrals of Hermite's type, the method of the integrals $`J_k`$; Fatou's theorem on approximations with $`|\alpha-\frac ab|\lt\frac1{b^2}`$, as cited by Dujella (Fatou's paper not read); Legendre's criterion in Mathlib, with the constant $`\frac12`$, not used. Also cited: a repository of D. Canter, produced by an AI system and not refereed, which claims for every integer value $`t`$ that $`\Sigma_{a,b}+\frac1m=t`$ has, for $`a\gt b/2`$, exactly the solutions $`(a,b,m)=(1,1,1),(2,2,2),(2,3,6)`$, and that every solution with $`b-a+1=R`$ has $`a\le2R`$; a research note of R. Nayak, prepared with a language model and not refereed, with its Theorem 3.2 on two intersecting intervals with integral total and its Theorem 15.2 on the endpoints of a disjoint family; notes on the Left to Solve page of the formal variant, of the user JohannesDav (1 December 2026: an expansion of $`\log(p/q)`$ around the integer target, uniform in the target, counting bounds $`O(X^{1/4})`$ and $`O_\varepsilon(X^\varepsilon)`$, $`b\ge2a`$ for large $`a`$, and every prime in $`(b/2,b]`$ dividing the denominator of the unit fraction) and of the user chenran818 (2 December 2026: a sketch on paper for the value $`1`$ with bounded greatest common divisor), and a Lean step of the user xor2k on the Left to Solve page, 5 December 2026, on the primes in $`(b/2,b]`$ for every integer value; two Zenodo notes of A. Henriksson, deriving the finiteness from three unproved assertions and studying a hypothetical infinite family, the first with the example $`\Sigma_{1,3}+\frac16=2`$. Our comparisons: at the value $`2`$, Proposition 3 is the case $`a\gt b/2`$ of Canter's first claim and Corollary 2(b) is the finiteness at each fixed length without the bound $`a\le2R`$; the fraction $`\frac{2m+1}{2n-1}`$ of Lim and Steinerberger is our $`p/q`$, the value $`2`$ lies outside their range, and the window of quality up to $`\frac23`$ takes the place of Legendre's criterion. The value $`1`$ of Theorem 1 and the intersecting case for two intervals are earlier results of the authors.

Ao Yuan and Qikai Gao study the [singleton case](https://github.com/AOZHIER/erdos-288-log-bounds), allowing the two intervals to overlap. Their Lean 4 theorem `singleton_finite_harmonic` in [v0.3.0](https://doi.org/10.5281/zenodo.25532621) (22 December 2026) proves finiteness of all triples $`0\le x\lt b`$, $`c\ge1`$ with $`H_b-H_x+1/c\in\mathbb Z`$, where $`H_j=\sum_{i=1}^{j}1/i`$. Putting $`x=a-1`$ and $`c=k`$ gives the closed-interval statement `erdos_288.variants.i2_card_eq_1`, proved explicitly in [v0.3.1](https://doi.org/10.5281/zenodo.25552148) (23 December 2026, 04:39 UTC). This covers all integer totals at once, including $`2`$.

The separate paper and exact computation of 25 December 2026 give $`b\lt29{,}050{,}000`$ in [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and $`b\lt10{,}000{,}000`$ in [v0.5.0](https://doi.org/10.5281/zenodo.25630013). They classify the six triples $`(x,b,c)`$ for the plus sign. The triples $`(0,1,1),(0,2,2),(0,3,6)`$ have total $`2`$ and $`(1,2,2),(1,3,6),(2,6,20)`$ have total $`1`$. For total $`2`$ the triples $`(a,b,k)`$ are $`(1,1,1),(1,2,2),(1,3,6)`$, giving exactly $`[1,1]`$, $`[1,2]`$ and $`[1,3]`$. The classification has no end-to-end Lean proof in these releases. This Lean project checks neither external result.

[Finiteness for a bounded greatest common divisor at the value two](lean/HarmonicIntervalTwo/Main.lean#L73 "HarmonicIntervalTwo.main") · [Finiteness at each fixed length](lean/HarmonicIntervalTwo/Extras.lean#L72 "HarmonicIntervalTwo.fixedLength_finite") · [The case b < 2a: only a = b = 1](lean/HarmonicIntervalTwo/Extras.lean#L91 "HarmonicIntervalTwo.top_half") · [The window of approximation quality for coth 1](lean/HarmonicIntervalTwo/Convergents.lean#L247 "HarmonicIntervalTwo.exists_den_bound2")

[Guide](GUIDE.pdf) · [Research note](harmonic-interval-value-two.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicIntervalTwo`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
