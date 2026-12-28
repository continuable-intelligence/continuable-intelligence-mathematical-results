# Harmonic intervals completed to two and the convergents of coth(1)

Erdős and Graham asked whether a harmonic interval plus one unit fraction can be an integer infinitely often. Our formulation fixes the total at two and asks for an effective count and a restriction on the endpoints of large solutions. For $`X\ge3`$ there are at most $`B+3\log\log X+6`$ such intervals with right endpoint at most $`X`$, for an explicit $`B`$. The argument applies without a bound on $`\gcd(2a-1,2b+1)`$. [Single-fraction formulation of Problem 288](https://www.erdosproblems.com/288).

## Our contribution

We give an effective count and a restriction on the possible endpoints. Every sufficiently large solution produces a convergent of $`\coth 1`$ and an integer square in an explicit shrinking interval. The resulting gap between indices gives the count. A separate argument by [OpenAI Codex and C. Davis](https://github.com/1337isnot1337/solved-conjectures/tree/2cb64226) claims finiteness for each fixed total. That would imply a bound with an unspecified constant. Our explicit inequalities are independent of that claim and of the [singleton classification](https://doi.org/10.5281/zenodo.25630013) by Qikai Gao and Ao Yuan. The latter gives the exact list for total two.

## Result

P. Erdős and R. L. Graham (Monogr. Enseign. Math. 28, Genève, 1980, p. 34) write: "Suppose we let $`\Sigma_{a,b}`$ denote the sum $`\sum_{i=0}^{b-a}\frac1{a+i}`$. It is probably true that $`\Sigma_{a,b}+\Sigma_{c,d}`$ is an integer only finitely often. However this will probably be difficult to prove since we can not even show that $`\Sigma_{a,b}+\frac1n`$ is an integer only a finite number of times."

Let $`\mathcal S`$ be the set of pairs $`(a,b)`$, $`1\le a\le b`$, such that

```math
\sum_{m=a}^{b}\frac1m+\frac1k=2\qquad\text{for some integer }k\ge1 ;
```

for example $`(1,1)`$, $`(1,2)`$ and $`(1,3)`$ lie in $`\mathcal S`$, with $`k=1,2,6`$, and $`(2,2)`$ does not. Convergents are numbered from $`0`$. Put

```math
s=\frac16\sinh2,\qquad d=\gcd(2a-1,2b+1),\qquad A=16\cdot15\cdot15!+8192,
```

$`P_0=P_1=1`$, $`P_{n+2}=(2n+3)P_{n+1}+P_n`$ and $`Q_0=0`$, $`Q_1=1`$, $`Q_{n+2}=(2n+3)Q_{n+1}+Q_n`$; then $`P_{n+1}/Q_{n+1}`$ is the convergent of index $`n`$ of $`\coth1`$, and $`q_n=Q_{n+1}\,|Q_{n+1}\coth1-P_{n+1}|`$ is its quality.

**Theorem 1.** Let $`L=A+69\,Q_{32}`$ and $`B=(L+1)(9L+1)`$. For every integer $`X\ge3`$ the number of $`(a,b)\in\mathcal S`$ with $`b\le X`$ is at most $`B+3\log\log X+6`$. Consequently it is at most $`C\log\log X`$ with $`C=50(B+6)+3`$.

**Theorem 2.** For every $`\varepsilon\gt0`$, all but finitely many $`(a,b)\in\mathcal S`$ have an index $`n`$ such that $`(a+b)/(b-a+1)`$ is the convergent of index $`n`$ of $`\coth1`$ and

```math
\Bigl|(2n+3)^3\Bigl(d^2-s\Bigl(2n+3+\frac2{2n+3}\Bigr)\Bigr)-\sinh2\Bigr|\le\varepsilon .
```

**Theorem 11.** Let $`\mathcal R`$ be the set of indices $`n\ge0`$ for which some natural number $`d`$ satisfies

```math
\Bigl|d^2-\frac{s}{q_n}\Bigr|\le\frac{21636\,(2n+5)}{Q_{n+1}} .
```

Every $`(a,b)\in\mathcal S`$ with $`a\ge A`$ whose ratio $`(a+b)/(b-a+1)`$ is the convergent of index $`n`$ satisfies this inequality with $`d=\gcd(2a-1,2b+1)`$, so $`n\in\mathcal R`$. If $`\mathcal R`$ is finite, then $`\mathcal S`$ is finite.

So $`\mathcal R`$ is the set of indices at which $`s/q_n`$ lies within $`21636(2n+5)/Q_{n+1}`$, a distance at most $`21636(2n+5)/3^n`$, of the square of a natural number; it is defined by $`e^2`$ and the convergents of $`\coth1`$ alone. The question here is whether $`\mathcal R`$ is finite. The implication in Theorem 11 goes from finiteness of the indices to finiteness of the solutions. The external classification of the solutions does not decide the index question.

Ao Yuan and Qikai Gao study the [singleton case](https://github.com/AOZHIER/erdos-288-log-bounds), allowing the two intervals to overlap. In [v0.2.0-preprint](https://doi.org/10.5281/zenodo.25405572) (19 December 2026) they give a finiteness argument. Their Lean 4 theorem `singleton_finite_harmonic` in [v0.3.0](https://doi.org/10.5281/zenodo.25532621) (22 December 2026) proves finiteness of all triples $`0\le x\lt b`$, $`c\ge1`$ with $`H_b-H_x+1/c\in\mathbb Z`$, where $`H_j=\sum_{i=1}^{j}1/i`$. Putting $`x=a-1`$ and $`c=k`$ gives the closed-interval statement `erdos_288.variants.i2_card_eq_1`, proved explicitly in [v0.3.1](https://doi.org/10.5281/zenodo.25552148) (23 December 2026, 04:39 UTC). This covers all integer totals at once, including $`2`$.

The separate paper and exact computation of 25 December 2026 give $`b\lt29{,}050{,}000`$ in [v0.4.0](https://doi.org/10.5281/zenodo.25619559) and $`b\lt10{,}000{,}000`$ in [v0.5.0](https://doi.org/10.5281/zenodo.25630013). They classify the six triples $`(x,b,c)`$ for the plus sign. The triples $`(0,1,1),(0,2,2),(0,3,6)`$ have total $`2`$ and $`(1,2,2),(1,3,6),(2,6,20)`$ have total $`1`$. For total $`2`$ the triples $`(a,b,k)`$ are $`(1,1,1),(1,2,2),(1,3,6)`$, giving exactly $`[1,1]`$, $`[1,2]`$ and $`[1,3]`$. The classification has no end-to-end Lean proof in these releases. This Lean project checks neither external result.

Two earlier drafts treat pairs of intervals. Their claims are outside this Lean project. OpenAI Codex and C. Davis (`github.com/1337isnot1337/solved-conjectures`, folder `results/erdos-288-harmonic-intervals`, commit ef499451 of 12 December 2026 and last change 2cb64226 of 13 December 2026; no independent review and no Lean) write the disjoint intervals in increasing order as $`[a,b],[c,d]`$ (in this paragraph and the next, $`c`$ and $`d`$ are the ends of the second interval) and state: "Fix $`6/7\lt\theta\lt1`$. There are only finitely many disjoint pairs with positive integer total $`m`$ satisfying $`m\le(\log b)\exp(-(\log\log b)^\theta)`$, $`b\ge3`$", and "This includes each fixed total and allows both lengths to vary." The proof of the claim rests on a separation theorem stated "for all sufficiently large $`b`$", without an explicit threshold. The audit of that text credits an earlier argument of the same project for fixed totals to c1-06 (cited, not read, as reported in that audit). By Lemma 7, a pair $`(a,b)\in\mathcal S`$ with $`a\ge A`$ and the integer $`k`$ of its equation form such a pair with $`c=d=k\gt b`$ and total $`2`$, and by Lemma 9 the pairs with $`a\lt A`$ are finitely many; so the claim, if correct, gives the finiteness of $`\mathcal S`$, Theorem 2, and Theorem 1 with a constant that is not explicit.

J. He with OpenAI Codex agents ([github.com/jasonjche/erdos-288](https://github.com/jasonjche/erdos-288), commit 9d532440, 17 December 2026; private drafts for independent review) consider pairs of intervals with $`H_b-H_n+H_d-H_{c-1}=k\in\mathbb Z`$, $`n=a-1`$ in their notation, $`b\le d`$, $`H_j=\sum_{i\le j}1/i`$. Their draft on the logarithmic count states in its Theorem A that the number of pairs with $`b\le X`$ is at most $`\log X/\log(5/4)+O((\log X)^{1/2}(\log\log X)^{3/2})`$, and in its Section 9 the bound $`Z/\log(5/4)+O((Z(\log Z)^2)^{5/9})`$, $`Z=\log X`$. Their companion draft on interpolation states in its Section 1 the bound $`O(\log B\log\log B)`$ for the pairs with $`b\le B`$, and: "For any fixed $`\epsilon\gt0`$, at most $`O_\epsilon((\log\log B)^3)`$ pairs with $`b\le B`$ have $`n\ge b^\epsilon`$"; it adds that "[t]he finiteness problem remains open here, including for $`c=d`$". By Lemma 7, a pair $`(a,b)\in\mathcal S`$ with $`a\ge A`$ and the integer $`k`$ of its equation is such a pair with $`c=d=k\gt b`$ (from $`b^3\lt512k`$) and $`n=a-1\ge b/9-1`$ (from $`b\le9a`$), so that second bound concerns these solutions; Theorem 1 has $`\log\log X`$ in place of $`(\log\log X)^3`$. The texts of these drafts that we read mention neither $`\coth1`$ nor continued fractions.

## How the proof works

- **The continued fraction of $`\coth1`$ (Lemma 3).** Put $`z=\coth1=(e^2+1)/(e^2-1)`$, $`K_0=e^2+1`$ and $`K_{n+1}=2^{n+1}n!^{-1}\int_0^1(x(1-x))^ne^{2x}\,dx`$. Integration by parts gives $`K_n=(2n+1)K_{n+1}+K_{n+2}`$ with $`K_n\gt0`$, and $`z=K_0/K_1`$. The complete quotients $`K_n/K_{n+1}=2n+1+K_{n+2}/K_{n+1}`$ with $`0\lt K_{n+2}/K_{n+1}\lt1`$ give the partial quotients $`2n+1`$, so $`z=[1;3,5,7,\dots]`$ and its convergent of index $`n`$ is $`P_{n+1}/Q_{n+1}`$; by induction $`Q_nz-P_n=(-1)^{n+1}K_{n+1}/K_1`$, $`K_1=Q_{n+1}K_{n+1}+Q_nK_{n+2}`$ and $`3^n\le Q_{n+1}`$. The expansion is classical and goes back to Lambert (Mémoire sur quelques propriétés remarquables des quantités transcendantes circulaires et logarithmiques, Hist. Acad. Roy. Sci. Berlin 1761 (1768), 265–322; cited, not read, with its years and pages as listed in reference [2] of [M. Waldschmidt's outline](https://swc-math.github.io/aws/2008/08WaldschmidtOutline.pdf)); Lemma 3 proves it in the form used here.
- **The quality is exact (Lemmas 4 and 5).** With $`f_n=Q_n/Q_{n+1}+K_{n+3}/K_{n+2}`$ one has $`(2n+3+f_n)\,q_n=1`$ and $`0\le f_n\le2`$, because $`q_n=Q_{n+1}K_{n+2}/K_1`$ and $`K_1=Q_{n+2}K_{n+2}+Q_{n+1}K_{n+3}`$. One more step of the two recurrences bounds both ratios in $`f_n`$ by rational functions of $`m=2n+3`$ and gives $`|m^2(mf_n-2)-6|\le54/m`$ for $`n\ge3`$.
- **Quality below $`\frac23`$ forces a convergent (Lemma 6).** Write a rational $`\rho`$ as $`r/t`$ in lowest terms with $`Q_{n+1}\le t\lt Q_{n+2}`$, and $`(r,t)=u(P_n,Q_n)+v(P_{n+1},Q_{n+1})`$ with integers $`u,v`$ (the determinant is $`\pm1`$). For $`n\ge1`$ and $`u\ne0`$ a case analysis with the partial quotient $`2n+3\ge5`$ gives $`t\,|tz-r|\ge\frac23`$; $`u=0`$ forces $`v=1`$; and for $`n=0`$ the bounds $`1.313\lt z\lt1.3131`$ leave only $`\rho=1`$. So $`\mathop{\mathrm{den}}\nolimits(\rho)^2|z-\rho|\lt\frac23`$ makes $`\rho`$ a convergent of $`z`$. Legendre's criterion, in Mathlib as `Real.exists_rat_eq_convergent`, needs the constant $`\frac12`$. The step is of the type of Fatou's theorem, quoted by A. Dujella ([Continued fractions and RSA with small secret exponent, arXiv:cs/0402052v1, p. 4](https://arxiv.org/abs/cs/0402052)) after Fatou (C. R. Acad. Sci. Paris 139 (1904), 1019–1021; cited, not read, as cited by Dujella): "if $`|\alpha-\frac ab|\lt\frac1{b^2}`$, then $`\frac ab=\frac{p_m}{q_m}`$ or $`\frac{p_{m+1}\pm p_m}{q_{m+1}\pm q_m}`$". The Lean proof uses the lattice decomposition and neither of these theorems.
- **The error of a solution (Lemma 7).** With $`M=a+b`$, $`N=b-a+1`$, $`p=2b+1`$, $`q=2a-1`$ and $`\epsilon(a,b)=N(Nz-M)`$ one has $`(e^2-1)\,\epsilon(a,b)=N(p-qe^2)`$. Every $`(a,b)\in\mathcal S`$ has $`b\le9a`$, and for $`a\ge A`$ the earlier note gives, with no condition on the greatest common divisor, $`2a\le b`$, $`b^3\lt512k`$ and $`\frac1{64}\le\epsilon(a,b)\lt\frac23`$. With $`E=e^2`$, $`t=1/q`$, $`w=1/p^2`$ and $`p=qEu`$, $`u=e^\eta`$, the bounds $`2x+\frac23x^3\le\log\frac{1+x}{1-x}\le2x+\frac23\frac{x^3}{1-x^2}`$, the equation of $`\mathcal S`$ and $`1/k\le512t^3`$ give $`t^2/6-w/6-513t^3\le\eta\le t^2/6-w/6`$; the cubic term of the exponential then puts $`\epsilon(a,b)=\frac{E/2}{E-1}(Eu-1)\,q^2(u-1)`$ within $`2404\,t`$ of $`(E^2-1)/(12E)=s`$, so $`|\epsilon(a,b)-s|\le2404/a`$, and $`\frac35\lt s\lt\frac{61}{100}`$.
- **The index and the square.** Since $`p`$ and $`q`$ are odd, $`d=\gcd(p,q)=\gcd(M,N)`$ and $`N=d\,\mathop{\mathrm{den}}\nolimits(r)`$ for $`r=M/N`$, so $`\epsilon(a,b)=d^2\mathop{\mathrm{den}}\nolimits(r)^2|z-r|`$. For $`a\ge A`$ the quality of $`r`$ is below $`\frac23`$, so $`r`$ is the convergent of some index $`n`$, the index of $`(a,b)`$, and $`d^2=\epsilon(a,b)\,(2n+3+f_n)`$.
- **The window (Lemma 8).** For $`a\ge A`$, index $`n\ge3`$ and $`m=2n+3`$, the identity $`m^3\bigl(d^2-s(m+\frac2m)\bigr)-6s=s\bigl(m^2(mf_n-2)-6\bigr)+m^3(m+f_n)(\epsilon(a,b)-s)`$ and $`Q_{n+1}=\mathop{\mathrm{den}}\nolimits(r)\le N\le9a`$ give $`\bigl|m^3\bigl(d^2-s(m+\frac2m)\bigr)-6s\bigr|\le\frac{33}m+\frac{21636\,m^3(m+2)}{Q_{n+1}}`$. For $`n\ge32`$ the right side is at most $`1`$: $`33/m\le\frac12`$, and $`2\cdot21636\,m^3(m+2)\le3^n\le Q_{n+1}`$ is one numeral comparison at $`n=32`$ and, for $`n=k+32`$, the identity $`3(2n+3)^3(2n+5)-(2n+5)^3(2n+7)=32k^4+4256k^3+212112k^2+4694712k+38933802\gt0`$.
- **Near pairs and gaps (Lemmas 9 and 10).** The pairs with $`a\lt A`$, or with $`a\ge A`$ and index below $`n_0`$, have $`a\le L_{n_0}=A+(2n_0+5)Q_{n_0}`$ and $`b\le9L_{n_0}`$, since then $`d^2\lt\frac23(2n+5)`$, $`N=d\,Q_{n+1}\le(2n_0+5)Q_{n_0}`$ and $`a\lt N`$. For two pairs with $`a,a'\ge A`$ and indices $`32\le n\le n'`$, write $`d^2=s(m+2/m)+\beta/m^3`$ and $`d'^2=s(m'+2/m')+\beta'/m'^3`$ with $`|\beta-6s|\le1`$ and $`|\beta'-6s|\le1`$. If $`m+2\le m'\le\frac75m`$, the integer $`d^2m'-d'^2m`$ would lie strictly between $`0`$ and $`1`$, because $`2s(\frac75-\frac57)\lt0.837`$ and $`m\ge67`$; so $`n\lt n'`$ forces $`7(2n+3)\lt5(2n'+3)`$, and $`n=n'`$ gives $`m^3|d^2-d'^2|\le2`$, hence $`d=d'`$ and equal pairs.
- **Assembly.** For Theorem 2, the right side of Lemma 8 tends to $`0`$ since $`n^4/3^n\to0`$, and Lemma 9 leaves finitely many pairs below any index. For Theorem 1, at most $`B`$ pairs have $`a\lt A`$ or an index below $`32`$ (Lemma 9 with $`n_0=32`$); every other pair with $`b\le X`$ has $`3^n\le Q_{n+1}\le N\le X`$, so $`2n+3\le5\log X`$, and its value $`\lfloor\log(2n+3)/\log\frac75\rfloor`$ determines it by Lemma 10; since $`\log\frac75\gt\frac13`$ and $`3\log5\lt5`$ there are at most $`3\log\log X+6`$ such values, and $`\log\log3\ge\frac1{50}`$ gives $`C`$. For Theorem 11, $`d^2-s(2n+3+f_n)=(\epsilon(a,b)-s)(2n+3+f_n)`$ with $`|\epsilon(a,b)-s|\le21636/Q_{n+1}`$ and $`2n+3+f_n\le2n+5`$, while $`s(2n+3+f_n)=s/q_n`$; Lemmas 9 and 10 map the remaining pairs injectively into $`\mathcal R`$.

## Formal verification

Lean proves Theorem 1 in both forms, the explicit bound $`B+3\log\log X+6`$ and the existence of a constant $`C`$ with the count at most $`C\log\log X`$ for every natural $`X\ge3`$, and Theorem 2 as stated, with the sum taken in the rationals and the convergents taken from Mathlib's continued fraction of the real number $`\cosh1/\sinh1`$. It proves Theorem 11, with the set of indices written through $`s\,(2n+3+f_n)`$, and every lemma of the accompanying note: the continued fraction of $`\coth1`$ through the integrals $`K_n`$ and the integer parts of the complete quotients, the exact quality and its second-order bound, the step from quality below $`\frac23`$ to a convergent, the bounds on the error with the constants $`A`$ and $`2404`$, the window with the constants $`54`$, $`33`$, $`21636`$ and the threshold $`32`$, the near pairs and the gap between indices; it also checks the examples $`(1,1)`$, $`(1,2)`$, $`(1,3)`$ and $`(2,2)`$. The kernel accepts the main theorems. The intended axiom bound allows only `propext`, `Classical.choice` and `Quot.sound`.

**Shared Lean code.** This project includes all nine Lean files of the [bounded-gcd proof](../harmonic-interval-value-two/) unchanged and adapts parts of the [continued-fraction study](../harmonic-interval-second-floor/). The counting bound here is doubly logarithmic in the endpoint cutoff and requires no gcd bound.

Cited from the literature and outside the Lean project: the sentence of Erdős and Graham; the statement `erdos_288.variants.i2_card_eq_1` of formal-conjectures (commit 9dcbeca), the external Lean proof of Yuan and Gao and their separate classification; the bounds of J. He with OpenAI Codex agents and the claim of OpenAI Codex and C. Davis, which are claims and are not checked in Lean, and the earlier argument for fixed totals that the audit of the latter credits to c1-06 (cited, not read, as reported there); the expansion $`\coth1=[1;3,5,7,\dots]`$, attributed to Lambert (cited, not read; years and pages as listed in reference [2] of M. Waldschmidt's outline); Fatou's theorem as quoted by Dujella (Fatou's paper cited, not read, as cited by Dujella); and Legendre's criterion in Mathlib, which the proofs do not use. Reading of the sources: the texts of those drafts that we read mention neither $`\coth1`$ nor continued fractions, and the separation theorem of that claim is stated for all sufficiently large $`b`$, without an explicit threshold. Argued in the note: the two comparisons of the Result section, by which a solution with $`a\ge A`$ is a pair of those texts with the single-element interval $`[k,k]`$, $`k\gt b`$.

| Statement | Content | Lean declaration |
| --- | --- | --- |
| Theorem 1 | The count with an explicit constant B | [`HarmonicTwoCount.main_explicit`](lean/HarmonicTwoCount/Main.lean#L428) |
| Theorem 1 | A uniform multiple of log log X for X ≥ 3 | [`HarmonicTwoCount.main`](lean/HarmonicTwoCount/Main.lean#L540) |
| Theorem 2 | Convergents of coth 1 and the limit law | [`HarmonicTwoCount.main_convergent`](lean/HarmonicTwoCount/Main.lean#L157) |
| Convergents | Quality below 2/3 forces a convergent of coth 1 | [`HarmonicTwoCount.exists_conv_of_quality`](lean/HarmonicTwoCount/Conv.lean#L40) |
| Gap | Separation of the indices of two large solutions | [`HarmonicTwoCount.far_gap`](lean/HarmonicTwoCount/Main.lean#L297) |
| Theorem 11 | The square of the gcd lies in a shrinking interval | [`HarmonicTwoCount.far_square_window`](lean/HarmonicTwoCount/Rung2.lean#L29) |
| Theorem 11 | Finiteness follows from finiteness of the admissible indices | [`HarmonicTwoCount.solutions_finite_of_rung2`](lean/HarmonicTwoCount/Rung2.lean#L70) |

[Guide](GUIDE.pdf) · [Research note](harmonic-interval-value-two-count.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicTwoCount`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
