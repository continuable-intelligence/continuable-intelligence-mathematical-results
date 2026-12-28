# Harmonic polynomials p + conj(q) of degrees n and 2 with at least 3n zeros

We settle the case $`m=2`$ of the lower half of Wilmshurst's conjecture on the maximum valence of harmonic polynomials, in the form stated by Lundberg: for every $`n\ge3`$ there are complex polynomials $`p`$ of degree $`n`$ and $`q`$ of degree $`2`$ such that the zero set of $`p+\overline q`$ is finite and has at least $`3n`$ points, so $`N(n,2)\ge3n`$. Lundberg defines the maximum valence $`N(n,m)`$ and quotes Wilmshurst's conjecture $`N(n,m)=3n-2+m(m-1)`$ [Lundberg, Section 1](https://arxiv.org/abs/2201.00788v2), and Lee, Lerario and Lundberg write it as the bound $`N\le3n-2+m(m-1)`$ [Section 1](https://arxiv.org/abs/1308.6474v1); Wilmshurst's own paper is known to us through these statements and was not read. The polynomials are $`p=\varepsilon z^n+q`$ and $`q=\tfrac{w^2}{4}z^2+wz+\tfrac12`$ with $`w=e^{i\pi/(8n)}`$ and a small real $`\varepsilon`$ of a suitable sign, members of Lundberg's family $`\varepsilon z^n+q+\overline q`$.

## Result

For polynomials $`p,q\in\mathbb C[z]`$ write $`Z(p,q)=\{z\in\mathbb C:p(z)+\overline{q(z)}=0\}`$; points are counted without multiplicity. Lundberg's maximum valence is

```math
N(n,m)=\max\bigl|\{z\in\mathbb C:\ p(z)+\overline{q(z)}=0\}\bigr|\qquad(n\gt m\ge1),
```

the maximum over polynomials $`p`$ of degree $`n`$ and $`q`$ of degree $`m`$. In the column $`m=2`$ Wilmshurst's value $`3n-2+m(m-1)`$ is $`3n`$.

**Theorem 1.** For every integer $`n\ge3`$ there are polynomials $`p,q\in\mathbb C[z]`$ with $`\deg p=n`$ and $`\deg q=2`$ such that $`Z(p,q)`$ is finite and has at least $`3n`$ points. Hence $`N(n,2)\ge3n`$ for every $`n\ge3`$.

Finiteness is part of the statement, so a count of points is never the count of an infinite set; it is a real condition, since $`Z(z,-z)`$ contains the real line. The theorem is the lower half of Wilmshurst's equality in the column $`m=2`$: it shows that the value $`3n`$ is reached for every $`n\ge3`$. At $`n=3`$ the value is $`3n=9=n^2`$, the case $`m=n-1`$ of the conjecture, whose value $`n^2`$ is attained by Wilmshurst's examples, so the case $`n=3`$ is known. For $`m=2`$, Khavinson, Lee and Saez report in the caption of their Figure 3 parameters that produce $`12`$ roots at $`n=4`$ and $`15`$ at $`n=5`$, read from a picture of two curves [arXiv:1508.04439v2](https://arxiv.org/abs/1508.04439v2); we found no proof of these counts in that paper. Lee and Saez write that for $`(n,m)=(4,2)`$ the maximal valence achieved so far is $`12`$. A proof of $`N(n,2)\ge3n`$ for every $`n\ge4`$ was not found by the recorded search of 10 December 2026.

Our [construction by pairing lines](../wilmshurst-column-two-excess/) gives at least $`3n+2`$ zeros when $`n\equiv2\pmod4`$. Part I of [our study of two polynomial families](../harmonic-valence-quadratic-pencils/) proves that the maximum in Lundberg’s family is $`3n+2`$ in that class and $`3n`$ otherwise. For the unrestricted problem in Section 4(a) of the note, Part II gives more than $`3n`$ zeros for every $`n\ge5`$. Its lower bound at $`n=4`$ is $`12`$.

## How the proof works

Fix $`n\ge3`$, put $`w=e^{i\pi/(8n)}`$, $`q(z)=\tfrac{w^2}{4}z^2+wz+\tfrac12`$ and $`p_\varepsilon=\varepsilon z^n+q`$ with $`\varepsilon`$ real. For $`0\le j\lt n`$ let

```math
\theta_j=\frac{\pi(8j+1)}{8n},\qquad a_j=\tfrac12\cos2\theta_j,\qquad b_j=2\cos\theta_j,\qquad g_{j,\varepsilon}(u)=\varepsilon(-1)^ju^n+a_ju^2+b_ju+1 .
```

- **The zeros lie on $`n`$ lines.** On the line $`z=ue^{i\pi j/n}`$, $`u\in\mathbb R`$, one has $`wz=ue^{i\theta_j}`$ and $`z^n=(-1)^ju^n`$, so $`p_\varepsilon(z)+\overline{q(z)}=\varepsilon z^n+2\mathop{\mathrm{Re}}\nolimits q(z)=g_{j,\varepsilon}(u)`$. Conversely, the imaginary part of $`p_\varepsilon+\overline q`$ is $`\varepsilon\mathop{\mathrm{Im}}\nolimits z^n`$, so for $`\varepsilon\ne0`$ every zero lies on one of the $`n`$ lines $`\mathop{\mathrm{Im}}\nolimits z^n=0`$, and none is $`0`$ because $`g_{j,\varepsilon}(0)=1`$. Distinct lines meet only at $`0`$, so $`Z(p_\varepsilon,q)`$ is finite and $`|Z(p_\varepsilon,q)|`$ is the sum over $`j\lt n`$ of the numbers of real roots of $`g_{j,\varepsilon}`$. This family and its reduction to the lines are Lundberg's (Section 3, (3.1)–(3.6), there with $`\varepsilon\gt 0`$).
- **The quadratic parts.** From $`\cos2\theta=2\cos^2\theta-1`$, $`b_j^2-4a_j=2\gt 0`$, so each quadratic part $`a_ju^2+b_ju+1`$ has two real roots; and $`a_j\ne0`$, since $`\cos2\theta_j=0`$ would force the odd number $`8j+1`$ to equal $`2n(2k+1)`$.
- **One line.** Let $`a\ne0`$, $`c\gt 0`$, $`4ac\lt b^2`$ and $`\sigma\ne0`$. For all $`\varepsilon\ne0`$ close to $`0`$, $`\varepsilon\sigma u^n+au^2+bu+c`$ has at least $`2`$ distinct real roots, at least $`3`$ if $`n`$ is odd, and at least $`4`$ if $`n`$ is even and $`\varepsilon\sigma a\lt 0`$. Reason: three points where the quadratic part has the signs $`+,-,+`$ relative to $`a`$ keep them for small $`\varepsilon`$, which gives two roots; far out the term $`\varepsilon\sigma u^n`$ dominates and adds one sign change for odd $`n`$, and two for even $`n`$ when its sign is opposite to that of $`a`$.
- **All lines.** For small $`\varepsilon\ne0`$, every line carries at least $`2`$ zeros, at least $`3`$ if $`n`$ is odd, and at least $`4`$ on a good line, one with $`\varepsilon(-1)^ja_j\lt 0`$, when $`n`$ is even.
- **The sign of $`\varepsilon`$.** For odd $`n`$ the count is at least $`3n`$. For even $`n`$ the numbers $`c_j=(-1)^ja_j`$ are nonzero; if at least half of them are positive take $`\varepsilon\lt 0`$, otherwise more than half are negative and take $`\varepsilon\gt 0`$. Then at least $`n/2`$ lines are good, and $`|Z(p_\varepsilon,q)|\ge2n+2\cdot\tfrac n2=3n`$.

For $`n=4`$: $`c_0=\tfrac12\cos\tfrac\pi{16}\approx0.490`$, $`c_1=\tfrac12\sin\tfrac\pi{16}\approx0.098`$, $`c_2=-c_0`$, $`c_3=-c_1`$. Two of the four are positive, so $`\varepsilon\lt 0`$ makes the lines $`j=0,1`$ good, and the count is at least $`2\cdot4+2\cdot2=12`$ zeros, the number that Lee and Saez give as the maximal valence achieved so far at $`(4,2)`$.

## Formal verification

Lean proves Theorem 1 in the form "for every $`n\ge3`$ there are $`p,q\in\mathbb C[X]`$ with $`\deg p=n`$ and $`\deg q=2`$ whose zero set $`\{z:p(z)+\overline{q(z)}=0\}`$ is finite and has at least $`3n-2+2\cdot1`$ points", with the explicit witnesses $`p_\varepsilon`$ and $`q`$ above. Every lemma of the note is proved in Lean: the reduction to the $`n`$ lines with the zero set as a disjoint union of line roots, the identity $`b_j^2-4a_j=2`$ and $`a_j\ne0`$, the root counts on one line for small $`\varepsilon`$, the count over all lines, and the choice of the sign of $`\varepsilon`$ by majority. The checks of the definitions are proved as well: Wilmshurst's value is $`3n`$ at $`m=2`$, $`3n-2`$ at $`m=1`$ and $`n^2`$ at $`m=n-1`$; $`Z(z,0)=\{0\}`$; no $`p`$ of degree $`1`$ with constant $`q`$ gives a finite zero set with two points; and $`Z(z,-z)`$ is infinite. The intended axiom bound allows only `propext`, `Classical.choice` and `Quot.sound`.

Cited from the literature and outside the Lean project: the definition of $`N(n,m)`$, Wilmshurst's conjecture, the family $`\varepsilon z^n+q+\overline q`$ with its restriction to the lines, the Descartes bound $`n(m+2)`$ for that family, the problem of choosing $`q`$ deterministically and the bound $`N(n,m)\ge\lceil n\sqrt m\rceil`$ (Lundberg); the bound form of the conjecture and the conjecture $`N_-\le m(n-1)`$ for the orientation-reversing zeros, which they show implies $`N_F\le2m(n-1)+n`$ for $`F=p+\overline q`$ without singular zeros (Lee, Lerario and Lundberg), and that conjecture in the form $`N(n,m)\le2m(n-1)+n`$ (Lundberg, Section 4.1); the lower bounds $`3n-2`$ and $`m^2+m+n`$ and the caption of Figure 3, with $`12`$ roots at $`(4,2)`$ and $`15`$ at $`(5,2)`$ for parameters chosen by hand in pictures of two curves (Khavinson, Lee and Saez); the footnote on $`(4,2)`$ (Lee and Saez); the earlier counterexamples for $`m=n-3`$, for $`m=n-2`$ and in certified finite cases (Lee, Lerario and Lundberg; Lee and Saez; Hauenstein, Lerario, Lundberg and Mehta, as Lundberg cites them); the bound $`(4m+1)n-5m`$ for polynomials in $`z`$ and $`\overline z`$ of bidegree $`(n,m)`$ (Lundberg, Rosen and Zhang); and, from the abstract of Gao and Liu, a condition for exactly $`9`$ zeros of $`z^3+a\overline z^2+bz+1`$. Wilmshurst's finiteness and $`n^2`$ bound, the sharp case $`m=n-1`$ (Wilmshurst; Bshouty, Hengartner and Suez) and the case $`m=1`$ (Khavinson and Świątek; Geyer's proof of the Crofoot–Sarason conjecture) are cited, not read, as Lundberg reports them. Our reading of the source: we found no proof of the counts of Figure 3 of Khavinson, Lee and Saez in that paper.

[Theorem 1: N(n, 2) ≥ 3n for every n ≥ 3](lean/HarmonicValenceTwo/Main.lean#L23 "HarmonicValenceTwo.main") · [The count over the n lines](lean/HarmonicValenceTwo/Lines.lean#L291 "HarmonicValenceTwo.valence_lower") · [Real roots on one line for small ε](lean/HarmonicValenceTwo/RealLine.lean#L225 "HarmonicValenceTwo.line_count") · [The zero set is the union of the line roots](lean/HarmonicValenceTwo/Lines.lean#L207 "HarmonicValenceTwo.zeroSet_eq")

[Guide](GUIDE.pdf) · [Research note](harmonic-valence-column-two.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicValenceTwo`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
