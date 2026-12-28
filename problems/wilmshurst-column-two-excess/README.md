# Harmonic polynomials p + conj(q) of degrees n and 2 with at least 3n + 2 zeros when n ≡ 2 (mod 4)

We settle the case of the pairs $`(n,2)`$ with $`n\equiv2\pmod4`$ of Wilmshurst's conjecture on the maximum valence of harmonic polynomials, in the form stated by Lundberg and by Lee, Lerario and Lundberg, in the negative: for every $`n\ge3`$ with $`n\equiv2\pmod4`$, that is $`n=6,10,14,\dots`$, there are complex polynomials $`p`$ of degree $`n`$ and $`q`$ of degree $`2`$ such that the zero set of $`p+\overline q`$ is finite and has at least $`3n+2`$ points, so $`N(n,2)\ge3n+2`$ and Wilmshurst's value $`3n`$ fails at these pairs. Lundberg defines the maximum valence $`N(n,m)`$ and quotes Wilmshurst's conjecture $`N(n,m)=3n-2+m(m-1)`$ [Lundberg, Section 1](https://arxiv.org/abs/2201.00788v2), and Lee, Lerario and Lundberg write it as the bound $`N\le3n-2+m(m-1)`$ [Section 1](https://arxiv.org/abs/1308.6474v1); Wilmshurst's own paper is known to us through these statements and was not read. The polynomials are $`p=\varepsilon z^n+q`$ and $`q=\tfrac{w^2}{4}z^2+wz+\tfrac12`$ with $`w=e^{i\pi/(8n)}`$ and a small real $`\varepsilon`$ of a suitable sign, in Lundberg's family $`\varepsilon z^n+q+\overline q`$, and the two extra zeros come from pairing the lines $`j`$ and $`j+n/2`$.

## Result

For polynomials $`p,q\in\mathbb C[z]`$ write $`Z(p,q)=\{z\in\mathbb C:p(z)+\overline{q(z)}=0\}`$; points are counted without multiplicity. Lundberg's maximum valence is

```math
N(n,m)=\max\bigl|\{z\in\mathbb C:\ p(z)+\overline{q(z)}=0\}\bigr|\qquad(n\gt m\ge1),
```

the maximum over polynomials $`p`$ of degree $`n`$ and $`q`$ of degree $`m`$. In the column $`m=2`$ Wilmshurst's value $`3n-2+m(m-1)`$ is $`3n`$.

**Theorem 1.** For every integer $`n\ge3`$ with $`n\equiv2\pmod4`$ there are polynomials $`p,q\in\mathbb C[z]`$ with $`\deg p=n`$ and $`\deg q=2`$ such that $`Z(p,q)`$ is finite and has at least $`3n+2`$ points. Hence $`N(n,2)\ge3n+2`$, and the bound $`N(n,2)\le3n`$ of Wilmshurst's conjecture fails at $`(n,2)`$ for every such $`n`$. At $`n=6`$ the bound is $`20`$ points.

Finiteness is part of the statement, so a count of points is never the count of an infinite set; it is a real condition, since $`Z(z,-z)`$ contains the real line. The theorem is a lower bound in the column $`m=2`$ for the residue class $`n\equiv2\pmod4`$. The target $`3n+2`$ stays within Wilmshurst's bound $`n^2`$ for every $`n\ge4`$.

Part I of [our study of two polynomial families](../harmonic-valence-quadratic-pencils/) proves that $`3n+2`$ is the exact maximum in Lundberg’s family for $`n\equiv2\pmod4`$. For the unrestricted question in Section 4(c) of the note, Part II gives $`N(n,2)\ge4n-4\gt3n+2`$ in that class for $`n\ge10`$. At $`n=6`$ both constructions guarantee at least $`20`$ zeros.

Counterexamples to Wilmshurst's conjecture were known for other pairs: for $`m=n-3`$ (Lee, Lerario and Lundberg), for $`m=n-2`$ (Lee and Saez), for specific pairs by computer-assisted proof (Hauenstein, Lerario, Lundberg and Mehta), and $`N(n,m)\ge\lceil n\sqrt m\rceil`$ (Lundberg, Theorem 1.1), which exceeds Wilmshurst's value for each fixed $`m\gt 9`$ and all large $`n`$. A zero count above $`3n`$ in the column $`m=2`$ was not found by the recorded search of 10 December 2026.

## How the proof works

Fix $`n\ge3`$, put $`w=e^{i\pi/(8n)}`$, $`q(z)=\tfrac{w^2}{4}z^2+wz+\tfrac12`$ and $`p_\varepsilon=\varepsilon z^n+q`$ with $`\varepsilon`$ real. For $`0\le j\lt n`$ let

```math
\theta_j=\frac{\pi(8j+1)}{8n},\qquad a_j=\tfrac12\cos2\theta_j,\qquad c_j=(-1)^ja_j .
```

- **The count on the lines.** By our [companion construction](../harmonic-valence-column-two/), for even $`n`$ and all real $`\varepsilon\ne0`$ close to $`0`$: $`\deg p_\varepsilon=n`$, $`\deg q=2`$, all zeros of $`p_\varepsilon+\overline q`$ lie on the $`n`$ lines $`z=ue^{i\pi j/n}`$, $`u\in\mathbb R`$, where the equation becomes $`\varepsilon(-1)^ju^n+a_ju^2+2\cos\theta_j\,u+1=0`$; $`Z(p_\varepsilon,q)`$ is finite; every line carries at least two zeros and a good line, one with $`\varepsilon c_j\lt 0`$, at least four. So $`|Z(p_\varepsilon,q)|\ge2n+2|G|`$ for every set $`G`$ of good lines, and $`c_j\ne0`$ for all $`j`$.
- **Pairing.** Let $`n=2h`$ with $`h`$ odd. Then $`2\theta_{j+h}=2\theta_j+\pi`$, so $`a_{j+h}=-a_j`$, and $`(-1)^{j+h}=-(-1)^j`$ because $`h`$ is odd; hence $`c_{j+h}=c_j`$. A line $`j\lt h`$ and its partner $`j+h`$ are good together.
- **Good sets.** For $`S\subseteq\{0,\dots,h-1\}`$ with $`\varepsilon c_j\lt 0`$ on $`S`$, the set $`G=S\cup(S+h)`$ has $`2|S|`$ elements and consists of good lines.
- **The sign of $`\varepsilon`$.** Split $`\{0,\dots,h-1\}`$ into $`P=\{j:c_j\gt 0\}`$ and $`N=\{j:c_j\lt 0\}`$. Since $`|P|+|N|=h`$ is odd, one of them has at least $`(h+1)/2`$ elements. Take a small $`\varepsilon\lt 0`$ and $`S=P`$ if $`2|P|\gt h`$, otherwise a small $`\varepsilon\gt 0`$ and $`S=N`$. Then $`|G|=2|S|\ge h+1`$ and $`|Z(p_\varepsilon,q)|\ge2n+2(h+1)=3n+2`$.

The gain over $`3n`$ is the parity of $`h`$: with $`h`$ odd the majority among $`h`$ lines is strict, and the pairing doubles it to $`h+1=n/2+1`$ good lines out of $`n`$. For $`n=6`$, $`h=3`$: $`c_0\approx0.496`$, $`c_1\approx-0.191`$, $`c_2\approx-0.304`$, and $`c_3,c_4,c_5`$ repeat them. Two of the three first values are negative, so $`\varepsilon\gt 0`$ and $`S=\{1,2\}`$ give the good lines $`G=\{1,2,4,5\}`$ and at least $`2\cdot6+2\cdot4=20=3\cdot6+2`$ zeros.

## Formal verification

Lean proves Theorem 1 in the form "for every $`n\ge3`$ with $`n\bmod4=2`$ there are $`p,q\in\mathbb C[X]`$ with $`\deg p=n`$ and $`\deg q=2`$ whose zero set $`\{z:p(z)+\overline{q(z)}=0\}`$ is finite and has at least $`3n-2+2\cdot1+2`$ points", with the explicit witnesses above. Every lemma of the note is proved in Lean: the count on the lines, with the reduction to the $`n`$ lines, the identities for the quadratic parts and the root counts on one line; the pairing $`c_{j+h}=c_j`$; the good sets; and the choice of the sign of $`\varepsilon`$. The modules `RealLine` and `Lines` come from the [companion proof](../harmonic-valence-column-two/) with only the namespace changed. The definitions of `zeroSet`, `wilmshurst` and `ValenceAtLeast` are the same. The statement here adds the congruence condition and raises the target by two. The checks of the definitions are proved as well: Wilmshurst's value is $`3n`$ at $`m=2`$; $`n=6`$ meets the hypotheses with target $`20`$; $`3n+2\le n^2`$ for $`n\ge4`$; $`Z(z,0)=\{0\}`$; no $`p`$ of degree $`1`$ with constant $`q`$ gives a finite zero set with two points; and $`Z(z,-z)`$ is infinite. The intended axiom bound allows only `propext`, `Classical.choice` and `Quot.sound`.

Cited from the literature and outside the Lean project: the definition of $`N(n,m)`$, Wilmshurst's conjecture, the family $`\varepsilon z^n+q+\overline q`$ with its restriction to the lines, the Descartes bound $`n(m+2)`$ for that family, the problem of choosing $`q`$ deterministically, and the bound $`N(n,m)\ge\lceil n\sqrt m\rceil`$ with Remark 2 (Lundberg); the bound form of the conjecture and the conjecture $`N_-\le m(n-1)`$ for the orientation-reversing zeros, which they show implies $`N_F\le2m(n-1)+n`$ for $`F=p+\overline q`$ without singular zeros (Lee, Lerario and Lundberg), and that conjecture in the form $`N(n,m)\le2m(n-1)+n`$ (Lundberg, Section 4.1); the counterexamples above; the lower bounds $`3n-2`$ and $`m^2+m+n`$ and the caption of Figure 3, with $`12`$ roots at $`(4,2)`$ and $`15`$ at $`(5,2)`$ for parameters chosen by hand in pictures of two curves (Khavinson, Lee and Saez); the footnote on $`(4,2)`$ (Lee and Saez); the bound $`(4m+1)n-5m`$ for polynomials in $`z`$ and $`\overline z`$ of bidegree $`(n,m)`$ (Lundberg, Rosen and Zhang); and, from the abstract of Gao and Liu, lower bounds for regular harmonic polynomials in alternating patterns. Wilmshurst's $`n^2`$ bound and the cases $`m=1`$ (Khavinson and Świątek; Geyer's proof of the Crofoot–Sarason conjecture) and $`m=n-1`$ are cited, not read, as Lundberg reports them. Our reading of the source: the counts of Figure 3 of Khavinson, Lee and Saez are read from the pictures, and we found no proof of these counts in that paper.

[Theorem 1: N(n, 2) ≥ 3n + 2 for n ≡ 2 (mod 4)](lean/WilmshurstColumnTwo/Main.lean#L69 "WilmshurstColumnTwo.main") · [The lines j and j + n/2 have equal signs](lean/WilmshurstColumnTwo/Main.lean#L22 "WilmshurstColumnTwo.pair_sign") · [Good lines come in pairs](lean/WilmshurstColumnTwo/Main.lean#L40 "WilmshurstColumnTwo.good_pairs") · [The count over the n lines](lean/WilmshurstColumnTwo/Lines.lean#L291 "WilmshurstColumnTwo.valence_lower")

[Guide](GUIDE.pdf) · [Research note](wilmshurst-column-two-excess.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `WilmshurstColumnTwo`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
