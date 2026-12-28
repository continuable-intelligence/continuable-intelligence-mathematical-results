# A block law between the lower and upper limits of the counting function of a B3 set

We prove, in a precise form that we state, a law between the lower and upper limits $`l`$ and $`L`$ of $`|A\cap[1,N]|/N^{1/3}`$ for an infinite set $`A`$ of natural numbers whose sums of three elements are distinct: every truncation of an explicit block sum obeys $`l^3S_I(L/l)\le6`$, and the block sums $`S_I(1)`$ are unbounded. The question behind it is [Erdős Problem 41](https://www.erdosproblems.com/41), which asks whether $`l=0`$ for every infinite such set; the law constrains only sets with $`l\gt 0`$ and says nothing about whether $`l=0`$. O'Bryant announces, for a later part of his series, a bound of the lower limit in terms of the upper limit for odd $`h`$, without a formula [O'Bryant, Section 5.2](https://arxiv.org/abs/2607.23795v2). We formulate the block sum and the two statements here. Together the two theorems give $`l=0`$ or $`l\lt L`$, and hence Helm's theorem (1996) that no such set has $`|A\cap[1,N]|/N^{1/3}\to\alpha`$ with $`\alpha\gt 0`$: this is Helm's published theorem, formalized here in Lean and credited to him. We cite the theorem through Parobek and Helm's abstract as quoted in O'Bryant's annotated bibliography.

## Result

A set $`A\subset\mathbb N`$ is a $`B_3`$ set if $`a+b+c=d+e+f`$ with elements of $`A`$ implies that the multisets $`\{a,b,c\}`$ and $`\{d,e,f\}`$ are equal. Put $`A(N)=|A\cap[1,N]|`$ and

```math
l(A)=\liminf_{N\to\infty}\frac{A(N)}{N^{1/3}},\qquad L(A)=\limsup_{N\to\infty}\frac{A(N)}{N^{1/3}} .
```

For a $`B_3`$ set, $`A(N)^3\le27(3N+1)`$ and $`A(N)/N^{1/3}\le5`$ for $`N\ge1`$, so $`0\le l(A)\le L(A)\le5`$. For $`r\in\mathbb R`$ and $`i,I\in\mathbb N`$ let

```math
h_r(i)=\max\bigl(0,\,(i+1)^{1/3}-r\,i^{1/3}\bigr),\qquad S_I(r)=\sum_{i=1}^{I}\sum_{j=1}^{I}h_r(i)\,h_r(j)\,h_r(i+j) .
```

When $`l=0`$ the quotient $`L/l`$ is read as $`0`$, as in Lean; since then $`l^3=0`$, its value is immaterial.

**Theorem 1 (block law).** For every infinite $`B_3`$ set $`A`$ and every $`I\in\mathbb N`$, with $`l=l(A)`$ and $`L=L(A)`$,

```math
l^3\,S_I(L/l)\le6 .
```

**Theorem 2 (divergence).** For every $`M\in\mathbb R`$ there is $`I`$ with $`S_I(1)\gt M`$; explicitly $`S_{2m}(1)\ge\bigl(\log(m+2)-\log2\bigr)/108`$ for every $`m\in\mathbb N`$.

Theorem 2 concerns the function $`S_I`$ alone and no set. With Theorem 1 it gives a corollary that is a published theorem of Helm (1996), not our result: for every infinite $`B_3`$ set $`A`$, $`l(A)=0`$ or $`l(A)\lt L(A)`$; in Helm's form, no infinite $`B_3`$ set has $`A(N)/N^{1/3}\to\alpha`$ with $`\alpha\gt 0`$.

The inequality of Theorem 1 holds for every set with $`l(A)=0`$, since then its left side is $`0`$. Theorem 1 therefore constrains only infinite $`B_3`$ sets with $`l(A)\gt 0`$, the sets that a positive answer to Erdős's question would exclude, and it says nothing about whether $`l(A)=0`$. It does not improve the upper bounds of $`l(A)`$ alone: Parobek proves $`l(A)\le3^{1/3}`$, in Lean, and $`l(A)\le1.199856`$, and an earlier note of ours proves $`l(A)\le59/50`$.

**Later literature.** This note appeared on 11 December 2026. On 21 December 2026, Aleksei Voskresenskii posted “Upper Bounds, Coupling Laws, and First-Moment Barriers for Lower Densities of Infinite $`B_{2k+1}`$ Sets and Sidon Sequences (Erdős Problems 41 and 1191)”, Zenodo, DOI [10.5281/zenodo.25465347](https://doi.org/10.5281/zenodo.25465347). Theorem 2 reports the sharper bound $`l(A)\lt53/46\approx1.152174`$ for every infinite $`B_3`$ set. Theorem 1 gives a different quantitative relation between the lower and upper limits for every odd $`h=2k+1\ge3`$. We cite this unrefereed preprint as external literature. We have not independently verified its proofs or rebuilt the reported Lean 4 development (mathlib v4.37.0).

The hypotheses are used. The powers of $`4`$ form an infinite $`B_3`$ set, so Theorem 1 is not vacuous. The cubes $`C=\{k^3:k\ge1\}`$ are not a $`B_3`$ set ($`1+1+12^3=1+9^3+10^3`$) and have $`l(C)=L(C)=1`$, so the conclusion of the corollary fails for them. The set $`D=\{(k+2)^3+j:k\in\mathbb N,\ 0\le j\lt10\}`$ is not a $`B_3`$ set ($`8+8+10=8+9+9`$) and has $`l(D)=L(D)=10`$; since $`S_1(1)=h_1(1)^2h_1(2)\gt 9/800`$, the inequality of Theorem 1 fails for $`D`$ at $`I=1`$. Finally $`S_I(2)=0`$ for every $`I`$, so the divergence of Theorem 2 belongs to the ratio $`1`$.

By Theorem 1, $`l(A)`$ lies in $`\Lambda(L)=\{x\in[0,L]:\ x=0\ \text{or}\ x^3S_I(L/x)\le6\ \text{for all}\ I\}`$ with $`L=L(A)`$.

**Bounding the lower limit in terms of the upper limit.** Fix $`h=2k+1\ge3`$. For an infinite $`B_h`$ set let $`l_h,L_h`$ be the lower and upper limits of $`A(N)/N^{1/h}`$. Put $`p=k+1`$, $`q=k`$ and $`K_h=p!\,q!\,\Gamma(p/h)\Gamma(q/h)/\Gamma(1+1/h)^h`$. For $`0\lt l_h\lt L_h`$, the logarithmic estimate in Voskresenskii's Theorem 1(a) gives, with $`r=(l_h/L_h)^h`$,

```math
L_h^h\log\frac{1}{1-r}\le K_h,\qquad
l_h\le\varphi_h(L_h),\qquad
\varphi_h(L)=L\bigl(1-\exp(-K_h/L^h)\bigr)^{1/h}\lt L\quad(L\gt0).
```

The second inequality follows by exponentiation. Part (b) excludes $`l_h=L_h\gt0`$, and $`l_h=0`$ is immediate with $`\varphi_h(0)=0`$. Thus the reported coupling supplies the function sought for $`h=3`$ and its odd-order analogue. It bounds the limits of actual sets. A bound on all of $`\Lambda(L)`$ from the block inequalities alone is a separate question.

Does the specific block inequality extend to odd $`h\ge5`$? The proposed analogue uses $`S_I^{(h)}(r)`$, with the sum over $`h-1`$ indices of $`\prod_s h^{(h)}_r(i_s)\cdot h^{(h)}_r(i_1+\dots+i_{h-1})`$ and $`h^{(h)}_r(i)=\max(0,(i+1)^{1/h}-r\,i^{1/h})`$.

## How the proof works

- **Few triples in blocks.** For a block length $`\ell\ge1`$ let $`n_i=|A\cap[i\ell,(i+1)\ell)|`$. A triple $`(a,b,c)`$ with $`a`$ in block $`i`$, $`b`$ in block $`j`$ and $`c`$ in block $`i+j`$ has $`c\notin\{a,b\}`$ and $`0\lt a+b+\ell-c\lt3\ell`$. If two such triples give the same value, then $`a+b+c'=a'+b'+c`$, and the $`B_3`$ property with $`c\notin\{a,b\}`$ gives $`c=c'`$ and $`\{a,b\}=\{a',b'\}`$. So each of the $`3\ell`$ values is taken by at most two triples, and

```math
\sum_{i=1}^{K}\sum_{j=1}^{K}n_i\,n_j\,n_{i+j}\le6\ell\qquad\text{for all }\ell,K .
```

- **Blocks are filled from below.** For $`t\gt 0`$ there is $`x_0\ge1`$ with $`(l-t)N^{1/3}\le A(N)\le(L+t)N^{1/3}`$ for all $`N\ge x_0`$. If moreover $`t\le l`$, $`t\lt1`$, $`\ell\ge x_0`$ and $`t\ell\ge1`$, then $`A((i+1)\ell-1)\le n_i+A(i\ell)`$ and $`(i+1)\ell-1\ge(i+1-t)\ell`$ give

```math
n_i\ge\ell^{1/3}g_t(i),\qquad g_t(i)=\max\bigl(0,\,(l-t)(i+1-t)^{1/3}-(L+t)\,i^{1/3}\bigr).
```

- **Slack, then the limit.** With $`G_I(t)=\sum_{i,j=1}^{I}g_t(i)g_t(j)g_t(i+j)`$ and $`\ell=\max(x_0,\lceil1/t\rceil)`$, the two steps give $`\ell\,G_I(t)\le6\ell`$, so $`G_I(t)\le6`$ for $`0\lt t\lt\min(l,1)`$. Each term is continuous in $`t`$, and for $`l\gt 0`$, $`g_0(i)=l\,h_{L/l}(i)`$, so $`G_I(0)=l^3S_I(L/l)`$; letting $`t\to0^+`$ proves Theorem 1. For $`l\le0`$ the left side is at most $`0`$.
- **A harmonic lower bound at ratio one.** With $`x=(k+1)^{1/3}`$, $`y=k^{1/3}`$, the identity $`3x^2(x-y)-(x^3-y^3)=(x-y)^2(2x+y)`$ gives $`1\le3(k+1)^{2/3}h_1(k)`$. Multiplying three such bounds and using $`(i+1)(j+1)(i+j+1)\le6(i+1)^3`$ on the strip $`i\le j\le2i`$ gives $`1\le108\,(i+1)^2h_1(i)h_1(j)h_1(i+j)`$ there. Row $`i\le m`$ of $`S_{2m}(1)`$ holds $`i+1`$ such terms and all terms are nonnegative, so

```math
S_{2m}(1)\ge\frac1{108}\sum_{i=1}^{m}\frac1{i+1}\ge\frac{\log(m+2)-\log2}{108},
```

  the last step by $`\log x\le x-1`$ and induction; given $`M`$, $`m=\lceil\exp(108M+\log2)\rceil`$ proves Theorem 2.
- **Helm's theorem as a consequence.** If $`l\gt 0`$ and $`l=L`$, Theorem 2 gives $`I`$ with $`S_I(1)\gt 6/l^3`$, and then $`l^3S_I(L/l)=l^3S_I(1)\gt 6`$ contradicts Theorem 1. If $`A(N)/N^{1/3}\to\alpha\gt 0`$, then $`l=L=\alpha`$, which this excludes.

## Formal verification

Lean proves Theorem 1 and Theorem 2 with the definitions of the formal statement `erdos_41` in formal-conjectures: a $`B_3`$ set is one in which the sum of a multiset of three of its elements determines the multiset, and $`l`$ and $`L`$ are the `liminf` and `limsup` of $`|A\cap[1,N]|/N^{1/3}`$ along the natural numbers. It proves every numbered statement of the accompanying note: the bound $`A(N)^3\le27(3N+1)`$ and $`0\le l\le L\le5`$, the bound on triples in blocks, the lower bound for the blocks, the slack inequality with its continuity and its value at $`t=0`$, the inequality on the strip, the explicit harmonic lower bound, both forms of Helm's theorem as a consequence of the two theorems, and the examples (the powers of $`4`$, the cubes, the set $`D`$, $`S_I(2)=0`$, and the law at $`l=0`$). The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Cited from the literature and outside the Lean project: the question of Erdős Problem 41 and its formal statement `erdos_41` in formal-conjectures; O'Bryant's announcement, in Section 5.2 of the second part of his series, of a bound of the lower limit in terms of the upper limit for odd $`h`$; Parobek's bounds $`l\le3^{1/3}`$ (in Lean) and $`l\le1.199856`$, his Lemma 1 on the distinct values $`a+b-c`$, Theorem 2.4 of his withdrawn manuscript (if $`A(x)/x^{1/3}`$ tends to $`c`$, then $`c=0`$), retained by the README of his repository, and his bound $`S^{(N)}\le2N+1`$ for the two-sided count $`S^{(N)}`$ considered by Helm; the section "Consequence for counting functions" of the README of the repository erdos-b3-density of dhhjejjd (no $`B_3`$ set has $`A(t)=t^{1/3}p(\log_qt)+o(t^{1/3})`$ with $`p`$ positive, continuously differentiable and of period one); the concentration theorem under positive lower limit of jeanfelixM; and the Lean proof of the Sidon analogue $`\liminf A(N)/N^{1/2}=0`$ by laughingbear. Cited through other sources are Helm's theorem and Lemma 1 of his paper in [J. Number Theory 58 (1996)](https://doi.org/10.1006/jnth.1996.0069), and his two-sided count $`S^{(N)}=\#\{(a,b,c)\in A^3:a\le b\lt c,\ |a+b-c|\le N\}`$ in Progr. Math. 139 (1996), as cited by Parobek, with Helm's abstract of the former as quoted in O'Bryant's annotated bibliography; the distinctness device of Graham, as cited by Parobek; and the construction of Wang and Yang of sets with positive upper limit and lower limit $`0`$, as cited by Parobek and by jeanfelixM. Argued in the note: that the corollary $`l=0`$ or $`l\lt L`$ is Helm's theorem, and that Helm's theorem is a case of Theorem 2.4 of Parobek's withdrawn manuscript, of the consequence for counting functions of dhhjejjd (with $`p`$ constant) and of the concentration theorem of jeanfelixM; and that Theorem 1 improves neither $`l\le3^{1/3}`$, $`l\le1.199856`$ nor $`l\le59/50`$. The comparison with Voskresenskii's preprint, including the formula for $`\varphi_h`$, lies outside this Lean project.

[The block law l³ S_I(L/l) ≤ 6 for every infinite B3 set](lean/BThreeBlockLaw/Main.lean#L179 "BThreeBlockLaw.main") · [The block sums at ratio one are unbounded](lean/BThreeBlockLaw/Divergence.lean#L161 "BThreeBlockLaw.main_divergence") · [Helm's theorem, l = 0 or L exceeds l, as a consequence of the two theorems](lean/BThreeBlockLaw/Main.lean#L196 "BThreeBlockLaw.helm") · [At most 6ℓ triples in blocks of a B3 set](lean/BThreeBlockLaw/Triples.lean#L111 "BThreeBlockLaw.block_triples")

[Guide](GUIDE.pdf) · [Research note](b3-liminf-limsup-block-law.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BThreeBlockLaw`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
