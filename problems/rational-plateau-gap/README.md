# A rational gap at the plateau endpoints of the 1-ratio function

We prove a precise form, stated by us, of a Diophantine step toward Question 3 of Hare, Morris, Sidorov and Theys: for all integer $`2\times2`$ matrices $`B_1,B_2\ge I`$ (entrywise) of determinant one with $`\mathop{\mathrm{tr}}\nolimits (B_1B_2)\gt 2`$ and all natural numbers $`q_1\le q`$, the number $`e=\rho(B_1P)^q/\rho(B_1B_2)^{q_1}`$ of the closed formula of Morris and Sidorov for the left plateau endpoint is a root of an integer quadratic with coefficients at most $`2H^2`$, $`H=(8\sigma^4)^q`$, and every rational $`a/b`$ with $`|a/b-e|\lt 1/(3b^2H^2)`$ equals $`e`$. For the pair $`\{A_0,\alpha A_1\}`$ with $`A_0=\begin{pmatrix}1&1\\0&1\end{pmatrix}`$, $`A_1=A_0^{\mathsf T}`$ and the 1-ratio $`\mathfrak r(\alpha)`$ of its products of maximal growth, the question reads: "If the answer to the previous question is yes, then is it true that $`\mathfrak r^{-1}(\gamma)\notin\mathbb Q`$ whenever $`\gamma\notin\mathbb Q`$?" [Source paper, §9 Question 3](https://arxiv.org/abs/1006.2117v2). The previous question, whether $`\mathfrak r^{-1}(\gamma)`$ is a single point for irrational $`\gamma`$, is answered yes by Theorem 2.3(iii) of Morris and Sidorov, whose Theorem 2.3(ii) gives the closed formula [Endpoint formula, Theorem 2.3](https://arxiv.org/abs/1107.3506v3). Question 3 itself is not decided by our theorem: it is the half of a Liouville argument that does not depend on $`\gamma`$.

## Result

Let $`B_1,B_2`$ be integer $`2\times2`$ matrices with $`B_1,B_2\ge I`$ entrywise and $`\det B_1=\det B_2=1`$, let $`A=B_1B_2`$ with $`T=\mathop{\mathrm{tr}}\nolimits A\gt 2`$, and let $`q_1\le q`$ be natural numbers. Put

```math
\rho=\frac{T+\sqrt{T^2-4}}2,\qquad P=\frac{A-\rho^{-1}I}{\rho-\rho^{-1}},\qquad e=\frac{\mathop{\mathrm{tr}}\nolimits (B_1P)^q}{\rho^{q_1}},
```

$`\sigma`$ the sum of the entries of $`A`$, and $`H=(8\sigma^4)^q`$. Here $`\rho`$ is the spectral radius of $`A`$, $`P=\lim_n\rho^{-n}A^n`$ is its Perron projection, and $`\mathop{\mathrm{tr}}\nolimits (B_1P)`$ is the spectral radius of the rank-one matrix $`B_1P`$, so $`e=\rho(B_1P)^q/\rho(A)^{q_1}`$ is the closed formula of Morris and Sidorov.

**Theorem 1.** (i) There are integers $`c_2\ne0`$, $`c_1`$, $`c_0`$ with $`c_2e^2+c_1e+c_0=0`$ and $`|c_i|\le2H^2`$. (ii) If $`a\in\mathbb Z`$, $`b\ge1`$ and $`|a/b-e|\lt 1/(3b^2H^2)`$, then $`a/b=e`$.

For a standard pair $`(u,v)`$ of a rational $`p/q`$, with $`B_1=\mathcal A(u)`$, $`B_2=\mathcal A(v)`$, $`q=|u|+|v|`$ and $`q_1=|u|`$, the number $`e`$ is the left endpoint of the plateau $`\mathfrak r^{-1}(p/q)`$ (Morris and Sidorov, Theorem 2.3(ii)). [Morris and Sidorov, p. 8, after Theorem 2.3](https://arxiv.org/abs/1107.3506v3) already observed that for rational $`A_0,A_1`$ in their setting, both endpoints have algebraic degree one or two. In the quadratic case they lie in the same quadratic field. For the left endpoint formula, Theorem 1(i) gives the explicit coefficient bound $`2H^2`$ and part (ii) gives the separation $`1/(3b^2H^2)`$ from a distinct rational $`a/b`$. Under our integer matrix hypotheses the pair need not be standard and $`q,q_1`$ need not be word lengths.

## How the proof works

- **Liouville gap (Lemma 2).** If an integer quadratic $`Ax^2+Bx+C=A(x-e)(x-e')`$ does not vanish at $`a/b`$, then $`b^2|A|\,|a/b-e|\,|a/b-e'|\ge1`$, because the left side is $`|Aa^2+Bab+Cb^2|`$, a nonzero integer.
- **Perron data (Lemma 3).** Since $`\det A=1`$, the characteristic polynomial of $`A`$ is $`X^2-TX+1`$, with roots $`\rho\gt 1`$ and $`\rho^{-1}`$. Cayley-Hamilton makes $`P`$ idempotent with $`AP=PA=\rho P`$, so $`\rho^{-n}A^n=P+\rho^{-2n}(I-P)\to P`$; moreover $`\det(B_1P)=0`$ and $`\mathop{\mathrm{tr}}\nolimits (B_1P)\gt 0`$, because $`B_1,B_2\ge I`$ make all entries nonnegative and the diagonals at least $`1`$.
- **The endpoint in $`\mathbb Z[s]`$ (Lemma 4).** With $`s=\sqrt{T^2-4}`$, $`m=\mathop{\mathrm{tr}}\nolimits (B_1A)`$ and $`\tau=\mathop{\mathrm{tr}}\nolimits B_1`$ one has $`\mathop{\mathrm{tr}}\nolimits (B_1P)=(2m-\tau T+\tau s)/(2s)`$ and $`\rho^{-1}=(T-s)/2`$, so $`e=(x+ys)/M`$ with integers $`x,y`$ and $`M=2^{q+q_1}(T^2-4)^q`$. The weight $`w(x+ys)=|x|+|y|T`$ is submultiplicative on $`\mathbb Z[s]`$ since $`s^2\le T^2`$, and $`\tau,T\le\sigma`$, $`m\le\sigma^2`$ give $`0\lt M\le H`$ and $`|x|+|y|T\le H`$.
- **Height (part (i)).** $`e`$ and $`e'=(x-ys)/M`$ are the roots of $`M^2X^2-2xMX+(x^2-(T^2-4)y^2)`$, whose coefficients are at most $`2H^2`$.
- **Exclusion (part (ii)).** Suppose $`a/b\ne e`$ with $`\delta=|a/b-e|\lt 1/(3b^2H^2)\le1/M`$. If $`a/b`$ is a root, it is $`e'`$, and then $`\delta=2|y|s/M\ge2/M`$, since $`s\ge1`$ for the integer $`T\ge3`$. Otherwise Lemma 2 gives $`1\le b^2M^2\delta\,|a/b-e'|`$, and $`M^2|a/b-e'|\le M^2+2M|y|s\le3H^2`$, so $`1\le3b^2H^2\delta`$. Both cases contradict the hypothesis.

**Example.** The note's fixed instance is the slope $`2/5`$: $`B_1=A_0A_1A_0=\begin{pmatrix}2&3\\1&2\end{pmatrix}`$, $`B_2=A_0A_1=\begin{pmatrix}2&1\\1&1\end{pmatrix}`$, $`q=5`$, $`q_1=3`$. Then $`A=\begin{pmatrix}7&5\\4&3\end{pmatrix}`$, $`T=10`$, $`\rho=5+2\sqrt6`$, $`\mathop{\mathrm{tr}}\nolimits (B_1P)=2+17\sqrt6/24`$, and

```math
e=\frac{(2+17\sqrt6/24)^5}{(5+2\sqrt6)^3}=\frac{18577}{18432}-\frac{23339}{221184}\sqrt6=0.7494\ldots\lt \frac34 .
```

Here $`\sigma=19`$ and $`H=(8\cdot19^4)^5=1042568^5\gt 10^{30}`$, so Theorem 1(ii) says that no fraction other than $`e`$ comes within $`1/(3b^2H^2)\lt 10^{-60}/b^2`$ of $`e`$.

## Formal verification

Lean proves Theorem 1 as three statements: the Liouville gap of Lemma 2, the height bound (i) and the exclusion (ii), for all matrices and numbers allowed above. It also proves Lemmas 3 and 4, including that $`P`$ is the limit of $`\rho^{-n}A^n`$, the definition of the Perron projection in the source, and that $`B_1P`$ has determinant zero, so that its spectral radius is its trace. The value of $`e`$ for the slope $`2/5`$ and the inequality $`e\lt 3/4`$ are checked exactly in $`\mathbb Q(\sqrt6)`$, as a regression of the formula. Cited from Morris and Sidorov and not checked in Lean: the identification of $`e`$ with the left plateau endpoint for a standard pair (Theorem 2.3(ii)), Theorem 2.3(iii), and the plateau length bound of Corollary 6.6. The note argues in its abstract, outside Lean, that a bound $`|\alpha_\gamma-e_n|\le K\,q_{n+1}^2\vartheta^{q_{n+1}}`$ for the convergents $`p_n/q_n\gt \gamma`$ of an irrational $`\gamma`$, which is the next question, would together with Theorem 1(ii) exclude a rational $`\alpha_\gamma`$ whenever $`q_{n+1}\log(1/\vartheta)-2q_n\log(8\sigma_n^4)-2\log q_{n+1}\to\infty`$.

[Height and exclusion at the left endpoint](lean/RationalPlateauGap/Main.lean#L156 "RationalPlateauGap.main") · [Exclusion of close rationals](lean/RationalPlateauGap/Main.lean#L58 "RationalPlateauGap.exclusionStatement") · [The endpoint as an element of Z[s] of bounded weight](lean/RationalPlateauGap/Core.lean#L82 "RationalPlateauGap.core") · [The endpoint for the slope 2/5](lean/RationalPlateauGap/Sanity.lean#L223 "RationalPlateauGap.leftEndpoint_two_fifths")

[Guide](GUIDE.pdf) · [Research note](rational-plateau-gap.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `RationalPlateauGap`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
