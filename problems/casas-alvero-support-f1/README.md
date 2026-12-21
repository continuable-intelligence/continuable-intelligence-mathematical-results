# No Casas-Alvero polynomial with support {2, q, 2q − 1} in degree 2q for q ≥ 15

We prove, in a precise form that we state, that over every algebraically closed field of characteristic zero, for every integer $`q\ge15`$ and all nonzero $`a,b,c`$, the polynomial $`X^{2q}+aX^{2q-2}+bX^q+cX`$ does not share a root with each of its derivatives of orders $`1,\dots,2q-1`$: this is the Casas-Alvero conjecture on the support $`\{2,q,2q-1\}`$ of the centred normal form in degree $`2q`$. Castryck, Laterveer and Ounaïes state the conjecture [Castryck, Laterveer and Ounaïes, Math. Comp. 83 (2014), (1.1) Conjecture 1](https://arxiv.org/abs/1208.5404v1), and Marashdeh brings a counterexample to centred normal form and writes that "the centred normal form of a counterexample to the Casas–Alvero conjecture has at least four nonzero terms" [Marashdeh, arXiv:2608.14726v1, Section 1, Lemma 2.2 and Definition 2.3](https://arxiv.org/abs/2608.14726v1). No source we read asks the conjecture on the support $`\{2,q,2q-1\}`$ as a question, and the exact statement with the range $`q\ge15`$ is ours; the impossibility of the support $`\{2,m,2m-1\}`$ is stated with an argument in an unrefereed AI-generated manuscript dated 2026-12-13 [Cuixjnoob/AI4Maths, folder CasasAlvero, Lemma sparse-first](https://github.com/Cuixjnoob/AI4Maths/tree/f23856567704d4570558d9945bdc297f3fe2ceeb/CasasAlvero), whose argument for odd $`3\le m\lt100000`$ rests on a script that we did not run, and the Lean proof of the step over $`\mathbb C`$ on which our theorem rests was committed on 2026-12-11. The theorem says nothing about the values $`q\le14`$ or about any other support, and on its own it decides the Casas-Alvero conjecture in no degree.

## Result

For a field $`K`$ and $`f\in K[X]`$, say that $`f`$ has the Casas-Alvero property if for every $`j`$ with $`1\le j\le\deg f-1`$ some $`\alpha\in K`$ satisfies $`f(\alpha)=f^{(j)}(\alpha)=0`$. The conjecture, as Castryck, Laterveer and Ounaïes state it, says that a complex polynomial of degree $`d\gt0`$ with this property is the $`d`$-th power of a linear polynomial. By Marashdeh (Lemma 2.2), a monic polynomial of degree $`d`$ with the property over an algebraically closed field of characteristic not dividing $`d`$ is a translate of a monic polynomial in centred normal form $`x^d+a_2x^{d-2}+\dots+a_{d-1}x`$, whose support is $`\{m:a_m\ne0\}`$ (Definition 2.3).

**Theorem.** Let $`K`$ be an algebraically closed field of characteristic zero, let $`q\ge15`$ be an integer and let $`a,b,c\in K`$ be nonzero. Then

```math
f=X^{2q}+aX^{2q-2}+bX^q+cX
```

does not have the Casas-Alvero property: for some $`j`$ with $`1\le j\le2q-1`$ the polynomials $`f`$ and $`f^{(j)}`$ have no common root in $`K`$.

On this family the conclusion of the conjecture is exactly the failure of the property. The polynomial $`f`$ has degree $`2q`$, coefficient $`0`$ at $`X^{2q-1}`$ and coefficient $`a\ne0`$ at $`X^{2q-2}`$, so it is never of the form $`u(X-\alpha)^{2q}`$; hence the conjecture over every algebraically closed field of characteristic zero implies the theorem. The hypotheses carry the content: in characteristic zero every $`(X-r)^n`$ with $`n\ge1`$ has the property, and so does $`f`$ with $`a=b=c=0`$. They are satisfied by $`K=\mathbb C`$, $`q=15`$, $`a=b=c=1`$, that is by $`X^{30}+X^{28}+X^{15}+X`$.

Earlier work bears on some of these degrees for all supports at once. Graf von Bothmer, Labs, Schicho and van de Woestijne prove the conjecture in the degrees $`p^k`$ and $`2p^k`$ [Graf von Bothmer, Labs, Schicho and van de Woestijne, J. Algebra 316 (2007)](https://arxiv.org/abs/math/0605090v2); in our reading, the degrees $`2q`$ among them are those with $`q=p^k`$. Castryck, Laterveer and Ounaïes state their main theorem as Theorem 3 (no polynomial with the property of degree $`d`$ over $`\mathbb F_p`$ gives the conjecture in the degrees $`dp^k`$), attribute the bad primes $`3,5,7`$ of degree $`4`$ to De Jong and Draisma (not read; as cited by Castryck, Laterveer and Ounaïes), give the bad primes of degrees $`5`$, $`6`$ and $`7`$ in their Theorem 4 and Table 1, and cite Chellali and Salinier for the degrees $`5p^e`$ (not read; as cited by Castryck, Laterveer and Ounaïes). Among the degrees $`d\le100`$ that they record as open in (6.5), those in the range $`2q\ge30`$ of the theorem are $`30,36,40,42,48,56,60,66,70,72,78,80,84,88,90,98,100`$. The bad primes of degree $`8`$ are determined in an unrefereed preprint of Yan, Zhao, Wang, Gan and Huang (we read its abstract) [doi:10.5281/zenodo.24599833](https://doi.org/10.5281/zenodo.24599833). Wu and Peng, in an unrefereed repository (statements read, proofs not read), state that every nontrivial centred polynomial with the property of degree $`p+1`$, $`p\ge5`$ prime, has a support of at least four elements, which in degree $`2q`$ concerns the $`q`$ with $`2q-1`$ prime, and of at least five elements in the degrees $`24`$ and $`30`$, which includes $`q=15`$ [Wu and Peng, Theorems 1.1 and 1.3](https://github.com/zxcipo753/casas-alvero-sparse-support-and-cyclic-code-bounds).

The questions the theorem leaves open: whether for every $`q`$ with $`3\le q\le14`$ and all nonzero $`a,b,c`$ the polynomial $`X^{2q}+aX^{2q-2}+bX^q+cX`$ fails the property; whether the mirror support $`\{q,2q-2,2q-1\}`$, that is $`X^{2q}+aX^q+bX^2+cX`$, fails it for every $`q\ge3`$; and whether every three-element support fails it, that is $`X^d+aX^{d-m_1}+bX^{d-m_2}+cX^{d-m_3}`$ for every $`d`$, every $`2\le m_1\lt m_2\lt m_3\le d-1`$ and all nonzero $`a,b,c`$, a statement which implies the theorem.

## How the proof works

The property is reduced to a system of four equations in three unknowns over $`\mathbb C`$, and that system is refuted by comparing moduli. Write $`d=2q`$ and $`(m_1,m_2,m_3)=(2,q,2q-1)`$, so that $`f=X^d+aX^{d-m_1}+bX^{d-m_2}+cX^{d-m_3}`$, and put

```math
A=\binom{2q}{2}=q(2q-1),\qquad C=\binom q2=\frac{q(q-1)}2,\qquad N=\binom{2q}{q}.
```

- **Three orders carry the property.** Since $`f^{(j)}(0)=j!\,[X^j]f`$ and $`f(0)=0`$, the condition of order $`j`$ holds at $`0`$ for every $`j\le d-1`$ outside $`\{d-m_1,d-m_2,d-m_3\}=\{2q-2,q,1\}`$. At the three orders $`j=d-m_k`$ the coefficient is nonzero, so a common root $`\theta_k`$ is nonzero, and with $`u_0=\theta_k^d`$, $`u_1=a\theta_k^{d-m_1}`$, $`u_2=b\theta_k^{d-m_2}`$, $`u_3=c\theta_k^{d-m_3}`$ the condition is the linear form $`\binom{d}{d-m_k}u_0+\sum_{i\lt k}\binom{d-m_i}{d-m_k}u_i+u_k=0`$. For three-element supports this is the support reduction and the triangular form of Marashdeh (Corollary 3.2, Theorem 4.1).
- **Normal form.** With $`\ell_k=\theta_1/\theta_k`$, $`\beta=b\theta_1^{-q}`$ and $`\gamma=c\theta_1^{-(2q-1)}`$, the condition at $`\theta_1`$ gives $`a\theta_1^{-2}=-A`$ and $`\beta+\gamma=A-1`$, and dividing the equations at $`\theta_2`$ and $`\theta_3`$ by $`\theta_k^{2q}`$ leaves equations in $`\beta,\ell_2,\ell_3`$ with rational coefficients.
- **Transfer to the complex numbers.** Eliminating $`\beta`$ and $`\gamma`$ shows that $`\ell_2`$ is a root of a nonzero polynomial with rational coefficients, that $`\beta,\gamma\in\mathbb Q(\ell_2)`$, and that $`\ell_3`$ is a root of a polynomial with constant term $`1`$. So a solution lies in the relative algebraic closure of $`\mathbb Q`$ in $`K`$, which embeds into $`\mathbb C`$, and a solution over $`K`$ gives one over $`\mathbb C`$.
- **The system on this support.** With $`y=\ell_2`$, $`x=\ell_3`$ and $`\gamma=A-1-\beta`$, a solution gives nonzero $`\beta,y,x`$ with $`A-1-\beta\ne0`$ and

```math
\begin{aligned}
&\beta y^q=N(Cy^2-1), &&1-Ay^2+(A-1)y^{2q-1}+N(Cy^2-1)(1-y^{q-1})=0,\\
&(q-1)\beta x^q=(2q-3)Ax^2-(2q-1), &&(q-1)(A-1-\beta)x^{2q-1}=q-(q-2)Ax^2,
\end{aligned}
```

  where the left equation at $`y`$ uses $`\binom{2q-2}{q}\binom{2q}{2}=\binom{2q}{q}\binom q2`$.
- **The side of x.** Put $`s=|x|`$, $`P=|\beta|`$, $`G=|A-1-\beta|`$ and $`K_q=4(2q-3)A+2q-1`$. The triangle inequality applied to the equations at $`x`$ gives six real inequalities, and from them either (a) $`s\lt\frac12`$, $`(q-2)As^2\le q+\frac3{10}`$ and $`1\le(q-1)Ps^q`$, or (b) $`(q-1)P\lt8K_q`$ and $`(q-2)A-4q\lt512(q-1)G`$. The cases are $`s\lt\frac12`$, then $`s^{q-1}\le\frac14`$ (excluded), then $`s^{q-2}\ge4`$ (excluded), and the remaining range $`\frac12\le s\lt2`$.
- **The side of y refutes both.** Put $`Y=|y|`$ and $`\eta=|Cy^2-1|`$, so that $`PY^q=N\eta`$. Under (b), if $`Y\le1`$ then $`\eta\lt\frac1{10}`$, so $`Cy^2`$ is close to $`1`$, and the equations at $`y`$ contradict a polynomial inequality in $`q`$; if $`Y\gt1`$ the bounds combine to $`N(C-1)((q-2)A-4q)(q-1)\lt4096K_q((1+A)(q-1)+8K_q)`$, against $`N\gt64q^5`$. Under (a), the three cases $`Y^{q-1}\ge2`$, $`\frac12\le Y^{q-1}\lt2`$ and $`Y^{q-1}\lt\frac12`$ end against polynomial inequalities in $`q`$, the last one against $`784q^2\le3^q`$.
- **The constants.** The argument uses $`8q^3\le2^q`$, $`784q^2\le3^q`$ and $`64q^5\lt N\le4^q`$ for $`q\ge15`$, proved by induction from $`q=15`$ and from the bound $`4^q\lt q\binom{2q}{q}`$, and thirteen polynomial inequalities in a real $`Q\ge15`$, each closed by linear arithmetic over the nonnegative products $`(Q-15)^k`$ with $`k\le24`$. The bound $`15`$ is the range in which these inequalities are proved.

At $`q=15`$ the quantities are $`A=435`$, $`C=105`$, $`K_q=47009`$ and $`N=\binom{30}{15}=155117520`$, with $`64q^5=48600000\lt N\le4^{15}=1073741824`$; the inequality $`8q^3\le2^q`$, used for $`s\lt\frac12`$, reads $`27000\le32768`$ at $`q=15`$ and fails at $`q=14`$, where $`21952\gt16384`$.

## Formal verification

Lean defines the Casas-Alvero property literally, for every $`j`$ with $`1\le j\le\deg f-1`$ a common root of $`f`$ and of its $`j`$-th iterated derivative, and proves the theorem for every algebraically closed field $`K`$ of characteristic zero, every natural number $`q\ge15`$ and all nonzero $`a,b,c\in K`$. It proves every numbered statement of the accompanying note: the shape of $`f`$, the implication from the conjecture, the property of $`(X-r)^n`$ and of $`f`$ with $`a=b=c=0`$, the reduction to three orders with its linear forms, the normal form, the transfer to $`\mathbb C`$, the system on the support, the bounds $`8q^3\le2^q`$, $`784q^2\le3^q`$ and $`64q^5\lt N\le4^q`$, the thirteen polynomial inequalities, the two sides of the comparison of moduli, and the absence of a complex solution. It also proves that the hypotheses are satisfied at $`K=\mathbb C`$, $`q=15`$, $`a=b=c=1`$, and that the statement for every three-element support implies the theorem. The reduction, the transfer and the comparison of moduli are a library adapted from an earlier formalization by the authors on three-term centred supports. The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Cited from the literature and outside the Lean project: from Castryck, Laterveer and Ounaïes, the conjecture in their words ((1.1), Conjecture 1), their Theorem 3, the bad primes of degree $`4`$ as cited in (1.7), their Theorem 4 and Table 1, and the open degrees (6.5); from Marashdeh, the centred normal form (Lemma 2.2, Definition 2.3), the support reduction (Corollary 3.2), the triangular form of the conditions (Theorem 4.1), Theorems B and D (no polynomial with the property in characteristic zero whose support has one, respectively two, elements) and the sentence on four nonzero terms; the theorem of Graf von Bothmer, Labs, Schicho and van de Woestijne, with Lean formalizations of it claimed in the GitHub repositories yooeonwoo/casas-alvero-lean (2026-11-29) and ChironTheCentaur/formal-conjectures-proofs (formal-conjectures pull request 8802, 2026-12-08), which we did not build; Theorems 1.1 and 1.3 of Wu and Peng, statements only; the abstract of Yan, Zhao, Wang, Gan and Huang; and the manuscript in Cuixjnoob/AI4Maths, its Theorem sparse and Lemma sparse-first, whose script we did not run and whose Lean folder, by its README, states the derivative and witness recurrences and neither of these two results. Cited, not read: the bad primes of degree $`4`$ of De Jong and Draisma and the degrees $`5p^e`$ of Chellali and Salinier, as cited by Castryck, Laterveer and Ounaïes. Reading of the sources: no source we read asks the conjecture on the support $`\{2,q,2q-1\}`$ as a question.

[No polynomial X^(2q) + aX^(2q−2) + bX^q + cX with q ≥ 15 and nonzero a, b, c has the Casas-Alvero property](lean/CasasAlveroSupportF1/Main.lean#L42 "CasasAlveroSupportF1.main") · [The system on the support {2, q, 2q − 1} has no complex solution for q ≥ 15](lean/CasasAlveroThreeTerm/ArchE.lean#L765 "CasasAlveroThreeTerm.not_normalForm_F₁_complex") · [A solution over a field of characteristic zero gives one over the complex numbers](lean/CasasAlveroThreeTerm/Trans.lean#L79 "CasasAlveroThreeTerm.normalForm_complex") · [The Casas-Alvero conjecture implies the theorem](lean/CasasAlveroSupportF1/Sanity.lean#L96 "CasasAlveroSupportF1.statement_of_conjecture")

[Guide](GUIDE.pdf) · [Research note](casas-alvero-support-f1.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CasasAlveroSupportF1`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
