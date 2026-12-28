# The Casas–Alvero conjecture for support {2, q, 2q − 1} in degree 2q for q ≥ 15

The [Casas–Alvero conjecture](https://arxiv.org/abs/1208.5404v1) asks whether a polynomial that shares a root with each of its nonconstant derivatives must be a power of a linear polynomial. The common root may depend on the derivative. In degree $`2q`$ we choose the centred support $`\{2,q,2q-1\}`$ and the range $`q\ge15`$.

## Our contribution

We give an independent Lean proof for the family $`X^{2q}+aX^{2q-2}+bX^q+cX`$ in every even degree $`2q\ge30`$ over an algebraically closed field of characteristic zero, with $`a,b,c\ne0`$. In the [centred normal form of Marashdeh](https://arxiv.org/abs/2608.14726v1), this is the three-element support $`\{2,q,2q-1\}`$. We reduce the common-root conditions to four equations in three complex unknowns and derive incompatible bounds on their absolute values, uniformly in $`q`$.

A [separate manuscript by Cuixjnoob/AI4Maths](https://github.com/Cuixjnoob/AI4Maths/tree/f23856567704d4570558d9945bdc297f3fe2ceeb/CasasAlvero) states a stronger result covering every three-element support, including this one for $`q\ge3`$. Our proof checks the full argument for $`q\ge15`$ in Lean.

## Result

For a field $`K`$ and $`f\in K[X]`$, say that $`f`$ has the Casas-Alvero property if for every $`j`$ with $`1\le j\le\deg f-1`$ some $`\alpha\in K`$ satisfies $`f(\alpha)=f^{(j)}(\alpha)=0`$. The conjecture, as Castryck, Laterveer and Ounaïes state it, says that a complex polynomial of degree $`d\gt0`$ with this property is the $`d`$-th power of a linear polynomial. By Marashdeh (Lemma 2.2), a monic polynomial of degree $`d`$ with the property over an algebraically closed field of characteristic not dividing $`d`$ is a translate of a monic polynomial in centred normal form $`x^d+a_2x^{d-2}+\dots+a_{d-1}x`$, whose support is $`\{m:a_m\ne0\}`$ (Definition 2.3).

**Theorem.** Let $`K`$ be an algebraically closed field of characteristic zero, let $`q\ge15`$ be an integer and let $`a,b,c\in K`$ be nonzero. Then

```math
f=X^{2q}+aX^{2q-2}+bX^q+cX
```

does not have the Casas-Alvero property: for some $`j`$ with $`1\le j\le2q-1`$ the polynomials $`f`$ and $`f^{(j)}`$ have no common root in $`K`$.

On this family the conclusion of the conjecture is exactly the failure of the property. The polynomial $`f`$ has degree $`2q`$, coefficient $`0`$ at $`X^{2q-1}`$ and coefficient $`a\ne0`$ at $`X^{2q-2}`$, so it is never of the form $`u(X-\alpha)^{2q}`$; hence the conjecture over every algebraically closed field of characteristic zero implies the theorem. The hypotheses carry the content: in characteristic zero every $`(X-r)^n`$ with $`n\ge1`$ has the property, and so does $`f`$ with $`a=b=c=0`$. They are satisfied by $`K=\mathbb C`$, $`q=15`$, $`a=b=c=1`$, that is by $`X^{30}+X^{28}+X^{15}+X`$.

The range overlaps established degree results. [Graf von Bothmer, Labs, Schicho and van de Woestijne](https://arxiv.org/abs/math/0605090v2) prove the conjecture for all supports when $`q`$ is a prime power. [Wu and Peng, Theorems 1.1 and 1.3](https://github.com/zxcipo753/casas-alvero-sparse-support-and-cyclic-code-bounds) state support bounds that apply when $`2q-1`$ is prime and in particular at $`q=15`$.

The paper also discusses three extensions of this proof. These are the cases $`3\le q\le14`$, the mirror support $`\{q,2q-2,2q-1\}`$ and the full family of three-element supports.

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
- **Bounds from the equations in x.** Put $`s=|x|`$, $`P=|\beta|`$, $`G=|A-1-\beta|`$ and $`K_q=4(2q-3)A+2q-1`$. The triangle inequality applied to the equations at $`x`$ gives six real inequalities, and from them either (a) $`s\lt\frac12`$, $`(q-2)As^2\le q+\frac3{10}`$ and $`1\le(q-1)Ps^q`$, or (b) $`(q-1)P\lt8K_q`$ and $`(q-2)A-4q\lt512(q-1)G`$. The cases are $`s\lt\frac12`$, then $`s^{q-1}\le\frac14`$ (excluded), then $`s^{q-2}\ge4`$ (excluded), and the remaining range $`\frac12\le s\lt2`$.
- **Incompatible bounds from the equations in y.** Put $`Y=|y|`$ and $`\eta=|Cy^2-1|`$, so that $`PY^q=N\eta`$. Under (b), if $`Y\le1`$ then $`\eta\lt\frac1{10}`$, so $`Cy^2`$ is close to $`1`$, and the equations at $`y`$ contradict a polynomial inequality in $`q`$; if $`Y\gt1`$ the bounds combine to $`N(C-1)((q-2)A-4q)(q-1)\lt4096K_q((1+A)(q-1)+8K_q)`$, against $`N\gt64q^5`$. Under (a), the three cases $`Y^{q-1}\ge2`$, $`\frac12\le Y^{q-1}\lt2`$ and $`Y^{q-1}\lt\frac12`$ end against polynomial inequalities in $`q`$, the last one against $`784q^2\le3^q`$.
- **The constants.** The argument uses $`8q^3\le2^q`$, $`784q^2\le3^q`$ and $`64q^5\lt N\le4^q`$ for $`q\ge15`$, proved by induction from $`q=15`$ and from the bound $`4^q\lt q\binom{2q}{q}`$, and thirteen polynomial inequalities in a real $`Q\ge15`$, each closed by linear arithmetic over the nonnegative products $`(Q-15)^k`$ with $`k\le24`$. The bound $`15`$ is the range in which these inequalities are proved.

At $`q=15`$ the quantities are $`A=435`$, $`C=105`$, $`K_q=47009`$ and $`N=\binom{30}{15}=155117520`$, with $`64q^5=48600000\lt N\le4^{15}=1073741824`$; the inequality $`8q^3\le2^q`$, used for $`s\lt\frac12`$, reads $`27000\le32768`$ at $`q=15`$ and fails at $`q=14`$, where $`21952\gt16384`$.

## Formal verification

Lean defines the Casas–Alvero property using the iterated derivative at every order from one to the degree minus one. The argument includes the transfer to the complex numbers, the uniform inequalities and the conclusion over the original field.

Lean proves every numbered statement in the paper. The intended axiom bound allows only `propext`, `Classical.choice` and `Quot.sound`. The [formalization notes](lean/README.md) give the full correspondence.

| Statement | What it says | Lean declaration |
| --- | --- | --- |
| Theorem 1 | Exclusion of the support for q ≥ 15 | [`Main.lean:42`](lean/CasasAlveroSupportF1/Main.lean#L42 "CasasAlveroSupportF1.main") `main` |
| Proposition 2 | Implication from the general conjecture | [`Sanity.lean:96`](lean/CasasAlveroSupportF1/Sanity.lean#L96 "CasasAlveroSupportF1.statement_of_conjecture") `statement_of_conjecture` |
| Lemma 5 | Transfer to the complex numbers | [`Trans.lean:79`](lean/CasasAlveroThreeTerm/Trans.lean#L79 "CasasAlveroThreeTerm.normalForm_complex") `normalForm_complex` |
| Lemma 6 | Four equations for this support | [`Arch.lean:29`](lean/CasasAlveroThreeTerm/Arch.lean#L29 "CasasAlveroThreeTerm.archSystem_F₁") `archSystem_F₁` |
| Theorem 12 | No complex solution in the required range | [`ArchE.lean:765`](lean/CasasAlveroThreeTerm/ArchE.lean#L765 "CasasAlveroThreeTerm.not_normalForm_F₁_complex") `not_normalForm_F₁_complex` |

[Guide](GUIDE.pdf) · [Research note](casas-alvero-support-f1.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CasasAlveroSupportF1`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
