# Five eigenvalues in the Fuglede inequality: a bracket for the constant and the bordering rule

We prove a precise form, stated by us, of the five-eigenvalue case of the quantitative Fuglede question: the least constant $`c_5`$ with $`\|A^*X-XA^*\|\le c_5\|AX-XA\|`$ for all normal matrices $`A`$ of any order with at most five distinct eigenvalues and all $`X`$ exists and satisfies $`\tfrac{1+\sqrt{33}}4\le c_5\le2`$, and adding one eigenvalue to a set with constant $`c\ge0`$ gives the constant $`\tfrac12(c+\sqrt{c^2+4})`$. The problem comes from a list of open problems drawn from the research literature, which asks for sharp finite-dimensional ratios of these two norms; the questions answered here, the value for five points and rules relating the constants of different sets, are ours. Aleksandrov and Peller name the least constant for normal operators with spectrum in a set $`F`$ the commutator Lipschitz constant of $`\bar z`$ on $`F`$ [Related setting, §3.1](https://arxiv.org/abs/1611.01593v1); in our companion result the largest value for at most four points is $`\tfrac32`$, and Aleksandrov's Lemma 7.4 (Zap. Nauchn. Sem. POMI 401, 2012) adds at most $`1`$ for one more point. The search recorded for the note (24 November 2026, with Aleksandrov's paper read again on 26 November 2026) found no sentence that asks for or gives the least constant for five or more points.

## Result

Matrices carry the operator norm and $`A^*`$ is the conjugate transpose. For a set $`S\subset\mathbb C`$ and an order $`n`$, let $`\mathcal K(S,n)`$ be the set of real $`c`$ with

```math
\|A^*X-XA^*\|\le c\,\|AX-XA\|
```

for all normal $`A`$ of order $`n`$ with spectrum in $`S`$ and all $`X`$ of order $`n`$; $`\mathcal K_5(n)`$ is the same set for all normal $`A`$ of order $`n`$ with at most five distinct eigenvalues, and $`\mathcal K(A)`$ the set for one matrix $`A`$. Put $`g(c)=\tfrac12(c+\sqrt{c^2+4})`$, $`\varphi=\tfrac12(1+\sqrt5)`$, $`P_n=\{0\}\cup\{z:z^n=1\}`$, $`A_5=\mathrm{diag}(0,1,-1,i\sqrt3,-i\sqrt3)`$ and $`T(z)=(az+b)/(\gamma z+\delta)`$.

**Theorem.** (a) $`2\in\mathcal K_5(n)`$ for every $`n`$; the set of $`c`$ lying in $`\mathcal K_5(n)`$ for all $`n`$ has a least element $`c_5`$, and $`\tfrac{1+\sqrt{33}}4\le c_5\le2`$; every $`c\in\mathcal K_5(5)`$ satisfies $`c\ge\tfrac{1+\sqrt{33}}4`$. (b) Every $`c\in\mathcal K(A_5)`$ satisfies $`c\ge\tfrac{1+\sqrt{33}}4`$. (c) For $`S\subset\mathbb C`$, $`p\in\mathbb C`$, every $`n`$ and $`c\ge0`$: if $`c\in\mathcal K(S,n)`$, then $`g(c)\in\mathcal K(S\cup\{p\},n)`$. (d) If $`a\delta-b\gamma\ne0`$ and $`\gamma z+\delta\ne0`$ for $`z\in S`$, then $`\mathcal K(T(S),n)=\mathcal K(S,n)`$ for every $`n`$. (e) $`\mathcal K(\bar S,n)=\mathcal K(S,n)`$ for every $`S`$ and $`n`$. (f) For $`n\ge4`$ the least $`c`$ lying in $`\mathcal K(P_n,m)`$ for all $`m`$ is $`\varphi`$, and every $`c\in\mathcal K(P_n,n+1)`$ satisfies $`c\ge\varphi`$.

In (c) and (d) the set $`S`$ need not be finite, and in (c) the point $`p`$ may lie in $`S`$. The theorem gives a bracket for $`c_5`$, not its value. Further, $`g(0)=1`$, $`g(1)=\varphi`$, $`g(\tfrac32)=2`$, and $`g(c)\lt c+1`$ for $`c\gt 0`$. The bordering rule is attained for $`S=\{0\}`$, $`c=0`$: the least constant for the eigenvalues $`\{0,1\}`$ is $`1=g(0)`$. The hypothesis $`c\ge0`$ cannot be dropped: $`-1\in\mathcal K(\{0\},2)`$, while $`g(-1)=\tfrac{\sqrt5-1}2`$ is not in $`\mathcal K(\{0,1\},2)`$.

For the single spectrum $`S=\{0,\pm1,\pm i\sqrt3\}`$, the [triangular bipyramid study](../bipyramid-fuglede/) proves that $`t=(1+\sqrt{33})/4`$ is the least constant valid across all orders. Order five already requires it. The question for $`c_5`$ is whether the same upper bound holds for every spectrum with at most five points.

## How the proof works

- **A quadratic inequality.** For $`c\ge0`$, $`g=g(c)`$ satisfies $`g^2=cg+1`$, and $`y^2+(x+cy)^2\le g^2(x^2+y^2)`$ for real $`x,y`$, because $`g\,(g^2(x^2+y^2)-y^2-(x+cy)^2)=c\,(gx-y)^2`$.
- **A block bound.** If $`P`$ is an orthogonal projection, $`Q=1-P`$, $`PKP=0`$, $`\|PKQ\|,\|QKP\|\le d`$ and $`\|QKQ\|\le cd`$, then $`\|K\|\le g(c)\,d`$: with $`x=\|Pv\|`$ and $`y=\|Qv\|`$ one has $`\|PKv\|\le dy`$ and $`\|QKv\|\le d(x+cy)`$.
- **Bordering.** Let $`P`$ be the spectral projection of $`A`$ at $`p`$, $`D=AX-XA`$ and $`E=A^*X-XA^*`$. Then $`PEP=0`$, and $`PEQ=PDQ\,W`$, $`QEP=W\,QDP`$ with $`W`$ the function $`\overline{(p-z)}/(p-z)`$ of $`A`$, of norm at most one. The corner $`QEQ`$ is the commutator of $`QXQ`$ with a normal matrix whose spectrum lies in $`S`$, so $`\|QEQ\|\le c\|D\|`$. The block bound with $`d=\|D\|`$ gives (c).
- **The upper bound 2.** Remove one eigenvalue; at most four remain, with the constant $`\tfrac32`$ of the four-point theorem, and $`g(\tfrac32)=2`$.
- **The lower bound.** For $`a=(0,1,-1,r,-r)`$, $`r=i\sqrt3`$, an explicit matrix $`Y`$ with $`Y^*Y=4\cdot1`$ and a real symmetric matrix $`M`$ satisfy $`\overline{(a_i-a_j)}Y_{ij}=M_{ij}(a_i-a_j)`$, and $`Mv=-\tfrac{1+\sqrt{33}}2v`$ for $`v=(1,s,s,1,1)`$, $`s=\tfrac{\sqrt{33}-3}4`$. With $`X_{ij}=Y_{ij}/(a_i-a_j)`$, $`A_5X-XA_5=Y`$ has norm $`2`$ and $`A_5^*X-XA_5^*=M`$ has norm at least $`\tfrac{1+\sqrt{33}}2`$. The least $`c_5`$ exists because the admissible constants form a closed set containing $`2`$ and bounded below.
- **Fractional linear maps and conjugation.** If $`B=T(A)`$, then $`BX-XB=(a\delta-b\gamma)\,W(AX-XA)W`$ with $`W`$ a function of $`B`$ commuting with $`A`$, and the adjoint identity differs by a unimodular function of $`B`$; this transfers every constant from $`S`$ to $`T(S)`$ and back through $`T^{-1}`$. For conjugation, apply the inequality to $`B^*`$ and $`X^*`$.
- **The centred polygon.** A normal matrix with spectrum on the unit circle is unitary and $`A^*X-XA^*=-A^*(AX-XA)A^*`$, so the constant is $`1`$; bordering with $`p=0`$ gives $`g(1)=\varphi`$. In order $`n+1`$ the cyclic shift on $`n`$ basis vectors plus a zero gives an $`X`$ with $`\|AX-XA\|\le1`$ and $`\|A^*X-XA^*\|\ge\varphi`$, through the eigenvector $`e_0+\varphi f_2`$ of $`F^*F`$.

For $`A_5`$ the first row of $`M`$ is $`(0,-1,-1,-1,-1)`$, and $`(Mv)_0=-(2+2s)=-\tfrac{1+\sqrt{33}}2`$; so the ratio of the two commutator norms for this $`X`$ is at least $`\tfrac{1+\sqrt{33}}4\approx1.686`$, above the four-point value $`\tfrac32`$ and below the bordering bound $`2`$.

## Formal verification

Lean proves the whole theorem, parts (a) to (f), with the order-five sentence of (a), the checks of the bordering function and its limits, and every lemma of the argument: the quadratic inequality, the block bound in a Hilbert space, the spectral parts in a unital C*-algebra, the commutator identity for fractional linear maps, the explicit matrices $`Y`$, $`M`$ and the eigenvector, the unit circle, and the shift matrix of the centred polygon. The bound $`\tfrac32`$ for at most four eigenvalues is the upper bound of our four-point result, and its Lean proof is copied from that project. Fuglede's theorem (cited in the form of Sunder's note; the original was not read), Kamowitz's theorem, Proposition 1 of Moore and Weiss, the definition and Theorem 3.1.10 of Aleksandrov and Peller, and Lemma 7.4, Theorem 7.6 and Corollary 7.7 of Aleksandrov are quoted, not formalized. The note argues that Aleksandrov's Lemma 7.4 for $`\bar z`$ gives the bound $`c+1`$; Lean checks the value $`1`$ of the supremum there and $`g(c)\lt c+1`$.

[The bracket for c₅ and the rules](lean/FivePointFuglede/Main.lean#L13 "FivePointFuglede.main") · [Bordering by one eigenvalue](lean/FivePointFuglede/Border.lean#L191 "FivePointFuglede.bordering_mem") · [The lower bound at 0, ±1, ±i√3](lean/FivePointFuglede/Bipyramid.lean#L147 "FivePointFuglede.bipyramid_le") · [Invariance under fractional linear maps](lean/FivePointFuglede/Mobius.lean#L163 "FivePointFuglede.mobius_eq")

[Guide](GUIDE.pdf) · [Research note](five-point-fuglede.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `FivePointFuglede`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
