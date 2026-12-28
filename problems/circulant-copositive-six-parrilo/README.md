# Circulant 6 × 6 copositive matrices with an all-ones diagonal lie in Parrilo's cone K_6^(2)

We settle the case of circulant matrices of Question 5.1 of Laurent and Vargas, in the affirmative: every circulant copositive $`6\times6`$ matrix with an all-ones diagonal lies in Parrilo's cone $`\mathcal K_6^{(2)}`$, hence in $`\bigcup_{r\ge0}\mathcal K_6^{(r)}`$. Laurent and Vargas ask whether every $`M\in\mathrm{COP}_6`$ with an all-ones diagonal lies in $`\bigcup_{r\ge0}\mathcal K_6^{(r)}`$, and write that "the case $`n=6`$ remains open" [Laurent and Vargas, Section 5, Question 5.1](https://arxiv.org/abs/2205.05381v1); their earlier paper asks the same in Question 3.5 [Laurent and Vargas, Question 3.5](https://arxiv.org/abs/2109.12876v1). By their account the answer is positive for $`n\le4`$, where $`\mathcal K_n^{(0)}=\mathrm{COP}_n`$, and for $`n=5`$, where Dickinson, Dür, Gijben and Hildebrand show that such matrices lie in $`\mathcal K_5^{(1)}`$ (not read; as reported by Laurent and Vargas), and negative for every $`n\ge7`$. The restriction to circulant matrices is ours; on this class the level $`0`$ does not suffice.

## Result

For a real symmetric $`n\times n`$ matrix $`M`$ put $`p_M(x)=\sum_{i,j}M_{ij}x_i^2x_j^2`$. Following Laurent and Vargas, (1.1) and (1.3),

```math
\mathrm{COP}_n=\{M\in S^n:\ x^{\mathsf T}Mx\ge0\ \text{for all}\ x\in\mathbb R^n_+\},\qquad
\mathcal K_n^{(r)}=\Bigl\{M\in S^n:\ \Bigl(\sum_{i=1}^n x_i^2\Bigr)^{r}p_M(x)\in\Sigma\Bigr\}\quad(r\in\mathbb N),
```

where $`\Sigma`$ is the cone of sums of squares of real polynomials. A matrix $`M\in\mathbb R^{6\times6}`$ is *circulant* if $`M_{ij}=v_{i-j}`$ for some $`v\in\mathbb R^6`$, with indices in $`\mathbb Z/6`$.

**Theorem.** Let $`M\in\mathrm{COP}_6`$ be circulant with $`M_{ii}=1`$ for all $`i`$. Then $`M\in\mathcal K_6^{(2)}`$; in particular $`M\in\bigcup_{r\ge0}\mathcal K_6^{(r)}`$.

Question 5.1 concerns every $`M\in\mathrm{COP}_6`$ with an all-ones diagonal, and the theorem answers it for the circulant ones; the rest of the quantifier prefix, $`\forall M\ \exists r`$, is the source's. The restriction is proper: there is a nonnegative symmetric $`6\times6`$ matrix with an all-ones diagonal, hence copositive, that is not circulant. The hypotheses are not empty: the identity matrix and the all-ones matrix satisfy them, while $`\mathrm{circ}(1,-2,0,0,0,-2)`$ has an all-ones diagonal and is not copositive.

**Level zero.** For $`t\in\mathbb R`$ let $`T(t)=\mathrm{circ}(1,-t,2t^2-1,3t-4t^3,2t^2-1,-t)`$, the circulant matrix with first row $`v=(1,-t,2t^2-1,3t-4t^3,2t^2-1,-t)`$. For $`\tfrac12\lt t\lt1`$ the matrix $`T(t)`$ is circulant, copositive, has an all-ones diagonal, and $`T(t)\notin\mathcal K_6^{(0)}`$. So the least $`r`$ with every such matrix in $`\mathcal K_6^{(r)}`$ is $`1`$ or $`2`$.

## How the proof works

- **One family.** Put $`C(a,b,c)=\mathrm{circ}(1,a,b,c,b,a)`$, whose entry is $`1,a,b,c`$ at cyclic distance $`0,1,2,3`$. A symmetric circulant matrix with an all-ones diagonal and $`M_{ij}=v_{i-j}`$ equals $`C(v_1,v_2,v_3)`$.
- **Cone facts.** $`\mathcal K_n^{(r)}`$ is closed under sums and nonnegative multiples, since $`p_M`$ is linear in $`M`$; $`\mathcal K_n^{(r)}\subseteq\mathcal K_n^{(r+1)}`$, since multiplying a sum of squares by $`\sum x_i^2`$ gives a sum of squares; and $`\mathcal K_n^{(r)}\subseteq\mathrm{COP}_n`$, by evaluating the sum of squares at $`(\sqrt{x_1},\dots,\sqrt{x_n})`$ for $`x\ge0`$.
- **A Fourier certificate at level zero.** Put $`\lambda_0=1+2a+2b+c`$, $`\lambda_1=1+a-b-c`$, $`\lambda_2=1-a-b+c`$, $`\lambda_3=1-2a+2b-c`$. If $`n_1,n_2,n_3\ge0`$ and $`\lambda_k'=\lambda_k(a-n_1,b-n_2,c-n_3)\ge0`$ for $`k=0,1,2,3`$, then $`C(a,b,c)\in\mathcal K_6^{(0)}`$: with $`y_i=x_i^2`$,

```math
\begin{aligned}
p_{C(a,b,c)}={}&\tfrac{\lambda_0'}6\Bigl(\sum_i y_i\Bigr)^2+\tfrac{\lambda_3'}6\Bigl(\sum_i(-1)^iy_i\Bigr)^2
+\tfrac{\lambda_1'}{12}(2y_0+y_1-y_2-2y_3-y_4+y_5)^2+\tfrac{\lambda_1'}4(y_1+y_2-y_4-y_5)^2\\ &+\tfrac{\lambda_2'}{12}(2y_0-y_1-y_2+2y_3-y_4-y_5)^2+\tfrac{\lambda_2'}4(y_1-y_2+y_4-y_5)^2\\ &+2n_1\sum_{i\in\mathbb Z/6}(x_ix_{i+1})^2+2n_2\sum_{i\in\mathbb Z/6}(x_ix_{i+2})^2+2n_3\sum_{i=0}^{2}(x_ix_{i+3})^2 .
\end{aligned}
```

  Gulati, Nechita and Park write the membership of the circulant matrices $`J-tA_{C_n}`$ ($`n\ge5`$ odd) in $`\mathrm{PSD}+N`$ with circulant summands as a linear program in the entries through the discrete Fourier transform; this lemma is the direction of such a program that is needed here, written out by us for $`n=6`$.
- **Test vectors.** If $`C(a,b,c)\in\mathrm{COP}_6`$, its values at $`(1,1,0,0,0,0)`$, $`(1,0,1,0,1,0)`$, $`(1,0,0,1,0,0)`$ and $`(1,\dots,1)`$ give $`a\ge-1`$, $`b\ge-\tfrac12`$, $`c\ge-1`$ and $`\lambda_0\ge0`$.
- **The easy region, $`2+3a+b\ge0`$.** The level-zero certificate applies with $`n=(a+1,b-1,c+1)`$ if $`b\ge1`$; with $`n=(a+b,0,c+1)`$ if $`b\lt1`$ and $`a+b\ge0`$; with $`n=(0,0,\lambda_0)`$ if $`a+b\lt0`$.
- **The hard region, $`2+3a+b\lt0`$.** Then $`a\lt-\tfrac12`$, and the value at $`(1,-2a,1,0,0,0)`$ gives $`1+b-2a^2\ge0`$, hence $`1+a\gt 0`$ and $`3+4a+b\gt 0`$. Put

```math
\tau=-\frac{2a+1+b}{2(1+a)},\qquad w=\frac{2(1+a)^2}{3+4a+b},\qquad
n_3=4\Bigl(\frac{1+b}2+\frac{3a+c}4+2\tau\Bigl(a+\frac{1+b}2\Bigr)+\tau^2(1+a)\Bigr).
```

  Then $`\tfrac12\lt\tau\lt1`$ and $`0\le w\le1`$, the value at $`(1,2\tau+1,1+2\tau,1,0,0)`$ gives $`n_3\ge0`$, and

```math
C(a,b,c)=w\,T(\tau)+(1-w)\,A+n_3E_3,\qquad A=C(-1,1,-1),\quad E_3=\mathrm{circ}(0,0,0,1,0,0).
```

  Here $`A\in\mathcal K_6^{(0)}`$ because $`p_A=\bigl(\sum_i(-1)^ix_i^2\bigr)^2`$, and $`E_3\in\mathcal K_6^{(0)}`$ because $`p_{E_3}=2\sum_{i\lt3}(x_ix_{i+3})^2`$. The cone facts reduce the theorem to the curve.
- **The curve, at its ends.** At $`C(-t,2t^2-1,3t-4t^3)=T(t)`$ the four numbers $`\lambda_k`$ are $`(1-t)(2t-1)(2t+1)`$, $`-2(1-t)(2t-1)(1+t)`$, $`2(2t+1)(1-t)(1+t)`$ and $`(1+t)(2t-1)(2t+1)`$; at $`t=\tfrac12`$ and $`t=1`$ they are nonnegative, and the level-zero certificate with $`n=0`$ applies.
- **The curve, inside.** For $`\tfrac12\lt t\lt1`$ put $`s=2t-1\in(0,1)`$ and $`y_i=x_i^2`$. The proof writes $`\bigl(\sum_i x_i^2\bigr)^2p_{T(t)}(x)`$ as an explicit polynomial $`R(s;y_0,\dots,y_5)`$: a sum of terms $`y_iy_{i+1}\,q_2(\varepsilon_i,\delta_i)`$, $`y_iy_{i+2}\,q_3(\varepsilon_i,\delta_i,y_{i+4})`$ and $`y_iy_{i+3}\,q_2(\sigma_i,\rho_i)`$ over the rotations $`i`$, three quadratic forms in further linear and quadratic forms of $`y`$, and two sums of squarefree monomials $`y_iy_jy_ky_l`$ with coefficients $`c_A(s),c_B(s)`$. The $`\varepsilon_i,\delta_i,\sigma_i,\rho_i`$ are linear forms in $`y`$ with coefficients polynomial in $`s`$, for instance $`\varepsilon_0=y_0-y_1+sy_2+(1-s-s^2)y_3+(s^2+s-1)y_4-sy_5`$, and each quadratic form $`q_m`$ in $`m=2,3,4`$ arguments has Gram entries that are polynomials of degree at most $`8`$ in $`s`$ with rational coefficients.
- **Positivity of the certificate.** A quadratic form with positive leading pivots is a sum of squares in the polynomial ring, by completing squares. For $`0\lt s\lt1`$ every leading minor of every block is, up to powers of $`s`$ and $`1-s`$, a product of polynomials in $`s`$ each positive on $`[0,1]`$ by positive Bernstein coefficients on finitely many subintervals, and $`c_A,c_B\gt 0`$ in the same way. So $`R(s;x_0^2,\dots,x_5^2)`$ is a sum of squares and $`T(t)\in\mathcal K_6^{(2)}`$.
- **Why level zero fails on the curve.** If $`p_{T(t)}=\sum_kq_k^2`$, each $`q_k`$ is a quadratic form, since $`q_k^2\le p_{T(t)}`$ pointwise and $`p_{T(t)}`$ is a form of degree $`4`$. The form $`p_{T(t)}`$ vanishes at every $`x=e_j+ue_{j+1}+we_{j+2}`$ with $`u^2=2t`$, $`w^2=1`$, $`j\in\mathbb Z/6`$, so every $`q_k`$ does, and the parallelogram law gives $`D_j+2tD_{j+1}+D_{j+2}=0`$ for $`D_j=q_k(e_j)`$. For $`t\ge0`$, $`t\ne\tfrac12`$, $`t\ne1`$ these six relations force $`D_0=0`$, so $`\sum_kq_k(e_0)^2=0`$, while $`p_{T(t)}(e_0)=1`$.

Substituting $`t=\tfrac34`$ in the definition of the curve gives $`T(\tfrac34)=\mathrm{circ}(1,-\tfrac34,\tfrac18,\tfrac9{16},\tfrac18,-\tfrac34)`$, with $`(\lambda_0,\lambda_1,\lambda_2,\lambda_3)=(\tfrac5{16},-\tfrac7{16},\tfrac{35}{16},\tfrac{35}{16})`$. The vector $`y=(1,\tfrac32,1,0,0,0)`$, that is $`x=(1,\sqrt{3/2},1,0,0,0)`$, gives $`y^{\mathsf T}T(\tfrac34)\,y=1+\tfrac94+1+2\bigl(-\tfrac34\cdot\tfrac32-\tfrac34\cdot\tfrac32+\tfrac18\bigr)=0`$, one of the zeros used in the argument above.

## Formal verification

The theorem `main : Statement` fixes the level at $`r=2`$. Every real $`6\times6`$ matrix $`M`$ with $`M=\mathrm{circulant}(v)`$ for some $`v`$, copositive (symmetric with $`x^{\mathsf T}Mx\ge0`$ for every $`x\ge0`$) and with an all-ones diagonal lies in $`\mathcal K_6^{(2)}`$. Here $`\mathcal K_n^{(r)}`$ is the set of symmetric $`M`$ such that $`\bigl(\sum x_i^2\bigr)^r\sum M_{ij}x_i^2x_j^2`$ is a sum of squares in the ring of real polynomials in $`n`$ variables. The corollary `main_exists : ExistenceStatement` gives the existential form of Question 5.1 for this family. Lean checks every numbered statement of the note, including the family $`C(a,b,c)`$, the cone facts, the level-zero certificate, the polynomial identity for the curve (one normalisation of a commutative ring expression) with the positivity of every pivot, the decomposition in both regions, and the examples that test the hypotheses, including the identity and all-ones matrices, the non-copositive $`\mathrm{circ}(1,-2,0,0,0,-2)`$, and $`A`$, which is copositive, lies in $`\mathcal K_6^{(0)}`$ and has $`x^{\mathsf T}Ax=0`$ at $`x=(\tfrac12,\tfrac12,0,0,0,0)`$. Lean also proves that $`\mathcal K_n^{(r)}\subseteq\mathrm{COP}_n`$, that $`T(t)`$ satisfies every hypothesis and lies outside $`\mathcal K_6^{(0)}`$ for $`\tfrac12\lt t\lt1`$, and that a non-circulant matrix satisfies the other hypotheses. The definitions of the cones and several lemmas on sums of squares are taken from the published package copositive-hierarchy-strictness.

**Shared Lean code.** The cone definitions, sum-of-squares lemmas and parts of the level-zero exclusion come from the [strictness study](../copositive-hierarchy-strictness/). Here level two suffices for the unit-diagonal circulant family. The [bordered Horn study](../bordered-horn-copositive-six-parrilo/) reuses our addition and scaling lemmas to prove a level-one bound for its own family.

Cited from the literature and outside the Lean project: Question 5.1, the definitions (1.1) and (1.3), the inclusions (1.4), the covering (1.5) of the interior of $`\mathrm{COP}_n`$, and the account in Section 5 of the cases $`n\le4`$ and $`n\ge7`$, of Laurent and Vargas (2022); Theorem 3.2, (3.3), Example 3.4 and Question 3.5 of Laurent and Vargas (2021); the linear program, through the discrete Fourier transform, for the membership of the circulant matrices $`J-tA_{C_n}`$ ($`n\ge5`$ odd) in $`\mathrm{PSD}+N`$ with circulant summands, in the proof of Proposition 7.11 of Gulati, Nechita and Park; Theorem V.12 of Gulati, Nechita and Singh on the faces of the cone of completely positive circulant $`6\times6`$ matrices. Cited, not read, as reported by Laurent and Vargas: the results of Dickinson, Dür, Gijben and Hildebrand that every $`5\times5`$ copositive matrix with an all-ones diagonal lies in $`\mathcal K_5^{(1)}`$ and that for every $`M\in\mathrm{COP}_n\setminus\mathcal K_n^{(0)}`$ and every $`r`$ some positive diagonal scaling of $`M`$ lies outside $`\mathcal K_n^{(r)}`$; and Reznick's theorem behind the covering (1.5), as used by Laurent and Vargas. A claim of Shmalo on generators of the cone of completely positive circulant matrices, in a manuscript that declares itself written by AI agents, was read and is not used. The Gram entries of the certificate for the curve were found by a numerical semidefinite computation on a chosen shape of certificate, rounded on the grid $`2^{-12}`$ and recomputed exactly by computer algebra as polynomials in $`s`$; that computation is not part of the proof, since the kernel checks the identity and the positivity of every pivot.

[Level two suffices for every circulant copositive 6 × 6 matrix with unit diagonal](lean/CirculantCopositiveSix/Main.lean#L245 "CirculantCopositiveSix.main") · [Level two with the hypotheses written out](lean/CirculantCopositiveSix/Extras.lean#L58 "CirculantCopositiveSix.Extras.circulant_mem_parrilo_two") · [Existence of a level for each such matrix](lean/CirculantCopositiveSix/Main.lean#L252 "CirculantCopositiveSix.main_exists") · [The curve T(t) lies in K_6^(2) for t strictly between 1/2 and 1](lean/CirculantCopositiveSix/ArcSOS.lean#L173 "CirculantCopositiveSix.ArcSOS.arcT_mem_parrilo") · [T(t) satisfies the hypotheses and lies outside K_6^(0)](lean/CirculantCopositiveSix/Extras.lean#L74 "CirculantCopositiveSix.Extras.arcT_level_zero")

[Guide](GUIDE.pdf) · [Research note](circulant-copositive-six-parrilo.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CirculantCopositiveSix`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
