# Copositive bordered Horn matrices lie in Parrilo's cone K_6^(1)

We answer the case of bordered Horn matrices of Question 5.1 of Laurent and Vargas in the affirmative: every copositive $`6\times6`$ matrix $`M_b=\begin{pmatrix}H&b\\ b^{\mathsf T}&1\end{pmatrix}`$, with $`H`$ the $`5\times5`$ Horn matrix and $`b\in\mathbb R^5`$ arbitrary, lies in Parrilo's cone $`\mathcal K_6^{(1)}`$, hence in $`\bigcup_{r\ge0}\mathcal K_6^{(r)}`$. Laurent and Vargas ask whether every $`M\in\mathrm{COP}_6`$ with an all-ones diagonal lies in $`\bigcup_{r\ge0}\mathcal K_6^{(r)}`$, and write that "the case $`n=6`$ remains open" [Laurent and Vargas, Section 5, Question 5.1](https://arxiv.org/abs/2205.05381v1); their earlier paper asks the same in Question 3.5 [Laurent and Vargas, Question 3.5](https://arxiv.org/abs/2109.12876v1). By their account the answer is positive for $`n\le4`$ and for $`n=5`$, where Dickinson, Dür, Gijben and Hildebrand show that such matrices lie in $`\mathcal K_5^{(1)}`$ (cited, not read; as reported by Laurent and Vargas), and negative for every $`n\ge7`$. The restriction to the bordered Horn family is ours; on this family copositivity, membership in $`\mathcal K_6^{(1)}`$ and ten linear inequalities on $`b`$ are one condition.

## Result

For a real symmetric $`n\times n`$ matrix $`M`$ put $`p_M(x)=\sum_{i,j}M_{ij}x_i^2x_j^2`$. Following Laurent and Vargas, (1.1) and (1.3),

```math
\mathrm{COP}_n=\{M\in S^n:\ x^{\mathsf T}Mx\ge0\ \text{for all}\ x\in\mathbb R^n_+\},\qquad
\mathcal K_n^{(r)}=\Bigl\{M\in S^n:\ \Bigl(\sum_{i=1}^n x_i^2\Bigr)^{r}p_M(x)\in\Sigma\Bigr\}\quad(r\in\mathbb N),
```

where $`\Sigma`$ is the cone of sums of squares of real polynomials. Indices of $`5\times5`$ matrices and of vectors $`b\in\mathbb R^5`$ run over $`\mathbb Z/5=\{0,\dots,4\}`$, and the sixth index is $`5`$. The Horn matrix is the matrix $`H=2(A_{C_5}+I)-J`$ displayed by Laurent and Vargas (2021), Example 2.6:

```math
H=\begin{pmatrix}1&1&-1&-1&1\\ 1&1&1&-1&-1\\ -1&1&1&1&-1\\ -1&-1&1&1&1\\ 1&-1&-1&1&1\end{pmatrix},\qquad
H_{ij}=1\ \text{if}\ j-i\in\{0,\pm1\},\quad H_{ij}=-1\ \text{if}\ j-i=\pm2 .
```

For $`b\in\mathbb R^5`$ put $`M_b=\begin{pmatrix}H&b\\ b^{\mathsf T}&1\end{pmatrix}\in S^6`$, a matrix with an all-ones diagonal, and

```math
\mathcal P=\{b\in\mathbb R^5:\ b_j\ge-1\ \text{and}\ b_j+b_{j+2}\ge0\ \text{for every}\ j\in\mathbb Z/5\}.
```

**Theorem.** Let $`b\in\mathbb R^5`$. If $`M_b\in\mathrm{COP}_6`$, then $`M_b\in\mathcal K_6^{(1)}`$; in particular $`M_b\in\bigcup_{r\ge0}\mathcal K_6^{(r)}`$.

**Theorem (the copositive borders).** For $`b\in\mathbb R^5`$ the following are equivalent: (i) $`M_b\in\mathrm{COP}_6`$; (ii) $`b\in\mathcal P`$; (iii) $`M_b\in\mathcal K_6^{(1)}`$.

**Corollary.** If $`M`$ is obtained from some $`M_b`$ by a simultaneous permutation of rows and columns and $`M\in\mathrm{COP}_6`$, then $`M\in\mathcal K_6^{(1)}`$.

Question 5.1 concerns every $`M\in\mathrm{COP}_6`$ with an all-ones diagonal, and the theorem answers it for the matrices whose leading $`5\times5`$ block is the Horn matrix, and, by the corollary, for their images under simultaneous permutations; the rest of the quantifier prefix, $`\forall M\ \exists r`$, is the source's. The level is $`r=1`$ for every member of the family. Level one does not suffice for every matrix of Question 5.1: Hildebrand and Afonin give an extreme copositive $`6\times6`$ matrix with an all-ones diagonal outside $`\mathcal K_6^{(1)}`$ [Hildebrand and Afonin, Theorem 4.3](https://arxiv.org/abs/2209.08039v1). The hypotheses are not empty and do cut the family: $`M_0=\mathrm{diag}(H,1)`$ and $`M_v`$ with $`v=(-1,1,1,1,-1)`$ are copositive, while $`M_{(-2,0,0,0,0)}`$ is not, since $`x=e_0+e_5`$ gives $`x^{\mathsf T}M_{(-2,0,0,0,0)}x=-2`$.

## How the proof works

- **Cone facts.** $`\mathcal K_n^{(r)}`$ is closed under sums and nonnegative multiples, since $`p_M`$ is linear in $`M`$. Every entrywise nonnegative $`N\in S^n`$ lies in $`\mathcal K_n^{(1)}`$, since $`p_N=\sum_{i,j}N_{ij}(x_ix_j)^2`$ is a sum of squares. $`\mathcal K_n^{(r)}\subseteq\mathrm{COP}_n`$, by evaluating the sum of squares at $`(\sqrt{x_1},\dots,\sqrt{x_n})`$ for $`x\ge0`$. Both cones are invariant under simultaneous permutations of rows and columns, which rename the variables and fix $`\sum_i x_i^2`$.
- **Rotations.** $`H_{i+c,\,j+c}=H_{ij}`$ for all $`i,j,c\in\mathbb Z/5`$. So the permutation $`\varrho_c`$ that sends $`i\mapsto i+c`$ on $`\mathbb Z/5`$ and fixes $`5`$ turns $`M_b`$ into $`M_{b(\cdot+c)}`$, and both copositivity and membership in $`\mathcal K_6^{(r)}`$ pass from $`b`$ to every rotation $`b(\cdot+c)`$.
- **Necessity of the inequalities.** If $`M_b\in\mathrm{COP}_6`$, then $`x=e_0+e_5`$ gives $`2+2b_0\ge0`$. For $`x=e_0+e_2+\tau e_5`$ with $`\tau\ge0`$, $`x^{\mathsf T}M_bx=2\tau(b_0+b_2)+\tau^2`$, since $`H_{00}+H_{22}+2H_{02}=0`$; if $`b_0+b_2\lt0`$, then $`\tau=-(b_0+b_2)`$ gives $`-(b_0+b_2)^2\lt0`$. The other indices follow by rotation, so $`b\in\mathcal P`$.
- **Two identities.** Write $`\rho_i=\sum_{j\in\mathbb Z/5}H_{ij}x_j^2`$ for $`i\in\mathbb Z/5`$ and $`\sigma=\sum_{i=0}^5x_i^2`$. Then

```math
4\,\sigma\,p_{M_0}(x)=3\sum_{i\in\mathbb Z/5}(x_i\rho_i)^2+\sum_{i\in\mathbb Z/5}\bigl(4x_{i-1}x_ix_{i+1}\bigr)^2
+\sum_{i\in\mathbb Z/5}\bigl(x_i(\rho_i+2x_5^2)\bigr)^2+\bigl(2x_5^3\bigr)^2 ,
```

```math
\begin{aligned}
\sigma\,p_{M_v}(x)={}&\sum_{i\in\mathbb Z/5}\bigl(x_i(\rho_i+v_ix_5^2)\bigr)^2+\bigl(x_5(\rho_2+x_5^2)\bigr)^2
+\sum_{i\in\mathbb Z/5}\bigl(2x_{i-1}x_ix_{i+1}\bigr)^2\\
&+(2x_5x_0x_1)^2+(2x_5x_1x_3)^2+(2x_5x_3x_4)^2 ,
\end{aligned}
```

  so $`M_0\in\mathcal K_6^{(1)}`$ and $`M_v\in\mathcal K_6^{(1)}`$, and by rotation every $`M_{v(\cdot+k)}`$, $`k\in\mathbb Z/5`$, lies in $`\mathcal K_6^{(1)}`$. The border $`v`$ is the column of $`H`$ with index $`2`$. The identity for $`M_0`$ completes a square in the level-one certificate (2.7) of $`H`$ displayed by Laurent and Vargas (2021).
- **Credit for the rotations of $`M_v`$.** $`M_v=2(A_G+I)-J`$ for the graph $`G`$ on $`\{0,\dots,5\}`$ formed by the $`5`$-cycle $`i\sim i+1`$ and the vertex $`5`$ joined to $`1,2,3`$, and $`\alpha(G)=2`$. By Laurent and Vargas (2021), Lemma 4.7 and Example 4.8 with (1.7), after de Klerk and Pasechnik (as credited there), a graph with $`\alpha(G)=2`$ has $`2(A_G+I)-J\in\mathcal K_n^{(1)}`$; so the membership of $`M_v`$ and of its rotations is an instance of that theorem. Since $`v`$ is the column of $`H`$ with index $`2`$ and $`H_{22}=1`$, $`M_v`$ is also $`H`$ with its row and column $`2`$ repeated as a sixth row and column, and by permutation invariance and the duplication lemma of the published package copositive-hierarchy-strictness (Lemma 7 there), $`M_v\in\mathcal K_6^{(1)}`$ if and only if $`H\in\mathcal K_5^{(1)}`$; for $`5\times5`$ matrices the same duplication equivalence is stated by Aguentil, Theorem 1.4 (i). Baek and Vargas [Baek and Vargas](https://arxiv.org/abs/2609.01010v2) consider the symmetric matrices with an all-ones diagonal and off-diagonal entries in $`\{-1,0,1\}`$: by their Theorem 3.2 such a matrix is copositive if and only if it satisfies the sign condition of their Definition 3.1; by their Lemma 3.10 such a matrix that satisfies the condition and has at most four zero entries in every row lies in their cone $`\mathcal Q_n^{(1)}`$; and $`\mathcal Q_n^{(r)}\subseteq\mathcal K_n^{(r)}`$ (their Section 1). Together these statements cover every copositive $`M_b`$ with $`b\in\{-1,0,1\}^5\setminus\{0\}`$, since rows $`0,\dots,4`$ of $`M_b`$ have at most one zero entry and row $`5`$ has as many as $`b`$, at most four; in particular they cover the rotations of $`M_v`$, but not $`M_0=\mathrm{diag}(H,1)`$, whose last row has five zero entries. By their Remark 3.9, their argument giving such matrices outside every $`\mathcal K_n^{(r)}`$ for $`n\ge7`$ does not resolve the case $`n=6`$. The proofs here are the explicit identities above and use none of these results.
- **One decomposition.** For $`d\in\mathbb R^5`$ let $`N(d)\in S^6`$ have last row and column $`(d,0)`$ and all other entries $`0`$, and let $`v'=v(\cdot+4)=(-1,-1,1,1,1)`$. For all $`b\in\mathbb R^5`$ and $`s,t,u\in\mathbb R`$,

```math
M_b=(1-s)\,M_0+\tfrac{s+t-u}{2}\,M_{v'}+\tfrac{s-t+u}{2}\,M_v
+N\bigl(b_0+s,\ b_1+t-u,\ b_2-s,\ b_3-s,\ b_4-t+u\bigr).
```

- **The coefficients are nonnegative.** Let $`b\in\mathcal P`$ with least entry $`b_0`$, and put $`s=\max(0,-b_0)`$, $`t=\max(0,-b_1)`$, $`u=\max(0,-b_4)`$. From $`b_0\ge-1`$ and the minimality of $`b_0`$: $`s\le1`$, $`t\le s`$, $`u\le s`$. From $`b_1+b_4\ge0`$: $`u\le b_1+t`$ and $`t\le b_4+u`$. From $`b_0+b_2\ge0`$, $`b_3+b_0\ge0`$ and $`b_2,b_3\ge b_0`$: $`s\le b_2`$ and $`s\le b_3`$; and $`b_0+s\ge0`$ by the choice of $`s`$. So the four coefficients and the five border entries of $`N`$ are nonnegative, with no case split, and the cone facts place $`M_b`$ in $`\mathcal K_6^{(1)}`$.
- **Conclusion.** For $`b\in\mathcal P`$ choose $`c`$ with $`b_c=\min_jb_j`$; the rotation $`b(\cdot+c)`$ lies in $`\mathcal P`$ with least entry at index $`0`$, so $`M_{b(\cdot+c)}\in\mathcal K_6^{(1)}`$, and rotating back gives $`M_b\in\mathcal K_6^{(1)}`$. With the necessity of the inequalities this proves the theorem, and with $`\mathcal K_6^{(1)}\subseteq\mathrm{COP}_6`$ the equivalence of (i), (ii) and (iii). The corollary undoes the permutation, applies the theorem and permutes back.

## Formal verification

Lean proves the theorem in the form: for every $`b:\mathrm{Fin}\,5\to\mathbb R`$, if the $`6\times6`$ matrix $`M_b`$ is copositive (symmetric with $`x^{\mathsf T}M_bx\ge0`$ for every $`x\ge0`$), then $`M_b\in\mathcal K_6^{(r)}`$ for some $`r`$, where $`\mathcal K_n^{(r)}`$ is the set of symmetric $`M`$ such that $`\bigl(\sum x_i^2\bigr)^r\sum M_{ij}x_i^2x_j^2`$ is a sum of squares in the ring of real polynomials in $`n`$ variables, and $`H`$ is written entry for entry as displayed by Laurent and Vargas. Every numbered statement of the note is proved in Lean: the level $`r=1`$ for every member, the cone facts and their invariance under permutations, the rotations, the necessity of the inequalities, the two identities (one normalisation of a commutative ring expression each), the decomposition and the nonnegativity of its coefficients, and the examples that test the hypotheses: $`M_0`$ and $`M_v`$ are copositive and $`M_{(-2,0,0,0,0)}`$ is not. Separately from the main statement, Lean proves the equivalence of copositivity, the inequalities defining $`\mathcal P`$ and membership in $`\mathcal K_6^{(1)}`$, the corollary on permutations, and the description of $`M_v`$ as the matrix $`2(A_G+I)-J`$ of a graph with $`\alpha(G)=2`$. The definitions of the cones and of $`H`$, and several lemmas on sums of squares, are taken from the published package copositive-hierarchy-strictness; four lemmas on sums and nonnegative multiples in $`\mathcal K_n^{(r)}`$ are taken from the published package circulant-copositive-six-parrilo.

Cited from the literature and outside the Lean project: Question 5.1, the definitions (1.1) and (1.3), the inclusions (1.4), the covering (1.5) of the interior of $`\mathrm{COP}_n`$ through a theorem of Reznick (cited, not read; as used by Laurent and Vargas), and the account in Section 5 of the cases $`n\le4`$, $`n=5`$ and $`n\ge7`$, of Laurent and Vargas (2022); Example 2.6 and the certificate (2.7) of the Horn matrix, with $`H\in\mathcal K_5^{(1)}`$ (Parrilo, cited, not read; as reported by Laurent and Vargas), Example 3.4 ($`H\notin\mathcal K_5^{(0)}`$), Question 3.5, (1.7), Lemma 4.7 and Example 4.8 (de Klerk and Pasechnik, as credited there), of Laurent and Vargas (2021); Definition 3.1, Theorem 3.2, Lemma 3.10, the inclusion $`\mathcal Q_n^{(r)}\subseteq\mathcal K_n^{(r)}`$ and Remark 3.9 of Baek and Vargas; Theorem 4.3 of Hildebrand and Afonin; the duplication lemma of the published package copositive-hierarchy-strictness. Argued in the note and outside the Lean project: that the membership of $`M_v`$ is an instance of the theorem of de Klerk and Pasechnik and, through the duplication lemma, equivalent to $`H\in\mathcal K_5^{(1)}`$, and that the cited statements of Baek and Vargas together cover the copositive $`M_b`$ with $`b\in\{-1,0,1\}^5\setminus\{0\}`$ but not $`M_0`$. Two claims of Aguentil were read and are not used: Theorem 1.4 (i), the duplication equivalence for $`5\times5`$ matrices, and Theorem 1.4 (ii), that $`\mathrm{diag}(100H,1)\notin\mathcal K_6^{(1)}`$, a matrix whose diagonal is not all ones. The Gram matrices of the identity for $`M_v`$ were read off a numerical semidefinite computation; that computation is outside the proof, since the kernel checks the identity.

[Every copositive bordered Horn matrix lies in some K_6^(r)](lean/BorderedHornSix/Main.lean#L33 "BorderedHornSix.main") · [The level is 1 for every such matrix](lean/BorderedHornSix/Main.lean#L17 "BorderedHornSix.main_explicit") · [The decomposition of M_b](lean/BorderedHornSix/Polyhedron.lean#L77 "BorderedHornSix.borderedHorn_decomp") · [On the family, copositivity and membership in K_6^(1) coincide](lean/BorderedHornSix/Extras.lean#L51 "BorderedHornSix.copositive_iff_mem_parrilo_one")

[Guide](GUIDE.pdf) · [Research note](bordered-horn-copositive-six-parrilo.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BorderedHornSix`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
