# Elimination of free coordinates for cones between sums of squares and nonnegative forms

We prove a precise form, stated by us, of the elimination of free coordinates for the cones of Goel, Hess and Kuhlmann between the sums of squares and the nonnegative forms, in any number of variables: for a set $`M`$ of monomials of degree $`d`$, a form has a Gram matrix nonnegative on the real points of the variety $`W(M)`$ if and only if it is a sum of squares of forms of degree $`d`$ plus the Gram form of a symmetric matrix supported on $`M`$ and nonnegative on those points. As a consequence, the existence question of their Open Problem 5, for $`W_2=W(M_2)`$, becomes membership of one form in this cone: a quadratic form $`q'`$ vanishing on the Veronese variety with $`q+q'\ge0`$ on the real points of $`W_2`$ exists exactly when the Gram form of $`q`$ has the decomposition above for $`M_2`$ [Source paper, §3.3 Open Problems 5 and 6](https://arxiv.org/abs/2411.06468v1). Open Problems 5 and 6 ask when such a $`q'`$ exists; that question, and a test of the membership, are the next questions.

## Result

Let $`\sigma`$ be a finite set of variables, $`d\ge0`$, and $`E`$ the set of exponents of degree $`d`$. For $`M\subseteq E`$ let

```math
P(M)=\{z\in\mathbb C^E:\ \exists x\in\mathbb C^\sigma,\ z_\alpha=x^\alpha\ (\alpha\in M)\},
```

with the coordinates outside $`M`$ free, and let $`W(M)(\mathbb R)\subseteq\mathbb R^E`$ be the set of the real common zeros of the homogeneous polynomials that vanish on $`P(M)`$; for $`d\ge1`$ this is the set of real points of the Zariski closure $`W(M)`$ of $`P(M)`$. For a real symmetric $`E\times E`$ matrix $`A`$ let $`\mathop{\mathrm{gram}}\nolimits A=\sum_{\alpha,\beta}A_{\alpha\beta}x^{\alpha+\beta}`$ and $`Q_A(z)=z^{\mathsf T}Az`$. Let $`C(M)`$ be the set of the forms $`\mathop{\mathrm{gram}}\nolimits A`$ with $`Q_A\ge0`$ on $`W(M)(\mathbb R)`$.

**Theorem 1.** For every $`\sigma`$ and $`d`$:

1. if $`z\in W(M)(\mathbb R)`$ and $`\nu\notin M`$, then $`z+te_\nu\in W(M)(\mathbb R)`$ for every real $`t`$;
2. $`Q_A`$ vanishes on $`P(E)=\{(x^\alpha)_{\alpha\in E}:x\in\mathbb C^\sigma\}`$ if and only if $`\mathop{\mathrm{gram}}\nolimits A=0`$;
3. $`f\in C(M)`$ if and only if $`f=\sum_kh_k^2+\mathop{\mathrm{gram}}\nolimits B`$ with forms $`h_k`$ of degree $`d`$ and $`B`$ symmetric, supported on $`M`$ and with $`Q_B\ge0`$ on $`W(M)(\mathbb R)`$;
4. for symmetric $`A`$ and $`M_2\subseteq E`$, a symmetric $`Q`$ with $`Q_Q=0`$ on $`P(E)`$ and $`Q_{A+Q}\ge0`$ on $`W(M_2)(\mathbb R)`$ exists if and only if $`\mathop{\mathrm{gram}}\nolimits A`$ has the form of part 3 for $`M_2`$.

Part 2 is the observation of Goel, Hess and Kuhlmann that the quadrics vanishing on the Veronese variety are the kernel of the Gram map. Part 4 is stated without the hypothesis of Open Problem 5 that $`q`$ is locally positive semidefinite on $`W_1(\mathbb R)`$. The sets $`P(M)`$, $`W(M)`$ and $`C(M)`$ for an arbitrary $`M`$ are our notation; the source builds them for initial segments of a monomial order.

## How the proof works

- **Scaling (Lemma 2).** For $`d\ge1`$, replacing $`x`$ by $`\mu x`$ with $`\mu^d=c`$ multiplies every $`x^\alpha`$ by $`c`$, so $`P(M)`$ is closed under complex scaling; a polynomial vanishing on such a set has all its homogeneous components vanishing there.
- **Free coordinates translate (Lemma 3, part 1).** For $`\nu\notin M`$, $`P(M)`$ is invariant under $`w\mapsto w+se_\nu`$. If $`F`$ is homogeneous and vanishes on $`P(M)`$, so does $`w\mapsto F(w+te_\nu)`$, hence each of its homogeneous components, which therefore vanish at $`z`$; their sum is $`F(z+te_\nu)`$.
- **Quadrics on the Veronese variety (Lemma 4, part 2).** At $`w_\alpha=x^\alpha`$ one has $`Q_A(w)=\mathop{\mathrm{gram}}\nolimits A(x)`$, and a polynomial vanishing on $`\mathbb C^\sigma`$ is zero.
- **Elimination (Proposition 5, part 3).** Let $`Q_A\ge0`$ on $`S=W(M)(\mathbb R)`$, $`\nu\notin M`$, $`a=A_{\nu\nu}`$ and $`b`$ the row $`\nu`$. By part 1, $`t\mapsto Q_A(z+te_\nu)=at^2+2t\,b^{\mathsf T}z+Q_A(z)`$ is nonnegative, so $`a\ge0`$. If $`a\gt 0`$, split off the square: $`Q_A=(b^{\mathsf T}z)^2/a+Q_{A'}`$ with $`A'=A-bb^{\mathsf T}/a`$, whose row $`\nu`$ vanishes and with $`Q_{A'}(z)=Q_A(z-(b^{\mathsf T}z/a)e_\nu)\ge0`$. If $`a=0`$, then $`b^{\mathsf T}z=0`$ on $`S`$ and the row can be cleared. Repeating over all $`\nu\notin M`$ and evaluating at the real points $`z_\alpha=x^\alpha`$ gives the decomposition; the converse holds because a sum of squares has a Gram matrix positive semidefinite everywhere.
- **Extension (Proposition 6, part 4).** A quadric $`Q`$ vanishing on $`P(E)`$ has $`\mathop{\mathrm{gram}}\nolimits Q=0`$, so the existence of $`Q`$ is the membership $`\mathop{\mathrm{gram}}\nolimits A\in C(M_2)`$, and part 3 applies.

**Example (ours).** In three variables with $`d=3`$, let $`M=\{x_0^2x_1,\,x_0x_1^2,\,x_2^3,\,x_0x_1x_2\}`$. On $`W(M)(\mathbb R)`$ the coordinates $`a,b,c,m`$ of these monomials satisfy $`abc=m^3`$, so $`a^2+b^2+c^2-3m^2\ge0`$ by the inequality of the means. Take the form

```math
f=(x_0^3+x_0x_1x_2)^2+x_0^4x_1^2+x_0^2x_1^4+x_2^6-3x_0^2x_1^2x_2^2 ,
```

whose Gram matrix has the entries $`1`$ at $`(x_0^3,x_0^3)`$ and $`(x_0^3,x_0x_1x_2)`$, $`-2`$ at $`(x_0x_1x_2,x_0x_1x_2)`$ and $`1`$ at the other three diagonal places of $`M`$. Eliminating the free coordinate $`\nu=x_0^3`$ with $`a=1`$ and $`b^{\mathsf T}z=z_{x_0^3}+z_{x_0x_1x_2}`$ splits off $`(x_0^3+x_0x_1x_2)^2`$ and leaves $`B=\mathop{\mathrm{diag}}\nolimits (1,1,1,-3)`$ on $`M`$, whose Gram form is Motzkin's form $`x_0^4x_1^2+x_0^2x_1^4+x_2^6-3x_0^2x_1^2x_2^2`$.

## Formal verification

Lean proves Theorem 1 and Lemmas 2 to 4 and Propositions 5 and 6 for every finite type of variables and every degree, with the real points of $`W(M)`$ defined literally as the real common zeros of all homogeneous complex polynomials vanishing on $`P(M)`$, and with Lemma 2 identifying them with the real points of the Zariski closure for $`d\ge1`$. For three variables it recovers, as corollaries, the elimination theorem of the companion result *Strict inclusions between cones of ternary forms along a monomial order*, its converse and the extension criterion. Code is copied from the Lean project of that companion result and adapted from three to any finite number of variables: the definitions of the cone and of the real points, the elimination step (which here runs over an arbitrary translation-closed set), and three checks of the definitions. Cited from Goel, Hess and Kuhlmann: the kernel of the Gram map, Open Problems 5 and 6, and the two steps of the proof of their Theorem 3.5 in an earlier paper (a vanishing diagonal entry in a free coordinate forces its row to vanish, and a free coordinate is removed by completing the square). Our reading of the sources, outside Lean: the comparison of parts 2 to 4 with these, namely that part 4 restates the existence question of Open Problem 5 for $`W_2=W(M_2)`$, and that the forward half of part 3 applies both steps to every coordinate outside an arbitrary set $`M`$.

[The four parts in every number of variables](lean/ConeFiltrations/Main.lean#L19 "ConeFiltrations.main") · [Membership in the cone after elimination](lean/ConeFiltrations/Elimination.lean#L352 "ConeFiltrations.mem_cone_iff") · [The existence question of Open Problem 5 restated](lean/ConeFiltrations/Quadrics.lean#L68 "ConeFiltrations.extends_iff") · [Free coordinates translate real points](lean/ConeFiltrations/Translation.lean#L93 "ConeFiltrations.realPoints_add_single")

[Guide](GUIDE.pdf) · [Research note](cone-filtrations-general.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ConeFiltrations`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
