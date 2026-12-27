# The nuclear norm conjecture for gradient flow: number of measurements and matrix completion

We prove a precise form, stated by us, of the question for which numbers of measurements and for which matrix completion problems the nuclear norm conjecture of Gunasekar, Woodworth, Bhojanapalli, Neyshabur and Srebro holds: for $`m`$ linearly independent measurements of symmetric $`n\times n`$ matrices it is true for all families exactly when $`n\le2`$, $`m\le1`$ or $`m\ge n(n+1)/2`$, and for matrix completion exactly when $`n\le2`$. The conjecture says that gradient flow on a symmetric factorisation, started at $`\alpha X_{\mathrm{init}}`$ with $`\alpha\to0`$, selects a feasible matrix of least nuclear norm whenever the limits exist and fit the measurements [Source paper, §3](https://arxiv.org/abs/1705.09280v1). Gunasekar et al. prove it for commuting measurements and $`X_{\mathrm{init}}=I`$, and Li, Luo and Lyu refute it by a matrix completion problem of size four [Counterexample](https://arxiv.org/abs/2012.09839v2). The companion result of this collection, ["The nuclear norm conjecture for gradient flow holds exactly up to size two"](../nuclear-bias-dimension/), decides the sizes for all measurements; we read no source that asks the questions answered here.

## Result

Let $`A_1,\dots,A_m`$ be symmetric real $`n\times n`$ matrices, $`y\in\mathbb R^m`$, $`\langle A,X\rangle=\mathop{\mathrm{tr}}\nolimits (AX)`$, and

```math
M(X)=\sum_i(y_i-\langle A_i,X\rangle)A_i,\qquad f(X)=\tfrac12\sum_i(\langle A_i,X\rangle-y_i)^2,\qquad X'=M(X)X+XM(X).
```

The conjecture for $`(A_i)`$, $`y`$ is the statement of Section 3 of Gunasekar et al.: for every positive definite $`X_{\mathrm{init}}`$ let $`X_\alpha`$ be the solution of $`X'=M(X)X+XM(X)`$ on $`[0,\infty)`$ with $`X_\alpha(0)=\alpha X_{\mathrm{init}}`$; if $`X_\infty(\alpha)=\lim_{t\to\infty}X_\alpha(t)`$ exists for all small $`\alpha\gt 0`$, if $`\widehat X=\lim_{\alpha\to0}X_\infty(\alpha)`$ exists and $`\langle A_i,\widehat X\rangle=y_i`$ for all $`i`$, then $`\widehat X`$ has the least nuclear norm among the positive semidefinite $`Z`$ with $`\langle A_i,Z\rangle=y_i`$ (the feasible matrices).

**Theorem 1.** The conjecture is true for all families of $`m`$ linearly independent symmetric $`n\times n`$ matrices and all $`y`$ if and only if $`n\le2`$, or $`m\le1`$, or $`m\ge n(n+1)/2`$.

**Theorem 2.** The conjecture is true for all families of $`m`$ symmetric $`n\times n`$ matrices and all $`y`$ if and only if $`n\le2`$ or $`m\le1`$.

**Theorem 3.** In a matrix completion problem the measurements are entries of $`X`$ at different positions on or above the diagonal, $`A_i=\frac12(E_{ab}+E_{ba})`$ with $`a\le b`$. The conjecture is true for all matrix completion problems of size $`n`$ if and only if $`n\le2`$.

The negative halves are witnessed with $`X_{\mathrm{init}}=I`$: there the limits exist, fit the measurements, and have larger trace than another feasible matrix. For a positive semidefinite matrix the nuclear norm is the trace.

## How the proof works

- **A recipe for counterexamples (Lemma 6).** By the first phase theorem (which goes back to Li, Luo and Lyu), the solutions from $`\alpha I`$, shifted in time, follow a trajectory $`x(s)x(s)^{\mathsf T}`$ that leaves the origin along the leading eigenvector of $`M(0)`$. If every such trajectory inside a closed invariant set $`P`$ tends to a feasible $`E`$, flows near $`E`$ converge to feasible matrices near $`E`$, and a feasible $`Z`$ has $`\mathop{\mathrm{tr}}\nolimits Z\lt \mathop{\mathrm{tr}}\nolimits E`$, then the limits exist, tend to $`E`$, and the conjecture fails.
- **Attraction of a rank-one point (Lemma 7).** If $`xx^{\mathsf T}`$ is feasible and $`\bigl(\sum_ir_iA_i\bigr)x=0`$ forces $`\sum_ir_iA_i=0`$, then near $`xx^{\mathsf T}`$ one has $`2f(X)\le c\,|M(X)x|^2`$; the loss decays exponentially along the flow, which moves only by a multiple of $`\sqrt{f}`$ and converges.
- **Two measurements in size three (Proposition 4).** For the measurements $`X_{11}+2X_{22}=1`$ and $`X_{22}+\frac12X_{12}-2X_{33}=0`$, the sign change of the third coordinate keeps the trajectory in a plane $`x=(a,b,0)`$; the region $`a\lt 0`$, $`b+\frac a2\gt 0`$, $`1-a^2-2b^2\gt 0`$ is invariant (Lemma 8), and its only critical point with smaller loss is $`z=(-2k,k,0)`$, $`k=1/\sqrt6`$, of trace $`\frac56`$, while $`Z=\mathop{\mathrm{diag}}\nolimits (0,\frac12,\frac14)`$ has trace $`\frac34`$.
- **Matrix completion in size three (Proposition 5).** With $`X_{12}=3`$, $`X_{13}=3`$, $`X_{23}=1`$ observed, exchanging the second and third coordinates is a symmetry, so the trajectory is $`x=(u,v,v)`$ with $`u'=(3-uv)v`$, $`v'=\frac12\bigl((3-uv)u+(1-v^2)v\bigr)`$ (Lemma 9). Its only critical points are the origin and $`\pm(3,1)`$, the trajectory stays bounded, and it tends to $`z=(3,1,1)`$.
- **All sizes and numbers (Lemmas 10, 11).** A measurement that vanishes along the flow and at $`E`$ and $`Z`$ can be added with the value $`0`$; so Proposition 4 with the entries $`X_{13}`$, $`X_{23}`$ measured gives $`m=2,3,4`$ in size three, and an example of the companion result gives $`m=5`$. A zero row and column, and a measured new diagonal entry with the value $`0`$, carry a counterexample of size $`n`$ to size $`n+1`$ with any number from $`0`$ to $`n+1`$ of new measurements; so every $`m`$ with $`2\le m\lt n(n+1)/2`$ occurs for every $`n\ge3`$. If $`m\ge n(n+1)/2`$ independent measurements are given, they span the identity and all feasible matrices have the same trace. The cases $`m\le1`$ and $`n\le2`$ are theorems of the companion result.

In Proposition 5, $`zz^{\mathsf T}`$ has diagonal $`9,1,1`$ and trace $`11`$, while the completion with diagonal $`6,2,2`$ is positive semidefinite (eigenvalues $`9,1,0`$) and has trace $`10`$: the flow from small $`\alpha I`$ selects the completion of rank one, not the one of least nuclear norm.

## Formal verification

Lean proves Theorems 1, 2 and 3, Propositions 4 and 5 and Lemmas 6 to 11, for all $`n`$ and $`m`$, with the flow, its limits and the nuclear norm defined from Mathlib. The first phase theorem, the case of multiples of one matrix and the theorem for size two are proved in the companion Lean project and copied into this one. Outside Lean are the remarks on the literature: the theorem of Gunasekar et al. for commuting measurements and their grid search over $`3\times3`$ completion problems with four observed entries, the counterexample of size four of Li, Luo and Lyu, and the study of nonsymmetric factorisations by Bai, Zhao and Zhang. The note argues that Theorem 2 is contained in Theorem 1 except for dependent families, and that with the loss of Li, Luo and Lyu, in which an off-diagonal observation counts twice, the positive half of Theorem 3 and Proposition 5 hold after a change of weights or of time scale.

[Theorem 1: independent measurements](lean/NuclearBiasPairs/IndepMain.lean#L201 "NuclearBiasPairs.independent_main") · [Theorem 2: all measurements](lean/NuclearBiasPairs/MainMore.lean#L59 "NuclearBiasPairs.measurement_main") · [Theorem 3: matrix completion](lean/NuclearBiasPairs/MainMore.lean#L105 "NuclearBiasPairs.completion_main") · [Proposition 5: the 3 × 3 completion counterexample](lean/NuclearBiasPairs/Completion3.lean#L419 "NuclearBiasPairs.Completion3.not_conjecture")

[Guide](GUIDE.pdf) · [Research note](nuclear-bias-pairs.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `NuclearBiasPairs`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
