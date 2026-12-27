# The nuclear norm conjecture for gradient flow holds exactly up to size two

We prove a precise form, stated by us, of the question in which matrix sizes the nuclear norm conjecture of Gunasekar, Woodworth, Bhojanapalli, Neyshabur and Srebro holds: for all measurements and all positive definite initialisations it is true for symmetric $`n\times n`$ matrices when $`n\le2`$ and false for every $`n\ge3`$. The conjecture says that gradient flow on a symmetric factorisation, started at $`\alpha X_{\mathrm{init}}`$ with $`\alpha\to0`$, tends to a feasible matrix of least nuclear norm whenever the limits exist and fit the measurements [Source paper, §3](https://arxiv.org/abs/1705.09280v1). Gunasekar et al. prove it for commuting measurements and $`X_{\mathrm{init}}=I`$, and Li, Luo and Lyu refute it by a matrix completion problem of size four [Counterexample](https://arxiv.org/abs/2012.09839v2); so three is the least size in which it fails. We read no source that asks for the least size. The companion result [*The nuclear norm conjecture for gradient flow: number of measurements and matrix completion*](../nuclear-bias-pairs/) treats the number of measurements and proves that matrix completion holds exactly up to size two, with the explicit size-three counterexample $`X_{12}=X_{13}=3`$, $`X_{23}=1`$.

## Result

Let $`A_1,\dots,A_m`$ be symmetric real $`n\times n`$ matrices, $`y\in\mathbb R^m`$, $`\langle A,X\rangle=\mathop{\mathrm{tr}}\nolimits (AX)`$, and

```math
M(X)=\sum_i(y_i-\langle A_i,X\rangle)A_i,\qquad f(X)=\tfrac12\sum_i(\langle A_i,X\rangle-y_i)^2,\qquad X'=M(X)X+XM(X),
```

the last equation being the gradient flow of $`U\mapsto\frac12f(UU^{\mathsf T})`$ written for $`X=UU^{\mathsf T}`$. The conjecture for size $`n`$ is the statement of Section 3 of Gunasekar et al.: for all $`m`$, $`A_i`$, $`y`$ and every positive definite $`X_{\mathrm{init}}`$, let $`X_\alpha`$ be the solution on $`[0,\infty)`$ with $`X_\alpha(0)=\alpha X_{\mathrm{init}}`$; if $`X_\infty(\alpha)=\lim_{t\to\infty}X_\alpha(t)`$ exists for all small $`\alpha\gt 0`$, if $`\widehat X=\lim_{\alpha\to0}X_\infty(\alpha)`$ exists and $`\langle A_i,\widehat X\rangle=y_i`$ for all $`i`$, then $`\widehat X`$ has the least nuclear norm among the positive semidefinite $`Z`$ with $`\langle A_i,Z\rangle=y_i`$ (the feasible matrices, whose nuclear norm is the trace).

**Theorem 1.** The conjecture for size $`n`$ is true if and only if $`n\le2`$. In particular three is the least size in which it fails.

**Proposition 2.** Let $`n=m=3`$, $`y=(0,1,0)`$, and let the measurements of a symmetric $`X`$ be $`X_{22}-X_{33}`$, $`X_{11}+3X_{12}`$ and $`X_{12}-X_{22}`$. Then $`E=E_{11}`$ is feasible of trace $`1`$, $`Z=\frac14\begin{pmatrix}1&1&0\\1&1&0\\0&0&1\end{pmatrix}`$ is feasible of trace $`\frac34`$, and for every neighbourhood $`W`$ of $`E`$ and all small $`\alpha\gt 0`$ the solution from $`\alpha I`$ converges to a feasible matrix in $`W`$.

The positive half covers every number of measurements and every positive definite initialisation; the negative half is witnessed by $`X_{\mathrm{init}}=I`$, for which all limits exist and fit.

## How the proof works

- **The flow (Lemma 3).** From a positive semidefinite start the flow exists for all times, is $`UU^{\mathsf T}`$ with $`U'=M(UU^{\mathsf T})U`$, the loss does not increase, and the trace grows at most linearly.
- **First phase (Theorem 4).** If the largest eigenvalue of $`M(0)`$ is positive and simple, with unit eigenvector $`e`$, the solutions from $`\alpha X_{\mathrm{init}}`$, shifted by times $`T_\alpha\to\infty`$, converge along every ultrafilter $`\alpha\to0`$ to $`x(s)x(s)^{\mathsf T}`$ for a curve with $`x'=M(xx^{\mathsf T})x`$ that leaves the origin in the direction $`e`$. The ratio of the mass off $`e`$ to the mass along $`e`$ stays bounded while the trace is small. The limit has rank one: for antisymmetric $`S`$, $`Z=VSV^{\mathsf T}`$ satisfies $`(|Z|^2)'\le(2(\mu_1+\mu_2)+4C|V|^2)|Z|^2`$ and $`|Z|\le c|S|e^{2\mu_1s}`$ for $`s\le0`$, where $`\mu_2\lt \mu_1`$ bounds $`M(0)`$ off $`e`$; so $`Z=0`$.
- **Stability and the easy cases (Lemmas 5, 6).** A feasible $`xx^{\mathsf T}`$ for which $`\bigl(\sum_ir_iA_i\bigr)x=0`$ forces $`\sum_ir_iA_i=0`$ attracts nearby flows; for $`y=0`$, and for multiples of one matrix, the conjecture holds in every size.
- **Size two (Theorem 7, Lemmas 8 to 10).** If a feasible $`Z`$ had smaller trace than $`\widehat X`$, then $`N=\widehat X-Z`$ is orthogonal to all $`A_i`$. When $`N`$ is positive semidefinite, every feasible matrix is $`zz^{\mathsf T}+\tau N`$, $`\tau\ge0`$, and the rank-one curve ends at $`zz^{\mathsf T}`$. When $`N`$ is indefinite, the $`A_i`$ are combinations of $`uu^{\mathsf T}`$ and $`vv^{\mathsf T}`$ for two isotropic vectors of $`N`$, and $`(x\cdot u,x\cdot v)`$ solves a planar system whose solutions from the origin stay positive and converge (Theorem 7). In both cases the limit is the feasible rank-one matrix of least trace, which is stable, so $`\widehat X`$ equals it.
- **Size three and more (Lemmas 11 to 13).** In Proposition 2, $`M(0)`$ has eigenvalues $`\frac12(1\pm\sqrt{10})`$ and $`0`$; the flow from $`\alpha I`$ stays block diagonal, the rank-one curve has the critical points $`x_2=0`$, $`x_1\in\{0,\pm1\}`$ only, and a Lyapunov function shows that $`E`$ attracts block diagonal flows, although Lemma 5 does not apply there ($`A_1e_1=0`$). So $`\widehat X=E`$ while $`\mathop{\mathrm{tr}}\nolimits Z\lt \mathop{\mathrm{tr}}\nolimits E`$. A zero row and column carries the failure to every larger size.

The rank-one matrix $`hh^{\mathsf T}`$, $`h=(\frac12,\frac12,\frac12)`$, is also feasible with trace $`\frac34`$; the flow from $`\alpha I`$ stays block diagonal and does not reach it.

## Formal verification

Lean proves Theorem 1 with the statement that three is the least failing size, Proposition 2, the first phase theorem, the planar theorem and all lemmas, with the flow, its limits and the nuclear norm (the trace of $`(Z^{\mathsf T}Z)^{1/2}`$) defined from Mathlib. Outside Lean are the remarks on the literature: the proof of Gunasekar et al. for commuting measurements and $`X_{\mathrm{init}}=I`$, the counterexample of size four of Li, Luo and Lyu, the partial results of Belabbas for positive semidefinite measurements under a condition on the spectrum of $`\sum A_i`$, and the $`2\times2`$ example of Razin and Cohen for nonsymmetric products. Our readings of these sources are recorded in the note: Proposition 2 uses the idea of Li, Luo and Lyu for block diagonal matrices only and is not a matrix completion problem, and for size two the result of Belabbas concerns two measurements of rank one.

[Theorem 1: true exactly up to size two](lean/NuclearBiasDimension/Main.lean#L13 "NuclearBiasDimension.main") · [Three is the least failing size](lean/NuclearBiasDimension/Main.lean#L26 "NuclearBiasDimension.main_isLeast") · [The first phase theorem](lean/NuclearBiasDimension/FirstPhaseMain.lean#L31 "NuclearBiasDimension.first_phase") · [The planar system converges](lean/NuclearBiasDimension/PlanarLimit.lean#L245 "NuclearBiasDimension.PlanarFlow.converges")

[Guide](GUIDE.pdf) · [Research note](nuclear-bias-dimension.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `NuclearBiasDimension`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
