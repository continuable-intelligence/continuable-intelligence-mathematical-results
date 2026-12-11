# Intrinsic time of divisible families of geometric growth, and the cone of GKSL maps

We prove, in a precise form that we state, two exact theorems on the way to continuous unitary dilations of divisible families of CPTP maps: a divisible family of contractions whose growth $`\|\Phi(u,v)-1\|`$ is bounded by a continuous superadditive length on a linear order has a monotone continuous intrinsic time squeezed between the growth and the length, and the GKSL maps of $`M_d(\mathbb C)`$ form a convex cone, closed under pointwise limits, that contains $`T-1`$ for every CPTP map $`T`$ and every Lindblad generator. R. Dahya asks whether the continuous dilation theorems of [Dilations of non-Markovian dynamical systems on graphs](https://arxiv.org/abs/2508.07511v3) extend to families of CPTP maps (Remark 6.4). The two theorems are steps toward that question and do not answer it; its finite-dimensional case, stated below as (T1), is the next question.

## Result

Let $`X`$ be a complex normed space, $`\Omega`$ a linear order with its order topology, $`E=\{(u,v):u\le v\}`$, $`\Phi(u,v)`$ for $`(u,v)\in E`$ bounded operators on $`X`$, and $`\ell:\Omega\times\Omega\to\mathbb R`$.

**Theorem 1 (A).** Suppose that for all $`u\le v\le w`$

```math
\|\Phi(u,v)\|\le1,\qquad \Phi(u,w)=\Phi(u,v)\Phi(v,w),\qquad \ell(u,v)+\ell(v,w)\le\ell(u,w),\qquad \|\Phi(u,v)-1\|\le\ell(u,v),
```

and that $`\ell`$ is continuous on $`E`$. Then some monotone continuous $`\tau:\Omega\to\mathbb R`$ satisfies $`\|\Phi(u,v)-1\|\le\tau(v)-\tau(u)\le\ell(u,v)`$ for all $`u\le v`$.

Part (A) does not assume $`\Phi(u,u)=1`$, $`\ell\ge0`$, $`\ell(u,u)=0`$ or completeness of $`X`$, which the setting of Dahya's paper includes.

**Theorem 1 (B).** Call a linear map $`L`$ of $`M_d(\mathbb C)`$ *GKSL* if $`\mathop{\mathrm{tr}}\nolimits L(\rho)=0`$, $`L(\rho^*)=L(\rho)^*`$, and $`x^*C(L)x\ge0`$ for every $`x\in\mathbb C^d\otimes\mathbb C^d`$ with $`\sum_ix_{ii}=0`$, where $`C(L)_{(i,k),(j,l)}=L(E_{ij})_{kl}`$ is the Choi matrix. For every $`d`$:

- $`T-1`$ is GKSL for every CPTP map $`T`$, that is, every $`T`$ with $`C(T)\ge0`$ and $`\mathop{\mathrm{tr}}\nolimits T(\rho)=\mathop{\mathrm{tr}}\nolimits \rho`$;
- sums and nonnegative multiples of GKSL maps are GKSL;
- a pointwise limit of GKSL maps along any nontrivial filter is GKSL.

Moreover (Proposition 5) every map $`L(\rho)=A\rho+\rho A^*+\sum_kK_k\rho K_k^*`$ with $`A+A^*+\sum_kK_k^*K_k=0`$ is GKSL, in particular every $`-i[H,\rho]+\sum_k\bigl(K_k\rho K_k^*-\frac12\{K_k^*K_k,\rho\}\bigr)`$ with $`H`$ Hermitian; and the positivity clause is not vacuous: for the transpose $`T`$ of $`M_2(\mathbb C)`$, $`T-1`$ is not GKSL.

**The next question (T1).** For $`d\lt \infty`$, every family $`\Phi(u,v)`$, $`(u,v)\in E`$, of CPTP maps on $`M_d(\mathbb C)`$ with $`\Phi(u,w)=\Phi(u,v)\Phi(v,w)`$, $`\Phi(u,u)=1`$ and $`\|\Phi(u,v)-1\|\le\ell(u,v)`$ for a continuous superadditive $`\ell\ge0`$ with $`\ell(u,u)=0`$ has a Hilbert space $`K`$, a pure state $`\omega`$ on $`K`$ and unitaries $`U(u,v)`$ on $`\mathbb C^d\otimes K`$, strongly continuous on $`E`$, with $`U(u,w)=U(u,v)U(v,w)`$ and $`\Phi(u,v)(s)=\mathop{\mathrm{tr}}\nolimits _2\bigl(U(u,v)(s\otimes\omega)U(u,v)^*\bigr)`$. This is the form of Theorem 1.7(c) of Dahya's paper with continuity added.

## How the proof works

- **Subadditivity of the growth.** With $`f(u,v)=\|\Phi(u,v)-1\|`$, the identity $`\Phi(u,w)-1=\Phi(u,v)(\Phi(v,w)-1)+(\Phi(u,v)-1)`$ and $`\|\Phi(u,v)\|\le1`$ give $`f(u,w)\le f(u,v)+f(v,w)`$.
- **The variation.** Let $`V(u,v)`$ be the supremum of $`f(u,x_1)+f(x_1,x_2)+\dots+f(x_n,v)`$ over chains $`u\le x_1\le\dots\le x_n\le v`$. Then $`f\le V\le\ell`$ (each chain sum is at most $`\ell(u,v)`$ by superadditivity), and $`V(u,w)=V(u,v)+V(v,w)`$: concatenating chains gives one inequality, and inserting $`v`$ into a chain does not decrease its sum, by subadditivity.
- **The intrinsic time.** Fix $`o\in\Omega`$ and put $`\tau(u)=V(o,u)`$ for $`u\ge o`$, $`\tau(u)=-V(u,o)`$ for $`u\lt o`$. Additivity gives $`\tau(v)-\tau(u)=V(u,v)`$. Superadditivity at $`u=v=w`$ and $`0\le f\le\ell`$ give $`\ell(x,x)=0`$, so $`|\tau(y)-\tau(x)|\le\ell(\min(x,y),\max(x,y))\to0`$ as $`y\to x`$.
- **The cone.** $`L\mapsto C(L)`$ is linear, and each of the three GKSL conditions is a closed condition on finitely many matrix entries, preserved by sums, nonnegative multiples and limits. For CPTP $`T`$, $`C(1)=\omega\omega^*`$ with $`\omega=\sum_ie_i\otimes e_i`$, so $`x^*C(T-1)x=x^*C(T)x\ge0`$ when $`\omega^*x=\sum_ix_{ii}=0`$.
- **Lindblad forms.** The Choi matrix of $`\rho\mapsto A\rho+\rho A^*`$ is $`a\omega^*+\omega a^*`$, which vanishes in $`x^*(\cdot)x`$ when $`\omega^*x=0`$, and that of $`\rho\mapsto K\rho K^*`$ is $`\kappa\kappa^*\ge0`$.

For the transpose of $`M_2(\mathbb C)`$, $`C(T)`$ is the swap of $`\mathbb C^2\otimes\mathbb C^2`$; with $`x=e_0\otimes e_1-e_1\otimes e_0`$ one has $`\sum_ix_{ii}=0`$, $`C(1)x=0`$ and $`C(T)x=-x`$, so $`x^*C(T-1)x=-2`$.

## Formal verification

Lean proves both parts of Theorem 1 as one statement, for every linear order $`\Omega`$, every complex normed space $`X`$ and every index type of the filter in (B), in the lowest universe, together with the subadditivity and additivity lemmas, the cone lemma, Proposition 5 and the transpose example. Complete positivity is defined in Lean by the positive semidefinite Choi matrix. Two classical results are cited, not read, and lie outside Lean: Choi's criterion of complete positivity, which (B) takes as the definition, and the theorem of Gorini, Kossakowski, Sudarshan and Lindblad that every GKSL map has the form of Proposition 5 and generates a semigroup of CPTP maps; Proposition 5 is the direction from the form to GKSL. (T1) is the next question; it is not a Lean result.

[Both parts of Theorem 1](lean/DivisibleIntrinsicTime/Main.lean#L13 "DivisibleIntrinsicTime.main") · [The intrinsic time](lean/DivisibleIntrinsicTime/Time.lean#L153 "DivisibleIntrinsicTime.intrinsicTime") · [The GKSL cone](lean/DivisibleIntrinsicTime/Cone.lean#L114 "DivisibleIntrinsicTime.gkslCone") · [Lindblad generators are GKSL](lean/DivisibleIntrinsicTime/Lindblad.lean#L98 "DivisibleIntrinsicTime.isGKSL_lindblad") · [The transpose minus the identity is not GKSL](lean/DivisibleIntrinsicTime/Sanity.lean#L45 "DivisibleIntrinsicTime.not_isGKSL_transpose_sub_one")

[Guide](GUIDE.pdf) · [Research note](divisible-cptp-intrinsic-time.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `DivisibleIntrinsicTime`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
