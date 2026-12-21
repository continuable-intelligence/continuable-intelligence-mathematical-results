# The absolute-stability margin of the plant G1 of Kharitenko and Scherer is exactly 73/34

We prove a precise form, stated by us, of the question of the value of the absolute-stability margin of the discrete-time plant $`G_1(z)=(1.1z+0.6)/(z^2+1.8z+0.9)`$ of Kharitenko and Scherer: in positive feedback with nonlinearities whose slope lies in $`[0,\kappa]`$, the loop is robustly stable, with one gain for the whole class, if and only if $`\kappa\lt 73/34`$, so $`\kappa_{\rm abs}(G_1)=73/34`$ exactly, the slope of the period-three free oscillation of $`G_1`$. This computes, for the plant $`G_1`$, the absolute-stability margin $`k_{AS}`$ whose computation Seiler and Carrasco state as an open question: "It remains an open question to provide necessary and sufficient conditions to compute this maximal stability interval $`k_{AS}`$" [Seiler and Carrasco, Section I](https://arxiv.org/abs/2009.02468v1). The question and its step "The value", $`\forall\kappa\lt 73/34:\ \mathrm{RS}(\kappa)`$ or its negation, are posed in Section 4 of our note on the interval $`107/50\le\kappa_{\rm abs}(G_1)\le73/34`$, where the question asks whether $`\sup_N\kappa_N(G)=\kappa_{\rm abs}(G)`$ for every stable plant $`G`$ of order two, $`\kappa_N(G)`$ being the supremum of the slope bounds at which the window test of [Kharitenko, Corollary 1 with condition (9)](https://arxiv.org/abs/2607.23599v1) with window length $`N`$ is feasible for $`G-1/\kappa`$. The margin is their $`k_{AS}`$, read with the loop and the uniform notion of robust stability of [Kharitenko and Scherer, Section 2.2](https://arxiv.org/abs/2210.14992v1), whose plant $`G_1`$ is that of their Section 4. The direction $`\mathrm{RS}(\kappa)\Rightarrow\kappa\lt 73/34`$ is a theorem of our earlier note, reused here with its formalization; the contribution here is robust stability for every $`\kappa\in[107/50,73/34)`$ by one certificate of Kharitenko's test at window length $`5`$, affine in a parameter $`s`$ on the line $`1/\kappa=34/73+(12/7811)s`$.

## Result

Signals are real sequences $`f_0,f_1,f_2,\dots`$. The plant acts by $`x=G_1v`$ if $`x_0=0`$, $`x_1=1.1v_0`$ and

```math
x_{t+2}+1.8\,x_{t+1}+0.9\,x_t=1.1\,v_{t+1}+0.6\,v_t\qquad(t\ge0),
```

that is, with zero initial conditions. For $`\kappa\in\mathbb R`$ the class $`\mathcal S_\kappa`$ consists of the functions $`\varphi:\mathbb R\to\mathbb R`$ with $`\varphi(0)=0`$ and $`0\le\varphi(b)-\varphi(a)\le\kappa(b-a)`$ for all $`a\lt b`$. The loop of $`\varphi`$ with input $`u=(u_1,u_2)`$ and response $`e=(e_1,e_2)`$ is the interconnection (1) of Kharitenko and Scherer, in positive feedback,

```math
e_2-u_2=G_1e_1,\qquad e_1=u_1+\varphi(e_2)\quad\text{pointwise in time.}
```

Write $`\|P_N(f,g)\|=\bigl(\sum_{t=0}^N(f_t^2+g_t^2)\bigr)^{1/2}`$. The loop is *total* if every input has a response, and *causal* if two solutions whose inputs agree at the times $`0,\dots,N`$ can be matched at these times by a response to the second input. $`\mathrm{RS}(\kappa)`$ holds if the loop of every $`\varphi\in\mathcal S_\kappa`$ is total and causal and

```math
\exists\gamma\ \ \forall\varphi\in\mathcal S_\kappa\ \ \exists\beta\ \ \forall\ \text{solutions }(u,e)\ \ \forall N:\qquad \|P_Ne\|\le\gamma\,\|P_Nu\|+\beta ,
```

one gain $`\gamma`$ for the whole class and an offset $`\beta`$ for each member, the uniform notion of Kharitenko and Scherer. The margin is $`\kappa_{\rm abs}(G_1)=\sup\{\kappa\gt 0:\mathrm{RS}(\kappa)\}`$, the $`k_{AS}`$ of Seiler and Carrasco for this plant.

**Theorem 1.** For every real $`\kappa`$, $`\mathrm{RS}(\kappa)`$ holds if and only if $`\kappa\lt\tfrac{73}{34}`$. Hence $`\kappa_{\rm abs}(G_1)=\tfrac{73}{34}`$.

**Theorem 10.** $`\mathrm{RS}(\kappa)`$ holds for every $`\kappa\in[\tfrac{107}{50},\tfrac{73}{34})`$.

"Exactly" means both directions at every real slope bound: robust stability holds at every $`\kappa\lt 73/34`$ and fails at $`\kappa=73/34`$ itself, so the supremum is a value of $`\kappa`$ at which the loop of a member of the class oscillates. The equation $`\kappa_{\rm abs}(G_1)=73/34`$ follows from the equivalence; the Lean statement carries both as one result. The definitions are not vacuous: the loop of every function $`\varphi`$ is total and causal, $`\mathcal S_0=\{0\}`$ and $`\mathrm{RS}(0)`$ holds, $`\mathcal S_\kappa`$ is empty and $`\mathrm{RS}(\kappa)`$ holds vacuously for $`\kappa\lt 0`$, $`\mathrm{RS}`$ passes to smaller slope bounds, and $`\mathcal S_\kappa`$ contains $`x\mapsto cx`$ for $`0\le c\le\kappa`$; so $`\mathrm{RS}`$ holds at $`0`$ on a nonempty class and fails at $`73/34`$, and neither side of Theorem 1 is constant in $`\kappa`$.

Earlier values for this plant, all from the literature: Kharitenko and Scherer give the Nyquist value $`\kappa=2.17`$ and instability for $`\kappa\gt 2.15`$; Kharitenko recalls that a Zames–Falb multiplier certifying stability exists only up to $`\kappa\approx1.8408`$ and that instability follows for $`\kappa\ge2.1471`$ by the criterion of Seiler and Carrasco, and reports a floating-point bisection with his test and condition (9) giving $`0.3317`$, $`1.2304`$, $`2.0784`$, $`2.1466`$, $`2.1466`$ at window lengths $`N=2,\dots,6`$.

With Theorem 1 the question of the interval note at $`G_1`$ is the alternative

```math
\sup_N\kappa_N(G_1)=\tfrac{73}{34}\qquad\text{or}\qquad\exists\bar\kappa\lt\tfrac{73}{34}\ \ \forall N:\ \kappa_N(G_1)\le\bar\kappa ,
```

together with the value of $`\kappa_N(G_1)`$ for every $`N`$; at window length $`5`$ the statement in question is $`\forall\kappa\in(0,\tfrac{73}{34}):\ T_5(G_1,\kappa)`$, where $`T_N(G,\kappa)`$ says that the test with (9) and window length $`N`$ is feasible for $`G-\frac1\kappa`$. For every $`\kappa\in[107/50,73/34)`$ the certificates below give the hypotheses of the window lemma at $`N=5`$, with (9) for the $`360`$ representative orderings. In full the question is whether $`\sup_N\kappa_N(G)=\kappa_{\rm abs}(G)`$ for every stable $`G=(b_1z+b_0)/(z^2+a_1z+a_0)`$; a counterexample is a stable $`G`$ of order two with $`\exists\bar\kappa\ \forall N:\ \kappa_N(G)\le\bar\kappa\lt\kappa_{\rm abs}(G)`$.

## How the proof works

- **The upper end, from the earlier note.** For $`\kappa\ge73/34`$ the clipped ramp $`\varphi^*(x)=\tfrac{73}{34}\min\bigl(\max(x-2166,0),3774\bigr)`$ lies in $`\mathcal S_\kappa`$, and the input $`u_1=(-2970,1674,0,0,\dots)`$, $`u_2=0`$ has a response that is periodic of period three from $`t=2`$ on, with $`e_1(3k+2)=8103`$ for every $`k`$; so $`\mathrm{RS}(\kappa)`$ fails. Hence $`\mathrm{RS}(\kappa)`$ implies $`\kappa\lt 73/34`$, $`\kappa_{\rm abs}(G_1)\le73/34`$, and $`\mathrm{RS}(\kappa_0)`$ with $`\kappa_0\gt 0`$ gives $`\kappa_0\le\kappa_{\rm abs}(G_1)`$.
- **Loop transform and windows.** In a solution put $`v=e_2`$, $`y=\varphi(v)`$ and $`x=v-y/\kappa`$. With window length $`N=M+1`$ the window is $`z_t=(x_t,\dots,x_{t-M},y_t,\dots,y_{t-M})`$, and the state $`\eta_t`$ joins the two plant states with the past $`M`$ values of $`x`$ and of $`y`$. At zero external input one step is linear in $`(\eta_t,y_t)`$: $`\eta_{t+1}=\Phi_\kappa(\eta_t,y_t)`$ and $`z_t=\Omega_\kappa(\eta_t,y_t)`$. For a window matrix $`Q`$ and a storage matrix $`X`$ put $`L_\kappa(Q,X)=\Phi_\kappa^{\mathsf T}X\Phi_\kappa-I_0^{\mathsf T}XI_0+\Omega_\kappa^{\mathsf T}Q\Omega_\kappa`$, where $`I_0`$ picks $`\eta_t`$.
- **The window lemma (Kharitenko's Corollary 1 with (9), in the direction used, proved for $`G_1`$ in the earlier note).** Let $`\kappa\gt 0`$, $`\varepsilon\gt 0`$, $`-L_\kappa(Q,X)-\varepsilon I\succeq0`$ and $`X\succeq0`$. Let $`S`$ be a set of permutations of $`\{0,\dots,N\}`$ containing $`\sigma`$ or its partner $`\sigma'(k)=\sigma(N-k)`$ for every $`\sigma`$, and for $`\sigma\in S`$ let $`K_\sigma^{\mathsf T}QK_\sigma=P_\sigma+N_\sigma`$ with $`P_\sigma\succeq0`$ and $`N_\sigma`$ entrywise nonnegative, $`K_\sigma=\mathop{\mathrm{diag}}\nolimits(L_\sigma,L_\sigma)`$ with the $`\{-1,0,1\}`$ matrix $`L_\sigma`$ of the ordering $`\sigma`$. Then $`\mathrm{RS}(\kappa)`$. Both $`v\mapsto v-\varphi(v)/\kappa`$ and $`\varphi`$ are nondecreasing, so each window, extended by a last label with $`v=0`$, is ordered by one permutation for $`x`$ and $`y`$ together, and $`z_t^{\mathsf T}Qz_t\ge0`$ on its cone; the cone of $`\sigma'`$ is the negative of the cone of $`\sigma`$. Summing the step inequality $`\eta_{t+1}^{\mathsf T}X\eta_{t+1}-\eta_t^{\mathsf T}X\eta_t+z_t^{\mathsf T}Qz_t\le-\frac\varepsilon2y_t^2+c'd_t^2`$, $`d=G_1u_1+u_2`$, with $`\eta_0=0`$ bounds the energy of $`y`$ by that of $`d`$, and the energy bound of $`G_1`$ gives one gain for the class.
- **The line in $`1/\kappa`$.** Put $`\eta_0=\tfrac{50}{107}-\tfrac{34}{73}=\tfrac{12}{7811}`$ and $`\tfrac1\kappa=\tfrac{34}{73}+\eta_0s`$: $`s=0`$ is $`\kappa=73/34`$, $`s=1`$ is $`\kappa=107/50`$, and $`s\in(0,1]`$ exactly for $`\kappa\in[107/50,73/34)`$. Only the entry $`-1/\kappa`$ in the row of $`x_t`$ depends on $`\kappa`$, so $`\Phi_\kappa=\Phi_*+sE_\Phi`$ and $`\Omega_\kappa=\Omega_*+sE_\Omega`$ with a single nonzero entry $`-\eta_0`$, and for $`\Pi(s)=\Pi_0+s\Pi_1`$, $`X(s)=X_0+sX_1`$ the matrix $`L_\kappa(\Pi(s),X(s))=L_0+sL_1+s^2L_2+s^3L_3`$ is a cubic in $`s`$ with fixed rational coefficients.
- **A cubic made nonnegative by two semidefinite blocks.** At $`N=5`$ there are rational $`10\times10`$ matrices $`\Pi_0,\Pi_1`$ on windows and $`X_0,X_1`$ on the state, rational $`22\times22`$ matrices $`A_0,A_1`$ with $`11\times11`$ blocks $`A^{(ij)}`$, $`\tilde A^{(12)}=A^{(12)}+A^{(21)}`$, and $`c=\tfrac{2499957}{250000000000}`$, with the four identities

```math
-L_0=A_0^{(11)},\qquad -L_1-cI=A_1^{(11)}+\tilde A_0^{(12)}-A_0^{(11)},\qquad -L_2=\tilde A_1^{(12)}+A_0^{(22)}-\tilde A_0^{(12)},\qquad -L_3=A_1^{(22)}-A_0^{(22)} .
```

  With $`U=(v,sv)`$ and $`\langle A\rangle_U=U^{\mathsf T}AU=v^{\mathsf T}A^{(11)}v+s\,v^{\mathsf T}\tilde A^{(12)}v+s^2v^{\mathsf T}A^{(22)}v`$, collecting powers of $`s`$ gives

```math
v^{\mathsf T}\bigl(-L_\kappa(\Pi(s),X(s))-c\,s\,I\bigr)v=s\,\langle A_1\rangle_U+(1-s)\,\langle A_0\rangle_U\ge0\qquad(0\le s\le1),
```

  since $`A_0`$ and $`A_1`$ are positive semidefinite. The dissipation margin is $`\varepsilon=c\,s`$, positive for $`s\gt 0`$.
- **Convexity for the rest.** $`X(s)=(1-s)X_0+s(X_0+X_1)\succeq0`$. With $`P^0_\sigma=K_\sigma^{\mathsf T}\Pi_0K_\sigma-N^0_\sigma\succeq0`$ and $`P^1_\sigma=K_\sigma^{\mathsf T}(\Pi_0+\Pi_1)K_\sigma-N^1_\sigma\succeq0`$ for nonnegative $`N^0_\sigma,N^1_\sigma`$, condition (9) holds along the family with $`P_\sigma(s)=(1-s)P^0_\sigma+sP^1_\sigma`$ and $`N_\sigma(s)=(1-s)N^0_\sigma+sN^1_\sigma`$, for each of $`360`$ permutations $`\sigma`$ of $`\{0,\dots,5\}`$ whose lists and their reversals are the $`720=6!`$ permutations.
- **Exact checkers.** Semidefiniteness is checked by a recursion on the rational matrix: a positive pivot and the Schur complement $`A_{ij}-A_{i0}A_{0j}/A_{00}`$. The checker of the family also admits an exact zero pivot with a zero row, and then drops that row and column, since the coordinate $`u_0`$ does not occur in $`u^{\mathsf T}Au`$. It checks $`4+720`$ matrices: $`A_0`$, $`A_1`$, $`X_0`$, $`X_0+X_1`$ and the two matrices $`P^0_\sigma`$, $`P^1_\sigma`$ for each of the $`360`$ permutations.
- **Assembly.** For $`\kappa\in[107/50,73/34)`$ put $`s=(\tfrac1\kappa-\tfrac{34}{73})\tfrac{7811}{12}\in(0,1]`$ and apply the window lemma with $`Q=\Pi(s)`$, $`X=X(s)`$ and $`\varepsilon=c\,s`$; this is Theorem 10. Below $`107/50`$, $`\mathrm{RS}`$ passes from $`107/50`$. For the margin, given $`c'\lt 73/34`$ the number $`d=\max(\tfrac12(c'+\tfrac{73}{34}),\tfrac{107}{50})`$ lies in $`[107/50,73/34)`$ and exceeds $`c'`$, and $`\mathrm{RS}(d)`$ gives $`d\le\kappa_{\rm abs}(G_1)`$.

A separate certificate of the same test at $`N=5`$, $`\kappa=2147/1000`$ and $`\varepsilon=10^{-8}`$, with $`\Pi`$ and $`X`$ in $`10^{-12}\mathbb Z`$, passes $`362`$ checks and gives $`\mathrm{RS}(2147/1000)`$; the family uses its set of $`360`$ permutations, compared with it as two fixed lists.

Both certificates were found numerically with the conic solver Clarabel (version 0.11.1) in double precision. The point certificate maximizes a uniform margin at $`\kappa=2147/1000`$, and its data were rounded to multiples of $`10^{-12}`$. For the family the solver ran on the conditions above, with equalities at $`s=0`$ imposed to tolerance $`10^{-12}`$ that make the windows of the period-three orbit null directions of the blocks at $`s=0`$. The data were rounded to multiples of $`10^{-12}`$; the data at $`s=0`$ ($`\Pi_0`$, $`X_0`$ and entries of the $`N^0_\sigma`$) were projected exactly onto these equalities in rational arithmetic; the blocks $`A_0^{(11)}`$, $`A_1^{(11)}`$, $`A_1^{(22)}`$ and $`\tilde A_1^{(12)}`$ were then computed exactly from the four identities; and every condition was checked in exact rational arithmetic. None of this is part of the proof: the Lean kernel evaluates every check on the fixed rational data. The family's data are one fixed list, the same for every $`\kappa`$; $`\kappa`$ enters only through $`s`$.

## Formal verification

Lean proves Theorems 1 and 2 and every numbered statement of the note: the checks of the definitions (every loop total and causal, $`\mathcal S_0=\{0\}`$ and $`\mathrm{RS}(0)`$, the empty class and vacuous $`\mathrm{RS}`$ for $`\kappa\lt 0`$, monotonicity of $`\mathrm{RS}`$ in $`\kappa`$, the linear members), the upper end with the clipped ramp and its period-three response, the window lemma, the cubic expansion along the line in $`1/\kappa`$, the soundness of both exact checkers, the certificate at $`\kappa=2147/1000`$, the family certificate with its four identities and $`4+720`$ checks, the convexity lemma, and robust stability on $`[107/50,73/34)`$. The certificates are evaluated by `decide +kernel` on fixed lists, with no compiled code, and the axioms are `propext`, `Classical.choice` and `Quot.sound`. The definitions with their checks, the upper end, the window lemma and the checker with positive pivots are byte-identical copies from the published package g1-absolute-stability-interval, which copies the orbit and the energy bound of $`G_1`$ from the published package kalman-discrete-period-three; the proof text of the certificate at $`2147/1000`$ follows the certificate modules of the former.

Cited from the literature and outside the Lean project: from Seiler and Carrasco, the definition of $`k_{AS}`$ and the open question of necessary and sufficient conditions to compute it (Section I, p. 1), in negative feedback; from Kharitenko and Scherer, the interconnection (1) and the uniform notion of robust stability (Section 2.2, p. 2), the plant $`G_1`$, the Nyquist value $`2.17`$ and instability for $`\kappa\gt 2.15`$ (Section 4, pp. 5–6); from Kharitenko, Corollary 1 with conditions (8) and (9) (p. 7), Theorem 3 there (cited there from its references [36, 37]), Lemma 4 there ("the following, trivial lemma"), and Example 2 (pp. 7–8): the Zames–Falb value $`1.8408`$, instability for $`\kappa\ge2.1471`$ by the criterion of Seiler and Carrasco, and the table of a floating-point bisection with condition (9). Reading of the source: the question and its step "The value" are posed in our note on the interval, not in a read source; Seiler and Carrasco ask for conditions that compute $`k_{AS}`$ in general. The numerical search for the certificates is outside the proof.

[Theorem 1: robust stability iff κ < 73/34, and κ_abs(G1) = 73/34](lean/G1AbsExact/Main.lean#L29 "G1AbsExact.main") · [Theorem 10: robust stability for 107/50 ≤ κ < 73/34 from one certificate family](lean/G1AbsExact/Family/Lower.lean#L98 "G1AbsExact.Family.robustlyStable_family") · [The strict dissipation inequality along the family, with margin c·s](lean/G1AbsExact/Family/Form.lean#L152 "G1AbsExact.Family.hS_family") · [The window lemma: robust stability from a dissipation certificate with condition (9)](lean/G1AbsStability/StrictLMI.lean#L207 "G1AbsStability.robustlyStable_of_cert9")

[Guide](GUIDE.pdf) · [Research note](g1-absolute-stability-exact.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `G1AbsExact`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
