# Earlier bounds on the absolute-stability margin of G₁

This note of 11 December 2026 proves the lower bound $`107/50`$ with a rational certificate at window length five and the upper bound $`73/34`$ with a period-three orbit. The [companion paper](../g1-stability-and-zames-falb/) of 23 December 2026 proves uniform robust stability for exactly the slope bounds $`\kappa\lt73/34`$. For each such bound a single gain works for the whole class. The margin is $`73/34`$, with failure at equality. See [G1AbsExact.Statement](../g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Statement.lean) and [G1AbsExact.main](../g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Main.lean).

Seiler and Carrasco define $`k_{AS}`$ as the supremum of the slope bounds for which the loop is stable for all slope-restricted nonlinearities and write that "it remains an open question to provide necessary and sufficient conditions to compute this maximal stability interval" [Seiler and Carrasco, Section I](https://arxiv.org/abs/2009.02468v1). We ask for the margin of the particular plant $`G_1(z)=(1.1z+0.6)/(z^2+1.8z+0.9)`$ from [Kharitenko and Scherer, Section 4, p. 5](https://arxiv.org/abs/2210.14992v1), using their positive feedback loop and uniform-gain definition of robust stability (Section 2.2). For this plant, [Kharitenko, Example 2](https://arxiv.org/abs/2607.23599v1) reports about $`2.1466`$ by floating-point bisection with the test of Corollary 1 and condition (9) at window lengths $`5`$ and $`6`$. Here the Lean kernel checks the certificate at $`107/50`$ on $`360`$ cones.

## Result

Signals are real sequences $`f_0,f_1,f_2,\dots`$. The plant acts by $`x=G_1v`$ if $`x_0=0`$, $`x_1=1.1v_0`$ and

```math
x_{t+2}+1.8\,x_{t+1}+0.9\,x_t=1.1\,v_{t+1}+0.6\,v_t\qquad(t\ge0),
```

that is, with zero initial conditions. For $`\kappa\in\mathbb R`$ the class $`\mathcal S_\kappa`$ consists of the functions $`\varphi:\mathbb R\to\mathbb R`$ with $`\varphi(0)=0`$ and $`0\le\varphi(b)-\varphi(a)\le\kappa(b-a)`$ for all $`a\lt b`$. The loop of $`\varphi`$ with input $`u=(u_1,u_2)`$ and response $`e=(e_1,e_2)`$ is the interconnection (1) of Kharitenko and Scherer,

```math
e_2-u_2=G_1e_1,\qquad e_1=u_1+\varphi(e_2)\quad\text{pointwise in time.}
```

Write $`\|P_N(f,g)\|=\bigl(\sum_{t=0}^N(f_t^2+g_t^2)\bigr)^{1/2}`$. The loop is *total* if every input has a response, and *causal* if two solutions whose inputs agree up to time $`N`$ can be matched up to time $`N`$ by a response to the second input. $`\mathrm{RS}(\kappa)`$ holds if the loop of every $`\varphi\in\mathcal S_\kappa`$ is total and causal and

```math
\exists\gamma\ \ \forall\varphi\in\mathcal S_\kappa\ \ \exists\beta\ \ \forall\ \text{solutions }(u,e)\ \ \forall N:\qquad \|P_Ne\|\le\gamma\,\|P_Nu\|+\beta ,
```

the uniform notion of Kharitenko and Scherer (Section 2.2): one gain $`\gamma`$ for the whole class, the offset $`\beta`$ depending on the member. The margin is $`\kappa_{\rm abs}(G_1)=\sup\{\kappa\gt 0:\mathrm{RS}(\kappa)\}`$, the $`k_{AS}`$ of Seiler and Carrasco for this plant. A *free oscillation* at $`\kappa`$ is a $`\varphi\in\mathcal S_\kappa`$ with a total and causal loop and a solution with $`u_2=0`$, $`u_1(t)=0`$ for $`t\ge2`$, $`e(t+3)=e(t)`$ for $`t\ge2`$ and $`e_1(2)\ne0`$.

**Theorem 1.** (a) $`\mathrm{RS}(\kappa)`$ holds for every $`\kappa\le\tfrac{107}{50}`$. (b) For every $`\kappa\ge\tfrac{73}{34}`$ there is a free oscillation at $`\kappa`$, and $`\mathrm{RS}(\kappa)`$ fails. (c) $`\tfrac{107}{50}\le\kappa_{\rm abs}(G_1)\le\tfrac{73}{34}`$.

The two ends are $`2.14`$ and $`2.14705\ldots`$; they differ by $`3/425`$. The definitions are not vacuous: the loop of every function $`\varphi`$ is total and causal, $`\mathcal S_0=\{0\}`$ and $`\mathrm{RS}(0)`$ holds, $`\mathcal S_\kappa`$ is empty for $`\kappa\lt 0`$, and $`\mathrm{RS}`$ is inherited by smaller slope bounds; so $`\mathrm{RS}`$ holds at $`0`$ on a nonempty class and fails at $`73/34`$. For $`\kappa\gt 0`$ a total relation $`R\ni(0,0)`$ with $`(w_1-w_2)\bigl((z_1-w_1/\kappa)-(z_2-w_2/\kappa)\bigr)\ge0`$ on all pairs of its points is exactly the graph of a member of $`\mathcal S_\kappa`$; this two-point inequality is the case $`n=2`$ of the cyclic monotonicity by which Kharitenko and Scherer define their class (Section 2.3).

Kharitenko states, from a floating-point bisection, that his test reaches about $`2.1466`$ at window lengths $`5`$ and $`6`$, and prints rational certificates only for window length $`4`$ and $`\kappa=2`$ (Example 2 and Appendix A). Theorem 1(a) proves robust stability up to $`107/50`$ with an exact certificate at window length $`5`$. A predecessor of this two-sided bound was not found by the recorded search of 10 December 2026.

The earlier [period-three construction](../kalman-discrete-period-three/) supplies the upper bound. The exact rational stability certificate at $`107/50`$ gives the lower bound. At $`\kappa=2`$, the loop is robustly stable and the [earlier multiplier result](../zames-falb-discrete-no-multiplier/) excludes an O’Shea–Zames–Falb multiplier of the stated class for this same plant and slope bound.

The [later exact result](../g1-stability-and-zames-falb/) uses a family of certificates covering $`[107/50,73/34)`$ under the same definition. Stability fails at the upper endpoint.

## How the proof works

- **The upper end.** For $`\kappa\ge73/34`$ take $`\varphi^*(x)=\tfrac{73}{34}\min\bigl(\max(x-2166,0),3774\bigr)`$, with slopes $`0`$ and $`73/34`$, so $`\varphi^*\in\mathcal S_\kappa`$. The input $`u_1=(-2970,1674,0,0,\dots)`$, $`u_2=0`$ has the response $`e_2=(0,-3267,5940,2166,-4383,5940,2166,-4383,\dots)`$ and $`e_1=(-2970,1674,8103,0,0,8103,0,0,\dots)`$, periodic of period three from $`t=2`$ on. The energy of $`e_1`$ over the first $`3k+2`$ samples is at least $`8103^2k`$ while the input energy stays $`2970^2+1674^2`$, so no $`\gamma,\beta`$ bound the loop.
- **Loop transform and windows.** In a solution put $`v=e_2`$, $`y=\varphi(v)`$ and $`x=v-y/\kappa`$. With window length $`N=M+1`$ the windows are $`z_t=(x_t,\dots,x_{t-M},y_t,\dots,y_{t-M})`$; the state $`\eta_t`$ joins the two plant states with the past $`M`$ values of $`x`$ and of $`y`$.
- **Ordered windows lie in cones.** For a permutation $`\sigma`$ of $`\{0,\dots,N\}`$ the cone $`C_\sigma`$ is the set of $`x\in\mathbb R^{N+1}`$ with $`x_N=0`$ and $`x_{\sigma(0)}\le\dots\le x_{\sigma(N)}`$. Both $`v\mapsto v-\varphi(v)/\kappa`$ and $`\varphi`$ are nondecreasing, so a window extended by the value $`0`$ lies in $`C_\sigma\times C_\sigma`$ for the permutation that sorts it.
- **A quadratic form nonnegative on a cone.** The gaps $`\alpha_k=x_{\sigma(k+1)}-x_{\sigma(k)}\ge0`$ give $`(x_0,\dots,x_{N-1})=L_\sigma\alpha`$ with a matrix $`L_\sigma`$ of entries $`0,\pm1`$ (the matrix (3) of Kharitenko). If $`K_\sigma^{\mathsf T}\Pi K_\sigma=P_\sigma+N_\sigma`$, $`K_\sigma=\mathop{\mathrm{diag}}\nolimits(L_\sigma,L_\sigma)`$, with $`P_\sigma`$ positive semidefinite and $`N_\sigma`$ entrywise nonnegative (condition (9)), then $`z^{\mathsf T}\Pi z\ge0`$ on the cone. The cones of $`\sigma`$ and of its partner $`\sigma'(k)=\sigma(N-k)`$ are negatives of each other, so one of each pair suffices.
- **Dissipation.** If a positive semidefinite storage matrix $`X`$ satisfies $`\eta_{t+1}^{\mathsf T}X\eta_{t+1}-\eta_t^{\mathsf T}X\eta_t+z_t^{\mathsf T}\Pi z_t\le-\varepsilon(|\eta_t|^2+y_t^2)`$ when the external input vanishes, the cross terms with the input are absorbed, summation along a solution bounds the energy of $`y`$ by that of the input, and the gain of $`G_1`$, at most $`30`$, bounds the rest: $`E_n(e_1)+E_n(e_2)\le(3602+3243600|c|/\varepsilon)(E_n(u_1)+E_n(u_2))`$ with one constant for the whole class.
- **The certificate.** At $`N=5`$, $`\kappa=107/50`$ and $`\varepsilon=10^{-7}`$ the data are rational $`10\times10`$ matrices $`\Pi`$ and $`X`$ with entries in $`10^{-12}\mathbb Z`$, a list of $`360`$ permutations whose reversals complete it to all $`6!=720`$, and a nonnegative $`N_\sigma`$ for each of them. An exact checker, positivity of a pivot and recursion on the Schur complement, verifies $`362`$ semidefiniteness conditions: one $`11\times11`$ matrix for the dissipation inequality, $`X`$, and $`K_\sigma^{\mathsf T}\Pi K_\sigma-N_\sigma`$ for each of the $`360`$ permutations.

The certificate was found numerically, by a log-barrier path-following method in $`200`$-bit ball arithmetic started from a double-precision path, and rounded to multiples of $`10^{-12}`$. This computation is not part of the proof: every inequality of the rounded data is checked by the Lean kernel. The directions of Theorem 2, Theorem 3 and Lemma 4 of Kharitenko that the lower end uses (the cone characterization, stability under a hard integral quadratic constraint, and the hard constraint for similarly ordered windows) are proved here for $`G_1`$ in the form above.

## Formal verification

Lean proves Theorem 1 and every numbered statement of the note: the checks of the definitions (well-posedness of every loop, the classes at $`\kappa\le0`$, monotonicity of $`\mathrm{RS}`$ in $`\kappa`$, the two-point characterization of the class), the upper end with the clipped ramp and its period-three response, the cone lemmas and the partner pairing, the dissipation theorem with its explicit gain constant, the soundness of the exact checker, and the certificate at $`N=5`$, $`\kappa=107/50`$. The certificate is evaluated by `decide +kernel` on the exact checker, with no compiled code. The intended axiom bound allows only `propext`, `Classical.choice` and `Quot.sound`. The decimal values $`2.14`$ and $`2.14705\ldots`$ of the two ends and their difference $`3/425`$ are arithmetic of the note.

**Shared Lean sources.** Seven modules from the [period-three proof](../kalman-discrete-period-three/) supply the upper bound and the gain bound $`30`$ for $`G_1`$, with changes only to import paths. This project and the [exact-margin project](../g1-stability-and-zames-falb/) share 18 identical Lean files, including the certificate theorem `G1AbsStability.robustlyStable_of_cert9` in `StrictLMI.lean`. The later proof adds the family of certificates that closes the gap.

Cited from the literature and outside the Lean project: the definition of $`k_{AS}`$ with the question of conditions that compute it, and Proposition 1 on periodic solutions (Seiler and Carrasco); the interconnection (1), well-posedness and the uniform notion of robust stability, the plant, the Nyquist value $`2.17`$ and instability for $`\kappa\gt 2.15`$ (Kharitenko and Scherer); the cones $`C_\sigma`$ and the matrices $`L_\sigma`$, $`K_\sigma`$ of (3) and Theorem 2, Theorem 3, which Kharitenko cites from papers of Seiler and of Scherer and Veenman (these papers cited, not read; known through Kharitenko), Lemma 4 (called trivial, with no printed proof), Corollary 1 and condition (9), the bisection table of Example 2 ($`2.0784`$ at $`N=4`$, $`2.1466`$ at $`N=5`$ and $`N=6`$, numerical), the instability value $`2.1471`$ attributed to Seiler and Carrasco, the rational certificates at $`N=4`$, $`\kappa=2`$ (Appendix A) and the terminal-cost test of Remark 5 (Kharitenko). Our reading of the sources: no read source asks for $`k_{AS}`$ of this plant, and Kharitenko's value $`2.1466`$ is the output of a floating-point bisection with his test, stated without proof; cyclic monotonicity itself is not part of the Lean project.

[Theorem 1: 107/50 ≤ κ_abs(G1) ≤ 73/34](lean/G1AbsStability/CertN5/Lower.lean#L305 "G1AbsStability.main") · [Robust stability at κ = 107/50 from the certificate](lean/G1AbsStability/CertN5/Lower.lean#L295 "G1AbsStability.CertN5.robustlyStable_107_50") · [A free oscillation for every κ ≥ 73/34](lean/G1AbsStability/Upper.lean#L48 "G1AbsStability.hasFreeOscillation") · [Robust stability from a strict dissipation certificate with condition (9)](lean/G1AbsStability/StrictLMI.lean#L207 "G1AbsStability.robustlyStable_of_cert9")

[Guide](GUIDE.pdf) · [Research note](g1-absolute-stability-interval.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `G1AbsStability`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
