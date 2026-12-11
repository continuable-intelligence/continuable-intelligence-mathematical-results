# One quadratic form against m quadratic pieces for switched linear systems

We determine, in a precise form stated by us, the exact price of replacing a Lyapunov function that is a maximum of $`m`$ positive definite quadratic forms by a single quadratic form, for continuous-time switched linear systems in $`\mathbb R^n`$ with arbitrary switching: the least factor is $`\min(m,n)`$, and the least time span over which some quadratic form never increases is $`\log\min(m,n)/(2a)`$. Both values are already attained by systems of two matrices. The problem comes from a list of open problems drawn from the research literature; the statements are formulated by us, and no source we read asks them. Maxima of $`m`$ quadratic forms as Lyapunov functions are taken from Ahmadi and Jungers. [Related setting: maxima of quadratic forms as Lyapunov functions](https://arxiv.org/abs/1504.03761v1)

## Result

Let $`A_1,\dots,A_N`$ be real $`n\times n`$ matrices. A transition of duration $`t`$ is a product of finitely many matrices $`e^{sA_i}`$, $`s\ge0`$, whose durations add up to $`t`$. Write $`P(x)=x^{\mathsf T}Px`$. The system has an $`m`$-piece certificate of rate $`a`$ if there are positive definite $`Q_1,\dots,Q_m`$ such that $`V=\max_iQ_i(\cdot)`$ satisfies

```math
V(\Phi x)\le e^{-2at}V(x)\qquad\text{for all transitions }\Phi\text{ of duration }t\text{ and all }x .
```

It has a quadratic certificate of rate $`a`$ with the factor $`\kappa`$ if some positive definite $`P`$ satisfies $`P(\Phi x)\le\kappa e^{-2at}P(x)`$ for all these $`\Phi`$, $`t`$ and $`x`$; with $`\kappa=1`$ and $`a\gt 0`$ this is a common quadratic Lyapunov function.

**Theorem 1.** Let $`n,m\ge1`$, $`N\ge2`$ and $`a\in\mathbb R`$. The least $`\kappa`$ such that every system of $`N`$ matrices with an $`m`$-piece certificate of rate $`a`$ has a quadratic certificate of rate $`a`$ with the factor $`\kappa`$ is $`\min(m,n)`$.

**Theorem 2.** Let $`n,m\ge1`$, $`N\ge2`$ and $`a\gt 0`$. The least $`\tau\ge0`$ such that every such system has a positive definite $`P`$ with $`P(\Phi x)\le P(x)`$ for all $`x`$ and all transitions of duration at least $`\tau`$ is $`\log\min(m,n)/(2a)`$.

**Theorem 3.** Let $`n\ge1`$, $`N\ge2`$ and $`a\in\mathbb R`$. If instead the transitions only satisfy $`\|\Phi x\|\le Ce^{-at}\|x\|`$ for some $`C`$, the least factor is $`n`$.

For two matrices in $`\mathbb R^3`$ the least factor is $`2`$ for two pieces and $`3`$ for every number $`m\ge3`$ of pieces. "Least" means that the factor is enough for every system of the class and that no smaller factor is. The number $`N\ge2`$ of matrices plays no role. Theorem 2 compares the form over time spans of length at least $`\tau`$; it is not a dwell-time condition on the switching, which stays arbitrary.

## How the proof works

- **Upper bound $`m`$.** The sum $`P=Q_1+\dots+Q_m`$ satisfies $`P(\Phi x)\le mV(\Phi x)\le me^{-2at}V(x)\le me^{-2at}P(x)`$.
- **Upper bound $`n`$.** Take the closed convex hull $`K`$ of all matrices $`e^{2at}\Phi^{\mathsf T}\Phi`$ and its element $`q`$ of largest determinant. Every transition maps $`K`$ into itself. Comparing determinants along the segment from $`q`$ to any $`P\in K`$ gives $`P\le n\,q`$, so $`q`$ is a certificate with the factor $`n`$. This is John's theorem applied to an invariant norm.
- **A chain of projections.** For $`k=\min(m,n)`$, operators $`T_j^{\pm}`$, $`j\lt k`$, overwrite the coordinates up to $`j`$: $`T_j^+`$ by $`x_j`$, and $`T_j^-`$ by $`\pm x_0`$ with alternating signs. Systems of $`N\ge2`$ matrices built from them have an $`m`$-piece certificate of rate $`a`$ with pieces $`x_{\min(i,k-1)}^2+\sum_{l\ge k}x_l^2+e|x|^2`$. As a parameter grows, their transitions of any prescribed duration $`\tau\gt 0`$ approach $`e^{-a\tau}`$ times every product of the $`T_j^{\pm}`$ that contains $`T_{k-1}^+`$.
- **The lower bound.** Products of the $`T_j^{\pm}`$ send each unit vector $`e_i`$, $`i\lt k`$, to every sign vector $`\pm(v_0,\dots,v_{k-1})`$. Given $`P`$, let $`S=\sum_{l\lt k}P(e_l)`$. Some $`e_i`$ has $`P(e_i)\le S/k`$, and by the parallelogram law some sign vector has $`P(v)\ge S`$. A transition close to $`e_i\mapsto e^{-a\tau}v`$ then forces $`\kappa\ge k`$, and for Theorem 2 it forces $`\tau\ge\log k/(2a)`$.

For $`k=2`$, with $`P`$ the identity: $`P(e_0)=P(e_1)=1`$, $`S=2`$, and $`v=(1,1)`$ has $`P(v)=2`$. The product $`T_1^+T_1^-`$ sends $`e_0`$ to $`(-1,-1)`$, so its approximating transitions of duration $`t`$ have $`P(\Phi e_0)`$ close to $`2e^{-2at}P(e_0)`$, and the factor $`2`$ cannot be lowered.

## Formal verification

Lean proves Theorems 1–3 with "least" stated as the least element of the set of admissible factors or time spans, the corollary for $`\mathbb R^3`$, and all lemmas, for every $`N\ge2`$. Transitions are defined inductively as products of matrix exponentials. The remark of the note on the literature is not part of the formal proof. In discrete time the factor $`\min\{M,n\}`$ in terms of the number $`M`$ of matrices appears in Parrilo and Jadbabaie, and Gurvits and Samorodnitsky determine the discrete-time factor in terms of the number of matrices; there no pieces occur. A search dated 24 November 2026 did not find the dependence on $`m`$, Theorem 2, or the sufficiency of two matrices in dimension at least three.

[Least factor min(m, n)](lean/SwitchedLyapunovRatio/Main.lean#L214 "SwitchedLyapunovRatio.ratio_main") · [Least time span log min(m, n)/(2a)](lean/SwitchedLyapunovRatio/Main.lean#L225 "SwitchedLyapunovRatio.dwell_main") · [Least factor n for exponential bounds](lean/SwitchedLyapunovRatio/Main.lean#L256 "SwitchedLyapunovRatio.stable_main") · [Dimension three](lean/SwitchedLyapunovRatio/Sanity.lean#L111 "SwitchedLyapunovRatio.ratio_dim_three")

[Guide](GUIDE.pdf) · [Research note](switched-lyapunov-ratio.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SwitchedLyapunovRatio`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
