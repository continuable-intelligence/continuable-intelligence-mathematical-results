# Quadratic pieces against fewer quadratic pieces for switched linear systems

We determine, in a precise form stated by us, how much is lost when a Lyapunov function that is a maximum of $`m\le n`$ positive definite quadratic forms is replaced by a maximum of $`m'`$ forms, for continuous-time switched linear systems in $`\mathbb R^n`$ with arbitrary switching: the least factor is $`\lceil m/m'\rceil`$, and the least time span over which some maximum of $`m'`$ forms never increases is $`\log\lceil m/m'\rceil/(2a)`$. Both values are already attained by systems of two matrices, and for $`m'=1`$ they are the values of our companion result on a single quadratic form. The problem comes from a list of open problems drawn from the research literature; the statements are formulated by us, and no source we read asks them. [Related setting: maxima of quadratic forms as Lyapunov functions](https://arxiv.org/abs/1504.03761v1)

## Result

Let $`A_1,\dots,A_N`$ be real $`n\times n`$ matrices; a transition of duration $`t`$ is a product of finitely many $`e^{sA_i}`$, $`s\ge0`$, with durations adding up to $`t`$. Write $`Q(x)=x^{\mathsf T}Qx`$. The system has an $`m`$-piece certificate of rate $`a`$ with the factor $`\kappa`$ if there are positive definite $`Q_1,\dots,Q_m`$ such that $`V=\max_iQ_i(\cdot)`$ satisfies

```math
V(\Phi x)\le\kappa e^{-2at}V(x)\qquad\text{for all transitions }\Phi\text{ of duration }t\text{ and all }x ;
```

without a factor, $`\kappa=1`$.

**Theorem 1.** Let $`1\le m\le n`$, $`m'\ge1`$, $`N\ge2`$ and $`a\in\mathbb R`$. The least $`\kappa`$ such that every system of $`N`$ matrices in $`\mathbb R^n`$ with an $`m`$-piece certificate of rate $`a`$ has an $`m'`$-piece certificate of rate $`a`$ with the factor $`\kappa`$ is $`\lceil m/m'\rceil`$.

**Theorem 2.** Under the same assumptions with $`a\gt 0`$, the least $`\tau\ge0`$ such that for every such system some maximum $`V'`$ of $`m'`$ positive definite forms satisfies $`V'(\Phi x)\le V'(x)`$ for all $`x`$ and all transitions of duration at least $`\tau`$ is $`\log\lceil m/m'\rceil/(2a)`$.

**Theorem 3.** For all $`n,m,m'\ge1`$, every such system has $`m'`$-piece certificates with the factors $`\lceil m/m'\rceil`$ and $`n`$, and no factor below $`\lceil\min(m,n)/m'\rceil`$ works for all systems.

In $`\mathbb R^3`$, for two matrices, the least factor between three pieces and two pieces is $`2`$. If $`m'\ge m`$ the values are $`1`$ and $`0`$. Theorem 2 is not about dwell times of the switching, which stays arbitrary; $`\tau`$ is the length of the time span over which the function is compared.

## How the proof works

- **Grouping.** Split the $`m`$ pieces into $`m'`$ groups of at most $`q=\lceil m/m'\rceil`$ and let $`P_j`$ be the sum of the $`j`$th group. Then $`V\le V'=\max_jP_j\le qV`$, so $`V'(\Phi x)\le qV(\Phi x)\le qe^{-2at}V(x)\le qe^{-2at}V'(x)`$. A single quadratic form gives the factor $`n`$ in every case.
- **Test systems.** The two-matrix systems of the companion result have an $`m`$-piece certificate, and their transitions of a prescribed duration $`t`$ carry every unit vector $`e_i`$, $`i\le k=\min(m,n)`$, close to $`\pm e^{-at}`$ times every sign vector in the first $`k`$ coordinates.
- **Pigeonhole.** Given $`V'=\max_jP_j`$ with $`m'`$ forms, let $`e_i`$ minimise $`V'(e_i)=C`$. Each $`e_l`$, $`l\le k`$, attains $`V'(e_l)\ge C`$ at some form $`P_{j(l)}`$. Since $`m'(q-1)\lt k`$, some form is chosen at least $`q`$ times, so $`S=\sum_{l\le k}P_j(e_l)\ge qC`$.
- **Parallelogram law.** Choosing signs one after the other gives $`w=\sum_{l\le k}v_le_l`$ with $`P_j(w)\ge S`$. A transition close to $`e_i\mapsto\pm e^{-at}w`$ gives $`V'(\Phi e_i)\ge P_j(\Phi e_i)\approx e^{-2at}S\ge qe^{-2at}V'(e_i)`$. So no factor below $`q`$ works, and no time span below $`\log q/(2a)`$.

In $`\mathbb R^3`$ with $`m=3`$, $`m'=2`$, grouping the pieces near $`x_0^2,x_1^2,x_2^2`$ as $`\{x_0^2+x_1^2\},\{x_2^2\}`$ gives $`V'`$ with $`V'(e_i)=1`$ for all $`i`$. The form $`x_0^2+x_1^2`$ is chosen twice, $`S=2`$, and $`w=(1,1,1)`$ has $`V'(w)=2`$. So on the test systems this $`V'`$ needs the factor $`2=\lceil3/2\rceil`$, which the grouping attains.

## Formal verification

Lean proves Theorems 1–3, the corollary for $`\mathbb R^3`$ and the three lemmas, with "least" stated as the least element of the set of admissible factors or time spans, and with the ceiling taken in the natural numbers. The definitions, the test systems and the single-form bounds are copied from the Lean project of the companion result. The remark of the note on the literature is not part of the formal proof. In discrete time Ahmadi, Jungers, Parrilo and Roozbehani relate the number of pieces of a maximum of quadratic forms to the accuracy of a bound on the joint spectral radius. A search dated 24 November 2026 did not find a factor between $`m`$ and $`m'`$ pieces stated.

[Least factor between m and m′ pieces](lean/SwitchedLyapunovPieces/Pieces.lean#L125 "SwitchedLyapunovPieces.pieces_main") · [Least time span](lean/SwitchedLyapunovPieces/Pieces.lean#L133 "SwitchedLyapunovPieces.pieces_span_main") · [Bounds in every dimension](lean/SwitchedLyapunovPieces/Pieces.lean#L108 "SwitchedLyapunovPieces.pieces_bounds") · [Three pieces against two in dimension three](lean/SwitchedLyapunovPieces/SanityMore.lean#L46 "SwitchedLyapunovPieces.pieces_three_two")

[Guide](GUIDE.pdf) · [Research note](switched-lyapunov-pieces.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SwitchedLyapunovPieces`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
