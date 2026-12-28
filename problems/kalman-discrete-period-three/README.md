# A period-three orbit at the slope 73/34 for a discrete-time Lur'e system

For the second-order plant $`G_1(z)=(1.1z+0.6)/(z^2+1.8z+0.9)`$ studied by [Kharitenko and Scherer](https://arxiv.org/abs/2210.14992), we ask at what slope bound a nonzero period-three orbit first becomes possible. This note of 4 December 2026 gives the exact threshold $`73/34`$. A clipped ramp produces the orbit at the threshold, while a direct argument with successive differences rules out every nonzero solution of period dividing three below it.

For this plant, [Kharitenko, Example 2](https://arxiv.org/abs/2607.23599) reports a numerical bisection value of $`2.1466`$. Kharitenko and Scherer report the Nyquist value $`2.17`$. Heath, Carrasco and de la Sen already gave second-order counterexamples to the discrete-time Kalman conjecture (cited here through their abstract and Seiler and Carrasco). As the note explains, Proposition 1 of [Seiler and Carrasco](https://arxiv.org/abs/2009.02468) at frequency $`2\pi/3`$ also gives $`73/34`$ and a destabilizing nonlinearity for every $`\kappa\ge73/34`$.

**Later result.** The [companion paper](../g1-stability-and-zames-falb/) of 23 December 2026 proves uniform robust stability for exactly the slope bounds $`\kappa\lt73/34`$. For each such bound a single gain works for the whole class. The margin is $`73/34`$, with failure at equality. See [G1AbsExact.Statement](../g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Statement.lean) and [G1AbsExact.main](../g1-stability-and-zames-falb/lean/G1Window/G1AbsExact/Main.lean).

## Result

Signals are indexed by $`t\ge0`$. The plant acts by

```math
x_t+1.8\,x_{t-1}+0.9\,x_{t-2}=1.1\,v_{t-1}+0.6\,v_{t-2}
```

with zero initial values. A nonlinearity $`\varphi:\mathbb R\to\mathbb R`$ is admissible for $`\kappa`$ if $`\varphi(0)=0`$ and $`0\le(\varphi(a)-\varphi(b))/(a-b)\le\kappa`$ for $`a\ne b`$. The loop is $`e_2=G_1e_1+u_2`$, $`e_1=u_1+\varphi(e_2)`$, with positive feedback as in Kharitenko's paper. It is robustly stable for $`\kappa`$ if for every admissible $`\varphi`$ it has exactly one solution for every input and $`\|P_Ne\|\le\gamma\|P_Nu\|+\beta`$ for all $`N`$, with constants depending on $`\varphi`$; $`\kappa_{\rm abs}`$ is the supremum of the $`\kappa>0`$ for which it is robustly stable. A periodic solution (of period dividing three) for $`\varphi`$ is a pair of three-periodic sequences $`x,y`$, not both zero, with $`x_t+1.8x_{t-1}+0.9x_{t-2}=1.1y_{t-1}+0.6y_{t-2}`$ for all $`t`$, indices read modulo three, and $`y=\varphi(x)`$; it is the autonomous loop started from a suitable initial state of $`G_1`$.

**Theorem.** (1) For every $`\kappa\ge73/34`$ the nonlinearity

```math
\varphi^*(x)=\tfrac{73}{34}\,\min\bigl(\max(x-2166,0),\,3774\bigr)
```

is admissible for $`\kappa`$, its loop has exactly one solution for every input, and it is not bounded: the loop has the periodic solution $`x=(2166,-4383,5940)`$, $`y=\varphi^*(x)=(0,0,8103)`$, and the input $`u_1=(-2970,1674,0,0,\dots)`$, $`u_2=0`$ has a nonzero response of period three from $`t=2`$ on, of unbounded energy. (2) If the loop is robustly stable for $`\kappa`$, then $`\kappa<73/34`$; hence $`\kappa_{\rm abs}\le73/34`$. (3) For every real $`\kappa`$, a periodic solution exists for some admissible $`\varphi`$ if and only if $`\kappa\ge73/34`$.

The threshold in (3) is exact: below $`73/34`$ no admissible nonlinearity has a nonzero periodic solution of period dividing three, and from $`73/34`$ on the single function $`\varphi^*`$ has one. The notion of robust stability used here lets the constants depend on $`\varphi`$, so it is weaker than the one of Kharitenko, where the gain is uniform over the class; its failure is therefore the failure of Kharitenko's notion as well. In addition the loop is robustly stable for $`\kappa=1/60`$, and the $`\ell_2`$ gain of $`G_1`$ is at most $`30`$.

The [later uniform-gain theorem](../g1-stability-and-zames-falb/) supplies the matching lower bound on the margin. The period-three obstruction here applies even when each nonlinearity may have its own gain.

## How the proof works

- **Well-posedness.** $`G_1`$ is strictly proper: $`e_2`$ at time $`t`$ depends on $`e_1`$ up to time $`t-1`$, so the recursion determines a unique response for every function $`\varphi`$.
- **The orbit.** The slopes of $`\varphi^*`$ are $`0`$ and $`73/34`$, so it is admissible for every $`\kappa\ge73/34`$. It vanishes at $`2166`$ and $`-4383`$, and $`\varphi^*(5940)=\tfrac{73}{34}\cdot3774=8103`$. The three periodic equations hold, for example $`5940+1.8\cdot(-4383)+0.9\cdot2166=0=1.1\cdot0+0.6\cdot0`$.
- **Unboundedness.** The input $`(-2970,1674)`$ drives the zero state onto the orbit at $`t=2`$: the response is $`e_2=(0,-3267,5940,2166,-4383,\dots)`$ and $`e_1=(-2970,1674,8103,0,0,\dots)`$, periodic from $`t=2`$ on. The input has finite energy while the energy of $`e_1`$ over the first $`3k+2`$ samples is at least $`k\cdot8103^2`$. No bound $`\|P_Ne\|\le\gamma\|P_Nu\|+\beta`$ survives, which gives (2).
- **Increments of a periodic solution.** Put $`a_i=y_i-y_{i+1}`$, so $`a_0+a_1+a_2=0`$. The periodic equation is linear and gives $`x_i-x_{i+1}=(34a_i-59a_{i+1})/73`$. Admissibility in the form $`(\Delta y)^2\le\kappa\,\Delta x\,\Delta y`$ becomes $`(73-34\kappa)a_i^2\le-59\kappa\,a_ia_{i+1}`$ for each $`i`$.
- **The threshold.** Let $`0<\kappa<73/34`$; for $`\kappa<0`$ no $`\varphi`$ is admissible, and for $`\kappa=0`$ the inequality gives $`a_i=0`$. If some $`a_i\ne0`$, then $`a_ia_{i+1}<0`$ for every nonzero $`a_i`$, and a zero increment forces its neighbour to vanish. So all three increments are nonzero and alternate in sign around a cycle of length three, which is impossible. Hence $`y`$ is constant and $`x=\tfrac{17}{37}y`$. Since $`\varphi(0)=0`$, a nonzero constant solution needs $`\kappa\ge37/17>73/34`$.
- **Small slopes.** A quadratic storage function with an exact $`LDL^{\mathsf T}`$ certificate bounds the $`\ell_2`$ gain of $`G_1`$ by $`30`$, and the small-gain argument gives robust stability for $`\kappa=1/60`$.

On the orbit the increments are $`a=(0,-8103,8103)`$, and the formula gives $`x_0-x_1=59\cdot8103/73=6549`$, $`x_1-x_2=-93\cdot8103/73=-10323`$ and $`x_2-x_0=34\cdot8103/73=3774`$. At $`\kappa=73/34`$ the coefficient $`73-34\kappa`$ vanishes, and the pair of orbit points $`(2166,0)`$ and $`(5940,8103)`$ has slope exactly $`8103/3774=73/34`$.

## Formal verification

Lean verifies all three parts of the theorem for every real $`\kappa`$: the admissibility of $`\varphi^*`$, the well-posedness of the loop for every function $`\varphi`$, the periodic solution, the transient input with its response and unbounded energy, the failure of the bound, $`\kappa_{\rm abs}\le73/34`$, and both directions of the threshold. It also verifies the increment formula, the robust stability for $`\kappa=1/60`$ and the $`\ell_2`$ gain bound $`30`$ through the exact storage certificate. A periodic solution is stated in Lean as a pair of functions on the integers modulo three; the companion-state computation of the note is a hand check, and Lean checks the output recursion directly. The [earlier bounds on the margin](../g1-absolute-stability-interval/) and the [exact-margin proof](../g1-stability-and-zames-falb/) both use seven modules from this project, with changes only to import paths. The note argues outside this Lean project that Kharitenko's uniform notion of robust stability implies the one used here. The facts from the literature in the lead (Proposition 1 of Seiler and Carrasco, the Nyquist value reported by Kharitenko and Scherer and Kharitenko's numerical tests) are cited, not formalized, and the order-two counterexamples of Heath, Carrasco and de la Sen are cited, not read; the application of Proposition 1 of Seiler and Carrasco to $`G_1`$ is argued in the note.

[Formal statement](lean/KalmanPeriodThree/Statement.lean#L74 "KalmanPeriodThree.Statement") · [Main theorem with existential witnesses](lean/KalmanPeriodThree/Main.lean#L41 "KalmanPeriodThree.main") · [Exact threshold for period dividing three](lean/KalmanPeriodThree/Main.lean#L27 "KalmanPeriodThree.hasPeriodThree_iff") · [No nonzero solution of period dividing three below 73/34](lean/KalmanPeriodThree/Threshold.lean#L149 "KalmanPeriodThree.period_three_threshold") · [Robust stability at slope 1/60](lean/KalmanPeriodThree/SmallGain.lean#L142 "KalmanPeriodThree.robustlyStable_small")

**Explicit witnesses.** The first clause of `KalmanPeriodThree.Statement` quantifies the nonlinearity, orbit, input and response existentially. The proof of `KalmanPeriodThree.main` supplies the following witnesses.

[Clipped ramp φ*](lean/KalmanPeriodThree/Orbit.lean#L19 "KalmanPeriodThree.phiStar") · [Slope restriction](lean/KalmanPeriodThree/Orbit.lean#L31 "KalmanPeriodThree.slopeRestricted_phiStar") · [Orbit x = (2166, −4383, 5940)](lean/KalmanPeriodThree/Orbit.lean#L46 "KalmanPeriodThree.orbitX_vals") · [Orbit y = (0, 0, 8103)](lean/KalmanPeriodThree/Orbit.lean#L51 "KalmanPeriodThree.orbitY_vals") · [Plant recursion modulo three](lean/KalmanPeriodThree/Orbit.lean#L56 "KalmanPeriodThree.orbit_periodic") · [Feedback y = φ*(x)](lean/KalmanPeriodThree/Orbit.lean#L64 "KalmanPeriodThree.orbit_phi")

[Input (−2970, 1674, 0, …)](lean/KalmanPeriodThree/Orbit.lean#L79 "KalmanPeriodThree.inputStar") · [Loop equations](lean/KalmanPeriodThree/Orbit.lean#L94 "KalmanPeriodThree.resp_loop") · [Periodicity from time two](lean/KalmanPeriodThree/Orbit.lean#L127 "KalmanPeriodThree.resp_periodic") · [Unbounded response energy](lean/KalmanPeriodThree/Orbit.lean#L167 "KalmanPeriodThree.resp_unbounded") · [Failure of boundedness for the clipped ramp](lean/KalmanPeriodThree/Orbit.lean#L174 "KalmanPeriodThree.not_bounded_phiStar")

[Guide](GUIDE.pdf) · [Research note](kalman-discrete-period-three.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `KalmanPeriodThree`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
