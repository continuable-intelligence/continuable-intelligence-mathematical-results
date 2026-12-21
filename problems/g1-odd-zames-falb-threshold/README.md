# Odd Zames-Falb multipliers are exact for the plant G1 of Kharitenko and Scherer: robust stability over odd slope-restricted nonlinearities holds exactly for slope bounds below 37/17

We prove, in a precise form that we state, that for every slope bound $`\kappa\gt 0`$ the loop of the discrete-time plant $`G_1(z)=(1.1z+0.6)/(z^2+1.8z+0.9)`$ of Kharitenko and Scherer with odd nonlinearities whose slope lies in $`[0,\kappa]`$ is robustly stable, with one gain for all of them, if and only if $`\kappa\lt 37/17`$, and if and only if the odd O'Shea–Zames–Falb test holds. The plant, the interconnection and the uniform notion of robust stability are those of [Kharitenko and Scherer, Sections 2.1, 2.2 and 4](https://arxiv.org/abs/2210.14992v1); the multipliers are the class $`\mathcal M_{\mathrm{odd}}`$ of [Zhang, Carrasco and Heath, Definition 4](https://arxiv.org/abs/2008.11975v2), used after the loop transform $`G\mapsto G-1/\kappa`$ of [Kharitenko, Section 2.2](https://arxiv.org/abs/2607.23599v1). Our note on the same plant at slope bound $`2`$ asks whether, for every stable plant, uniform robust stability over the odd monotone nonlinearities is equivalent to the existence of an odd multiplier. The statement here is its instance at $`G_1`$, for every slope bound, in both directions and with the value of the common threshold; it says nothing about other plants.

## Result

Signals are real sequences $`f_0,f_1,f_2,\dots`$. The plant acts by $`x=G_1v`$ if $`x_0=0`$, $`x_1=1.1v_0`$ and

```math
x_{t+2}+1.8\,x_{t+1}+0.9\,x_t=1.1\,v_{t+1}+0.6\,v_t\qquad(t\ge0).
```

For $`\kappa\in\mathbb R`$ the class $`\mathcal S_\kappa`$ consists of the $`\varphi:\mathbb R\to\mathbb R`$ with $`\varphi(0)=0`$ and $`0\le\varphi(b)-\varphi(a)\le\kappa(b-a)`$ for all $`a\lt b`$; $`\varphi`$ is odd if $`\varphi(-x)=-\varphi(x)`$. The loop of $`\varphi`$ with input $`u=(u_1,u_2)`$ and response $`e=(e_1,e_2)`$ is the interconnection (1) of Kharitenko and Scherer in positive feedback,

```math
e_2-u_2=G_1e_1,\qquad e_1=u_1+\varphi(e_2)\quad\text{pointwise in time.}
```

Write $`\|P_N(f,g)\|=\bigl(\sum_{t=0}^N(f_t^2+g_t^2)\bigr)^{1/2}`$. The loop is total if every input has a response, and causal if two solutions whose inputs agree up to time $`N`$ can be matched up to time $`N`$ by a response to the second input. Odd robust stability $`\mathrm{RS}^{\mathrm{odd}}(\kappa)`$ holds if the loop of every odd $`\varphi\in\mathcal S_\kappa`$ is total and causal and

```math
\exists\gamma\ \ \forall\ \text{odd }\varphi\in\mathcal S_\kappa\ \ \exists\beta\ \ \forall\ \text{solutions }(u,e)\ \ \forall N:\qquad \|P_Ne\|\le\gamma\,\|P_Nu\|+\beta ,
```

one gain $`\gamma`$ for all odd members, the offset $`\beta`$ depending on the member; $`\mathrm{RS}(\kappa)`$ is the same over all of $`\mathcal S_\kappa`$. The class $`\mathcal M_{\mathrm{odd}}`$ consists of the real sequences $`(h_j)_{j\in\mathbb Z}`$ with $`h_0=0`$ and $`\sum_j|h_j|\le1`$, with $`M(e^{i\omega})=1-\sum_jh_je^{-i\omega j}`$, and the odd test $`\mathrm T(G,\kappa)`$ asks for one $`h\in\mathcal M_{\mathrm{odd}}`$ with

```math
\mathop{\mathrm{Re}}\nolimits \Bigl\{M(e^{i\omega})\Bigl(G(e^{i\omega})-\frac1\kappa\Bigr)\Bigr\}\lt 0\qquad\text{for every }\omega\in[0,2\pi].
```

**Theorem.** For every $`\kappa\gt 0`$,

```math
\mathrm{RS}^{\mathrm{odd}}(\kappa)\iff\kappa\lt\frac{37}{17}\iff\mathrm T(G_1,\kappa).
```

So at $`G_1`$ the odd multiplier test is necessary and sufficient for uniform robust stability over the odd slope-restricted nonlinearities, at every slope bound. The threshold is $`37/17=1/G_1(1)=2.1764\ldots`$, the slope at which the odd linear member $`\varphi(x)=\kappa x`$ puts a closed-loop pole at $`z=1`$.

The hypothesis $`\kappa\gt 0`$ is used: at $`\kappa=-1`$ and at $`\kappa=0`$ (with $`1/0`$ read as $`0`$) odd robust stability holds and $`\kappa\lt 37/17`$, while the test fails. The definitions are not vacuous: every linear $`\varphi(x)=cx`$ with $`0\le c\le\kappa`$ and the saturation $`\kappa\max(-1,\min(1,x))`$ are odd members of $`\mathcal S_\kappa`$, every loop is total and causal, the zero multiplier lies in $`\mathcal M_{\mathrm{odd}}`$, and the zero plant passes the test at $`\kappa=2`$ and fails it at $`\kappa=-2`$.

**Comparison.** With $`\kappa_{\rm abs}^{\rm odd}(G_1)=\sup\{\kappa\gt 0:\mathrm{RS}^{\mathrm{odd}}(\kappa)\}`$ and $`\kappa_{\rm abs}(G_1)=\sup\{\kappa\gt 0:\mathrm{RS}(\kappa)\}`$,

```math
\kappa_{\rm abs}^{\rm odd}(G_1)=\frac{37}{17}\gt \frac{73}{34}\ge\kappa_{\rm abs}(G_1),
```

and for every $`73/34\le\kappa\lt 37/17`$ odd robust stability holds while robust stability over the whole class fails. The bound $`\kappa_{\rm abs}(G_1)\le73/34`$ comes from a nonlinearity of the class with a period-three oscillation. Call the loop of the linear member $`\varphi(x)=cx`$ stable if it is total and causal and some $`\gamma,\beta`$ bound it as above; it is stable for every $`0\le c\lt 37/17`$ and for no $`c\ge37/17`$, so the threshold of the linear members equals $`\kappa_{\rm abs}^{\rm odd}(G_1)`$. For odd nonlinearities at this second-order plant the odd threshold is the threshold of the linear loops, the pattern of the Kalman conjecture in the sense of stability above. For odd nonlinearities in discrete time, Seiler and Carrasco take in negative feedback $`G(z)=z/(z^2-1.8z+0.81)`$, whose loop with a linear gain $`k`$ is stable for $`0\le k\lt 3.61`$, apply their Proposition 2 (whose proof is omitted there) over many pairs $`(\alpha,\beta)`$, find the minimum at $`\alpha=1`$, $`\beta=3`$, and state periodic behaviour for all $`k\ge1.3575410`$ [Seiler and Carrasco, Section VII-C](https://arxiv.org/abs/2009.02468v1). Kharitenko and Scherer give the Nyquist value of $`G_1`$ as $`2.17`$; the threshold of the linear loops is exactly $`37/17`$.

At $`G_1`$ the odd class certifies where the class of doubly hyperdominant multipliers does not: by our note on slope bound $`2`$, no multiplier of that class certifies $`G_1`$ at $`\kappa=2`$, while the single one-tap multiplier $`1+a^*e^{-i\omega}`$ of $`\mathcal M_{\mathrm{odd}}`$, with $`h_1=-a^*\lt 0`$, certifies it at every $`0\lt\kappa\lt 37/17`$.

The question for plants of order two is whether $`\mathrm{RS}^{\mathrm{odd}}_G(\kappa)\iff\mathrm T(G,\kappa)`$ for every stable $`G=(b_1z+b_0)/(z^2+a_1z+a_0)`$ and every $`\kappa\gt 0`$. A counterexample is a pair with $`\mathrm{RS}^{\mathrm{odd}}_G(\kappa)`$ and not $`\mathrm T(G,\kappa)`$. Zhang, Carrasco and Heath report for the plant $`G_6(z)=(-0.08658z+0.007162)/(z^2+1.415z+0.5523)`$ in negative feedback the Nyquist value $`37.36307`$ and, for odd nonlinearities, the numerical bounds $`22.686904`$ and $`22.73067`$ on the odd multiplier threshold (Tables I, II, IV); in the loop here the plant is $`-G_6`$, and the question at it is whether $`\mathrm{RS}^{\mathrm{odd}}_{-G_6}(23)`$ holds while $`\mathrm T(-G_6,23)`$ fails, or $`\mathrm{RS}^{\mathrm{odd}}_{-G_6}(23)`$ fails.

## How the proof works

- **The test fails at and above the threshold.** For $`h\in\mathcal M_{\mathrm{odd}}`$, $`M(1)=1-\sum_jh_j\ge0`$. At $`\omega=0`$ the test asks $`M(1)\,(G_1(1)-\frac1\kappa)\lt 0`$, and $`G_1(1)=\frac{1.7}{3.7}=\frac{17}{37}`$, so both factors are nonnegative for $`\kappa\ge37/17`$.
- **One tap passes below the threshold.** Take $`M=1+ae^{-i\omega}`$, that is $`h=-a\delta_1`$, in $`\mathcal M_{\mathrm{odd}}`$ for $`|a|\le1`$. With $`c=\cos\omega`$, $`D(z)=z^2+1.8z+0.9`$, $`|D|^2=3.6c^2+6.84c+3.25\gt 0`$, $`N(z)=1.1z+0.6`$ and $`\frac1\kappa=\frac{17}{37}+d`$, modulo $`\sin^2\omega+\cos^2\omega=1`$,

```math
\mathop{\mathrm{Re}}\nolimits \bigl\{M\,(N-D/\kappa)\,\overline D\bigr\}=-\Bigl(\frac{(1-c)\,R_a(c)}{3700}+d\,(1+ac)\,|D|^2\Bigr),\qquad R_a(c)=2760ac^2+(7264a-1680)c+(4403a-1579).
```

  The discriminant of $`R_a`$ is $`4156576a^2-6974880a+2822400`$, negative at its minimiser $`a^*=217965/259786=0.8390\ldots`$, so $`R_a\ge0`$ there; for $`0\lt\kappa\lt 37/17`$ we have $`d\gt 0`$ and $`1+a^*c\gt 0`$, and the real part of $`M(G_1-\frac1\kappa)`$ is negative at every frequency.
- **The linear member breaks stability at and above the threshold.** For $`\kappa\ge37/17`$, $`\varphi(x)=\kappa x`$, $`u_1=0`$ and $`u_2`$ a single sample $`1`$ at time $`1`$, the response is $`e_2=f`$, $`e_1=\kappa f`$ with $`f_0=0`$, $`f_1=1`$, $`f_2=1.1\kappa`$, $`f_3=\kappa(1.21\kappa-1.38)`$ and $`f_{n+4}=(1.1\kappa-1.8)f_{n+3}+(0.6\kappa-0.9)f_{n+2}`$. Both coefficients are nonnegative with sum $`1.7\kappa-2.7\ge1`$, so $`f_t\ge1`$ for $`t\ge2`$: the response energy grows without bound while the input energy is $`1`$.
- **An odd window inequality.** Let $`\varphi\in\mathcal S_\kappa`$ be odd, $`\kappa\gt 0`$, $`X(v)=v-\varphi(v)/\kappa`$, $`h`$ real with $`\sum_j|h_j|\le1`$ and $`W\subset\mathbb Z`$ finite. Then for every $`v`$

```math
\sum_{t\in W}\varphi(v_t)\Bigl(X(v_t)-\sum_{s\in W}h_{t-s}X(v_s)\Bigr)\ge0 .
```

  With the even potential $`F(v)=\int_0^v\varphi`$ and $`P=F-\varphi^2/(2\kappa)`$, the slope bounds give $`|\varphi(p)X(r)|\le P(r)+\bigl(\varphi(p)X(p)-P(p)\bigr)`$ and $`0\le P(p)\le\varphi(p)X(p)`$; summing these pair bounds against the Toeplitz kernel $`h_{t-s}`$, whose rows and columns have absolute sums at most $`1`$, gives the inequality. The pair bound is applied at $`r`$ and at $`-r`$, where $`F`$ is even because $`\varphi`$ is odd; this is what admits $`h_j`$ of both signs.
- **An exact dissipation certificate.** For the one-tap multiplier at $`a^*`$ an explicit rational quadratic storage, a sum of three squares with positive weights in the plant state, satisfies a step identity: storage at the next step minus storage now, plus the supply rate of the multiplier at $`\frac1\kappa=\frac{17}{37}`$, is minus a sum of three squares with positive weights. Summed along a solution and joined with the window inequality, it gives $`c^2E_n(y)\le4E_n(d)`$ for $`y=\varphi(e_2)`$ and $`d=G_1u_1+u_2`$, with $`c=(\frac1\kappa-\frac{17}{37})(1-a^*)\gt 0`$ and $`E_n(f)=\sum_{t\lt n}f_t^2`$.
- **The gain.** With $`E_n(G_1v)\le900E_n(v)`$, every input and response of the loop of every odd $`\varphi\in\mathcal S_\kappa`$, $`0\lt\kappa\lt 37/17`$, satisfies

```math
E_n(e_1)+E_n(e_2)\le\gamma^2\bigl(E_n(u_1)+E_n(u_2)\bigr),\qquad \gamma^2=2+1800\Bigl(2+\frac{7208}{c^2}\Bigr),
```

  so odd robust stability holds with gain $`\gamma`$ and offset $`0`$.

The entries of the storage were found by a floating-point search, three rounded to denominator $`1000`$ and three determined exactly from the condition at constant state, and the choice of a one-tap multiplier came from a floating-point linear program over finite multipliers. Neither computation is part of the proof: the Lean kernel checks both identities.

## Formal verification

Lean proves the theorem for every $`\kappa\gt 0`$ and every numbered statement of the accompanying note: the witnesses of both sides and the cases $`\kappa=-1`$ and $`\kappa=0`$, the test at $`\omega=0`$ with $`G_1(1)=17/37`$, the one-tap identity and the discriminant, the threshold of the test, the linear member at $`\kappa\ge37/17`$, the odd window inequality for every real $`h`$ with $`\sum_j|h_j|\le1`$, the rational storage and its step identity, robust stability with the explicit gain, the comparison $`\kappa_{\rm abs}^{\rm odd}(G_1)=37/17\gt 73/34\ge\kappa_{\rm abs}(G_1)`$, and the threshold of the linear members. The identities are checked by `ring` and `linear_combination`; `decide` enters only the copied modules of the period-three orbit, on fixed facts of $`\mathbb Z/3`$ and of numerals, and the axioms are `propext`, `Classical.choice` and `Quot.sound`. The definitions of $`G_1`$ and of $`\mathcal M_{\mathrm{odd}}`$ are byte-identical copies of definition modules of the published package zames-falb-discrete-no-multiplier. The loop, the class $`\mathcal S_\kappa`$, robust stability, the gain bound $`E_n(G_1v)\le900E_n(v)`$ and the bound $`\kappa_{\rm abs}(G_1)\le73/34`$ are byte-identical copies from the published package g1-absolute-stability-interval.

Cited from the literature and outside the Lean project: from Kharitenko and Scherer, boundedness of a relation (Section 2.1), the interconnection (1), well-posedness and the uniform notion of robust stability (Section 2.2), the plant $`G_1`$ and the Nyquist value $`2.17`$ (Section 4); from Zhang, Carrasco and Heath, the class $`\mathcal M_{\mathrm{odd}}`$ (Definition 4) with Remark 4, the odd test after the loop transformation (Corollary 6, (64), with its dual exclusion (63)), the Nyquist value (Definition 7), the Kalman conjecture (Conjecture 1) with the chain of thresholds on p. 11, and the plant $`G_6`$ with its numerical bounds (Tables I, II, IV); from Kharitenko, the loop transform (Section 2.2), Corollary 1 with condition (9) and Example 2; from Wang, Carrasco and Heath, Theorem II.8 (p. 3) on discrete-time Zames–Falb multipliers for odd nonlinearities, which they credit to earlier work and which the proof here does not use; and from Su, Seiler, Carrasco and Khong, the term "uniformly robustly stable" (Definition 3), whose bound has no offset and is distinguished from the notion proved here; and from Seiler and Carrasco, the plant $`z/(z^2-1.8z+0.81)`$ with its linear range $`0\le k\lt 3.61`$, Proposition 2 and the value $`1.3575410`$ for odd nonlinearities (Section VII-C). Reading of the source: the question of equivalence for odd nonlinearities is the one posed in our note on the same plant at slope bound $`2`$.

[For every positive slope bound: odd robust stability iff the bound is below 37/17 iff the odd test holds](lean/G1OddZamesFalb/Main.lean#L27 "G1OddZamesFalb.main") · [The odd test holds for G1 exactly at the positive slope bounds below 37/17](lean/G1OddZamesFalb/Test/OneTap.lean#L137 "G1OddZamesFalb.oddOZFTest_threshold") · [Robust stability over the odd members with an explicit gain below 37/17](lean/G1OddZamesFalb/Stability/Lower.lean#L292 "G1OddZamesFalb.oddRobustlyStable") · [The odd window inequality for slope-restricted odd nonlinearities](lean/G1OddZamesFalb/Stability/Rearrangement.lean#L319 "G1OddZamesFalb.odd_zames_falb_window_slope")

[Guide](GUIDE.pdf) · [Research note](g1-odd-zames-falb-threshold.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `G1OddZamesFalb`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
