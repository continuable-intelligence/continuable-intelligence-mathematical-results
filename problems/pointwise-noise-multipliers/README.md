# Multipliers for data-driven stabilization under pointwise bounded noise: the scalar state

We prove, in a precise form stated by us, when the linear matrix inequality with one multiplier per sample is exact for data-driven quadratic stabilization under noise bounded at every time step, for a scalar state and any number $`m`$ of inputs. It is necessary and sufficient when the data columns $`(x(t),u(t))`$ are linearly independent, and explicit data with two samples, and with $`m+2`$ samples and a data matrix of full row rank, show that independence cannot be dropped. The problem comes from a list of open problems drawn from the research literature. Huang, Camlibel and van Waarde write about this noise model that "as of yet, there are no tractable necessary and sufficient conditions for data-driven analysis and control available"; we found no source that asks for which data the multipliers are necessary. [Source of the quoted sentence, Section I](https://arxiv.org/abs/2606.28557)

## Result

Let $`x(0),\dots,x(T)\in\mathbb R`$ and $`u(0),\dots,u(T-1)\in\mathbb R^m`$ be measured. A system $`(A,B)`$, $`A\in\mathbb R`$, $`B\in\mathbb R^{1\times m}`$, is compatible with the data if $`x(t+1)=Ax(t)+Bu(t)+w(t)`$ for all $`t\lt T`$ with noise satisfying $`w(t)^2\le\varepsilon`$. The data are informative for quadratic stabilization if one $`P\gt 0`$ and one $`K\in\mathbb R^m`$ give $`P-(A+BK)P(A+BK)\gt 0`$ for all compatible $`(A,B)`$. The sufficient condition of Huang, Camlibel and van Waarde (their Proposition 1(i)) asks for $`P\gt 0`$, $`K`$, multipliers $`\alpha_0,\dots,\alpha_{T-1}\ge0`$ and $`\beta\gt 0`$ with

```math
\begin{pmatrix}P&0&0\\0&-P&-PK^{\mathsf T}\\0&-KP&-KPK^{\mathsf T}\end{pmatrix}
-\sum_{t\lt T}\alpha_t\begin{pmatrix}1&x(t+1)\\0&-x(t)\\0&-u(t)\end{pmatrix}
\begin{pmatrix}\varepsilon&0\\0&-1\end{pmatrix}\begin{pmatrix}1&x(t+1)\\0&-x(t)\\0&-u(t)\end{pmatrix}^{\mathsf T}
\succeq\begin{pmatrix}\beta&0\\0&0\end{pmatrix}.
```

**Theorem 1.** Let the state be scalar, $`m\ge0`$, $`T\ge0`$, $`\varepsilon\ge0`$. If the vectors $`(x(t),u(t))\in\mathbb R^{1+m}`$, $`t\lt T`$, are linearly independent, the data are informative for quadratic stabilization if and only if the inequality is feasible. For $`T=1`$ the equivalence holds for all data with a compatible system.

**Theorem 2.** Let $`m\ge0`$ and $`1\le\varepsilon\lt \tfrac{25}{16}`$. The following data have compatible systems and are informative, but the inequality is not feasible: (a) $`T=2`$, $`x=(1,-\tfrac12,-\tfrac34)`$, $`u=(0,0)`$; (b) $`T=m+2`$, $`x(t)=(-\tfrac14)^{m-t}`$ for $`t\le m`$, $`x(m+1)=-\tfrac12`$, $`x(m+2)=-\tfrac34`$, $`u(t)=e_t`$ for $`t\lt m`$ and $`u(m)=u(m+1)=0`$. The data matrix in (b) has full row rank $`m+1`$.

Independent columns force $`T\le m+1`$, and full row rank with $`T=m+1`$ forces independence. So among data of full row rank and $`\varepsilon\ge0`$ the two properties agree for $`T=m+1`$ samples and can differ for $`T=m+2`$; among data with a compatible system they agree for $`T=1`$ and can differ for $`T=2`$.

## How the proof works

- **The quadratic form.** The inequality holds exactly when $`\beta a^2+\sum_t\alpha_t(\varepsilon a^2-r_t^2)\le Pa^2-P(b+K^{\mathsf T}c)^2`$ for all $`(a,b,c)`$, with $`r_t=x(t+1)a-x(t)b-u(t)^{\mathsf T}c`$. For a compatible system $`r_t(1,A,B)=w(t)`$, which gives sufficiency.
- **Independent columns.** Every noise sequence then comes from a compatible system. So a stabilizing gain must have $`(1,K)=\sum_ta_t(x(t),u(t))`$, and the worst noise gives $`|A+BK|=|\sum_ta_tx(t+1)|+\sqrt\varepsilon\sum_t|a_t|\lt 1`$.
- **Multipliers from coefficients.** Write $`b+K^{\mathsf T}c=ya-\sum_ta_tr_t`$ with $`y=\sum_ta_tx(t+1)`$ and apply the Cauchy inequality with weights $`\rho|a_t|`$, $`\rho\gt \sqrt\varepsilon`$. This yields $`\alpha_t=S|a_t|/\rho`$, $`P=1`$ and $`\beta=1-S^2`$, where $`S=|y|+\rho\sum_t|a_t|\lt 1`$.
- **The gaps.** The last two samples confine $`A`$ to $`(-1,\tfrac34)`$, so $`K=0`$ stabilizes. Three choices of $`(a,b,c)`$ in the quadratic form, $`(1,\tfrac12,0)`$, $`(1,-\tfrac12,0)`$ and $`(0,1,0)`$, give $`\beta+\tfrac34\alpha_1\le\tfrac34P`$, $`\beta+\alpha_0\le\tfrac34P`$ and $`\alpha_0+\tfrac14\alpha_1\ge P`$, which contradict each other. In (b) the first $`m`$ samples are absorbed by choosing $`c`$.

For data (a) with $`\varepsilon=1`$: the second sample gives $`A\in[-\tfrac32,\tfrac12]`$ and the third $`A\in[-\tfrac12,\tfrac72]`$, so every compatible $`A`$ lies in $`[-\tfrac12,\tfrac12]`$ and $`K=0`$ stabilizes. Yet the three evaluations above leave no room for multipliers.

## Formal verification

Lean proves both theorems, the two propositions on rank and on informativity (including the dependence of the columns in the gap examples) and both lemmas, for every number of inputs and samples. The positive semidefinite inequality is stated with matrices indexed by $`1\oplus1\oplus m`$. The remark of the note cites the literature. For one sample the equivalence is, by our reading, Proposition 1(ii) of Huang, Camlibel and van Waarde, included for completeness. The inequality with several multipliers is used by van Waarde, Camlibel and Mesbahi, who remark that the procedure "is likely to be conservative", and by Bisoffi, De Persis and Tesi.

Theorem 2 has an existential statement in `gap_main`. For each input dimension its proof uses the same two data sets throughout the stated noise interval.

[Theorem 1 for independent columns and the one-sample case](lean/PointwiseNoise/Main.lean#L273 "PointwiseNoise.main") · [Coefficients of a stabilizing gain](lean/PointwiseNoise/Exact.lean#L90 "PointwiseNoise.exists_coefficients") · [Existence of the two gaps in Theorem 2](lean/PointwiseNoise/Main.lean#L265 "PointwiseNoise.gap_main")

- **Two samples.** [Data for part (a)](lean/PointwiseNoise/Main.lean#L39 "PointwiseNoise.dataTwo") · [Compatibility of the two samples](lean/PointwiseNoise/Main.lean#L43 "PointwiseNoise.compatible_two") · [Informativity of the two samples](lean/PointwiseNoise/Main.lean#L48 "PointwiseNoise.informative_two") · [No feasible multipliers for the two samples](lean/PointwiseNoise/Main.lean#L59 "PointwiseNoise.not_hasMultipliers_two")
- **Full row rank.** [State sequence for part (b)](lean/PointwiseNoise/Main.lean#L82 "PointwiseNoise.fullX") · [Data for m + 2 samples](lean/PointwiseNoise/Main.lean#L87 "PointwiseNoise.dataFull") · [Compatibility for m + 2 samples](lean/PointwiseNoise/Main.lean#L165 "PointwiseNoise.compatible_full") · [Informativity for m + 2 samples](lean/PointwiseNoise/Main.lean#L175 "PointwiseNoise.informative_full") · [No feasible multipliers for m + 2 samples](lean/PointwiseNoise/Main.lean#L187 "PointwiseNoise.not_hasMultipliers_full") · [Full row rank m + 1](lean/PointwiseNoise/Main.lean#L233 "PointwiseNoise.span_full")

[Guide](GUIDE.pdf) · [Research note](pointwise-noise-multipliers.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `PointwiseNoise`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
