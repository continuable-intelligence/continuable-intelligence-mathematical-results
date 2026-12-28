# Volume sampling and the worst matrix with a given spectrum: equality for two columns

We prove a precise form, stated by us, of a question about two columns in Problem 4.7 of the Simons workshop report: for every $`n\ge5`$ there are $`n`$ distinct positive numbers $`\lambda`$ at which the error $`x_2(\lambda)`$ of the best two columns of the worst matrix with spectrum $`\lambda`$ equals the mean error $`y_2(\lambda)`$ of volume sampling. The report defines both quantities and asks for tightness bounds between them [Source paper, §4.2, Problem 4.7](https://arxiv.org/abs/2602.05394v3). Neither the report nor the entry TR-03 of OpenProblemsInNLA asks whether equality can occur at a spectrum of distinct numbers. We did not find the theorem in the sources we read.

## Result

For a real symmetric $`n\times n`$ matrix $`K`$ and a set $`I`$ of columns with $`K_{I,I}`$ invertible, the trace error is $`\mathop{\mathrm{err}}\nolimits _I(K)=\mathop{\mathrm{tr}}\nolimits [K-K_{:,I}K_{I,I}^{-1}K_{I,:}]`$. For $`\lambda\in(0,\infty)^n`$, $`x_k(\lambda)`$ is the largest value over real orthogonal $`V`$ of $`\min_{|I|=k}\mathop{\mathrm{err}}\nolimits _I(V^{\mathsf T}\mathop{\mathrm{diag}}\nolimits (\lambda)V)`$. The mean error of volume sampling at $`\mathop{\mathrm{diag}}\nolimits (\lambda)`$ is $`y_k(\lambda)`$, with $`I`$ drawn with probability proportional to $`\det K_{I,I}`$.

**Theorem.** For every $`n\ge5`$ there are $`n`$ distinct positive numbers $`\lambda_0,\ldots,\lambda_{n-1}`$ with $`x_2(\lambda)=y_2(\lambda)`$. So the strict inequality $`x_2\lt y_2`$ fails at some spectrum of $`n`$ distinct positive numbers.

Always $`y_2=3e_3/e_2`$ and $`x_2\le y_2`$, and equality holds exactly when some matrix with the spectrum has all $`\binom n2`$ errors of two columns equal. The diagonal matrix does not: for $`\lambda=(1,2,3,4,5)`$ the errors of $`\{0,1\}`$ and $`\{3,4\}`$ are $`12`$ and $`6`$.

## How the proof works

- **Equality means equal errors.** Since $`\det K_{I,I}\mathop{\mathrm{err}}\nolimits _I(K)=\sum_{j\notin I}\det K_{I\cup j,I\cup j}`$, the determinant-weighted mean of the errors of every $`V^{\mathsf T}\mathop{\mathrm{diag}}\nolimits (\lambda)V`$ is $`3e_3(\lambda)/e_2(\lambda)`$. The least error equals the mean exactly when all errors are equal.
- **A second-order perturbation of the identity.** For a symmetric $`B`$ with zero diagonal and $`s_a=c_a-\sum_jB_{aj}^2`$, the matrix $`K=I+\varepsilon B+\varepsilon^2\mathop{\mathrm{diag}}\nolimits (s)`$ has $`\mathop{\mathrm{err}}\nolimits _{\{a,b\}}(K)=(n-2)+\varepsilon^2g_{ab}`$. Here $`g_{ab}`$ is smooth, and at $`\varepsilon=0`$ it equals $`\sum_js_j-c_a-c_b+2B_{ab}^2`$.
- **Inverse function theorem.** If $`2B_{ab}^2-c_a-c_b`$ is the same for all pairs and no off-diagonal entry vanishes, the map $`(\varepsilon,B)\mapsto(\varepsilon,\,B_{01},\,(g_{ab}-g_{01})_{ab\ne01})`$ has an invertible derivative at $`\varepsilon=0`$. So there are $`\varepsilon\ne0`$ and a nearby $`B`$ with all $`g_{ab}`$ equal: all errors of $`K`$ are equal.
- **Distinct eigenvalues.** A nonzero Krylov determinant, $`\det[v,Mv,\ldots,M^{n-1}v]\ne0`$, certifies distinct eigenvalues, and it stays nonzero under small perturbations. So $`K=I+\varepsilon M`$ keeps a spectrum of $`n`$ distinct positive numbers.
- **Seidel base matrices.** For even $`m`$, the matrix $`S_m`$ with entries $`(-1)^{\max(i,j)}`$ off the diagonal has distinct eigenvalues, proved by differences of rows, and an odd determinant. It serves as base for $`n=m`$. For $`n=m+1`$ the base is $`S_m`$ with an extra row and column of entries $`\gamma\ne0`$, and $`c_m=2\gamma^2-2`$.

For $`n=5`$ the base is $`S_4`$ bordered by $`\gamma`$. Every pair has $`2B_{ab}^2-c_a-c_b=2`$, so at $`\varepsilon=0`$ all $`g_{ab}`$ equal $`\sum_js_j+2`$, and the inverse function theorem keeps them equal for some $`\varepsilon\ne0`$.

## Formal verification

Lean proves the theorem for every $`n\ge5`$, the equality criterion, the error formula, the inverse-function step, the Krylov criterion, the Seidel lemmas and both parity cases. It also proves that the supremum defining $`x_k`$ is attained and that the errors of $`\mathop{\mathrm{diag}}\nolimits (1,\ldots,5)`$ differ. The quotation of the question, the relation to earlier work and the literature search are outside Lean. The earlier work includes Holden's $`x_1=y_1`$, the report's $`x_{n-1}=y_{n-1}`$, the case $`k=n-2`$ of a companion note in this collection and Mandal–Mehatari on Seidel spectra of threshold graphs.

**Shared Lean code.** The project reuses seven Lean files of the [Seidel study](../seidel-volume-sampling/), including the equality criterion for the worst matrix at a given spectrum. That study constructs simple positive spectra giving equality for n − 2 columns. Here the number of columns stays at two for every dimension n ≥ 5.

[Equality for two columns, every n ≥ 5](lean/TwoColumnEquality/Main.lean#L222 "TwoColumnEquality.main") · [From a base matrix to a spectrum](lean/TwoColumnEquality/Base.lean#L66 "TwoColumnEquality.exists_of_base") · [Even sizes](lean/TwoColumnEquality/Main.lean#L76 "TwoColumnEquality.even_case") · [Odd sizes](lean/TwoColumnEquality/Main.lean#L188 "TwoColumnEquality.odd_case")

[Guide](GUIDE.pdf) · [Research note](two-column-equality.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TwoColumnEquality`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
