# The worst matrix with a given spectrum and volume sampling: the value of R(4,2) and equality for n − 2 columns

We give a Lean proof for $`n=4`$, $`k=2`$ in Problem 4.7 of the Simons workshop report. The supremum of the ratio between the mean error of volume sampling and the error of the best two columns of the worst matrix with a given spectrum is $`R_{4,2}=6/(3+\sqrt5)`$ over all positive spectra of four numbers, and this constant is sharp. The report asks for tightness bounds between the two quantities [Source paper, §4.2, Problem 4.7](https://arxiv.org/abs/2602.05394v3), and entry TR-03 of OpenProblemsInNLA asks for the order of $`R_{n,k}`$. The lower bound $`R_{4,2}\ge6/(3+\sqrt5)`$ is due to S. Holden. The earlier preprint by [The Blank Beyond, Theorem 1.1, 28 November 2026](https://doi.org/10.5281/zenodo.24876046) gives $`x_2>(3+\sqrt5)y_2/6`$ for every positive spectrum of four numbers and establishes sharpness. Taking reciprocals gives the same supremum, which no positive spectrum attains. Our proof uses a one-parameter rotation and five polynomial inequalities. The note also characterizes equality for every number of columns and gives equality for $`n-2`$ columns at spectra of distinct numbers.

## Result

For a positive definite $`K`$ and a set $`I`$ of columns, $`\mathop{\mathrm{err}}\nolimits _I(K)=\mathop{\mathrm{tr}}\nolimits [K-K_{:,I}K_{I,I}^{-1}K_{I,:}]`$. For a spectrum $`\lambda\in(0,\infty)^n`$, $`x_k(\lambda)`$ is the largest, over matrices $`K=V^{\mathsf T}\mathop{\mathrm{diag}}\nolimits (\lambda)V`$, of the least error of $`k`$ columns. The mean error of volume sampling is $`y_k(\lambda)=(k+1)e_{k+1}(\lambda)/e_k(\lambda)`$. We put $`R_{n,k}=\sup_\lambda y_k/x_k`$.

**Theorem (the value of $`R_{4,2}`$).** $`R_{4,2}=6/(3+\sqrt5)\approx1.146`$. Equivalently, $`x_2(\lambda)\ge\frac{3+\sqrt5}6\,y_2(\lambda)`$ for every $`\lambda\in(0,\infty)^4`$, and the constant cannot be increased.

**Equality.** For $`0\le k\lt n`$, $`x_k(\lambda)\le y_k(\lambda)`$. Equality holds exactly when some matrix with spectrum $`\lambda`$ has equal errors for all sets of $`k`$ columns. For $`k=n-2`$, with $`L=K^{-1}`$, this means $`L_{ii}+L_{jj}=c\,(L_{ii}L_{jj}-L_{ij}^2)`$ for all $`i\ne j`$. It holds for $`K=(aI+bS)^{-1}`$ with $`S`$ a Seidel matrix (zero diagonal, entries $`\pm1`$ off it) and $`aI+bS`$ positive definite. For every $`n\ge3`$ some spectrum of $`n`$ distinct positive numbers has $`x_{n-2}=y_{n-2}`$. So for every $`n\ge4`$ the strict inequality $`x_{n-2}\lt y_{n-2}`$ fails at some spectrum of distinct numbers.

## Why the constant is 6/(3+√5)

- **A mean that does not depend on the matrix.** By $`\det K_{I,I}\mathop{\mathrm{err}}\nolimits _I(K)=\sum_{j\notin I}\det K_{I\cup j,I\cup j}`$, the determinant-weighted mean of the errors is $`(k+1)e_{k+1}/e_k`$ for every matrix with the spectrum. The least error is at most this mean, with equality exactly when all errors agree.
- **Errors of $`n-2`$ columns from the inverse.** By Jacobi's identity, $`(L_{ii}L_{jj}-L_{ij}^2)\mathop{\mathrm{err}}\nolimits _{[n]\setminus\{i,j\}}(K)=L_{ii}+L_{jj}`$. So the six errors of two columns of a $`4\times4`$ matrix are quotients of $`2\times2`$ blocks of its inverse.
- **Upper bound: a rotation with one parameter.** With $`a\ge b\ge c\ge d`$ the reciprocals of $`\lambda`$ and $`\kappa=(3-\sqrt5)/2`$, an explicit orthogonal $`V`$ depending on $`p\in[d,b]`$ makes the six quotients $`\frac{p+a}{pa}`$, $`\frac{r+c}{rc}`$ ($`r=b+d-p`$) and four times $`\frac{2e_1}{ac+bd+pc+ra}`$. Choosing $`p`$ by cases reduces everything to five polynomial inequalities in $`a,b,c,d`$. Two of them become, after the substitution $`c=d+u`$, $`b=c+v`$, $`a=b+w`$, polynomials with positive coefficients because $`0.381\lt\kappa\lt0.382`$.
- **Lower bound (Holden).** At the spectra $`(\frac1{1+q},\frac1{1+q},1,1)`$, every orthogonal matrix has some error at most $`1/s`$, $`s=\frac{q+1}4\bigl(3-\sqrt{(5q+2)/(q+2)}\bigr)`$, by a Plücker relation among the $`2\times2`$ minors of two orthonormal rows. So $`y_2/x_2\ge3\kappa(1-3/q)`$, which tends to $`3\kappa=6/(3+\sqrt5)`$.

At $`q=3`$ the spectrum $`(\tfrac14,\tfrac14,1,1)`$ has $`y_2=\tfrac{10}{11}`$, $`s=3-\sqrt{17/5}\approx1.156`$, and so $`y_2/x_2\ge1.051`$. For equality with $`n-2`$ columns, every $`2\times2`$ block of $`aI+bS`$ has trace $`2a`$ and determinant $`a^2-b^2`$, so all errors equal $`2a/(a^2-b^2)`$. For even $`n`$, the Seidel matrix with entries $`(-1)^{\max(i,j)}`$ has distinct eigenvalues, as Mandal and Mehatari showed.

## Formal verification

Lean proves $`R_{4,2}=6/(3+\sqrt5)`$ as a least upper bound, together with the five inequalities, the polynomial identities and positivity of Table 1, and the comparison with Holden's formula. It also proves the equality criterion for every $`k`$, the inverse condition for $`k=n-2`$, the Seidel case and equality at spectra of distinct numbers for every $`n\ge3`$. The strict comparison and nonattainment in the preprint by The Blank Beyond are outside this Lean proof. The literature remarks also cover Holden's submissions and their bounds on $`R_{n,k}`$, Guruswami–Sinop, Deshpande et al., Barrett–Butler–Hall and Mandal–Mehatari.

**Shared Lean code.** The [two-column equality study](../two-column-equality/) reuses seven Lean files, including the equality criterion. Here we construct simple positive spectra giving equality for n − 2 columns in every dimension n ≥ 3. The companion fixes the number of columns at two and treats every n ≥ 5.

[R(4,2) = 6/(3+√5)](lean/SeidelVolumeSampling/TwoLevel.lean#L422 "SeidelVolumeSampling.main_R42") · [Equality for n − 2 columns](lean/SeidelVolumeSampling/Main.lean#L236 "SeidelVolumeSampling.main") · [Equality criterion for every k](lean/SeidelVolumeSampling/Mean.lean#L155 "SeidelVolumeSampling.x_eq_y_iff") · [The choice of the rotation parameter](lean/SeidelVolumeSampling/Ineq.lean#L128 "SeidelVolumeSampling.exists_split")

[Guide](GUIDE.pdf) · [Research note](seidel-volume-sampling.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SeidelVolumeSampling`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
