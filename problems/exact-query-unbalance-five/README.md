# Exact quantum query complexity of EXACT with gap five

We settle the case $`l-k=5`$ of the conjecture of Ambainis, Iraids and Nagaj: for all $`n`$ and $`k`$ with $`k+5\le n`$, the exact quantum query complexity of $`\mathrm{EXACT}^n_{k,k+5}`$, the symmetric Boolean function that is $`1`$ exactly when the input has $`k`$ or $`k+5`$ ones, is $`\max\{n-k,k+5\}-1`$. Their conjecture reads: "If $`d\ge2`$, then $`Q_E(\mathrm{EXACT}^n_{k,l})=\max\{n-k,l\}-1`$", with $`d=l-k`$ [Source paper, Conjecture 1](https://arxiv.org/abs/1608.02374v2); they prove it for $`d\in\{2,3\}`$, the lower bound for every $`d`$, and the upper bound $`\max\{n-k,l\}+1`$ for $`d\ge4`$. For $`d=5`$ the case $`k=0`$ is [Theorem 2 of Yao and Ye](https://arxiv.org/abs/2303.10935v5), the case $`l=n`$ follows from it by taking complements of the input, [the anonymous note on Zenodo](https://doi.org/10.5281/zenodo.23509172) certifies the triples $`(8,1,6)`$, $`(9,1,6)`$ and $`(9,2,7)`$, and the gap four is treated in the [companion proof](../exact-query-unbalance-four/).

**Earlier finite cases.** Anonymous, Rational certificates for the exact quantum query complexity of nine open cases of `EXACT_{k,l}^n` (Ambainis-Iraids-Nagaj conjecture), version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172).

The companion proofs for [gap 6](../exact-query-unbalance-six/), [gap 7](../exact-query-unbalance-seven/) and [gap 8](../exact-query-unbalance-eight/) establish the same formula for all $`n,k`$ with $`k+d\le n`$ at those gaps. The [general study](../exact-query-all-gaps/) gives reductions for the remaining range $`d\ge9`$.

## Result

In the model of Ambainis, Iraids and Nagaj the query register has the basis $`0,1,\dots,n`$ and the workspace is any finite set; the oracle of $`x\in\{0,1\}^n`$ multiplies the basis states with query index $`i\ge1`$ by $`(-1)^{x_i}`$ and fixes those with index $`0`$. An algorithm with $`T`$ queries applies $`U_TO_xU_{T-1}\cdots O_xU_0`$, with unitaries independent of $`x`$, to a fixed basis state and labels the basis states by outputs; it computes $`f`$ exactly if every basis state with nonzero final amplitude carries the label $`f(x)`$. $`Q_E(f)`$ is the least such $`T`$.

**Theorem 1.** For all $`n`$ and $`k`$ with $`k+5\le n`$,

```math
Q_E\bigl(\mathrm{EXACT}^n_{k,k+5}\bigr)=\max\{n-k,\,k+5\}-1 .
```

Both directions are proved: an algorithm with this number of queries and no algorithm with fewer. The recursion and the lower bound are proved for every gap $`d`$; the starting subroutines, the bound for the recursion and the padding are written for $`d=5`$. The gaps $`d\ge6`$ are not treated.

## How the proof works

- **Solved kernels.** A Gram kernel $`\sum_wv_w(x)v_w(y)`$ that vanishes between inputs with different values of $`f`$ is solved with $`0`$ queries; $`K`$ is solved with $`T+1`$ queries if $`K=M_0+\sum_iM_i`$ with Gram kernels $`M_i`$ such that $`M_0+\sum_ix_iy_iM_i`$ is solved with $`T`$ queries, where $`x_i=\pm1`$ are the signs of the bits. A solution of the constant kernel $`1`$ with $`T`$ queries yields an exact algorithm with $`T`$ queries, since families of vectors with the same Gram matrix are exchanged by a unitary.
- **Nested kernels.** For symmetric functions the kernels are polynomials in sums of signs plus terms $`\frac12\sum_{i,j}(x_i-x_j)(y_i-y_j)`$ times kernels on fewer variables. One query step, described by levels of weighted pairs of polynomials in the sum $`s`$, changes such a kernel in closed form through the identity $`m\sum_lx_ly_l=s(x)s(y)+\frac12\sum_{i,j}(x_i-x_j)(y_i-y_j)`$.
- **Recursion for every gap.** After padding, $`f=1`$ exactly when the sum of all signs is $`\pm d`$. The property $`R(m,\gamma,T)`$ passes from $`m-2`$ to $`m`$ variables at the cost of one query, with $`\gamma'=\bigl(m^2(m-2)^2\gamma/(1-\gamma)+d^4\bigr)/(m^2-d^2)^2`$, as long as $`\gamma\lt 1`$; the constant kernel follows with one more query ($`U(m,T+1)`$).
- **Five starting subroutines.** $`R(5,\frac1{1000},3)`$, $`R(7,\frac1{1000},4)`$, $`R(9,\frac1{100},5)`$, $`R(11,\frac1{100},6)`$ and $`R(13,\frac1{100},7)`$ are given by explicit lists of levels with rational weights and polynomials with rational coefficients. They are exact rational points computed by a deterministic program; every polynomial identity and every vanishing condition at the sums $`\pm5`$ is checked in Lean. Every denominator of these data has at most $`117`$ digits.
- **The recursion never stops.** From $`\gamma_{13}=\frac1{100}`$, rational upper bounds for $`\gamma_{15},\dots,\gamma_{441}`$, each from the previous one, stay at most $`\frac1{25}`$, and $`\gamma_{441}\le2/455`$; from $`m=443`$ on, $`\gamma_{m-2}\le2/(m+12)`$ implies $`\gamma_m\le2/(m+14)`$, a cubic inequality with positive coefficients. With a constant $`a`$ in place of $`14`$ the leading coefficient of this inequality is a positive multiple of $`8a-108`$, so $`14`$ is the least integer above $`27/2`$.
- **Padding and lower bound.** Padding with ones or zeros to $`2(n-k)-5`$ or $`2k+5`$ variables gives $`n-k-1`$ or $`k+4`$ queries. The lower bound is the alternating-sum argument for polynomials of degree at most $`T`$ in the bits, with weights $`|B|-d`$.

For $`n=8`$, $`k=1`$, $`l=6`$, one of the triples of [the anonymous Zenodo note](https://doi.org/10.5281/zenodo.23509172), one added one gives nine variables with sum of signs $`7-2|x|`$, which is $`\pm5`$ exactly when $`|x|\in\{1,6\}`$; $`R(9,\frac1{100},5)`$ and the main routine give $`U(9,6)`$, six queries, and the lower bound gives $`\max\{7,6\}-1=6`$.

## Formal verification

Lean proves Theorem 1 in the model above, with $`Q_E`$ as the least number of queries over all finite workspaces, together with the realization of kernels satisfying `Solv`, the query step, the recursion and the lower bound for every gap, the five starting subroutines with all their identities, the bounds for $`\gamma_m`$ for every odd $`m\ge13`$, the constant $`14`$ of the envelope and the size of the denominators. The program that computed the data (an analytic centre, rounding of free variables to multiples of $`1/100`$, exact solution of linear equations, an $`LDL^T`$ decomposition) is a description of the method; Lean checks the data themselves. Much of the code is copied or adapted from the package on the gap four. Reading of the source: the properties $`R`$ and $`U`$ are the states of the subroutine and the main routine of Ambainis, Iraids and Nagaj, the recursion is their Lemmas 4 and 5, the padding their Lemma 3 and the lower bound their Theorem 5. Cited from the literature: the definition, Conjecture 1 and Theorems 2, 3 and 5 of Ambainis, Iraids and Nagaj; Theorem 2 of Yao and Ye; Theorem 3 of [the anonymous Zenodo note](https://doi.org/10.5281/zenodo.23509172); and the companion note on the gap four, proved in its own Lean project. Cited, not read: the semidefinite characterization of Barnum, Saks and Szegedy, of which kernels satisfying `Solv` are the primal side, as quoted in Lemma 1 of [the anonymous Zenodo note](https://doi.org/10.5281/zenodo.23509172). Argued in the note: the case $`l=n`$ from the case $`k=0`$ of Yao and Ye, by taking complements of the input.

[Exact query complexity of EXACT with gap five](lean/ExactUnbalanceFive/Main.lean#L79 "ExactUnbalanceFive.main") · [Starting subroutine on thirteen variables](lean/ExactUnbalanceFive/Base13.lean#L907 "ExactUnbalanceFive.R_13") · [The recursion can be continued for every odd size](lean/ExactUnbalanceFive/Chain.lean#L1007 "ExactUnbalanceFive.R_chain") · [The envelope constant 14](lean/ExactUnbalanceFive/EnvelopeConstant.lean#L66 "ExactUnbalanceFive.envelope_constant")

[Guide](GUIDE.pdf) · [Research note](exact-query-unbalance-five.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ExactUnbalanceFive`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
