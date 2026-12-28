# Exact quantum query complexity of EXACT with gap seven, for all n and k

We settle the case $`l-k=7`$, for all $`n`$ and $`k`$ with $`k+7\le n`$, of the question of Ambainis, Iraids and Nagaj on the exact quantum query complexity of $`\mathop{\mathrm{EXACT}}\nolimits^n_{k,l}`$, the symmetric Boolean function that is $`1`$ exactly when the input has $`k`$ or $`l`$ ones: $`Q_E(\mathop{\mathrm{EXACT}}\nolimits^n_{k,k+7})=\max\{n-k,k+7\}-1`$. Their question is Conjecture 1: "If $`d\ge2`$, then $`Q_E(\mathrm{EXACT}^n_{k,l})=\max\{n-k,l\}-1`$", with $`d=l-k`$ [Source paper, Conjecture 1](https://arxiv.org/abs/1608.02374v2); they prove it for $`d\in\{2,3\}`$, the lower bound for every $`d`$, and the upper bound $`\max\{n-k,l\}+1`$ for $`d\ge4`$. For every gap $`d\ge2`$, Yao and Ye proved the cases $`k=0`$ and $`(k,l)=(1,n-1)`$ ([Theorem 2](https://arxiv.org/abs/2303.10935v5)), which for $`d=7`$ are $`k=0`$ and the triple $`(9,\{1,8\})`$, and a Lean formalization of that theorem is in the repository google-deepmind/formal-papers-2023; an anonymous note certifies nine triples with $`n\le9`$, with gaps four, five and six; the gaps four, five and six, for all $`n`$ and $`k`$, are proved in the companion notes for [gap 4](../exact-query-unbalance-four/), [gap 5](../exact-query-unbalance-five/) and [gap 6](../exact-query-unbalance-six/).

The companion proof for [gap 8](../exact-query-unbalance-eight/) establishes the same formula for all $`n,k`$ with $`k+d\le n`$ at that gap. The [general study](../exact-query-all-gaps/) gives reductions for the remaining range $`d\ge9`$.

## Result

In the model of Ambainis, Iraids and Nagaj the query register has the basis $`0,1,\dots,n`$ and the workspace is any finite set; the oracle of $`x\in\{0,1\}^n`$ multiplies the basis states with query index $`i\ge1`$ by $`(-1)^{x_i}`$ and fixes those with index $`0`$. An algorithm with $`T`$ queries applies $`U_TO_xU_{T-1}\cdots O_xU_0`$, with unitaries independent of $`x`$, to a fixed basis state and labels the basis states by outputs; it computes $`f`$ exactly if for every $`x`$ every basis state with nonzero final amplitude carries the label $`f(x)`$. $`Q_E(f)`$ is the least such $`T`$.

**Theorem 1 (gap seven, all $`n`$ and $`k`$).** For all $`n`$ and $`k`$ with $`k+7\le n`$,

```math
Q_E\bigl(\mathop{\mathrm{EXACT}}\nolimits^n_{k,k+7}\bigr)=\max\{n-k,\,k+7\}-1 .
```

Both directions are proved: an algorithm with this number of queries, and no algorithm with fewer. The realization of solved kernels, the query step, the recursion and the lower bound are proved for every gap $`d`$; the starting subroutines, the bound for the recursion and the padding are written for $`d=7`$.

## How the proof works

- **Solved kernels.** A Gram kernel $`\sum_wv_w(x)v_w(y)`$ that vanishes between inputs with different values of $`f`$ is solved with $`0`$ queries; $`K`$ is solved with $`T+1`$ queries if $`K=M_0+\sum_iM_i`$ with Gram kernels $`M_i`$ such that $`M_0+\sum_ix_iy_iM_i`$ is solved with $`T`$ queries, where $`x_i=\pm1`$ are the signs of the bits. A solution of the constant kernel $`1`$ with $`T`$ queries yields an exact algorithm with $`T`$ queries, since families of vectors with the same Gram matrix are exchanged by a unitary.
- **Nested kernels and one query step.** For symmetric functions the kernels are polynomials in sums of signs $`s_A(x)=\sum_{i\in A}x_i`$ plus terms $`\frac12\sum_{i,j}(x_i-x_j)(y_i-y_j)`$ times kernels on fewer variables. One query step is given by levels of weighted triples $`(c,u,v)`$ of functions of $`s`$, and the identity $`m\sum_lx_ly_l=s(x)s(y)+\frac12\sum_{i,j}(x_i-x_j)(y_i-y_j)`$ turns it into an explicit change of the nested kernel.
- **Recursion for every gap.** After padding, $`f=1`$ exactly when the sum of all signs is $`\pm d`$. The property $`R(m,\gamma,T)`$ of the kernel $`ss'+\gamma\cdot(\dots)`$ passes from $`m-2`$ to $`m`$ variables at the cost of one query, with $`\gamma'=\bigl(m^2(m-2)^2\gamma/(1-\gamma)+d^4\bigr)/(m^2-d^2)^2`$, as long as $`\gamma\lt 1`$; the property $`U(m,T)`$ of the constant kernel follows with one more query.
- **Ten starting subroutines.** $`R\bigl(m,\frac1{400},\frac{m+3}2\bigr)`$ for $`m=7,9,11,\dots,25`$ are given by explicit lists of levels with rational weights $`c\ge0`$ and polynomials $`u,v`$ with rational coefficients. Their correctness is a set of polynomial identities in $`s,s'`$ linking consecutive steps, up to trailing zero kernels, and the vanishing of the last kernel at the pairs $`(\pm7,s')`$ and $`(s',\pm7)`$. The levels were located with the conic solver Clarabel, a floating-point interior-point method (for $`21`$, $`23`$ and $`25`$ variables after solving the linear equations exactly over the rationals in the form $`x=x_0+Nz`$), then rounded and solved exactly over the rationals, each Gram block written as $`LDL^T`$; no floating-point number enters the proof.
- **The recursion never stops.** From $`\gamma_{25}=\frac1{400}`$, rational upper bounds for $`\gamma_{27},\dots,\gamma_{173}`$, each from the previous one and rounded up to a multiple of $`10^{-9}`$, stay at most $`\frac1{25}`$, and $`\gamma_{173}\le\frac2{205}`$; from $`m=175`$ on, $`\gamma_{m-2}\le2/(m+30)`$ implies $`\gamma_m\le2/(m+32)`$, which with $`m=175+2t`$ reads $`2859885+3574984\,t+76620\,t^2+416\,t^3\ge0`$. With a constant $`a`$ in place of $`32`$ the coefficient of $`m^3`$ in the numerator of $`2/(m+a)-\gamma_m`$ is $`8a-204`$; the least integer for which it is positive is $`26`$, and the chain uses $`a=32`$, with coefficient $`52`$.
- **Padding and lower bound.** Padding with $`n-2k-7`$ ones if $`2k+7\le n`$, else with $`2k+7-n`$ zeros, makes the sum of all signs $`2k+7-2|x|`$, which is $`\pm7`$ exactly when $`|x|\in\{k,k+7\}`$, on $`2(n-k)-7`$ or $`2k+7`$ variables; with $`U(m,(m+5)/2)`$ for odd $`m\ge7`$ this gives $`n-k-1`$ or $`k+6`$ queries. The lower bound is the alternating-sum argument for polynomials of degree at most $`T`$ in the bits, with weights $`|B|-7`$.

For $`n=11`$, $`k=2`$, $`l=9`$ no padding is needed: the sum of the eleven signs is $`11-2|x|`$, which is $`\pm7`$ exactly when $`|x|\in\{2,9\}`$. The starting subroutine $`R(11,\frac1{400},7)`$ and the main routine give $`U(11,8)`$, eight queries, and the lower bound gives $`\max\{9,9\}-1=8`$.

## Formal verification

Lean proves Theorem 1 in the model above, with $`Q_E`$ as the least number of queries over all finite workspaces, together with the realization of solved kernels by algorithms, the query step, the recursion and the lower bound for every gap, the ten starting subroutines with all their identities and sign conditions, the bounds for $`\gamma_m`$ for every odd $`m\ge25`$, and the coefficient $`8a-204`$ of the envelope with its least positive integer $`26`$. The way the data were located (an interior point of the semidefinite problem, an exact parametrisation of the linear equations for $`21`$, $`23`$ and $`25`$ variables, rounding of free variables to rationals with a power of ten as denominator, exact solution of the linear equations, an $`LDL^T`$ decomposition) is a description of the method; Lean checks the data themselves. Much of the code is copied or adapted from the packages on the gaps five and six. Cited from the literature: the definition, Conjecture 1 and the results of Ambainis, Iraids and Nagaj for $`d\in\{2,3\}`$, for the lower bound and for the upper bound with $`d\ge4`$; Theorem 2 of Yao and Ye; the Lean formalization of that theorem in google-deepmind/formal-papers-2023, read as text, the project neither built nor run; the nine triples of the anonymous note; and the companion notes on the gaps four, five and six, each proved in its own Lean project. Cited, not read: the semidefinite characterization of exact query algorithms by Barnum, Saks and Szegedy, as quoted in Lemma 1 of the anonymous note. Reading of the source: solved kernels are the primal side of that characterization; the properties $`R`$ and $`U`$ are the states of the subroutine and of the main routine of Ambainis, Iraids and Nagaj, the recursion is their Lemmas 4 and 5, the padding their Lemma 3 and the lower bound their Theorem 5; the case $`(k,l)=(1,n-1)`$ of Yao and Ye at $`d=7`$ is the triple $`(9,\{1,8\})`$, and none of the nine triples of the anonymous note has $`d=7`$.

[Exact query complexity of EXACT with gap seven](lean/ExactUnbalanceSeven/Main.lean#L79 "ExactUnbalanceSeven.main") · [Starting subroutine on twenty-five variables](lean/ExactUnbalanceSeven/Base25.lean#L30430 "ExactUnbalanceSeven.R_25") · [The recursion can be continued for every odd size](lean/ExactUnbalanceSeven/Chain.lean#L418 "ExactUnbalanceSeven.R_chain") · [The envelope coefficient and the integer 26](lean/ExactUnbalanceSeven/EnvelopeConstant.lean#L66 "ExactUnbalanceSeven.envelope_constant")

[Guide](GUIDE.pdf) · [Research note](exact-query-unbalance-seven.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ExactUnbalanceSeven`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
