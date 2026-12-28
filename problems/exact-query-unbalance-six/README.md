# Exact quantum query complexity of EXACT with gap six, for all n and k

We settle the case $`l-k=6`$, for all $`n`$ and $`k`$ with $`k+6\le n`$, of the question of Ambainis, Iraids and Nagaj on the exact quantum query complexity of $`\mathop{\mathrm{EXACT}}\nolimits^n_{k,l}`$, the symmetric Boolean function that is $`1`$ exactly when the input has $`k`$ or $`l`$ ones: $`Q_E(\mathop{\mathrm{EXACT}}\nolimits^n_{k,k+6})=\max\{n-k,k+6\}-1`$. Their question is Conjecture 1: "If $`d\ge2`$, then $`Q_E(\mathrm{EXACT}^n_{k,l})=\max\{n-k,l\}-1`$", with $`d=l-k`$ [Source paper, Conjecture 1](https://arxiv.org/abs/1608.02374v2); they prove it for $`d\in\{2,3\}`$, the lower bound for every $`d`$, and the upper bound $`\max\{n-k,l\}+1`$ for $`d\ge4`$. For every gap $`d\ge2`$, Yao and Ye proved the cases $`k=0`$ and $`(k,l)=(1,n-1)`$ ([Theorem 2](https://arxiv.org/abs/2303.10935v5)), and a Lean formalization of that theorem is in the repository google-deepmind/formal-papers-2023; [the anonymous note on Zenodo](https://doi.org/10.5281/zenodo.23509172) certifies nine triples with $`n\le9`$, of which $`(9,\{1,7\})`$ has $`d=6`$; the gaps four and five, for all $`n`$ and $`k`$, are proved in the companion notes for [gap 4](../exact-query-unbalance-four/) and [gap 5](../exact-query-unbalance-five/).

**Earlier finite cases.** Anonymous, Rational certificates for the exact quantum query complexity of nine open cases of `EXACT_{k,l}^n` (Ambainis-Iraids-Nagaj conjecture), version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172).

The companion proofs for [gap 7](../exact-query-unbalance-seven/) and [gap 8](../exact-query-unbalance-eight/) establish the same formula for all $`n,k`$ with $`k+d\le n`$ at those gaps. The [general study](../exact-query-all-gaps/) gives reductions for the remaining range $`d\ge9`$.

## Result

In the model of Ambainis, Iraids and Nagaj the query register has the basis $`0,1,\dots,n`$ and the workspace is any finite set; the oracle of $`x\in\{0,1\}^n`$ multiplies the basis states with query index $`i\ge1`$ by $`(-1)^{x_i}`$ and fixes those with index $`0`$. An algorithm with $`T`$ queries applies $`U_TO_xU_{T-1}\cdots O_xU_0`$, with unitaries independent of $`x`$, to a fixed basis state and labels the basis states by outputs; it computes $`f`$ exactly if for every $`x`$ every basis state with nonzero final amplitude carries the label $`f(x)`$. $`Q_E(f)`$ is the least such $`T`$.

**Theorem 1 (gap six, all $`n`$ and $`k`$).** For all $`n`$ and $`k`$ with $`k+6\le n`$,

```math
Q_E\bigl(\mathop{\mathrm{EXACT}}\nolimits^n_{k,k+6}\bigr)=\max\{n-k,\,k+6\}-1 .
```

Both directions are proved: an algorithm with this number of queries, and no algorithm with fewer. The realization of solved kernels, the query step, the recursion and the lower bound are proved for every gap $`d`$; the starting subroutines, the bound for the recursion and the padding are written for $`d=6`$. At $`(n,k)=(6,0)`$, $`(8,1)`$ and $`(9,1)`$ the theorem gives $`5`$, $`6`$ and $`7`$ queries.

## How the proof works

- **Solved kernels.** A Gram kernel $`\sum_wv_w(x)v_w(y)`$ that vanishes between inputs with different values of $`f`$ is solved with $`0`$ queries; $`K`$ is solved with $`T+1`$ queries if $`K=M_0+\sum_iM_i`$ with Gram kernels $`M_i`$ such that $`M_0+\sum_ix_iy_iM_i`$ is solved with $`T`$ queries, where $`x_i=\pm1`$ are the signs of the bits. A solution of the constant kernel $`1`$ with $`T`$ queries yields an exact algorithm with $`T`$ queries, since families of vectors with the same Gram matrix are exchanged by a unitary.
- **Nested kernels and one query step.** For symmetric functions the kernels are polynomials in sums of signs $`s_A(x)=\sum_{i\in A}x_i`$ plus terms $`\frac12\sum_{i,j}(x_i-x_j)(y_i-y_j)`$ times kernels on fewer variables. One query step is given by levels of weighted triples $`(c,u,v)`$ of functions of $`s`$, and the identity $`m\sum_lx_ly_l=s(x)s(y)+\frac12\sum_{i,j}(x_i-x_j)(y_i-y_j)`$ turns it into an explicit change of the nested kernel.
- **Recursion for every gap.** After padding, $`f=1`$ exactly when the sum of all signs is $`\pm d`$. The property $`R(m,\gamma,T)`$ of the kernel $`ss'+\gamma\cdot(\dots)`$ passes from $`m-2`$ to $`m`$ variables at the cost of one query, with $`\gamma'=\bigl(m^2(m-2)^2\gamma/(1-\gamma)+d^4\bigr)/(m^2-d^2)^2`$, as long as $`\gamma\lt 1`$; the property $`U(m,T)`$ of the constant kernel follows with one more query.
- **Seven starting subroutines.** $`R(6,0,4)`$, $`R(8,0,5)`$, $`R(10,0,6)`$, $`R(12,0,7)`$, $`R(14,0,8)`$, $`R(16,0,9)`$ and $`R(18,\frac1{500},10)`$ are given by explicit lists of levels with rational weights $`c\ge0`$ and polynomials $`u,v`$ with rational coefficients. Their correctness is a set of polynomial identities in $`s,s'`$ linking consecutive steps and the vanishing of the last kernel at the pairs $`(\pm6,s')`$ and $`(s',\pm6)`$. The levels were located with floating-point interior-point solvers (the conic solver Clarabel for $`16`$ and $`18`$ variables), then rounded and solved exactly over the rationals, each Gram block written as $`LDL^T`$; no floating-point number enters the proof.
- **The recursion never stops.** From $`\gamma_{18}=\frac1{500}`$, rational upper bounds for $`\gamma_{20},\dots,\gamma_{480}`$, each from the previous one, stay at most $`\frac1{25}`$, and $`\gamma_{480}\le\frac2{500}`$; from $`m=482`$ on, $`\gamma_{m-2}\le2/(m+18)`$ implies $`\gamma_m\le2/(m+20)`$, which with $`m=482+2t`$ reads $`691008+3814144\,t+31232\,t^2+64\,t^3\ge0`$. With a constant $`a`$ in place of $`20`$ the coefficient of $`m^3`$ in the numerator of $`2/(m+a)-\gamma_m`$ is $`8a-152`$, so $`20`$ is the least integer for which it is positive.
- **Padding and lower bound.** Padding with $`n-2k-6`$ ones if $`2k+6\le n`$, else with $`2k+6-n`$ zeros, makes the sum of all signs $`2k+6-2|x|`$, which is $`\pm6`$ exactly when $`|x|\in\{k,k+6\}`$, on $`2(n-k-3)`$ or $`2k+6`$ variables; with $`U(m,m/2+2)`$ for even $`m\ge6`$ this gives $`n-k-1`$ or $`k+5`$ queries. The lower bound is the alternating-sum argument for polynomials of degree at most $`T`$ in the bits, with weights $`|B|-6`$.

For $`n=9`$, $`k=1`$, $`l=7`$, the triple of [the anonymous Zenodo note](https://doi.org/10.5281/zenodo.23509172), one added one gives ten variables with sum of signs $`8-2|x|`$, which is $`\pm6`$ exactly when $`|x|\in\{1,7\}`$; $`R(10,0,6)`$ and the main routine give $`U(10,7)`$, seven queries, and the lower bound gives $`\max\{8,7\}-1=7`$.

## Formal verification

Lean proves Theorem 1 in the model above, with $`Q_E`$ as the least number of queries over all finite workspaces, together with the realization of kernels satisfying `Solv` by algorithms, the query step, the recursion and the lower bound for every gap, the seven starting subroutines with all their identities and sign conditions, the bounds for $`\gamma_m`$ for every even $`m\ge18`$, the constant $`20`$ of the envelope, and the instances $`(6,0)`$, $`(8,1)`$ and $`(9,1)`$. The way the data were located (an interior point of the semidefinite problem, rounding of free variables to rationals with a power of ten as denominator, exact solution of the linear equations, an $`LDL^T`$ decomposition) is a description of the method; Lean checks the data themselves. Much of the code is copied or adapted from the package on the gap five. Cited from the literature: the definition, Conjecture 1 and the results of Ambainis, Iraids and Nagaj for $`d\in\{2,3\}`$, for the lower bound and for the upper bound with $`d\ge4`$; Theorem 2 of Yao and Ye; the Lean formalization of that theorem in google-deepmind/formal-papers-2023, whose README was read as text, the project neither built nor run; the nine triples of [the anonymous Zenodo note](https://doi.org/10.5281/zenodo.23509172); and the companion notes on the gaps four and five, each proved in its own Lean project. Cited, not read: the semidefinite characterization of exact query algorithms by Barnum, Saks and Szegedy, as quoted in Lemma 1 of [the anonymous Zenodo note](https://doi.org/10.5281/zenodo.23509172). Reading of the source: kernels satisfying `Solv` are the primal side of that characterization; the properties $`R`$ and $`U`$ are the states of the subroutine and of the main routine of Ambainis, Iraids and Nagaj, the recursion is their Lemmas 4 and 5, the padding their Lemma 3 and the lower bound their Theorem 5; and the instances $`(6,0)`$, $`(8,1)`$ and $`(9,1)`$ are cases of Yao and Ye and of [the anonymous Zenodo note](https://doi.org/10.5281/zenodo.23509172).

[Exact query complexity of EXACT with gap six](lean/ExactUnbalanceSix/Main.lean#L79 "ExactUnbalanceSix.main") · [Starting subroutine on eighteen variables](lean/ExactUnbalanceSix/Base18.lean#L3640 "ExactUnbalanceSix.R_18") · [The recursion can be continued for every even size](lean/ExactUnbalanceSix/Chain.lean#L1083 "ExactUnbalanceSix.R_chain") · [The envelope constant 20](lean/ExactUnbalanceSix/EnvelopeConstant.lean#L66 "ExactUnbalanceSix.envelope_constant")

[Guide](GUIDE.pdf) · [Research note](exact-query-unbalance-six.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ExactUnbalanceSix`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
