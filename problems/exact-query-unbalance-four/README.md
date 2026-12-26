# Exact quantum query complexity of EXACT with gap four

We settle the case $`l-k=4`$ of the conjecture of Ambainis, Iraids and Nagaj on the exact quantum query complexity of $`\mathrm{EXACT}^n_{k,l}`$, the symmetric Boolean function that is $`1`$ exactly when the input has $`k`$ or $`l`$ ones: for all $`n`$ and $`k`$ with $`k+4\le n`$, $`Q_E(\mathrm{EXACT}^n_{k,k+4})=\max\{n-k,k+4\}-1`$. Their Conjecture 1 reads: "If $`d\ge2`$, then $`Q_E(\mathrm{EXACT}^n_{k,l})=\max\{n-k,l\}-1`$", with $`d=l-k`$ [Source paper, Conjecture 1](https://arxiv.org/abs/1608.02374v2); they prove it for $`d\in\{2,3\}`$, the lower bound for every $`d`$, and the upper bound $`\max\{n-k,l\}+1`$ for $`d\ge4`$. For $`d\ge4`$, Yao and Ye proved the cases $`k=0`$ and $`(k,l)=(1,n-1)`$ ([Theorem 2](https://arxiv.org/abs/2303.10935v5)), the case $`l=n`$ follows from $`k=0`$ by taking complements of the input, and an anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)) gives rational certificates for nine triples with $`n\le9`$; no other infinite family with $`d\ge4`$ was found in a search of 24 November 2026.

## Result

An exact quantum query algorithm, in the model of Ambainis, Iraids and Nagaj, works on a query register with basis $`0,1,\dots,n`$ and a finite workspace. The oracle of the input $`x\in\{0,1\}^n`$ multiplies the basis states with query index $`i\ge1`$ by $`(-1)^{x_i}`$ and fixes those with index $`0`$. With $`T`$ queries the algorithm applies $`U_TO_xU_{T-1}\cdots O_xU_0`$ to a fixed basis state, where the unitaries $`U_t`$ do not depend on $`x`$, and labels the basis states by outputs; it computes $`f`$ exactly if for every $`x`$ every basis state with nonzero final amplitude carries the label $`f(x)`$. $`Q_E(f)`$ is the least such $`T`$.

**Theorem 1.** For all $`n`$ and $`k`$ with $`k+4\le n`$,

```math
Q_E\bigl(\mathrm{EXACT}^n_{k,k+4}\bigr)=\max\{n-k,\,k+4\}-1 .
```

Both directions are proved: an algorithm with this number of queries, and no algorithm with fewer. The gaps $`d\ge5`$ are not treated.

## How the proof works

- **Kernels instead of unitaries.** A kernel on inputs, a function $`K(x,y)`$, is solved with $`0`$ queries if it is a Gram kernel $`\sum_wv_w(x)v_w(y)`$ that vanishes between inputs with different values of $`f`$, and with $`T+1`$ queries if $`K=M_0+\sum_iM_i`$ with Gram kernels $`M_i`$ such that $`M_0+\sum_ix_iy_iM_i`$ is solved with $`T`$ queries (here $`x_i=\pm1`$ are the signs of the bits). If the constant kernel $`1`$ is solved with $`T`$ queries, there is an exact algorithm with $`T`$ queries: families of vectors with the same Gram matrix are exchanged by a unitary.
- **Nested kernels and one query step.** For symmetric functions the kernels are nested: a polynomial in the sums $`s_A(x)=\sum_{i\in A}x_i`$, plus terms $`\frac12\sum_{i,j}(x_i-x_j)(y_i-y_j)`$ times a nested kernel on the remaining variables. One query step is given by levels of weighted pairs of functions $`(u,v)`$; the identity $`m\sum_{l}x_ly_l=s(x)s(y)+\frac12\sum_{i,j}(x_i-x_j)(y_i-y_j)`$ turns such a level into an explicit change of the nested kernel.
- **The recursion of Ambainis, Iraids and Nagaj.** Pad the input to $`m`$ variables so that $`f=1`$ exactly when the sum of all signs is $`\pm4`$. A property $`R(m,\gamma,T)`$ of the kernel $`ss'+\gamma\cdot(\dots)`$ passes from $`m-2`$ to $`m`$ variables at the cost of one query, with $`\gamma`$ replaced by $`\gamma'=\bigl(m^2(m-2)^2\gamma/(1-\gamma)+256\bigr)/(m^2-16)^2`$, as long as $`\gamma\lt 1`$; and a property $`U(m,T)`$ of the constant kernel follows with one more query.
- **The starting subroutine.** The new part is $`R(4,0,2)`$, $`R(6,0,3)`$ and $`R(8,0,4)`$, given by explicit positive definite rational $`2\times2`$ matrices on pairs of polynomial functions of $`s`$. Their correctness is a set of polynomial identities in $`s,s'`$ and a check that the final kernel vanishes between the sums $`\pm4`$ and the others.
- **The recursion never stops.** Starting from $`\gamma_8=0`$, the values $`\gamma_m`$ stay below $`0.055`$ for $`m\le22`$, and from $`m=24`$ on $`\gamma_{m-2}\le2/(m+16)`$ implies $`\gamma_m\le2/(m+18)`$, a polynomial inequality in $`m`$. So $`R(m,\gamma_m,m/2)`$ for every even $`m\ge8`$ and $`U(m,m/2+1)`$ for every even $`m\ge4`$, which with padding to $`2(n-k-2)`$ or $`2(k+2)`$ variables gives the upper bound.
- **Lower bound.** Amplitudes after $`T`$ queries are polynomials of degree at most $`T`$ in the bits; on inputs $`z_B`$ indexed by subsets of a set $`C`$ of variables, an alternating sum with weights $`|B|-4`$ kills every monomial that misses two variables of $`C`$. Fixing $`k`$ ones, or flipping $`k+4`$ ones, gives $`n-k-1`$ and $`k+3`$.

For $`n=8`$, $`k=2`$, $`l=6`$ no padding is needed: the sum of the eight signs is $`8-2|x|`$, which is $`\pm4`$ exactly when $`|x|\in\{2,6\}`$. The starting subroutine $`R(8,0,4)`$ and the main routine of the recursion give $`U(8,5)`$, an algorithm with $`5`$ queries, and the lower bound gives $`\max\{6,6\}-1=5`$.

## Formal verification

Lean proves Theorem 1 in the model above, with unitaries on the query register times an arbitrary finite workspace and with $`Q_E`$ as the least number of queries; it proves the realization of solved kernels by algorithms, the query step, the recursion, the three starting subroutines with their rational matrices and polynomial identities, the bounds on $`\gamma_m`$ for all even $`m`$, and the lower bound. Reading of the source: the properties $`R`$ and $`U`$ are the states of the subroutine and of the main routine of Ambainis, Iraids and Nagaj, where the steps are unitary matrices; the recursion is their Lemma 4 for $`d=4`$ and their Lemma 5, the padding is their Lemma 3, and the lower bound is their Theorem 5; and the record of the literature search of 24 November 2026. Cited from the literature: the definition and Conjecture 1 of Ambainis, Iraids and Nagaj with their Theorems 2, 3 and 5; Theorem 2 of Yao and Ye; the nine certificates of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)). Cited, not read: the semidefinite characterization of exact query algorithms by Barnum, Saks and Szegedy, of which solved kernels are the primal side, as quoted in Lemma 1 of the anonymous note (Anonymous, *Rational certificates for the exact quantum query complexity of nine open cases of EXACT_{k,l}^n (Ambainis-Iraids-Nagaj conjecture)*, version 1.0.0, 20 October 2026, [Zenodo 10.5281/zenodo.23509172](https://doi.org/10.5281/zenodo.23509172)). Argued in the note: the case $`l=n`$ from the case $`k=0`$ of Yao and Ye, by taking complements of the input.

[Exact query complexity of EXACT with gap four](lean/ExactUnbalance/Main.lean#L77 "ExactUnbalance.main") · [Starting subroutine on eight variables](lean/ExactUnbalance/Base.lean#L360 "ExactUnbalance.R_eight") · [The recursion can be continued for ever](lean/ExactUnbalance/Chain.lean#L101 "ExactUnbalance.R_chain") · [Lower bound by an alternating sum](lean/ExactUnbalance/Lower.lean#L137 "ExactUnbalance.lower_bound")

[Guide](GUIDE.pdf) · [Research note](exact-query-unbalance-four.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ExactUnbalance`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
