# Minimum positive realization order at quarter-turn poles

H. Taghavian and J. Sjölund study minimum-size positive Markov realizations (CDC 2025, [arXiv:2502.21102v3](https://arxiv.org/abs/2502.21102v3)). This note treats sequences with reduced transfer denominator $`(z-1)(z^2+r^2)`$. A positive realization of size $`n`$ writes the sequence as $`h_j=c^{\mathsf T}A^j b`$ with entrywise nonnegative $`A,b,c`$ and $`n`$ states. [Source paper](https://arxiv.org/abs/2502.21102v3)

At $`r^2=1/3`$, a three-state positive realization exists exactly when all three quantities

```math
h_0,\qquad (3h_1-h_0)/2,\qquad (9h_2-6h_1+h_0)/4
```

are nonnegative. The poles can thus stay fixed while the minimum positive order changes. For the family with transfer function $`G_{r,a}(z)=1/(z-1)+(a/r^2)/(z^2+r^2)`$, $`0\lt a\le1`$, at this same radius the minimum is three when $`a\le2/9`$ and four when $`a\gt 2/9`$. These orders and the transition for the cosine family follow from Kevin Fathi’s earlier classification. We give Lean proofs and explicit Hankel rank certificates.

## From poles to a realization

A realization factors each finite Hankel block $`H_{ij}=h_{i+j}`$ into rows $`c^{\mathsf T}A^i`$ and columns $`A^j b`$. With the stated reduced denominator the leading three-by-three block is nonsingular, so three states are necessary. If a three-state realization exists, Cayley–Hamilton supplies a monic recurrence. The nonsingular block forces that recurrence to coincide with the reduced denominator. In particular $`\mathop{\mathrm{tr}}\nolimits A=1`$ and $`\mathop{\mathrm{tr}}\nolimits(A^2)=1-2r^2`$.

For entrywise nonnegative $`A`$, expanding the trace gives $`\mathop{\mathrm{tr}}\nolimits(A^2)\ge\sum_i A_{ii}^2\ge(\mathop{\mathrm{tr}}\nolimits A)^2/3`$. Hence $`r^2\le1/3`$. At the boundary equality forces the three diagonal entries to be $`1/3`$. The matrix $`P=(3A-I)/2`$ is then nonnegative, and its first three input–output moments must be nonnegative. Expanding them in powers of $`A`$ produces the three quantities displayed above.

Conversely, call those quantities $`m_0,m_1,m_2`$. Take $`P`$ to be the cyclic permutation of the three coordinate vectors, take $`A=(I+2P)/3`$, and set $`b=e_1`$, $`c=(m_0,m_1,m_2)^{\mathsf T}`$. This is an explicit positive realization. Matching the first three moments and the recurrence proves equality at every subsequent index.

## Formal scope

[Fathi’s working paper](https://doi.org/10.5281/zenodo.24047297) appeared in [v1 on 8 November 2026](https://doi.org/10.5281/zenodo.24047298) and [v8 on 19 November 2026](https://doi.org/10.5281/zenodo.24356987). We cite both versions as unrefereed work. They predate the checks on 27 November and the first publication of this record on 2 December 2026. The numbers below refer to the v8 companion “Positive Realization. Structural Methods and Exact Minimum Problems”.

Theorem 68.1 gives a general three-state test for nonnegative responses of degree three with one positive real pole and a nonreal conjugate pair of no larger modulus. For $`q=r^2`$, Proposition 77.2 and Theorem 78.1 give the order transition for $`F_r(z)=1/(z-1)+(z/4)/(z^2+r^2)`$. At $`q=1/3`$ our three quantities are the left sides of (78.5) in Theorem 78.4 multiplied by $`1,3/2,9/4`$. Remark 78.5 gives the matrix $`(I+2P)/3`$ up to permutation and diagonal similarity. For $`G_{r,a}`$ the third inequality is $`4/9-2a\ge0`$. This gives the threshold $`a=2/9`$ by substitution.

The Lean proof starts from the reduced denominator and checks the all-index realization without assuming nonnegativity of the sequence in advance. It proves that every finite rectangular Hankel block for $`F_r`$ has nonnegative rank at most three, with equality for the leading three-by-three block. For $`G_{r,a}`$ a Sperner argument gives nonnegative rank four for the leading four-by-four block and positive order four for $`0\lt r\le1`$, $`0\lt a\le1`$ when $`(1-a)(1+a/r^2)\lt1/9`$. Lean also verifies the strictly positive witness at $`a=1-[18(1+r^{-2})]^{-1}`$, the least controllable Markov companion order $`N_{\mathrm{M}}=4`$ for both families and preservation of orders and ranks under positive rescaling. The four-state companion is the case $`\mu=-q`$ of Fathi’s Theorem 79.1. See §4 of the note for the comparison.

[Three-state criterion at the boundary radius in Lean](lean/PositiveRealizationOrder/Reciprocal.lean#L117)

[Guide](GUIDE.pdf) · [Research note](positive-realization-order.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

With Elan and Git installed, build the proof from this directory.

```sh
cd lean
lake exe cache get
lake build
```
