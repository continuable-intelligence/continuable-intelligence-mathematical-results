# Unions of orthonormal bases with extremal spark

For every number $`L\ge3`$ of bases we answer the question of Gribonval and Nielsen exactly as they posed it: there are unions of $`L`$ orthonormal bases whose coherence $`M`$ and spark $`Z`$ satisfy $`MZ=1+1/(L-1)`$, over the reals and over the complex numbers, so the value of their bound is attained and not only approached. Gribonval and Nielsen proved $`MZ\ge1+1/(L-1)`$ and wrote that for $`L\ge3`$ it seems open whether $`MZ`$ can be arbitrarily close to this value [Source paper, Lemma 3 and p. 8](https://hal.science/inria-00071943). Shen, Yu, Shen and Li attained it over the reals for $`L=2^r+1`$ in dimension $`(L-1)^2`$ [Prior case L = 2^r + 1, Theorem I.1](https://arxiv.org/abs/2109.07782). We did not find the other values of $`L`$ in a search of 24 November 2026.

This construction treats $`m=1`$ in the [sharpness theorem](../orthonormal-bases-sharpness/). For $`M\lt1/(L-1)`$, equality occurs for some union in some dimension over either field exactly when $`M=1/((L-1)m)`$ for an integer $`m\ge2`$. The [dimension theorem](../orthonormal-bases-dimensions/) gives equality in all sufficiently large real dimensions for each fixed $`L,m`$.

## Result

A union $`D`$ of $`L`$ orthonormal bases of $`\mathbb R^N`$ or $`\mathbb C^N`$ has coherence $`M(D)`$, the largest modulus of the inner product of two different columns, and spark $`Z(D)`$, the smallest number of linearly dependent columns. For every such union with $`L\ge2`$, $`MZ\ge1+1/(L-1)`$.

**Theorem.**
- (a) For every $`L\ge3`$, over $`\mathbb R`$ and over $`\mathbb C`$, there are a dimension $`N`$ and $`L`$ orthonormal bases whose union has spark $`L`$ and coherence $`1/(L-1)`$, so $`MZ=1+1/(L-1)`$.
- (b) If $`L-1`$ is a prime power, such bases exist in $`\mathbb C^N`$ with $`N=(L-1)^2`$.
- (c) If $`L-1`$ is a power of two, such bases exist in $`\mathbb R^N`$ with $`N=(L-1)^2`$.

Two orthonormal bases always have $`NM^2\ge1`$, so $`(L-1)^2`$ is the least possible dimension for these bases. The general bound $`Z\ge1+1/M`$ coincides with the bound of Gribonval and Nielsen exactly when $`M=1/(L-1)`$.

## How the construction works

- **A form without zeros.** Over a field $`\mathbb F`$ with $`q`$ elements some $`t`$ makes $`x^2+x+t`$ rootless. Then $`Q(x)=x_1^2+x_1x_2+tx_2^2`$ vanishes on $`\mathbb F^2`$ only at $`0`$, and its polar part $`Q(x+h)-Q(x)-Q(h)`$ is a nonzero linear functional for $`h\ne0`$.
- **Bases from characters.** With a nontrivial additive character $`\chi`$, the vectors $`v_{a,b}(x)=q^{-1}\chi(aQ(x)+b\cdot x)`$ form, for each $`a\in\mathbb F`$, an orthonormal basis of a space of dimension $`q^2`$. The quadratic character sums have modulus $`q`$, so vectors of different bases, and of the standard basis, have inner products of modulus $`1/q`$.
- **A short dependence.** $`\sum_av_{a,0}=e_0`$, because $`q^{-1}\sum_a\chi(aQ(x))`$ is $`1`$ at $`x=0`$ and $`0`$ elsewhere. So the $`q`$ bases and the standard basis ($`L=q+1`$) have $`L`$ dependent columns, while coherence $`1/q`$ makes any $`q`$ columns independent. This gives (b), and (c) with a real character in characteristic $`2`$.
- **Every $`L`$.** Take $`L`$ bases from a large field of characteristic $`2`$ and the vertices $`s_l`$ of a regular simplex ($`\langle s_l,s_{l'}\rangle=-1/(L-1)`$, $`\sum_ls_l=0`$) spread over $`L`$ coordinates. A reflection of each basis that moves one of its vectors onto $`s_l`$ changes the other inner products by a small amount, so the coherence becomes $`1/(L-1)`$ and the $`L`$ vectors $`s_l`$ are the shortest dependence.

For $`L=3`$ over $`\mathbb F_2`$, with $`t=1`$ and $`\chi(y)=(-1)^y`$, the twelve columns in $`\mathbb R^4`$ are the standard basis, the Hadamard basis and the Hadamard basis with signs $`(1,-1,-1,-1)`$. Every inner product across bases is $`\pm\tfrac12`$, and $`v_{0,0}+v_{1,0}=e_0`$. So $`M=\tfrac12`$, $`Z=3`$ and $`MZ=\tfrac32`$.

## Formal verification

Lean proves all three parts of the theorem, the bound of Gribonval and Nielsen with its proof, the dimension bound $`NM^2\ge1`$ and every lemma of the construction, including the reflection estimates. The four-dimensional case $`L=3`$ is checked as an instance. The literature remark is not part of the Lean project: it cites the earlier real cases, Problem 1 of Zhang and Ge, and the later sentence of Gribonval and Nielsen on sharpness for three or more bases, and argues that Theorem I.1 of Shen, Yu, Shen and Li gives (b) for powers of two at once.

**Shared Lean code.** `BasesSpark` shares the `Sums` and `Rotate` proofs with the [spark sharpness study](../orthonormal-bases-sharpness/) under a different namespace. Parts of its `Field`, `Extras` and `Main` modules also use arguments from that study.

[Equality for every L, over the reals and complex numbers](lean/BasesSpark/Main.lean#L295 "BasesSpark.main") · [Bound of Gribonval and Nielsen](lean/BasesSpark/Extras.lean#L86 "BasesSpark.le_coherence_mul_spark") · [Prime-power case in dimension (L-1)^2](lean/BasesSpark/Field.lean#L232 "BasesSpark.extremal_complex_primePow") · [Every L by reflections](lean/BasesSpark/Main.lean#L172 "BasesSpark.exists_real")

[Guide](GUIDE.pdf) · [Research note](orthonormal-bases-spark.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BasesSpark`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
