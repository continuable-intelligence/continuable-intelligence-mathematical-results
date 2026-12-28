# Dimensions of unions of orthonormal bases with extremal spark

We settle the case of all sufficiently large dimensions in Problem 1 of Zhang and Ge. For every number $`d\ge2`$ of bases and every $`m\ge1`$, all sufficiently large real dimensions $`n`$ carry a union of $`d`$ orthonormal bases of $`\mathbb R^n`$ with coherence $`\frac1{(d-1)m}`$ whose spark attains the bound of Gribonval and Nielsen. Conversely, equality forces this coherence and $`n\ge((d-1)m)^2`$. Zhang and Ge ask "For which $`n,d`$, there exists a dictionary $`D`$ in $`\mathbb R^n`$, which is a union of $`d`$ orthonormal bases, such that the spark of $`D`$ attains bound (2)" [Source paper, Problem 1](https://arxiv.org/abs/2401.15571). For each $`d\ge3`$, the next question is which of the finitely many dimensions $`(d-1)^2\le n\lt n_0`$ occur.

## Result

A union $`D`$ of $`d`$ orthonormal bases of $`\mathbb R^n`$ with coherence $`\mu(D)`$, the largest modulus of the inner product of two different columns, has spark $`\eta(D)\ge(1+\frac1{d-1})\frac1{\mu(D)}`$, the bound of Gribonval and Nielsen. The spark is the smallest number of linearly dependent columns.

**Theorem.** Let $`d\ge2`$.
- (a) For every $`m\ge1`$ there is an $`n_0`$ such that for all $`n\ge n_0`$ some union of $`d`$ orthonormal bases of $`\mathbb R^n`$ has coherence $`\frac1{(d-1)m}`$ and spark $`dm`$, so equality holds in the bound.
- (b) If equality holds for a union of $`d`$ orthonormal bases of $`\mathbb R^n`$ with coherence $`\mu`$, then $`\mu=\frac1{(d-1)m}`$ and $`n\ge((d-1)m)^2`$ for some integer $`m\ge1`$.

So for each $`d`$ the dimensions of Problem 1 include all but finitely many positive integers, and none below $`(d-1)^2`$. The theorem asserts the existence of $`n_0`$ without a formula for it.

## How the proof works

- **Flat bases.** Call $`L`$ orthonormal bases of $`\mathbb R^N`$ $`\delta`$-flat if all their coordinates and all inner products across bases are at most $`\delta`$ in modulus. Direct sums of flat families in $`\mathbb R^N`$ and $`\mathbb R^{N'}`$ give a flat family in $`\mathbb R^{N+N'}`$.
- **Flat bases in dimension $`2p^2`$.** For a prime $`p\ge L`$, a rootless binary quadratic form over $`\mathbb F_p`$ and the character $`e^{2\pi iy/p}`$ give mutually unbiased bases of $`\mathbb C^{p^2}`$. Their real and imaginary parts give $`L`$ bases of $`\mathbb R^{2p^2}`$ that are $`\frac1p`$-flat.
- **All large even dimensions.** For primes $`p\lt q`$ larger than $`L`$ and $`1/\delta`$, every $`N\ge p^2q^2`$ is $`cp^2+bq^2`$ with $`b,c\ge0`$, so direct sums give $`\delta`$-flat bases of $`\mathbb R^{2N}`$.
- **Prescribed vectors, and odd dimensions.** In the flat bases, successive reflections place $`dm`$ block vectors with cross inner products $`-\frac1{(d-1)m}`$ and sum zero. Each stage multiplies the other inner products by at most $`81`$. For odd $`n`$ one extra coordinate is added, and its standard vector is rotated in by one more reflection. The block vectors are a dependence of size $`dm`$, and the bound forbids a smaller one.
- **Necessity.** The uncertainty inequality of Gribonval and Nielsen, rewritten as a sum of squares, forces at equality every basis to contribute $`m`$ columns to a shortest dependence, with $`\mu m=\frac1{d-1}`$. A vector of one basis expanded in another gives $`1\le n\mu^2`$, so $`n\ge((d-1)m)^2`$.

For $`d=3`$ the possible coherences are $`\frac12,\frac14,\frac16,\ldots`$ and require $`n\ge4,16,36,\ldots`$ respectively. The lower bound $`n=4`$ is attained for $`d=3`$ and $`m=1`$. More generally, for $`d=2^r+1`$ the cited constructions with $`(n,d)=(q^{2t},q+1)`$ and $`t=1`$ attain $`n=(d-1)^2`$.

## Formal verification

Lean proves both parts of the theorem for every $`d\ge2`$ and $`m\ge1`$, including the $`d=2`$ case in the uniform construction, the bound of Gribonval and Nielsen, the flat bases in dimension $`2p^2`$, their direct sums and their existence in all large even dimensions, the stage induction and the block vectors. Outside Lean is the remark on the literature. It covers the earlier settled cases $`(n,d)=(q^{2t},q+1)`$, $`q=2^r`$ (their consequence for $`d=2^r+1`$ is the note's own), and the origin of the real flat bases in the work of Yang, Zhang, Wen and Feng. It also notes that equality for all $`d\ge3`$ in some dimension, a power of four, is the result of the companion note on when the spark bound is sharp.

**Shared Lean code.** `BasesDim` reuses `Sums`, `Necessity`, `Rotate`, `Field` and `Bound` from the [spark sharpness study](../orthonormal-bases-sharpness/). The adaptations in `Blocks` and `Simplex` allow the coefficient identities to be used from `L = 2` onwards.

[All large dimensions and the necessary conditions](lean/BasesDim/Main.lean#L310 "BasesDim.main") · [Flat bases in all large even dimensions](lean/BasesDim/Good.lean#L148 "BasesDim.exists_good") · [From flat bases to equality](lean/BasesDim/Main.lean#L69 "BasesDim.attains_of_good") · [The dimension bound](lean/BasesDim/Main.lean#L283 "BasesDim.sq_le_of_attains")

[Guide](GUIDE.pdf) · [Research note](orthonormal-bases-dimensions.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BasesDim`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
