# Coprime mappings between long intervals on lines in quadratic rings

We prove the prediction of Carlos, Iwanojko, Keller and Robertson for the nine imaginary quadratic fields of class number one exactly as they posed it for primitive lines of nonzero determinant, and in a wider ring setting: if $`\mathbb Z[\omega]`$, $`\omega^2=a+b\omega`$, has a discriminant $`b^2+4a`$ that is not a square, then a line of the ring has a bound $`B_L`$ beyond which any $`n`$ consecutive elements of the line map bijectively and coprimely onto the next $`n`$ if and only if the line is primitive and its determinant is nonzero. In their Section 5 the authors give the lines with coprime mappings for all lengths, "predict that a bound $`B_L`$ will similarly exist" for the fields other than $`\mathbb Q(i)`$, and find the existence of such mappings between sufficiently long intervals plausible for all nine fields. [Source paper, §5](https://doi.org/10.5281/zenodo.8349070)

## Result

Let $`\mathcal O=\mathbb Z[\omega]`$ with $`\omega^2=a+b\omega`$ and discriminant $`D=b^2+4a`$. Two elements of $`\mathcal O`$ are coprime if they generate the unit ideal. For $`\alpha_0=a_0+b_0\omega`$ and $`\delta=c+d\omega`$ with $`\gcd(c,d)=1`$ the elements $`\alpha_k=\alpha_0+\delta k`$, $`k\in\mathbb Z`$, form a line $`L`$; it is primitive if $`\alpha_0,\delta`$ are coprime, and its determinant is $`\Delta=a_0d-b_0c`$.

**Theorem 1.** Let $`D`$ not be a square, and let $`L`$ be a primitive line with $`\Delta\ne0`$. There is $`B`$ such that for all $`n\gt B`$ and all $`k\in\mathbb Z`$ there is a bijection

```math
f:\{\alpha_k,\dots,\alpha_{k+n-1}\}\to\{\alpha_{k+n},\dots,\alpha_{k+2n-1}\}\quad\text{with }\alpha\text{ and }f(\alpha)\text{ coprime for every }\alpha .
```

**Corollary 2.** Let $`D`$ not be a square. Such a bound exists if and only if $`L`$ is primitive and $`\Delta\ne0`$. This holds in particular for $`D=-3,-4,-7,-8,-11,-19,-43,-67,-163`$.

The nine discriminants are those of the rings of integers of the imaginary quadratic fields of class number one, reached with $`(a,b)=(-1,1),(-1,0),(-2,1),(-2,0),(-3,1),(-5,1),(-11,1),(-17,1),(-41,1)`$; in these rings coprime means having no common prime divisor. Real quadratic rings such as $`\mathbb Z[\sqrt2]`$ are covered too. A primitive line with $`\Delta=0`$ is $`\{\delta k\}`$ with a unit $`\delta`$; for $`D=-4`$ these are the real and the imaginary line, for $`D=-3`$ three lines. The bound is not made explicit.

## How the proof works

- **Integers decide coprimality.** With $`Q(k)`$ the norm of $`\alpha_k`$: if $`\gcd(j-i,Q(i))=1`$, then $`\alpha_i`$ and $`\alpha_j`$ are coprime. Since $`4(x^2+bxy-ay^2)=(2x+by)^2-Dy^2`$, a prime modulo which $`D`$ is not a square divides $`Q(k)`$ only if it divides $`\Delta`$. Hence every *inert* difference, a positive integer whose primes are all non-residue primes for $`D`$ and do not divide $`\Delta`$, joins coprime elements.
- **Inert primes exist in a residue class.** Quadratic reciprocity and Dirichlet's theorem give coprime $`q,r`$ with $`D`$ a non-square modulo every prime $`p\equiv r\pmod q`$; this replaces the class $`3`$ modulo $`4`$ of the Gaussian case.
- **At most two marked classes.** For every odd prime $`p`$ the $`k`$ with $`p\mid Q(k)`$ lie in at most two classes modulo $`p`$, because $`Q`$ stays a nonzero quadratic polynomial modulo $`p`$ on a primitive line. With only this bound, the second moment of $`\rho(x)=\prod(1-1/p)`$ over the marking primes $`p\lt z`$ gives $`\sum\rho^{-2}\le2.93N+16^z`$; for vertices of degree near $`N/2`$ the note replaces it by a count of residue patterns modulo $`15`$ with a twelfth moment, which bounds the number of $`x`$ with $`\rho(x)\le\frac{401}{800}`$ by $`0.388N+16^z+5`$.
- **Descent, Hall and the scale.** As for Gaussian lines, a good length $`m\le n`$ with $`m+n`$ inert makes $`n`$ good, so one interval $`[B,1.02B]`$ of good lengths suffices; Hall's theorem on progressions of opposite parity with the degree bounds makes each such length good once two windows of differences hold many inert numbers, which happens at infinitely many scales by the lower bound for $`\sum\Lambda(n)n^{-1-s}`$ over a residue class.

For example, in $`\mathbb Z[\sqrt{-2}]`$ ($`D=-8`$) the line $`\alpha_k=(1+k)+k\sqrt{-2}`$ has $`\Delta=1`$ and $`Q(k)=3k^2+2k+1`$. The primes $`5`$ and $`7`$ are inert, so the length $`4`$ is good: shift the first three elements by $`5`$ and the last one by $`1`$; the split prime $`11`$ marks the two classes $`k\equiv6,8\pmod{11}`$, with $`Q(6)=121`$ and $`Q(8)=209`$.

## Formal verification

Lean proves Theorem 1 over Mathlib's `QuadraticAlgebra ℤ a b`, for all integers $`a,b`$ with $`b^2+4a`$ not a square, with coprimality as generation of the unit ideal; it proves Corollary 2 with the nine discriminants and every lemma of the note: the reduction to integers, the residue class of non-residue primes, the descent and base interval, the sieve, the moments, the pattern count, the degree criterion, the windows with Hall's theorem, and the choice of scale. Theorem 11, the prediction and the sentence on the nine fields from Sections 4 and 5 of the source are cited, with our reading of which rings and lines the source considers; the Gaussian case is the companion result on Gaussian lines.

**Shared Lean code.** The `Sieve`, `MulDense` and `Hall` modules of `QuadraticLine` reuse the proof code of the [Gaussian-line study](../gaussian-line-coprime-mappings/) under a new namespace. Other arguments, including those in `Base`, `Moments` and `Scales`, are adapted to the quadratic setting.

[Long intervals on primitive lines of nonzero determinant](lean/QuadraticLine/Main.lean#L337 "QuadraticLine.main") · [A bound exists exactly for these lines](lean/QuadraticLine/Extras.lean#L108 "QuadraticLine.bound_iff") · [The nine fields of class number one](lean/QuadraticLine/Extras.lean#L146 "QuadraticLine.class_number_one") · [Residue patterns modulo 15](lean/QuadraticLine/Patterns.lean#L97 "QuadraticLine.pattern_count")

[Guide](GUIDE.pdf) · [Research note](quadratic-line-coprime-mappings.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `QuadraticLine`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
