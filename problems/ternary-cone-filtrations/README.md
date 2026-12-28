# Strict inclusions between cones of ternary forms along a monomial order

We settle the case of ternary forms of degree $`2d\ge6`$ of the question of Goel, Hess and Kuhlmann on their chain of cones between the sums of squares and the nonnegative forms, "which properties of a monomial order influence the occurence of cone equalities and inequalities, and how?": for every monomial order with $`x_0\gt x_1\gt x_2`$, the cones of the initial segments are the sums of squares as long as the segment ends before $`v=x_0^{d-2}x_2^2`$, every later monomial enlarges the cone strictly, and so does $`v`$ itself when $`x_1^3\gt x_0x_2^2`$. Corollary 2 independently answers the question of their Example 3.2 on ternary decics, "it is not clear how many of these inclusions are strict and which ones": exactly ten of the eighteen inclusions are strict, namely the last ten. [Source paper, Example 3.2](https://arxiv.org/abs/2411.06468v1)

The filtration in Example 3.2, including all ten strict inclusions, was previously determined by Keito Takeyama, “Exact Cone Filtration of Example 3.2 (Ternary Decics) in Toric Separating Cones ([arXiv:2411.06468](https://arxiv.org/abs/2411.06468))”, Zenodo v1.0.0, 11 December 2026, DOI [10.5281/zenodo.25076097](https://doi.org/10.5281/zenodo.25076097) (see the report, Sections 2–4). The [sntntHb/toric-example32-separations-lean4](https://github.com/sntntHb/toric-example32-separations-lean4/commit/0adeccda00df31e318766c46daa9b14c96a65a0d) repository contains the result in its initial commit `0adeccd` dated 9 December 2026. Our [first commit for this result](https://github.com/continuable-intelligence/continuable-intelligence-mathematical-results/commit/13e636ec9a7e695b98db112f79be6d94654793c5) is dated 11 December 2026. Theorem 1 treats every ternary degree $`2d\ge6`$ and every order with $`x_0\gt x_1\gt x_2`$, with the stated condition at $`v`$.

## Result

Let $`d\ge3`$ and let $`I`$ be the set of the monomials of degree $`d`$ in $`x_0,x_1,x_2`$. For $`M\subseteq I`$ let $`V(M)`$ be the Zariski closure of

```math
H(M)=\{z\in\mathbb C^I:\ \exists x\in\mathbb C^3\ \ z_\alpha=x^\alpha\ \text{for}\ \alpha\in M\},
```

where the coordinates outside $`M`$ are free, and let $`C(M)`$ be the set of the forms $`f`$ of degree $`2d`$ that have a symmetric matrix $`A`$ with $`f(x)=\sum_{\alpha,\beta\in I}A_{\alpha\beta}x^{\alpha+\beta}`$ and $`\sum A_{\alpha\beta}z_\alpha z_\beta\ge0`$ at all real points of $`V(M)`$. These are the cones of the source: $`C(M)`$ contains the cone $`\Sigma`$ of sums of squares of forms of degree $`d`$, grows with $`M`$, and $`C(I)`$ is the cone of nonnegative forms. Fix a monomial order with $`x_0\gt x_1\gt x_2`$, put $`M_{\gt m}=\{\alpha\in I:\alpha\gt m\}`$, $`M_{\ge m}=M_{\gt m}\cup\{m\}`$ and $`v=x_0^{d-2}x_2^2`$.

**Theorem 1.** For every such order and every $`d\ge3`$:

1. if $`m\gt v`$, then $`C(M_{\ge m})=\Sigma`$;
2. if $`m\lt v`$, then $`C(M_{\gt m})\subsetneq C(M_{\ge m})`$;
3. if $`x_1^3\gt x_0x_2^2`$, then $`C(M_{\gt v})\subsetneq C(M_{\ge v})`$.

**Corollary 2.** In the example of the source ($`d=5`$, the monomials compared first by $`\alpha_0+\alpha_1`$ and then by $`\alpha_0`$, the cones $`C_0\subseteq\dots\subseteq C_{18}`$ indexed as there) one has $`C_0=\dots=C_8=\Sigma`$, and the ten inclusions $`C_8\subsetneq C_9\subsetneq\dots\subsetneq C_{18}`$ are strict.

In the remaining case $`x_1^3\lt x_0x_2^2`$ of the inclusion at $`v`$, the segment $`M_{\ge v}`$ consists of the products of $`x_0^{d-2}`$ with the six quadratic monomials, and the note shows $`C(M_{\ge v})=\Sigma`$ from the elimination lemma below and Hilbert's theorem on nonnegative ternary quartics (cited, not read). So the number of strict inclusions is the number of monomials smaller than $`v`$, plus one if $`x_1^3\gt x_0x_2^2`$. Forms in more than three variables are not treated.

## How the proof works

Write $`(a,b)`$ for the monomial $`x_0^{d-a-b}x_1^ax_2^b`$. In a monomial order with $`x_0\gt x_1\gt x_2`$, replacing $`x_2`$ by $`x_1`$, $`x_1`$ by $`x_0`$ or $`x_2`$ by $`x_0`$ makes a monomial greater; so every $`(a,b)`$ with $`b\ge2`$ is at most $`v=(0,2)`$.

- **Elimination of the free coordinates.** If $`f\in C(M)`$, then $`f=\sum h_k^2+g`$ with forms $`h_k`$ of degree $`d`$ and a form $`g\ge0`$ that has a Gram matrix supported on $`M\times M`$: a quadratic form that is nonnegative for every value of a free coordinate $`\zeta`$ is $`\delta\zeta^2+2\zeta\ell+r`$, and one splits off $`\delta(\zeta+\ell/\delta)^2`$. For $`M=M_{\gt m}`$ the monomial $`m^2`$ does not occur in $`g`$. Hence $`f\notin C(M_{\gt m})`$ as soon as $`m^2`$ occurs in $`f`$ and in no square $`h^2\le f`$.
- **Equalities.** Before $`v`$ every exponent has $`b\le1`$, so the remaining form $`g`$ is quadratic in $`x_2`$ on the chart $`x_0=1`$. A polynomial $`A+Bt+Ct^2`$ with $`A,B,C\in\mathbb R[y]`$ that is nonnegative for all real $`y,t`$ is a sum of squares of polynomials $`a+ct`$ (an induction on $`\deg C+\deg(4AC-B^2)`$). This gives part 1.
- **Triangles.** If $`p,q,c\gt m`$, $`m+p+q=3c`$ and $`m-c`$, $`p-c`$ form a basis of $`\mathbb Z^2`$, then $`x^{2m}+x^{2p}+x^{2q}-3x^{2c}`$ lies in $`C(M_{\ge m})`$ (on $`V(M_{\ge m})`$ one has $`z_mz_pz_q=z_c^3`$, and the inequality of the means applies) and not in $`C(M_{\gt m})`$ (a square below it cannot contain $`m^2`$, by growth in the Laurent variables $`U=x^{m-c}`$, $`W=x^{p-c}`$ and the four zeros $`(\pm1,\pm1)`$). Motzkin's form is the case $`m=(a,b)`$, $`a\ge1`$, $`b\ge2`$; other triangles cover $`a=0`$, $`b\ge3`$, the monomial $`v`$ when $`x_1^3\gt x_0x_2^2`$, and the row $`b=0`$ with odd $`a`$.
- **The row $`b=1`$.** For $`m=(a,1)\lt v`$ the form $`y^2+t^4+yG(y)t^2`$ with $`G(y)=2T_{2a-1}(y+\cos(3\pi/(4a-2)))`$, built from a Chebyshev polynomial, separates the two cones: $`2|y|+yG(y)\ge0`$ has $`a+1`$ zeros, too many for the coefficient of $`t`$ in a square below the form.
- **The row $`b=0`$ with even $`a`$.** For $`m=(4+2j,0)`$ an explicit nonnegative form $`F(Y,s)=4Y^2(Y^2-1)^2+Y^2(Y^2-1)s(s-2)+s^2(s-2Y^2)^2`$, shifted and rescaled, contains $`m^2`$ with coefficient $`4`$, and its zeros $`(\pm1,0)`$, $`(\pm1,-2)`$ force every square below it to miss $`m^2`$.

**The example.** For the order of Corollary 2, $`x_1^3\gt x_0x_2^2`$ because $`x_1^3`$ has the larger $`\alpha_0+\alpha_1`$; the eleven monomials before $`v=x_0^3x_2^2`$ are those with exponent of $`x_2`$ at most $`1`$, and nine monomials come after $`v`$. So nine strict inclusions come from part 2 and one from part 3. At $`v`$ the triangle $`m=(0,2)`$, $`p=(3,0)`$, $`q=(0,1)`$, $`c=(1,1)`$ gives (substituting $`d=5`$) the form $`x_0^4\,(x_1^6+x_0^4x_2^2+x_0^2x_2^4-3x_0^2x_1^2x_2^2)`$, which separates $`C_8=\Sigma`$ from $`C_9`$.

## Formal verification

In [Takeyama’s treatment of Example 3.2](https://doi.org/10.5281/zenodo.25076097), the ten strict inclusions from $`C_8`$ to $`C_{18}`$ leave nine strictly intermediate cones $`C_9,\ldots,C_{17}`$. His Lean file gives the ten strict separations and a decomposition at $`C_8`$. His report completes the proof that $`C_8=\Sigma`$ over the reals. We have not independently checked his build. Corollary 2 independently proves the entire decic filtration in Lean, including $`C_0=\cdots=C_8=\Sigma`$.

Lean proves Theorem 1 and Corollary 2 with the definitions of the source taken literally: the real points of the Zariski closure are the real common zeros of all homogeneous complex polynomials vanishing on $`H(M)`$, and the cones are defined through Gram matrices. It also proves the five lemmas behind them (elimination, the sums-of-squares lemma, the triangle, the row $`b=1`$ and the row $`b=0`$). The case $`x_1^3\lt x_0x_2^2`$ of the inclusion at $`v`$ and the count of the strict inclusions are argued in the note outside Lean, from the elimination lemma and Hilbert's theorem on ternary quartics (cited, not read). The note also remarks that part 1 follows from Proposition 3.2 of Goel, Hess and Kuhlmann together with the theorem of Blekherman, Smith and Velasco on varieties of minimal degree, and that the place of the first strict inclusion can be derived from Theorem 6.3 of the latter; that all later inclusions are strict was known for the lexicographic order (Goel, Hess and Kuhlmann). The bound of at most 13 cones strictly between $`\Sigma`$ and the nonnegative forms in the example is from the source; Corollary 2 gives exactly 9.

[Strictness along every monomial order](lean/TernaryCones/Main.lean#L175 "TernaryCones.main") · [Ten strict inclusions in the decic example](lean/TernaryCones/Example.lean#L174 "TernaryCones.example_main") · [The triangle form separates the two cones](lean/TernaryCones/Triangle.lean#L150 "TernaryCones.triangle_notMem") · [Equality before the monomial v](lean/TernaryCones/Equality.lean#L62 "TernaryCones.cone_eq_sumsOfSquares")

[Guide](GUIDE.pdf) · [Research note](ternary-cone-filtrations.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TernaryCones`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
