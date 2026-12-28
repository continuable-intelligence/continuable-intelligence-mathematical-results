# Rational parameters for mortality of a pair of matrices

Fix a rational $`2\times2`$ matrix $`H`$ with four nonzero entries. Only finitely many rational parameters $`\rho`$ make the pair $`A_\rho,B_H`$ below mortal, meaning that some nonempty word in the two matrices equals zero. We give explicit bounds on the absolute value and denominator of every such $`\rho`$.

[O. Bournez and M. Branicky, Problem 14](https://www.lix.polytechnique.fr/~bournez/load/Chapitre-Mortality.pdf) describe matrix mortality in low dimensions. We formulate a parameter problem for the family $`\{A_\rho,B_H\}`$ by fixing $`H`$ and varying $`\rho`$. The general decision problem for pairs of matrices lies outside this result.

## Our contribution

- **An orbit criterion and short witnesses.** For invertible $`H`$ we reduce mortality to the vanishing of one entry along a two-dimensional orbit. We also give two sufficient conditions for mortality that apply to singular $`H`$ as well (Part I, Theorem 1, `main` in `PairMortalityOrbit`).
- **An obstruction for words of every length.** We construct a $`p`$-adic invariant for the entire family of plane matrices indexed by nonnegative exponents (Part I, Lemma 7, `not_mortal_of_trap`). Letting the invariant depend on $`\rho`$ and $`H`$ gives a stronger exclusion test and bounds the denominator of a mortal parameter (Part II, Lemma 8 and Corollary 2, `not_mortal_of_padic`, `den_dvd`).
- **A finite set of candidates.** An invariant cone over the reals rules out large $`\lvert\rho\rvert`$. Combining this with the denominator bound proves finiteness for every $`H`$ with four nonzero entries, including rank-one matrices (Part II, Theorem 1 and Lemma 9, `finite_mortal`, `not_mortal_of_large`).

The orbit reduction uses the factorization identity of J. Cassaigne, V. Halava, T. Harju and F. Nicolas ([Lemma 6](https://arxiv.org/abs/1404.0644v3)). The technique of a common invariant defined by valuations appears for a fixed finite family in the work of Quartz, Shevchenko, De Sterck and Liu ([Section 5.1](https://arxiv.org/abs/2611.06562v1)).

**Mortality in dimension two.** The question about arbitrary finite families of $`2\times2`$ integer matrices was open in the 1999 account and in [Cassaigne et al., Section 5.1](https://arxiv.org/abs/1404.0644v3) (2014). In their [preprint of 4 November 2026, Theorem 1.1 and Corollary 1.2](https://arxiv.org/abs/2611.06562v1), Quartz, Shevchenko, De Sterck and Liu prove that mortality is undecidable for families of exactly 5,799 distinct $`2\times2`$ integer matrices. They fix 5,798 nonsingular matrices and vary one rank-one matrix. This settles the general problem $`M_2`$, called Mortality(2) by Bournez and Branicky.

The result does not decide $`M_3(2)`$ (mortality for pairs of rational $`3\times3`$ matrices), $`R_2(2)`$ (whether two $`2\times2`$ matrices generate a product with a zero in its upper-right corner), or mortality for the family $`\{A_\rho,B_H\}`$ studied here. In the notation of [Cassaigne et al., Section 1.2](https://arxiv.org/abs/1404.0644v3), the number in parentheses bounds the number of generators. Clearing denominators scales each product by a nonzero factor, so integer and rational inputs give equivalent decision problems.

## Result

For $`H=(h_{ij})\in M_2(\mathbb Q)`$ let

```math
A_\rho=\mathrm{diag}(1,1,\rho),\qquad
B_H=\begin{pmatrix}
h_{11}&h_{12}&h_{12}\\
h_{21}&h_{22}&h_{22}\\
-h_{21}&-h_{22}&-h_{22}
\end{pmatrix},\qquad
D(t)=\mathrm{diag}(1,t).
```

**Part I, Theorem 1.** If $`\det H\ne0`$, mortality is equivalent to the existence of $`m\ge0`$ and positive integers $`j_1,\ldots,j_m`$ such that

```math
\bigl(H D(1-\rho^{j_1})H\cdots D(1-\rho^{j_m})H\bigr)_{11}=0.
```

The empty sequence gives $`h_{11}=0`$. One exponent gives $`h_{11}^2+(1-\rho^j)h_{12}h_{21}=0`$ for some $`j\ge1`$. Either equality suffices for mortality without invertibility. In the opposite direction, if all entries of $`H`$ are nonzero and their $`p`$-adic valuations weakly decrease along each row and down each column, then $`v_p(\rho)\lt0`$ excludes mortality.

**Part II, Theorem 1 and Corollary 2.** Assume all entries of $`H`$ are nonzero. Mortality is impossible if, for some prime $`p`$,

```math
v_p(\rho)\lt0,\qquad
v_p(\rho)+2v_p(h_{22})\lt v_p(h_{12}h_{21}),\qquad
v_p(\rho)+v_p(h_{12}h_{21})\lt2v_p(h_{11}).
```

Write $`\mathrm{num}(x)`$ for the numerator in lowest terms and put

```math
\begin{aligned}
 K&=\max\left(\left\lvert\frac{h_{11}}{h_{21}}\right\rvert,\,2\left\lvert\frac{h_{12}}{h_{22}}\right\rvert\right),\\
 \theta(H)&=1+\frac{2K(\lvert h_{11}\rvert+K\lvert h_{21}\rvert)}{\lvert h_{12}\rvert},\\
 N(H)&=\left\lvert\mathrm{num}\left(\frac{h_{22}^2}{h_{12}h_{21}}\right)\right\rvert
 \left\lvert\mathrm{num}\left(\frac{h_{12}h_{21}}{h_{11}^2}\right)\right\rvert.
\end{aligned}
```

Every mortal parameter $`\rho=a/b`$ in lowest terms with $`b\gt0`$ satisfies $`b\mid N(H)`$ and $`\lvert a\rvert\lt b\theta(H)`$. These bounds produce a finite list. Deciding membership in the mortal subset of that list remains a separate problem.

## How the proof works

Factor $`B_H=CL`$ through a plane. The blocks between successive copies of $`B_H`$ become $`LA_\rho^k C=D(1-\rho^k)H`$. For invertible $`H`$, cutting a zero product at the rank-one blocks gives the orbit criterion. Conversely a vanishing upper-left entry can be placed between two rank-one blocks to produce a zero product.

To exclude mortality, start with the first column of $`H`$ and apply $`u\mapsto H(u_1,(1-\rho^k)u_2)^\mathsf{T}`$. At each prime dividing the denominator of $`\rho`$, the identity $`v_p(1-\rho^k)=k v_p(\rho)`$ for $`k\ge1`$ separates the valuations of the two summands in each coordinate. Under the two strict inequalities in Part II the first coordinate stays nonzero. The failure of these inequalities at a mortal parameter bounds each denominator exponent. Over the reals a two-sided bound on $`\lvert u_1/u_2\rvert`$ gives the independent estimate $`\lvert\rho\rvert\lt\theta(H)`$.

## Formal verification

The two projects formalize the numbered statements of their respective parts. The first proves both directions of the orbit reduction. The second proves finiteness directly from the plane reduction and the two invariants. The tables in the [Guide](GUIDE.pdf) connect the intermediate lemmas with their declarations.

| Statement | What it says | Lean declaration |
| --- | --- | --- |
| Part I, Theorem 1 | Orbit equivalence, the valuation obstruction and short witnesses. | [`Main.lean:28`](lean/PairMortalityOrbit/PairMortalityOrbit/Main.lean#L28 "PairMortalityOrbit.main") `main` |
| Part I, Theorem 1(3) | Either short witness gives a zero product, including for singular H. | [`Main.lean:17`](lean/PairMortalityOrbit/PairMortalityOrbit/Main.lean#L17 "PairMortalityOrbit.mortal_of_witness") `mortal_of_witness` |
| Part I, Lemma 3 | A factorization of the singular generator reduces the product problem to smaller matrices. | [`Transfer.lean:110`](lean/PairMortalityOrbit/PairMortalityThree/Transfer.lean#L110 "PairMortalityThree.mortal_pair_iff") `mortal_pair_iff` |
| Part I, Lemma 4 | Mortality of the pair is equivalent to mortality of the plane family. | [`Orbit.lean:54`](lean/PairMortalityOrbit/PairMortalityOrbit/Orbit.lean#L54 "PairMortalityOrbit.mortal_iff_member") `mortal_iff_member` |
| Part I, Lemma 5(i) | A vanishing upper-left entry gives a zero product. | [`Orbit.lean:74`](lean/PairMortalityOrbit/PairMortalityOrbit/Orbit.lean#L74 "PairMortalityOrbit.mortal_of_orbit") `mortal_of_orbit` |
| Part I, Lemma 5(ii) | For invertible H a zero product implies an orbit hit. | [`Orbit.lean:145`](lean/PairMortalityOrbit/PairMortalityOrbit/Orbit.lean#L145 "PairMortalityOrbit.orbit_of_mortal") `orbit_of_mortal` |
| Part I, Lemma 7 | A common valuation invariant excludes all zero products. | [`Trap.lean:133`](lean/PairMortalityOrbit/PairMortalityOrbit/Trap.lean#L133 "PairMortalityOrbit.not_mortal_of_trap") `not_mortal_of_trap` |
| Part I, Lemma 8 | The two-exponent expression for the upper-left entry. | [`Extras.lean:28`](lean/PairMortalityOrbit/PairMortalityOrbit/Extras.lean#L28 "PairMortalityOrbit.layer_two") `layer_two` |
| Part I, Lemma 8 | The coefficient identity involving the determinant of H. | [`Extras.lean:37`](lean/PairMortalityOrbit/PairMortalityOrbit/Extras.lean#L37 "PairMortalityOrbit.layer_two_disc") `layer_two_disc` |
| Part II, Theorem 1 | The two exclusion criteria and finiteness of the mortal parameter set. | [`Main.lean:14`](lean/PairMortalityFinite/PairMortalityFinite/Main.lean#L14 "PairMortalityFinite.main") `main` |
| Part II, Theorem 1(3) | Only finitely many rational parameters are mortal for a fixed matrix with four nonzero entries. | [`Finite.lean:81`](lean/PairMortalityFinite/PairMortalityFinite/Finite.lean#L81 "PairMortalityFinite.finite_mortal") `finite_mortal` |
| Part II, Corollary 2 | The denominator divides the explicit positive integer determined by H. | [`Finite.lean:51`](lean/PairMortalityFinite/PairMortalityFinite/Finite.lean#L51 "PairMortalityFinite.den_dvd") `den_dvd` |
| Part II, Lemma 6 | A preserved set of vectors with nonzero first coordinate excludes mortality. | [`Invariant.lean:34`](lean/PairMortalityFinite/PairMortalityFinite/Invariant.lean#L34 "PairMortalityFinite.not_mortal_of_invariant") `not_mortal_of_invariant` |
| Part II, Lemma 8 | The two strict valuation inequalities give a common invariant. | [`Padic.lean:68`](lean/PairMortalityFinite/PairMortalityFinite/Padic.lean#L68 "PairMortalityFinite.not_mortal_of_padic") `not_mortal_of_padic` |
| Part II, Lemma 9 | A real cone excludes parameters of large absolute value. | [`Arch.lean:69`](lean/PairMortalityFinite/PairMortalityFinite/Arch.lean#L69 "PairMortalityFinite.not_mortal_of_large") `not_mortal_of_large` |

[Guide](GUIDE.pdf) · [Research note](pair-mortality-rational-parameters.pdf) · [Lean projects](lean/) · [Formalization notes](lean/README.md)

## Build

Each Lake project builds independently with Lean 4.33.1 and its pinned Mathlib revision. With Git and Elan installed, run the following commands from this directory.

```sh
cd lean/PairMortalityOrbit && lake exe cache get && lake build && cd ../..
cd lean/PairMortalityFinite && lake exe cache get && lake build
```
