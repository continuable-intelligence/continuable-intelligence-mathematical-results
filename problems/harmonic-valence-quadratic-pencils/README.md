# Harmonic valence with a quadratic term in two polynomial families

The harmonic polynomial $`p+\overline q`$ has a sharp maximum of $`3n`$ or $`3n+2`$ distinct zeros in Lundberg’s family $`p=\varepsilon z^n+q`$ with $`\deg q=2`$. Replacing $`z^n`$ by $`\prod_{k=1}^n(z-k)`$ gives at least $`4n-4`$ distinct zeros with one fixed quadratic for every $`n\ge3`$.

## Our contribution

- **A sharp upper bound in Lundberg’s family.** We determine how many of the $`n`$ lines supporting the zeros can carry four of them. This gives an upper bound that matches the explicit lower constructions for every degree, including odd degrees (Part I, Theorems 2 and 3, `cap_all`, `isGreatest_familyCounts`).
- **One quadratic for every degree.** With $`q(z)=iz^2/2`$ and $`T_n(z)=\prod_{k=1}^n(z-k)`$, the polynomial $`\varepsilon T_n+q+\overline q`$ has at least $`4n-3`$ distinct zeros for odd $`n`$ and $`4n-4`$ for even $`n`$, for all sufficiently small positive real $`\varepsilon`$ (Part II, Theorem 2, `main_explicit`).
- **A larger leading coefficient.** The exact maximum in Lundberg’s family divided by $`n`$ tends to $`3`$. The guaranteed count in Part II divided by $`n`$ tends to $`4`$. This rules out any bound $`3n+C`$ for the unrestricted harmonic problem but leaves its limiting ratio undetermined (Part I, Corollary 4 and Part II, Corollaries 3 and 4, `tendsto_sSup_familyCounts_div`, `statement_slope`, `statement_not_upperBranch`).

E. Lundberg introduced the first family for positive $`\varepsilon`$, restricted it to lines and asked whether the resulting Descartes bound can be saturated ([Sections 3 and 4](https://arxiv.org/abs/2201.00788v2)). Part I proves that two constructions by SOTA PROJECT attain the maximum in this family. When $`n\equiv2\pmod4`$, the [construction by pairing lines](../wilmshurst-column-two-excess/) attains $`3n+2`$. In every other degree the [original construction](../harmonic-valence-column-two/) attains $`3n`$.

## Result

Write $`N(n,2)`$ for the maximum number of distinct complex zeros of $`p+\overline q`$ over complex polynomials of degrees $`n`$ and $`2`$, respectively. All counts below are without multiplicity and $`n\ge3`$.

**An upper bound for the harmonic problem.** [Lundberg, Rosen and Zhang, Theorem 1.1](https://arxiv.org/abs/2611.13278v1) (9 November 2026) bound the number of distinct zeros of $`f(z,\overline z)`$ by $`(4m+1)n-5m`$ when $`f(z,w)`$ has bidegree $`(n,m)`$, $`n\gt m\ge1`$, and the zero set of $`f(z,\overline z)`$ is finite. Here $`f(z,w)=p(z)+q^*(w)`$, where $`q^*`$ has the conjugate coefficients of $`q`$. Its bidegree is $`(n,2)`$ and finiteness follows from Wilmshurst’s theorem, as recalled on page 2 of their paper. Thus $`N(n,2)\le9n-10`$.

Their Proposition 4.1 gives examples with at least $`9(n-2)`$ zeros for all sufficiently large $`n`$ in the wider polyanalytic class. At $`m=2`$ they use $`z^{n-2}A(zw)+B(zw)`$ with $`A,B`$ quadratic. The coefficient of $`z^nw^2`$ is the nonzero leading coefficient of $`A`$. Since $`p(z)+q^*(w)`$ has no mixed terms, those examples do not establish a limiting ratio of $`9`$ for harmonic polynomials.

**Part I, Theorems 2 and 3.** Let $`M(n)`$ be the maximum for $`p=\varepsilon z^n+q`$ over all quadratics $`q`$ and nonzero real $`\varepsilon`$. Then

```math
M(n)=\begin{cases}
3n+2 & n\equiv 2\pmod 4,\\
3n & \text{otherwise}.
\end{cases}
```

In particular, $`M(n)\lt4n`$ for every $`n\ge3`$ and $`M(n)/n\to3`$.

**Part II, Theorems 1 and 2.** Take $`q(z)=iz^2/2`$ and $`p_\varepsilon(z)=\varepsilon\prod_{k=1}^n(z-k)+q(z)`$. For each $`n\ge3`$ there is $`\varepsilon_0(n)\gt0`$ such that for every real $`0\lt\varepsilon\lt\varepsilon_0(n)`$ the zero set of $`p_\varepsilon+\overline q`$ is finite and has at least

```math
K(n)=3n-2+2\left\lfloor\frac{n-1}{2}\right\rfloor
=\begin{cases}
4n-3 & n\text{ odd},\\
4n-4 & n\text{ even}
\end{cases}
```

points. Combining this lower count with the upper bound above gives

```math
4\le\liminf_{n\to\infty}\frac{N(n,2)}{n}
\le\limsup_{n\to\infty}\frac{N(n,2)}{n}\le9.
```

The existence and value of the limit remain undetermined by these results. For the second family, whether the count equals $`K(n)`$ for sufficiently small $`\varepsilon`$ remains a further question.

## How the proof works

In Part I, the imaginary part vanishes on the $`n`$ lines $`\mathrm{Im}\,z^n=0`$. Restriction to any one line gives a real polynomial with terms of degrees $`n,2,1,0`$. Rolle’s theorem gives at most three real roots in odd degree. In even degree, four roots require opposite signs for the leading and quadratic coefficients. Counting the equally spaced directions with that sign pattern gives the correction of two precisely when $`n\equiv2\pmod4`$. Explicit examples attain the bound.

In Part II, the $`n`$ real roots of $`T_n`$ persist exactly. Additional zeros lie near the $`n-1`$ critical points of $`T_n`$ and near crossings on the imaginary axis. The inverse function theorem continues these zeros and another group at scale $`\varepsilon^{-1/(n-2)}`$. When $`n`$ is even, a further zero occurs at scale $`\varepsilon^{-1/(n-1)}`$. Separating the scales prevents double counting. An eliminant proves finiteness.

## Formal verification

The first project proves the upper bound, attainment and the limit for Lundberg’s family. Both projects include an unchanged copy of `HarmonicValenceTwo/Statement.lean` from the [first construction](../harmonic-valence-column-two/). Part I also includes unchanged copies of `WilmshurstColumnTwo/Statement.lean` and `WilmshurstColumnTwo/Main.lean` from the [pairing construction](../wilmshurst-column-two-excess/). The proof of attainment uses the counts on the lines and the pairing lemma `good_pairs` to exhibit a member of the family.

The second project uses the same zero-set definition. It proves the lower count for one fixed quadratic and all sufficiently small positive parameters in each degree. This rules out a universal bound $`3n+C`$. The limit inferior bound follows in the paper. The Lean lemma `count_le_lrz` only compares $`K(n)`$ with $`9n-10`$ arithmetically. The upper bound for $`N(n,2)`$ comes from Lundberg, Rosen and Zhang. The [Guide](GUIDE.pdf) maps the numbered statements in both parts to their declarations.

| Statement | What it says | Lean declaration |
| --- | --- | --- |
| Part I, Theorem 1 | The upper bound for even degree in Lundberg’s family. | [`Main.lean:104`](lean/LundbergFamilyCap/LundbergFamilyCap/Main.lean#L104 "LundbergFamilyCap.main") `main` |
| Part I, Theorem 2 | The zero count is bounded by the parity-dependent maximum in every degree from three on. | [`OddCap.lean:59`](lean/LundbergFamilyCap/LundbergFamilyCap/OddCap.lean#L59 "LundbergFamilyCap.cap_all") `cap_all` |
| Part I, Theorem 3 | An explicit member attains the upper bound for every degree from three on. | [`Sharp.lean:123`](lean/LundbergFamilyCap/LundbergFamilyCap/Sharp.lean#L123 "LundbergFamilyCap.capValue_attained_all") `capValue_attained_all` |
| Part I, Theorem 3 | The attained count is the greatest element of the set of possible counts. | [`Sharp.lean:167`](lean/LundbergFamilyCap/LundbergFamilyCap/Sharp.lean#L167 "LundbergFamilyCap.isGreatest_familyCounts") `isGreatest_familyCounts` |
| Part I, Corollary 4 | The maximum divided by the degree tends to three. | [`Sharp.lean:178`](lean/LundbergFamilyCap/LundbergFamilyCap/Sharp.lean#L178 "LundbergFamilyCap.tendsto_sSup_familyCounts_div") `tendsto_sSup_familyCounts_div` |
| Part I, Corollary 5 | The upper bound excludes a fixed linear improvement over three along even degrees. | [`Sanity.lean:83`](lean/LundbergFamilyCap/LundbergFamilyCap/Sanity.lean#L83 "LundbergFamilyCap.statement_not_slopeAboveThree") `statement_not_slopeAboveThree` |
| Part I, Lemma 7 | Every line carries at most three roots in odd degree. | [`OddCap.lean:20`](lean/LundbergFamilyCap/LundbergFamilyCap/OddCap.lean#L20 "LundbergFamilyCap.card_roots_linePoly_le_three_of_odd") `card_roots_linePoly_le_three_of_odd` |
| Part I, Lemma 10 | The angular count bounds the number of lines eligible for four roots. | [`Main.lean:50`](lean/LundbergFamilyCap/LundbergFamilyCap/Main.lean#L50 "LundbergFamilyCap.good_lines_le") `good_lines_le` |
| Part II, Theorem 1 | One quadratic works for every degree from three on. | [`Main.lean:73`](lean/ColumnTwoPencil/ColumnTwoPencil/Main.lean#L73 "ColumnTwoPencil.main") `main` |
| Part II, Theorem 2 | The explicit product gives the stated lower count for all sufficiently small positive parameters. | [`Main.lean:66`](lean/ColumnTwoPencil/ColumnTwoPencil/Main.lean#L66 "ColumnTwoPencil.main_explicit") `main_explicit` |
| Part II, Theorem 2 | The disjoint groups of zeros give the lower count. | [`Main.lean:46`](lean/ColumnTwoPencil/ColumnTwoPencil/Main.lean#L46 "ColumnTwoPencil.eventually_count") `eventually_count` |
| Part II, Corollary 3 | The construction bounds maximum valence from below. | [`Sanity.lean:145`](lean/ColumnTwoPencil/ColumnTwoPencil/Sanity.lean#L145 "ColumnTwoPencil.statement_imp_valenceAtLeast") `statement_imp_valenceAtLeast` |
| Part II, Corollary 3 | A single quadratic realizes every target slope strictly below four for all sufficiently large degrees. | [`Sanity.lean:164`](lean/ColumnTwoPencil/ColumnTwoPencil/Sanity.lean#L164 "ColumnTwoPencil.statement_slope") `statement_slope` |
| Part II, Corollary 4 | No universal upper bound of three times the degree plus a constant holds. | [`Sanity.lean:185`](lean/ColumnTwoPencil/ColumnTwoPencil/Sanity.lean#L185 "ColumnTwoPencil.statement_not_upperBranch") `statement_not_upperBranch` |
| Part II, Lemma 6 | A nonzero quadratic monomial and an analytic polynomial of degree at least three give a finite zero set. | [`Finite.lean:189`](lean/ColumnTwoPencil/ColumnTwoPencil/Finite.lean#L189 "ColumnTwoPencil.zeroSet_C_mul_X_sq_finite") `zeroSet_C_mul_X_sq_finite` |
| Part II, Lemma 11 | The real roots and the nearby zeros give a bounded group. | [`Near.lean:162`](lean/ColumnTwoPencil/ColumnTwoPencil/Near.lean#L162 "ColumnTwoPencil.near_piece") `near_piece` |
| Part II, Lemma 12 | A rescaling gives zeros outside any fixed disk. | [`FarCount.lean:270`](lean/ColumnTwoPencil/ColumnTwoPencil/FarCount.lean#L270 "ColumnTwoPencil.far_piece") `far_piece` |
| Part II, Lemma 13 | In even degree another zero escapes at an intermediate scale. | [`Asymptote.lean:328`](lean/ColumnTwoPencil/ColumnTwoPencil/Asymptote.lean#L328 "ColumnTwoPencil.asym_piece") `asym_piece` |

[Guide](GUIDE.pdf) · [Research note](harmonic-valence-quadratic-pencils.pdf) · [Lean projects](lean/) · [Formalization notes](lean/README.md)

## Build

Each Lake project builds independently with Lean 4.33.1 and its pinned Mathlib revision. With Git and Elan installed, run the following commands from this directory.

```sh
cd lean/LundbergFamilyCap && lake exe cache get && lake build && cd ../..
cd lean/ColumnTwoPencil && lake exe cache get && lake build
```
