# The lower bound (2649/6180)·n/(n+1) for the logarithmic Mahler measure of integer polynomials with odd coefficients and no cyclotomic factor

We prove, in a precise form that we state, a lower bound for the Mahler measure of integer polynomials with odd coefficients: every $`f\in\mathbb Z[x]`$ of degree $`n`$ whose coefficients are all odd and which is divisible by no cyclotomic polynomial satisfies $`\log M(f)\ge\frac{2649}{6180}\cdot\frac{n}{n+1}`$, where $`2649/6180=0.428640\ldots`$. Borwein, Dobrowolski and Mossinghoff prove a bound of this form with the constant $`\frac14\log5`$ [Borwein, Dobrowolski and Mossinghoff, Ann. of Math. 166 (2007), Corollary 3.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v166-n2-p02.pdf), and Garza, Ishak, Mossinghoff, Pinner and Wiles give $`c_2=0.427800`$ in a bound $`h(\alpha)\ge c_2/(n+1)`$ for the height of a root, from which they derive the Mahler-measure form; at the end of their Section 3 they remark that additional factors could probably be added to their auxiliary polynomials for further improvements [Garza, Ishak, Mossinghoff, Pinner and Wiles, J. Théor. Nombres Bordeaux 22 (2010), Theorem 1.1](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.721.pdf). No source we read asks for a constant above $`0.42784`$; that threshold and the exact statement are ours. The theorem is a bound for polynomials with odd coefficients only and says nothing about Lehmer's problem for integer polynomials without restriction on the coefficients.

## Result

For a nonzero $`f\in\mathbb C[x]`$ the logarithmic Mahler measure is the Jensen integral

```math
\log M(f)=\frac1{2\pi}\int_0^{2\pi}\log\bigl|f(e^{i\theta})\bigr|\,d\theta=\log\Bigl(|\mathrm{lc}\,f|\prod_{f(\alpha)=0}\max(1,|\alpha|)\Bigr),
```

roots counted with multiplicity.

**Theorem.** Let $`f\in\mathbb Z[x]`$ have degree $`n\ge0`$, let all its coefficients $`a_0,\dots,a_n`$ be odd, and let no cyclotomic polynomial $`\Phi_k`$, $`k\ge1`$, divide $`f`$ in $`\mathbb Z[x]`$. Then

```math
\log M(f)\ \ge\ \frac{2649}{6180}\cdot\frac{n}{n+1},\qquad \frac{2649}{6180}=0.428640\ldots\gt 0.42784 .
```

The formal statement reads: there is $`c\gt 0.42784`$ with $`c\cdot\frac{n}{n+1}\le\log M(f)`$ for every such $`f`$; the proof gives $`c=2649/6180`$.

The theorem is in the Mahler-measure form only. The constant of Borwein, Dobrowolski and Mossinghoff is stated for degree $`n-1`$ with the factor $`1-\frac1n`$, which is the factor $`\frac{n}{n+1}`$ when $`n`$ is the degree. The constant $`0.427800`$ of Garza et al. belongs to their bound for the height of a root of $`f`$ that is not a $`2(n+1)`$st root of unity; their Mahler-measure corollary has the factor $`\frac{d}{n+1}`$ with $`d`$ the degree of the noncyclotomic part, which is $`n`$ here.

The hypotheses are used. The polynomial $`x+1=\Phi_2`$ has odd coefficients and $`\log M(x+1)=0`$, so without the condition on cyclotomic factors no positive constant is possible. The constant polynomial $`1`$ satisfies the hypotheses with both sides equal to $`0`$. The polynomial $`x-3`$ satisfies them with $`\log M(x-3)=\log3`$, so every admissible constant is at most $`2\log3`$. With $`c_2^*`$ the supremum of the admissible constants,

```math
\frac{2649}{6180}\ \le\ c_2^*\ \le\ 2\log3 .
```

For nonreciprocal polynomials with all coefficients odd, Borwein, Hare and Mossinghoff (not read; as reported in Section 5.4 of Smyth's survey) prove $`M(P)\ge\frac{1+\sqrt5}2`$; since $`\log\frac{1+\sqrt5}2=0.481211\ldots`$ exceeds $`\frac{2649}{6180}`$, for nonreciprocal $`f`$ that bound is the stronger one, and the theorem carries its own content for reciprocal $`f`$. For their root form, Garza et al. show $`c_2\le\log\frac{1+\sqrt5}2`$ (their Theorem 1.2).

The next questions are the value of $`c_2^*`$; whether some $`T\in\mathbb Z[t]`$ of positive degree with only real roots, all in $`[0,\frac14]`$, has

```math
-\frac{\log\max_{0\le t\le1/4}|T(t)|}{4\deg T}\gt \frac{2649}{6180},
```

which by the method below gives a larger admissible constant as long as it is at most $`\log2`$; and the supremum $`c_m^*`$ for the polynomials with all coefficients $`\equiv1\pmod m`$, $`m\ge3`$.

## How the proof works

The proof follows the auxiliary-polynomial method of Borwein, Dobrowolski and Mossinghoff (through a resultant) and of Garza et al. (through the product formula); the auxiliary polynomial is a product of real-rooted integer polynomials in $`t=(1-\cos\theta)/8`$.

- **Congruence.** For $`S=\sum_{i=0}^m s_it^i\in\mathbb Z[t]`$ of degree $`m`$ put $`\varphi_S(z)=\sum_i s_i(z-1)^{2i}(-16z)^{m-i}`$. If $`f`$ has degree $`n`$ and odd coefficients and $`N=n+1`$, then $`x^N=1+(x-1)f-2s`$ for some $`s\in\mathbb Z[x]`$, since every coefficient of $`(x-1)f-(x^N-1)`$ is even. Modulo $`f`$ this gives $`x^{2N}-1\equiv-4s(1-s)`$, and hence $`f\mid\varphi_S(x^{2N})-16^mH`$ for some $`H\in\mathbb Z[x]`$.
- **The auxiliary polynomial on the circle.** $`\varphi_S`$ has degree $`2m`$ and is self-reciprocal, $`\varphi_S(z)=z^{2m}\varphi_S(1/z)`$. If all roots of $`S`$ are real and lie in $`[0,\frac14]`$, all roots of $`\varphi_S`$ have modulus $`1`$. For $`|z|=1`$, $`(z-1)^2/(-16z)=(1-\mathrm{Re}\,z)/8`$, so $`|\varphi_S(z)|=16^m|S((1-\mathrm{Re}\,z)/8)|`$, and by the maximum modulus principle a bound on $`[0,\frac14]`$ bounds $`\varphi_S`$ on the closed unit disc.
- **Resultant.** Put $`G(x)=\varphi_T(x^{2N})`$ and let $`p`$ be an irreducible factor of $`f`$ of positive degree; its leading coefficient is odd. If $`\mathrm{Res}(p,G)\ne0`$, the congruence gives $`2^{4\deg T\cdot\deg p}\mid\mathrm{Res}(p,G)`$, and the product formula over the roots of $`p`$ gives $`|\mathrm{Res}(p,G)|\le B^{\deg p}M(p)^{\deg G}`$ with $`B=16^{\deg T}\max_{[0,1/4]}|T|`$. Together they give $`c\deg p\le N\log M(p)`$, and additivity of $`\log M`$ over the factors of $`f`$ gives the theorem.
- **Shared roots.** If $`\mathrm{Res}(p,G)=0`$, then $`p`$ divides $`G`$, so every root of $`p`$ has modulus $`1`$ and $`M(p)=|\mathrm{lc}\,p|`$. If $`|\mathrm{lc}\,p|=1`$, Kronecker's theorem, in the Mahler-measure form proved in mathlib, gives a cyclotomic factor of $`p`$ and of $`f`$, which is excluded; otherwise $`\log M(p)\ge\log2\ge c`$. This case takes the place of the coprimality assumption of Theorem 3.3 of Borwein, Dobrowolski and Mossinghoff and of the irreducibility argument of Garza et al., and needs no condition on the auxiliary polynomial beyond unimodular roots.
- **Reduction to one interval.** The steps above give: if $`T\in\mathbb Z[t]`$ of positive degree has only real roots, all in $`[0,\frac14]`$, $`|T|\le B_T`$ on $`[0,\frac14]`$, $`4c\deg T\le-\log B_T`$ and $`c\le\log2`$, then $`\log M(f)\ge c\frac{n}{n+1}`$ for every $`f`$ as in the theorem. With $`T=t^4(1-4t)`$ and $`B_T=5^{-5}`$ this gives back the constant $`\frac14\log5`$ of Borwein, Dobrowolski and Mossinghoff, as a check of the method.
- **The certificate.** With $`Q=941t^4-703t^3+193t^2-23t+1`$,

```math
T(t)=t^{1000}(1-4t)^{193}(1-5t)^{141}(1-6t)^{12}(29t^2-11t+1)^{51}(33t^2-12t+1)^{8}(169t^3-94t^2+17t-1)^{11}\,Q(t)^{12}
```

  has degree $`1545`$, and all its roots are real. With $`b_1\lt b_2`$, $`a_1\lt a_2`$, $`c_1\lt c_2\lt c_3`$ and $`q_1\lt\dots\lt q_4`$ the roots of the quadratic, quadratic, cubic and quartic factors in this order, they lie as

```math
0\lt q_1\lt a_1\lt c_1\lt b_1\lt\tfrac16\lt q_2\lt c_2\lt\tfrac15\lt q_3\lt b_2\lt a_2\lt q_4\lt c_3\lt\tfrac14 ,
```

  located by sign changes at rational bracket ends of width at most $`2\cdot10^{-10}`$. On each of the fourteen gaps between consecutive roots, a point $`t_0=p_j/10^6`$ and the tangent bound $`|T(t)|\le|T(t_0)|\exp\bigl((t-t_0)\sum_ie_iP_i'(t_0)/P_i(t_0)\bigr)`$ for a product $`T=\prod P_i^{e_i}`$ of real-rooted factors reduce $`|T|\le e^{-2649}`$ on the gap to one inequality between natural numbers. Then $`4\cdot\frac{2649}{6180}\cdot1545=2649`$ and $`\frac{2649}{6180}\lt0.4287\lt\log2`$.
- **Why the quartic.** Under $`u=1-8t`$, $`u=\cos\theta`$, the seven factor types of Garza et al. become, up to powers of $`2`$, the polynomials $`t`$, $`1-4t`$, $`1-5t`$, $`1-6t`$, $`29t^2-11t+1`$, $`33t^2-12t+1`$ and $`169t^3-94t^2+17t-1`$; for instance $`29u^2+30u+5=64(29t^2-11t+1)`$. An exact rational dual certificate shows that their bound (3.5), for products of powers of these seven polynomials alone, is at most $`1337/3125=0.42784`$ for all nonnegative exponents. This computation, outside Lean and used in no proof, explains the threshold $`0.42784`$ of the formal statement, which the quartic factor $`Q`$ takes the constant beyond.

The quartic $`Q`$ was found by lattice reduction and the exponents by a linear program over a grid; these searches are guides only. The brackets, the points $`t_0`$, the integers $`|10^{6\deg P_i}P_i(t_0)|`$ and the slack exponents of the fourteen gaps were produced by a script in exact rational arithmetic and are all checked by the Lean kernel; no floating-point number enters a proof.

## Formal verification

Lean proves the theorem with $`c=2649/6180`$, and the formal statement with a constant above $`0.42784`$, where $`\log M`$ is mathlib's logarithmic Mahler measure of $`f`$ over $`\mathbb C`$ (the Jensen integral), "odd coefficients" means that every coefficient up to the degree is odd, and "no cyclotomic factor" means that no $`\Phi_k`$, $`k\ge1`$, divides $`f`$ in $`\mathbb Z[x]`$. It proves every numbered statement of the accompanying note: the congruence, the two resultant lemmas, the properties of $`\varphi_S`$ including the unimodular roots and the maximum modulus step, the reduction to an auxiliary polynomial with the case of shared roots, the reduction to one interval, the recovery of $`\frac14\log5`$, the root locations, the tangent bound, the bound $`|T|\le e^{-2649}`$ on $`[0,\frac14]`$, and the examples $`x-3`$, $`1`$ and $`x+1`$. Kronecker's theorem is mathlib's theorem `Polynomial.cyclotomic_dvd_of_mahlerMeasure_eq_one`. The fourteen natural-number inequalities of the certificate are evaluated by `decide +kernel`, without `native_decide`. The kernel accepts the main theorem. The intended axiom bound allows only `propext`, `Classical.choice` and `Quot.sound`.

Cited from the literature and outside the Lean project: from Borwein, Dobrowolski and Mossinghoff, the class of polynomials with all coefficients $`\equiv1\pmod m`$, the normalization $`1-\frac1n`$ for degree $`n-1`$, Theorem 3.3 with its coprimality assumption, Corollary 3.4 with the constant $`\frac14\log5`$ and the auxiliary polynomial $`(1+x^2)(1-x^2)^4`$, and their remark on $`M(1+x-x^2-x^3-x^4+x^5+x^6)=1.556030\ldots`$; from Garza, Ishak, Mossinghoff, Pinner and Wiles, their Section 1 with the constant $`0.416230\ldots`$ of Dubickas and Mossinghoff (not read; as reported there), Theorem 1.1 ($`c_2=0.427800`$ and $`c_3=0.620362`$ in the root form), Theorem 1.2, and Section 3 (the seven factor types, the bound (3.5), the exponents $`(3977,780,328,96,24,16,16)`$, the irreducibility argument and the remark on additional factors); the bound $`M(P)\ge\frac{1+\sqrt5}2`$ of Borwein, Hare and Mossinghoff for nonreciprocal $`P`$ with odd coefficients, as reported in Section 5.4 of Smyth's survey, and its Lean formalizations claimed in the GitHub repositories stalex444/golden-mahler-bound-odd (2026-11-20) and yooeonwoo/lehmer-mahler-measure-lean (2026-11-29), whose READMEs we read and neither of which we built; and, from Section 1 of Chervonyi, Gukov and Luong, that Lehmer's polynomial is proved optimal for degree $`d\le54`$, as reported there. Computed outside Lean: the threshold $`0.42784`$ by an exact rational dual certificate for the seven factor types, with the change of variable $`u=1-8t`$, checked by an exact-arithmetic script; and the searches for $`Q`$ and the exponents. Reading of the sources: no source we read asks for a constant above $`0.42784`$; and the comparison of the case of shared roots with the coprimality assumption of Borwein, Dobrowolski and Mossinghoff and with the irreducibility argument of Garza et al.

[log M(f) ≥ (2649/6180)·n/(n+1) for every integer polynomial with odd coefficients and no cyclotomic factor](lean/OddCoeffLehmer/Certificate.lean#L897 "OddCoeffLehmer.main_explicit") · [The formal statement: a constant above 0.42784 in the same bound](lean/OddCoeffLehmer/Certificate.lean#L913 "OddCoeffLehmer.main") · [A real-rooted auxiliary polynomial with roots in the interval from 0 to 1/4 gives an admissible constant](lean/OddCoeffLehmer/Instance.lean#L19 "OddCoeffLehmer.logMahler_ge_of_sup") · [The auxiliary polynomial of degree 1545 is at most exp(−2649) for 0 ≤ t ≤ 1/4](lean/OddCoeffLehmer/Certificate.lean#L818 "OddCoeffLehmer.sup_bound")

[Guide](GUIDE.pdf) · [Research note](odd-coefficient-lehmer-constant.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `OddCoeffLehmer`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
