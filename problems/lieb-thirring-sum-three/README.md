# The Lieb–Thirring sum in three dimensions: the duality bridge and the reductions of the kinetic energy inequality

Lieb and Thirring conjectured the optimal constants of their inequality $`\sum_j\lvert\lambda_j\rvert^\gamma\le L_{\gamma,d}\int V_-^{\gamma+d/2}`$; in the form recalled by L. Schimmer ([arXiv:2203.06051v1](https://arxiv.org/abs/2203.06051v1), Section 4.1), $`L_{\gamma,d}=\max(L^{\mathrm{cl}}_{\gamma,d},L^{\mathrm{one}}_{\gamma,d})`$, and at $`\gamma=1`$, $`d=3`$ the maximum is the semiclassical constant. The conjecture there is the bound $`\sum_j\lvert\lambda_j(-\Delta-V)\rvert\le L\int_{\mathbb R^3}V^{5/2}`$ for every $`V\ge0`$ in $`L^{5/2}(\mathbb R^3)`$, with $`L=L^{\mathrm{cl}}_{1,3}=1/(15\pi^2)`$. This package states it in Lean 4 for weak eigenfunctions on the form domain with multiplicities in $`[0,\infty]`$, and proves in Lean that the kinetic energy inequality $`K\int\rho^{5/3}\le\sum_j\int\lvert\nabla u_j\rvert^2`$, $`K=\frac35(6\pi^2)^{2/3}`$, for every number $`N`$ of orthonormal functions implies it, with the scaled form for every constant $`c\,L`$. On the kinetic side it proves the reductions that the inequality admits (unitary mixing, real families, Stampacchia's lemma, Kato's identity, which reduce the case $`N=1`$ to nonnegative real functions) and the constant laws around the window $`1\le L_{1,3}/L\le2/\sqrt3`$ known from Weyl's asymptotics and from L. Read and M. R. Schulz ([arXiv:2609.10478v2](https://arxiv.org/abs/2609.10478v2), Theorem 2). An unrefereed claim ([doi:10.5281/zenodo.25121252](https://doi.org/10.5281/zenodo.25121252), 2026) states $`L_{1,3}/L<1.13`$; no counterexample is known. The kinetic energy inequality for every $`N`$ itself is the next formula.

## Our contribution

- **The exchange part does not carry the angular deficit** (Proposition 14). For every $`\kappa>0`$ there is a real orthonormal pair in $`H^1(\mathbb R^2)`$, three disjoint lumps along $`(1,0)`$, $`(\frac12,\frac{\sqrt3}2)`$, $`(-\frac12,\frac{\sqrt3}2)`$, with exchange part $`T_P=\int\lvert u_1\nabla u_2-u_2\nabla u_1\rvert^2/\rho=0`$ and rotation defect $`D_\theta=\frac14\int\rho^2`$ at every angle, so $`T_P\ge\kappa J^*\inf_\theta D_\theta`$ fails: `triad_rotation`, `lump_exchange_zero`, `rotation_quartic`, `triad_frame` (the $`H^1`$ membership of the lumps is argued in the note).
- **The one-band regime is empty for the delta comb** (Proposition 15). For every attractive delta comb $`-d^2/dx^2-\alpha\sum_n\delta(x-n)`$ whose lowest band lies below $`0`$, the second band starts below $`2\lvert E_b\rvert`$, so the negative spectrum of the separable potential in $`\mathbb R^3`$ is never carried by the lowest band of each coordinate alone, and to linear order the same holds for every periodic $`v\ge0`$: `one_band_window_empty`, `first_order_window_empty`, `four_lt_of_edge_top`, `no_edge_below_pi` (the band edges as the roots of $`\Delta=\pm1`$ are Floquet theory, argued in the note).
- **A pair constant from a one-function constant** (Proposition 11). For a real quadratic kinetic form, a constant $`J`$ for single normalised functions gives $`\frac34J`$ for every orthonormal pair, by the rotation of the pair by $`\pi/4`$: `pair_of_single`, `pair_quartic`.
- **The harmonic comparison** (Proposition 8). For every $`\mu`$, the oscillator lower bound for $`V=(\mu-\lvert x\rvert^2)_+`$ stays below $`L\int V^{5/2}=\mu^4/192`$, with an explicit positive deficit: `harmonic_sum_lt`, `harmonic_deficit`.
- **The frozen Townes pair** (Proposition 12(i)). The exact defect $`T-J^*\int\rho^2`$ of the orthonormal pair built from two Townes profiles, as a rational function of their overlaps: `dimer_defect`.

Proved again, with credit: the duality of E. H. Lieb and W. Thirring (1976), in the form of L. Schimmer ([arXiv:2203.06051v1](https://arxiv.org/abs/2203.06051v1), Section 2), by which the kinetic energy inequality for every $`N`$ implies the bound (Theorem 1, `statement_of_kinetic`), with the scaled form (Theorem 4), the real reduction (Theorem 5), Stampacchia's lemma and Kato's identity (Lemma 6, Theorem 7), the Legendre duality of the exponent pair $`(2,2)`$ (Proposition 9), the lifting law of the semiclassical constants of A. Laptev and T. Weidl (Proposition 10), Jensen's inequality for the cell average (Proposition 12(ii)) and Lagrange's identity with the Hölder step for products (Proposition 13).

## Result

Write $`\Sigma(V)=\sum_{E<0}\lvert E\rvert\,m(E)`$, $`m(E)\in[0,\infty]`$ the dimension of the span of the weak eigenfunctions of $`E`$, and $`\mathrm{KI}(N)`$ for the kinetic energy inequality for $`N`$ orthonormal $`u_j\in H^1(\mathbb R^3)`$ with $`\rho=\sum_j\lvert u_j\rvert^2`$.

**Theorem 1.** If $`\mathrm{KI}(N)`$ holds for every $`N`$, then $`\Sigma(V)\le L\int V^{5/2}`$ for every $`V\ge0`$ in $`L^{5/2}(\mathbb R^3)`$.

**Lemma 2.** $`a\rho\le La^{5/2}+K\rho^{5/3}`$ for $`a,\rho\ge0`$; $`L=\Gamma(2)/((4\pi)^{3/2}\Gamma(7/2))`$ and $`(\frac52L)^{5/3}(\frac53K)^{5/2}=1`$.

**Lemma 3.** A weak eigenfunction satisfies $`\int\lvert\nabla u\rvert^2-\int V\lvert u\rvert^2=E\int\lvert u\rvert^2`$; eigenfunctions of different eigenvalues are orthogonal; the span of the eigenfunctions of $`E`$ consists of eigenfunctions.

**Theorem 4.** For $`c>0`$, the kinetic energy inequality with constant $`c^{-2/3}K`$ for every $`N`$ gives $`\Sigma(V)\le cL\int V^{5/2}`$; these $`c`$ form an upper set and $`c=1`$ is the conjectured bound.

**Theorem 5.** Unitary mixing of an orthonormal family keeps orthonormality in $`H^1`$, the density and the kinetic energy; $`\mathrm{KI}(N)`$ is equivalent to its restriction to real functions with real gradients.

**Lemma 6.** For $`u\in H^1`$ with gradient $`G`$: $`u^\pm\in H^1`$ with gradients $`\pm\mathbf 1_{\pm\mathrm{Re}\,u>0}\mathrm{Re}\,G`$, $`\lvert\mathrm{Re}\,u\rvert\in H^1`$, and for real $`G`$, $`\int\lvert G\rvert^2=\int\lvert\nabla u^+\rvert^2+\int\lvert\nabla u^-\rvert^2=\int\lvert\nabla\lvert\mathrm{Re}\,u\rvert\rvert^2`$.

**Theorem 7.** $`\mathrm{KI}(1)`$ is equivalent to $`K\int u^{10/3}\le\int\lvert\nabla u\rvert^2`$ for real $`u\ge0`$ with $`\int u^2=1`$; this case and $`\mathrm{KI}(N)`$ for every $`N\ge2`$ imply the conjectured bound.

**Proposition 8.** For $`K\in\mathbb N`$ and $`\theta\ge0`$, $`192\sum_{n<K}(K-1-n+\theta)(n+1)(n+2)<(2K+1+2\theta)^4`$, with an explicit positive deficit.

**Proposition 9.** On any measure space, for $`\rho\ge0`$ in $`L^2`$ and $`J>0`$: $`J\int\rho^2\le T`$ if and only if $`\int V\rho-T\le\frac1{4J}\int V^2`$ for every $`V\ge0`$ in $`L^2`$.

**Proposition 10.** $`L^{\mathrm{cl}}_{\gamma,d_1}L^{\mathrm{cl}}_{\gamma+d_1/2,d_2}=L^{\mathrm{cl}}_{\gamma,d_1+d_2}`$ for $`\gamma,d_1,d_2\ge0`$, with the instances of the lifting chains to $`d=3`$.

**Proposition 11.** For a real quadratic kinetic form $`T`$, if $`J\int w^4\le T(w)`$ for every normalised $`w`$, then $`\frac34J\int(w_1^2+w_2^2)^2\le T(w_1)+T(w_2)`$ for every orthonormal pair.

**Proposition 12.** (i) The exact defect $`T-J^*\int\rho^2`$ of the frozen pair of Townes profiles as a rational function of $`N,s,M,I`$. (ii) $`(3p)^{5/2}\le\sum_{m=0}^3\binom3mp^m(1-p)^{3-m}m^{5/2}`$ for $`0\le p\le1`$.

**Proposition 13.** (i) $`(a^2+b^2)(\lVert g\rVert^2+\lVert h\rVert^2)=\lVert ag+bh\rVert^2+\lVert ah-bg\rVert^2`$ in a real inner product space. (ii) $`(\int\rho^{5/3})^3\le(\int\rho)^2\int\rho^3`$ for $`\rho\ge0`$. (iii) $`0\le K'\le3K_1`$ and $`K_1\int\rho^3\le T`$ give $`K'(\int\rho^{5/3})^3\le3T(\int\rho)^2`$. (iv) $`K<\pi^2`$.

**Proposition 14.** (i) For $`c^2+s^2=1`$, $`(ca+sb)^4+(cb-sa)^4=(a^2+b^2)^2-2((c^2-s^2)ab-cs(a^2-b^2))^2`$. (ii) $`e_0=(1,0)`$, $`e_1=(\frac12,\frac{\sqrt3}2)`$, $`e_2=(-\frac12,\frac{\sqrt3}2)`$ with weight $`\frac23`$ form a tight frame of the plane. (iii) For every rotation, the quartic sum over the three directions is $`\frac94`$. (iv) Where only one lump is nonzero, $`u_1\nabla u_2-u_2\nabla u_1=0`$. Consequence (argued in the note): for every $`\kappa>0`$ there is a real orthonormal pair in $`H^1(\mathbb R^2)`$ with zero exchange part and rotation defect $`\frac14\int\rho^2`$ at every angle, so the exchange part does not bound the angular deficit.

**Proposition 15.** For the band edges of the attractive delta comb $`-d^2/dx^2-\alpha\sum_n\delta(x-n)`$: (i) the edge equations $`\Delta=\pm1`$ in the variables $`t`$ and $`u`$; (ii) a top edge of the lowest band below $`0`$ forces $`\alpha>4`$; (iii) then the second band starts at $`\pi^2`$; (iv) $`\pi^2<2\lvert E_b\rvert`$, $`E_b`$ the bottom of the lowest band; (v) $`\lvert\int_0^1v\,e^{2\pi ix}\rvert\le\int_0^1v`$ for $`v\ge0`$; (vi) for $`B\le A`$, $`k<A+B`$ and $`3A\le k+B`$ exclude each other. So the regime in which the negative spectrum of the separable potential comes from the lowest band of each coordinate is empty for every delta comb, and to linear order for every $`v\ge0`$.

## How the proof works

The bridge is one chain of identities and one pointwise inequality. Orthonormal bases inside the eigenspaces form one orthonormal family of eigenfunctions; the energy identity turns $`\sum\lvert e_a\rvert`$ into $`\int V\rho-\sum\int\lvert\nabla w_a\rvert^2`$; the Legendre step $`V\rho\le LV^{5/2}+K\rho^{5/3}`$ and the kinetic energy inequality close it; an infinite multiplicity would give $`n\lvert E\rvert\le L\int V^{5/2}`$ for every $`n`$. Scaling the Legendre pair to $`(\kappa K,\kappa^{-3/2}L)`$ gives Theorem 4. The real reduction diagonalises the Gram matrix of the real and imaginary parts and uses that a convex function below an affine one at the vertices of the hypersimplex stays below it everywhere on it. Stampacchia's lemma is the chain rule passed to the limit along $`F_\varepsilon(t)=\frac12(t+\sqrt{t^2+\varepsilon^2}-\varepsilon)-\frac\varepsilon2\arctan(t/\varepsilon)`$. In two dimensions both exponents equal $`2`$, so the Legendre duality is $`(V-2J\rho)^2\ge0`$; the lifting law makes the semiclassical constants telescope; the pair law is the two-point rotation design $`a^4+b^4+\frac14(a+b)^4+\frac14(b-a)^4=\frac32(a^2+b^2)^2`$; the exchange identity is Lagrange's identity for two vectors, and the product inequality is Hölder with exponents $`\frac32`$ and $`3`$ on $`\rho^{2/3}\cdot\rho`$. The three lumps are a tight frame of three directions on which every rotation keeps three quarters of the quartic sum; the delta comb bounds use $`\tanh t<t`$, $`\tan u>u`$ and $`t_b>\frac{10}9`$, with $`8(\frac{10}9)^2>\pi^2`$.

## Formal verification

Lean proves every numbered statement of the note; the axioms are propext, Classical.choice and Quot.sound. The table lists the main declarations; [the formalization notes](lean/README.md) match all fifteen numbered statements to their declarations.

| Statement | What it says | Lean declaration |
| --- | --- | --- |
| Theorem 1 | the kinetic energy inequality for every $`N`$ implies $`\Sigma(V)\le L\int V^{5/2}`$ for every $`V\ge0`$ in $`L^{5/2}`$ | [`Bridge.lean:196`](lean/LiebThirringSum/LiebThirringSum/Bridge.lean#L196 "LiebThirringSum.statement_of_kinetic") `statement_of_kinetic` |
| Theorem 1 | every finite part $`\sum_{E\in s}n_E\lvert E\rvert`$ with $`n_E\le\dim`$ of the eigenspace is at most $`L\int V^{5/2}`$ | [`Bridge.lean:148`](lean/LiebThirringSum/LiebThirringSum/Bridge.lean#L148 "LiebThirringSum.finite_sum_bound") `finite_sum_bound` |
| Lemma 2 | $`a\rho\le L a^{5/2}+K\rho^{5/3}`$ for $`a,\rho\ge0`$ | [`Young.lean:18`](lean/LiebThirringSum/LiebThirringSum/Young.lean#L18 "LiebThirringSum.young_pointwise") `young_pointwise` |
| Lemma 2 | $`(\frac52L)^{5/3}(\frac53K)^{5/2}=1`$ | [`Sanity.lean:59`](lean/LiebThirringPair/LiebThirringPair/Sanity.lean#L59 "LiebThirringPair.Kcl3_dual") `Kcl3_dual` |
| Lemma 3 | the energy identity of a weak eigenfunction | [`Eigen.lean:29`](lean/LiebThirringSum/LiebThirringSum/Eigen.lean#L29 "LiebThirringSum.eigen_identity") `eigen_identity` |
| Theorem 4 | a kinetic constant $`c^{-2/3}K`$ for every $`N`$ gives $`\Sigma(V)\le cL\int V^{5/2}`$ | [`ScaledBridge.lean:226`](lean/LiebThirringSum/LiebThirringSum/ScaledBridge.lean#L226 "LiebThirringSum.spectralBound_of_kinetic") `spectralBound_of_kinetic` |
| Theorem 5(i) | unitary mixing keeps orthonormality, $`H^1`$, density and kinetic energy | [`Mixing.lean:162`](lean/LiebThirringPair/LiebThirringPair/Mixing.lean#L162 "LiebThirringPair.mix_invariance") `mix_invariance` |
| Theorem 5(ii) | the kinetic energy inequality for $`N`$ functions is equivalent to its real form | [`RealReduction.lean:555`](lean/LiebThirringPair/LiebThirringPair/RealReduction.lean#L555 "LiebThirringPair.kineticInequality_iff_real") `kineticInequality_iff_real` |
| Lemma 6 | $`\int\lvert G\rvert^2=\int\lvert\nabla u^+\rvert^2+\int\lvert\nabla u^-\rvert^2`$ for a real gradient | [`StampacchiaSplit.lean:174`](lean/LiebThirringPair/LiebThirringPair/StampacchiaSplit.lean#L174 "LiebThirringPair.kinetic_eq_posPart_add_negPart") `kinetic_eq_posPart_add_negPart` |
| Theorem 7 | the case $`N=1`$ is equivalent to its restriction to nonnegative real functions | [`KatoReal.lean:120`](lean/LiebThirringPair/LiebThirringPair/KatoReal.lean#L120 "LiebThirringPair.kineticInequality_one_iff_nonneg") `kineticInequality_one_iff_nonneg` |
| Theorem 7 | the case $`N=1`$ on nonnegative functions and every $`N\ge2`$ imply the conjectured bound | [`KatoChain.lean:2315`](lean/LiebThirringSum/LiebThirringSum/KatoChain.lean#L2315 "LiebThirringSum.statement_of_kineticInequalityOneNonneg") `statement_of_kineticInequalityOneNonneg` |
| Proposition 8 | $`192\sum_{n<K}(K-1-n+\theta)(n+1)(n+2)<(2K+1+2\theta)^4`$ | [`HarmonicComparison.lean:59`](lean/LiebThirringSum/LiebThirringSum/HarmonicComparison.lean#L59 "LiebThirringSum.harmonic_sum_lt") `harmonic_sum_lt` |
| Proposition 9 | $`J\int\rho^2\le T`$ iff $`\int V\rho-T\le\int V^2/(4J)`$ for every $`V\ge0`$ | [`WeinsteinDual.lean:36`](lean/LiebThirringSum/LiebThirringSum/WeinsteinDual.lean#L36 "LiebThirringSum.legendre_two_two") `legendre_two_two` |
| Proposition 10 | $`L^{\mathrm{cl}}_{\gamma,d_1}L^{\mathrm{cl}}_{\gamma+d_1/2,d_2}=L^{\mathrm{cl}}_{\gamma,d_1+d_2}`$ | [`SemiclassicalLift.lean:24`](lean/LiebThirringSum/LiebThirringSum/SemiclassicalLift.lean#L24 "LiebThirringSum.Lcl_mul") `Lcl_mul` |
| Proposition 11 | a constant $`J`$ for one function gives $`\frac34J`$ for every orthonormal pair | [`PairRotation.lean:39`](lean/LiebThirringSum/LiebThirringSum/PairRotation.lean#L39 "LiebThirringSum.pair_of_single") `pair_of_single` |
| Proposition 12(i) | the defect identity of the frozen pair | [`PairRotation.lean:123`](lean/LiebThirringSum/LiebThirringSum/PairRotation.lean#L123 "LiebThirringSum.dimer_defect") `dimer_defect` |
| Proposition 12(ii) | $`(3p)^{5/2}\le\sum_m\binom3m p^m(1-p)^{3-m}m^{5/2}`$ | [`PairRotation.lean:135`](lean/LiebThirringSum/LiebThirringSum/PairRotation.lean#L135 "LiebThirringSum.homogenized_le") `homogenized_le` |
| Proposition 13(i) | the exchange identity of a pair | [`ExchangeProd.lean:23`](lean/LiebThirringSum/LiebThirringSum/ExchangeProd.lean#L23 "LiebThirringSum.exchange_identity") `exchange_identity` |
| Proposition 13(ii) | Hölder with exponents $`\frac32`$ and $`3`$: $`(\int\rho^{5/3})^3\le(\int\rho)^2\int\rho^3`$ | [`ExchangeProd.lean:33`](lean/LiebThirringSum/LiebThirringSum/ExchangeProd.lean#L33 "LiebThirringSum.holder_five_thirds") `holder_five_thirds` |
| Proposition 13(iii) | a one-dimensional law with $`K\le3K_1`$ gives the inequality for a product of three band projections | [`ExchangeProd.lean:78`](lean/LiebThirringSum/LiebThirringSum/ExchangeProd.lean#L78 "LiebThirringSum.prod_of_band") `prod_of_band` |
| Proposition 13(iv) | $`K<\pi^2`$ | [`ExchangeProd.lean:94`](lean/LiebThirringSum/LiebThirringSum/ExchangeProd.lean#L94 "LiebThirringSum.Kcl3_lt_pi_sq") `Kcl3_lt_pi_sq` |
| Proposition 14(i) | the quartic sum of a rotated pair | [`ThreeLumps.lean:28`](lean/LiebThirringSum/LiebThirringSum/ThreeLumps.lean#L28 "LiebThirringSum.rotation_quartic") `rotation_quartic` |
| Proposition 14(ii) | the three directions with weight $`\frac23`$ form a tight frame | [`ThreeLumps.lean:39`](lean/LiebThirringSum/LiebThirringSum/ThreeLumps.lean#L39 "LiebThirringSum.triad_frame") `triad_frame` |
| Proposition 14(iii) | every rotation keeps exactly $`\frac94`$ of the quartic sum of the three directions | [`ThreeLumps.lean:48`](lean/LiebThirringSum/LiebThirringSum/ThreeLumps.lean#L48 "LiebThirringSum.triad_rotation") `triad_rotation` |
| Proposition 14(iv) | lumps with disjoint supports carry no exchange current | [`ThreeLumps.lean:60`](lean/LiebThirringSum/LiebThirringSum/ThreeLumps.lean#L60 "LiebThirringSum.lump_exchange_zero") `lump_exchange_zero` |
| Proposition 15(ii) | a top edge of the lowest band below $`0`$ forces $`\alpha>4`$ | [`DeltaCombBand.lean:84`](lean/LiebThirringSum/LiebThirringSum/DeltaCombBand.lean#L84 "LiebThirringSum.four_lt_of_edge_top") `four_lt_of_edge_top` |
| Proposition 15(iii) | for $`\alpha>4`$ the second band starts at $`\pi^2`$ | [`DeltaCombBand.lean:91`](lean/LiebThirringSum/LiebThirringSum/DeltaCombBand.lean#L91 "LiebThirringSum.no_edge_below_pi") `no_edge_below_pi`, [`DeltaCombBand.lean:110`](lean/LiebThirringSum/LiebThirringSum/DeltaCombBand.lean#L110 "LiebThirringSum.edge_at_pi") `edge_at_pi` |
| Proposition 15(iv) | the second band starts below $`2\lvert E_b\rvert`$ | [`DeltaCombBand.lean:154`](lean/LiebThirringSum/LiebThirringSum/DeltaCombBand.lean#L154 "LiebThirringSum.one_band_window_empty") `one_band_window_empty` |
| Proposition 15(vi) | to linear order the two conditions of the one-band regime exclude each other | [`DeltaCombBand.lean:178`](lean/LiebThirringSum/LiebThirringSum/DeltaCombBand.lean#L178 "LiebThirringSum.first_order_window_empty") `first_order_window_empty` |
| Definition | the conjectured bound for every $`V\ge0`$ in $`L^{5/2}(\mathbb R^3)`$ | [`Statement.lean:87`](lean/LiebThirringSum/LiebThirringSum/Statement.lean#L87 "LiebThirringSum.Statement") `Statement` |
| Definition | the kinetic energy inequality for $`N`$ orthonormal functions | [`Kinetic.lean:47`](lean/LiebThirringSum/LiebThirringSum/Kinetic.lean#L47 "LiebThirringSum.KineticInequality") `KineticInequality` |

The folder `lean/` holds two Lake projects; `LiebThirringSum/KatoChain.lean` repeats ten modules of `LiebThirringPair` with the namespace renamed, so that Kato's identity feeds the bridge on one set of definitions. No third-party code is copied or adapted; the projects depend on Lean and Mathlib only.

Outside Lean, argued in the note: the oscillator comparison behind Proposition 8 ($`-\Delta-(\mu-\lvert x\rvert^2)_+\le-\Delta+\lvert x\rvert^2-\mu`$, min-max and $`L\int(\mu-\lvert x\rvert^2)_+^{5/2}=\mu^4/192`$); the Townes profile, its identities and its decay behind Proposition 12(i); the homogenised limit and the one-band trace of the separable periodic potential behind Proposition 12(ii); the transfer of a two-dimensional operator-valued constant to $`d=3`$ by the lifting of A. Laptev and T. Weidl (Acta Math. 184 (2000)); the average over rotations giving $`3/(N+2)`$; the readings of Proposition 13 for a pair (von Weizsäcker and exchange parts) and for the product of three band projections; the three-lump pair behind Proposition 14 (the $`H^1`$ membership of the translates); the identification of the band edges of the delta comb with $`\Delta=\pm1`$ (Floquet theory) and the linear-order edges behind Proposition 15. Cited: L. Schimmer, [arXiv:2203.06051v1](https://arxiv.org/abs/2203.06051v1) (Sections 2 and 4.1); L. Read and M. R. Schulz, [arXiv:2609.10478v2](https://arxiv.org/abs/2609.10478v2) (Theorem 2); R. L. Frank, D. Gontier and M. Lewin, [arXiv:2002.04964v3](https://arxiv.org/abs/2002.04964v3) (Theorem 1) and [arXiv:2010.02981v2](https://arxiv.org/abs/2010.02981v2) (Theorem 1.1). Cited, not read: E. H. Lieb and W. Thirring (1976); M. I. Weinstein, Comm. Math. Phys. 87 (1983); R. de L. Kronig and W. G. Penney (1931); the claim at [doi:10.5281/zenodo.25121252](https://doi.org/10.5281/zenodo.25121252) (2026).

[Guide](GUIDE.pdf) · [Research note](lieb-thirring-sum-three.pdf) · [Lean projects](lean/) · [Formalization notes](lean/README.md)

## Build

Each Lake project builds alone with the pinned Lean 4.33.1 toolchain and Mathlib revision; with Git and Elan installed, run from this directory:

```sh
cd lean/LiebThirringSum && lake exe cache get && lake build && cd ../..
cd lean/LiebThirringPair && lake exe cache get && lake build
```
