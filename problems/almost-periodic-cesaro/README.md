# Cesàro means of periodic and almost periodic evolution families

We prove a precise form, stated by us, of the question when the forward Cesàro means of an evolution family converge: on a reflexive Banach space the means of a periodic family converge as soon as the powers of its monodromy operator are bounded, with the limit identified as the mean over one period of the orbit of a fixed point of that operator; and there is a Bohr almost periodic real function $`a`$ with mean value zero such that no nonzero orbit of $`x'=ia(t)x`$ on $`\mathbb C`$ has a Cesàro mean. The problem comes from a list of open problems drawn from the research literature; we know of no source that asks for the second theorem. The first combines the mean ergodic theorem for power bounded operators on reflexive spaces [Related setting, Section 3](https://arxiv.org/abs/2204.13411v1) with the standard reduction of a periodic family to its monodromy operator. Failure of means for almost periodic generators goes back to Chojnacki (J. London Math. Soc. 1987, Theorem 1.2 and the example on p. 98), whose trajectory has the same form $`e^{iA}`$; what is added here is a definite function with mean value zero and forward means at every starting time, which we did not find in the sources we read (search of 24 November 2026; several older works were not available to us).

## Result

An evolution family on a Banach space $`X`$ is a family of bounded operators $`U(t,s)`$, $`s\le t`$, with $`U(s,s)=1`$, $`U(t,r)U(r,s)=U(t,s)`$ and $`t\mapsto U(t,s)x`$ continuous on $`[s,\infty)`$; it is $`\tau`$-periodic if $`U(t+\tau,s+\tau)=U(t,s)`$. A continuous function is Bohr almost periodic if for every $`\varepsilon\gt0`$ every interval of some length $`L`$ contains an $`\varepsilon`$-period; the family is called almost periodic if $`s\mapsto U(s+h,s)x`$ is Bohr almost periodic for every $`h\ge0`$ and every $`x`$ (the almost periods may depend on $`h`$). The forward mean at time $`s`$ is

```math
C_T(s)x=\frac1T\int_0^TU(s+h,s)x\,dh .
```

**Theorem 1.** Let $`X`$ be reflexive, $`\tau\gt0`$, $`U`$ a $`\tau`$-periodic evolution family, $`s\in\mathbb R`$, and let the powers of $`M=U(s+\tau,s)`$ be bounded. For every $`x\in X`$ there is a unique $`z\in X`$ with $`Mz=z`$ and $`x-z\in\overline{\mathop{\mathrm{ran}}\nolimits (M-1)}`$, and $`C_T(s)x\to C_\tau(s)z`$ in norm as $`T\to\infty`$.

**Theorem 2.** There is a Bohr almost periodic $`a:\mathbb R\to\mathbb R`$ with $`\frac1T\int_0^Ta\to0`$ such that $`U(t,s)=\exp\bigl(i\int_s^ta\bigr)`$ on $`\mathbb C`$ is an almost periodic evolution family of isometries, and for every $`s\in\mathbb R`$ and every $`x\ne0`$ the means $`C_T(s)x`$ have no limit as $`T\to\infty`$.

The failure is not a convergence to zero: along the times $`P_n`$ below, the means of $`U(h,0)1`$ stay within $`\frac1{30}`$ of $`R_ne^{i\theta_n}`$ with $`R_n\in[\frac12,1]`$ and $`\theta_n\to\infty`$, turning around the annulus $`\frac12\le|w|\le1`$. A continuous periodic $`a`$ cannot serve, since then the family is periodic and all means converge.

## How the proof works

- **Mean ergodic theorem.** If $`\|M^n\|\le K`$ on a reflexive space, the means $`\frac1n\sum_{j\lt n}M^jx`$ tend to zero on $`\mathop{\mathrm{ran}}\nolimits (M-1)`$ and on its closure. A limit along an ultrafilter, made a vector by reflexivity, gives a fixed point $`z`$ of $`M`$, and the Hahn–Banach theorem gives $`x-z\in\overline{\mathop{\mathrm{ran}}\nolimits (M-1)}`$; the means of $`x`$ converge to $`z`$, which makes $`z`$ unique.
- **Theorem 1.** Since $`U(s+n\tau+r,s)=U(s+r,s)M^n`$, the integral of the orbit over $`[0,n\tau]`$ is the integral over one period of the orbit of $`\sum_{j\lt n}M^jx`$. The operators $`U(s+r,s)`$, $`0\le r\le\tau`$, are uniformly bounded by Banach–Steinhaus, and the incomplete last period vanishes after division by $`T`$.
- **The function.** With $`P_0=1`$, $`P_{k+1}=2^{k+10}P_k`$, $`\omega_k=2\pi/P_{k+1}`$ and $`c_k=1/(k+2)`$,

  ```math
  A(t)=\sum_{k\ge0}c_k(1-\cos\omega_kt),\qquad a=A'=\sum_{k\ge0}c_k\omega_k\sin\omega_kt .
  ```

  The series for $`a`$ converges uniformly with periodic partial sums, so $`a`$ is Bohr almost periodic, and bounded primitives give mean value zero.
- **One scale at a time.** The mean of $`e^{ic(1-\cos(2\pi t/Q))}`$ over a period is $`\rho e^{ic}`$ with $`1-c^2/2\le\rho\le1`$, and averaging a periodic function against a Lipschitz one costs at most $`n\ell P^2`$ over $`n`$ periods. So the mean $`m_n`$ of $`e^{iA_n}`$ over $`[0,P_n]`$ is within $`\frac12\sum_{k\lt n}2\pi/2^{k+10}`$ of $`R_ne^{i\theta_n}`$, with $`\theta_n=\sum_{k\lt n}c_k`$ and $`R_n\ge\frac{n+2}{2(n+1)}`$.
- **No limit.** The phases $`\theta_n`$ grow like the harmonic series with steps at most $`\frac12`$, so they come close to every residue modulo $`2\pi`$ infinitely often, while the moduli of the means stay at least $`\frac12-\frac1{30}`$. Changing $`s`$ multiplies the mean by a unimodular factor up to $`O(1/T)`$.

In numbers (substitution into these formulas): $`P_1=2^{10}`$, $`P_2=2^{21}`$, $`P_3=2^{33}`$; $`\theta_1=0.5`$, $`\theta_2\approx0.833`$, $`\theta_3\approx1.083`$, $`\theta_{12}\approx2.180`$, with $`R_1\ge\frac34`$, $`R_2\ge\frac23`$, $`R_{12}\ge\frac7{13}`$, and every error is below $`2\pi/2^{10}\approx0.0061\lt\frac1{30}`$.

## Formal verification

Lean proves both theorems, the proposition on the spiral of means, periodic generators, the uniform almost periods of the family and the constant cases, and the four lemmas, for evolution families on real or complex Banach spaces with reflexivity as surjectivity of the inclusion into the double dual. The almost periodicity of a family is the notion defined above, with almost periods depending on $`h`$. The results quoted in the remark on the sources (Schreiber, Chojnacki, Johnson, Batty and Seifert; Furstenberg cited, not read) are cited, not formalized; the comparisons with them and the record of the search are our reading of the sources.

For Theorem 1, `main` gives existence and convergence. The uniqueness statement fixes the initial vector $`x`$. It singles out the fixed point $`z`$ for which $`x-z`$ lies in the closure of the range of $`M-1`$.

[Existence and Cesàro convergence in Theorem 1](lean/AlmostPeriodicCesaro/Main.lean#L16 "AlmostPeriodicCesaro.main") · [Uniqueness for the given initial vector](lean/AlmostPeriodicCesaro/Sanity.lean#L140 "AlmostPeriodicCesaro.fixed_unique") · [Theorem 2: an almost periodic phase without Cesàro means](lean/AlmostPeriodicCesaro/Main.lean#L125 "AlmostPeriodicCesaro.main_almost_periodic") · [The means spiral around the annulus](lean/AlmostPeriodicCesaro/Sanity.lean#L73 "AlmostPeriodicCesaro.spiral") · [Mean ergodic decomposition on reflexive spaces](lean/AlmostPeriodicCesaro/MeanErgodic.lean#L115 "AlmostPeriodicCesaro.exists_fixed")

[Guide](GUIDE.pdf) · [Research note](almost-periodic-cesaro.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `AlmostPeriodicCesaro`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
