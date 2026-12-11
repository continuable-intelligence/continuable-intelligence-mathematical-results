# Transference for lattices with a large group of isometries

We prove a precise form, stated by us, of a transference inequality for lattices with symmetry: if a group of linear isometries acts irreducibly on a full lattice $`L`$ of a Euclidean space of dimension $`N`$, then all successive minima of $`L`$ coincide, all those of the dual lattice $`L^*`$ coincide, and $`\lambda_1(L)\lambda_N(L^*)\le\gamma_N`$, the Hermite constant. The same inequality $`\lambda_1(M)\lambda_{2n}(M^*)\le\gamma_{2n}`$ holds for every NTRU lattice $`M`$ of rank $`2n`$ over $`\mathbb Z[x]/(x^n+1)`$, $`n`$ a power of two, in the coefficient embedding. The problem comes from a list of open problems drawn from the research literature; we know of no source that asks for these statements. For all lattices, Banaszczyk's theorem (cited, not read; as quoted by Bost) gives the bound $`N`$ in place of $`\gamma_N`$ ([Related setting: Bost, Theorem 3.2.1](https://arxiv.org/abs/1909.04992v1)), and the blocks of equal minima of module lattices are studied by [de Boer, Page, Toma and Wesolowski, Lemmas 2.12–2.14](https://arxiv.org/abs/2511.13659v1).

## Result

For a full lattice $`L`$ of a Euclidean space $`E`$ of dimension $`N\ge1`$, $`L^*=\{x\in E:\langle x,y\rangle\in\mathbb Z\text{ for all }y\in L\}`$, $`\lambda_i(L)`$ is the infimum of the $`r`$ such that the vectors of $`L`$ of norm at most $`r`$ span a space of dimension at least $`i`$, and $`\gamma_N=\sup_L\lambda_1(L)^2/\mathop{\mathrm{covol}}\nolimits (L)^{2/N}`$. A group $`G`$ of linear isometries acts irreducibly on $`L`$ if it preserves $`L`$ and every nonzero subgroup of $`L`$ preserved by $`G`$ has rank $`N`$.

**Theorem 1.** For $`N\ge1`$ the supremum $`\gamma_N`$ is finite and $`\gamma_N\le\frac4\pi\,\Gamma\bigl(\frac N2+1\bigr)^{2/N}`$.

**Theorem 2.** If a group of linear isometries acts irreducibly on $`L`$, then $`\lambda_1(L)=\lambda_N(L)`$, $`\lambda_1(L^*)=\lambda_N(L^*)`$ and $`\lambda_1(L)\lambda_N(L^*)\le\gamma_N`$.

Let $`n=2^k`$, $`R=\mathbb Z[x]/(x^n+1)`$, embedded in $`\mathbb R^n`$ by its coefficients.

**Theorem 3.** For every nonzero ideal $`I`$ of $`R`$: $`\lambda_1(I)=\lambda_n(I)`$, $`\lambda_1(I^*)=\lambda_n(I^*)`$, and $`\lambda_1(I)\lambda_n(I^*)\le\gamma_n`$, which is at most $`(n+2)/\pi`$ for $`n\ge2`$.

**Theorem 4.** Let a group of linear isometries preserve a full lattice $`L`$ of dimension $`2n`$, let every subgroup of $`L`$ it preserves have rank $`0`$, $`n`$ or $`2n`$, and let $`L^*=q^{-1}\varphi(L)`$ for a linear isometry $`\varphi`$ and $`q\gt 0`$. Then $`\lambda_1(L)\lambda_{2n}(L^*)\le\gamma_{2n}`$.

**Theorem 5.** For an integer $`q\ge1`$ and $`h\in R`$ let $`M=\{(f,g)\in R^2:g\equiv hf\bmod q\}`$. Then $`\lambda_1(M)=\lambda_n(M)`$, $`\lambda_{n+1}(M)=\lambda_{2n}(M)`$ and

```math
\lambda_1(M)\,\lambda_{2n}(M^*)\le\gamma_{2n}\le\frac{2n+2}{\pi}.
```

Every full lattice satisfies $`\lambda_1(L)\lambda_1(L^*)\le\gamma_N`$; the theorems bound the product with the largest dual minimum $`\lambda_N(L^*)`$ in its place.

## How the proof works

- **Invariant pieces of a lattice.** The vectors of $`L`$ of norm at most $`r`$ generate a subgroup $`L_r`$, $`\lambda_i(L)`$ is the infimum of the $`r`$ with $`\mathop{\mathrm{rank}}\nolimits L_r\ge i`$, and every isometry preserving $`L`$ preserves each $`L_r`$. Under an irreducible action $`L_r`$ is $`0`$ or of full rank, so all minima are equal.
- **Duality.** $`L^{**}=L`$, $`\mathop{\mathrm{covol}}\nolimits (L)\mathop{\mathrm{covol}}\nolimits (L^*)=1`$, and an irreducible action on $`L`$ is irreducible on $`L^*`$: the vectors of $`L`$ orthogonal to a small invariant subgroup of $`L^*`$ would form a nonzero invariant subgroup of smaller rank. With Minkowski's first theorem, $`\lambda_1(L)\lambda_1(L^*)\le\gamma_N`$, and $`\lambda_1(L^*)=\lambda_N(L^*)`$ gives Theorem 2.
- **Ideals.** Multiplication by $`x`$ permutes the coefficients up to a sign, so it is an isometry; subgroups closed under it are ideals, and since $`x^n+1`$ is irreducible every nonzero ideal has rank $`n`$. The linear bound uses $`m!\le((m+1)/2)^m`$.
- **Two blocks.** If invariant subgroups have rank $`0`$, $`n`$ or $`2n`$, the minima form two blocks $`a=\lambda_1=\dots=\lambda_n`$ and $`b=\lambda_{n+1}=\dots=\lambda_{2n}`$. When $`a\lt b`$, stretching the span $`V`$ of the short vectors by $`1/a`$ and its complement by $`1/b`$ gives a lattice with minimum at least $`1`$, so $`ab\le\gamma_{2n}\mathop{\mathrm{covol}}\nolimits (L)^{1/n}`$; isoduality $`L^*=q^{-1}\varphi(L)`$ forces $`\mathop{\mathrm{covol}}\nolimits (L)=q^n`$ and $`\lambda_{2n}(L^*)=b/q`$.
- **NTRU lattices.** Multiplication of pairs by $`x`$ preserves $`M`$; its invariant subgroups are $`R`$-modules, extensions of an ideal by an ideal, of rank $`0`$, $`n`$ or $`2n`$. With the conjugation $`x\mapsto x^{-1}`$, the isometry $`\varphi(f,g)=(\bar g,-\bar f)`$ satisfies $`M^*=q^{-1}\varphi(M)`$, and Theorem 4 applies.

For example, for $`n=2`$ the ideal $`I=(1+x)`$ of $`\mathbb Z[x]/(x^2+1)`$ is the lattice of the vectors $`(u,v)\in\mathbb Z^2`$ with $`u\equiv v\pmod 2`$, and $`I^*=\frac12I`$; so $`\lambda_1(I)=\lambda_2(I)=\sqrt2`$, $`\lambda_1(I^*)=\lambda_2(I^*)=1/\sqrt2`$, and the product is $`1\le\gamma_2\le4/\pi`$.

## Formal verification

Lean proves Theorems 1 to 5 with Mathlib's full lattices (`IsZLattice`) in an arbitrary finite-dimensional real inner product space, the successive minima and the dual lattice as defined above, the Hermite constant as a supremum shown to be a least upper bound, and the ring $`\mathbb Z[x]/(x^{2^k}+1)`$ with its coefficient embedding; it also proves the lemmas on invariant subgroups, duality and the stretch, the isoduality of NTRU lattices and both linear bounds. The facts quoted from the literature are cited and lie outside Lean: well rounded ideal lattices (Fukshansky and Petersen), duals of ideal lattices (Peikert and Rosen), the constant of Bergé and Martinet (Oggier, Liu and Liu), blocks of minima of module lattices (de Boer, Page, Toma and Wesolowski), the isoduality of NTRU lattices for $`x^n-1`$ (Gama, Howgrave-Graham and Nguyen) and Banaszczyk's bound (Bost). Our dated search record lies outside Lean as well.

[Irreducible symmetry gives the transference bound](lean/LatticeTransference/Dual.lean#L245 "LatticeTransference.main") · [NTRU lattices over the ring of x^n + 1](lean/LatticeTransference/NTRU.lean#L420 "LatticeTransference.ntru_main") · [Ideal lattices](lean/LatticeTransference/Ring.lean#L242 "LatticeTransference.ideal_main") · [Two blocks of minima](lean/LatticeTransference/Blocks.lean#L172 "LatticeTransference.twoBlock_main") · [The Hermite constant is finite](lean/LatticeTransference/Hermite.lean#L103 "LatticeTransference.hermite_main")

[Guide](GUIDE.pdf) · [Research note](lattice-irreducible-transference.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `LatticeTransference`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
