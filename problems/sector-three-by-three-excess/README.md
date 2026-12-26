# A three-by-three matrix above the two-by-two formula of a sector

We prove a precise form, stated by us, of a comparison for the sector $`\overline{S_\alpha}=\{0\}\cup\{|\arg z|\le\alpha\}`$ at $`\alpha=\pi/16`$: an explicit $`3\times3`$ matrix $`A`$ with numerical range in the sector and a rational function bounded by one on the sector give $`\|f(A)x\|\gt\sup_{y\gt0}\varphi_\alpha(y)\,\|x\|`$, where $`\varphi_\alpha`$ is the function that Putinar and Tsikalas quote, from Crouzeix 2004 (cited, not read; as quoted by [arXiv:2611.01503v2](https://arxiv.org/abs/2611.01503v2), Remark 5.16), as the constant of the sector for $`2\times2`$ matrices [Related setting, Remark 5.16](https://arxiv.org/abs/2611.01503v2). The problem comes from a list of open problems drawn from the research literature; Putinar and Tsikalas prove the bounds $`2^{1-2\alpha/\pi}`$ and $`\sqrt{4-8\alpha/\pi}`$ for the optimal constant of the sector and write that they do not know it. Nothing here concerns that optimal constant or the value of the $`3\times3`$ constant. That matrices of some size exceed the formula already follows, as the note argues outside Lean, from their Proposition 5.15 together with the inequality of the companion page on the $`2\times2`$ constant of a sector; the content here is the size three, with an exact certificate of the form used by [Crouzeix, Section 8](https://arxiv.org/abs/1601.06159).

## Result

Let $`W(A)=\{x^*Ax:\|x\|=1\}`$ be the numerical range and

```math
\varphi_\alpha(y)=\tanh\frac{\pi y}4\;\frac{\sin\alpha+\sqrt{\sin^2\alpha+\sinh^2(\alpha y)}}{\sinh(\alpha y)}\qquad(y\gt0).
```

**Theorem.** Let $`\alpha=\pi/16`$. The function $`\varphi_\alpha`$ is bounded on $`y\gt0`$, and there are a $`3\times3`$ complex matrix $`A`$ with $`W(A)\subseteq\overline{S_\alpha}`$, polynomials $`p,q`$ with $`q\ne0`$ and $`|p|\le|q|`$ on $`\overline{S_\alpha}`$, and a vector $`x\ne0`$ such that $`q(A)`$ is invertible and

```math
\sup_{y\gt0}\varphi_\alpha(y)\,\|x\|\lt\|p(A)q(A)^{-1}x\| .
```

So at this angle the supremum of $`\varphi_\alpha`$ is not the constant of $`3\times3`$ matrices. The data are explicit Gaussian rationals:

```math
B=\frac1{100}\begin{pmatrix}101&3+4i&10+10i\\3-4i&100&-9i\\10-10i&9i&101\end{pmatrix},\quad E=\mathop{\mathrm{diag}}\nolimits (1+\tau i,1-\tau i,1-\tau i),\quad\tau=\tfrac{1989}{10000},
```

$`A=BEB`$, $`p(z)=(z^8-g_1)(z^8-g_2)`$, $`q(z)=(z^8+\overline{g_1})(z^8+\overline{g_2})`$ with $`g_1=2.44-1.91i`$, $`g_2=0.31-0.24i`$, and $`x=q(A)w`$, $`w=\frac1{100}(-62-42i,\ 24+88i,\ 100-9i)`$.

## How the proof works

- **The numerical range.** $`B`$ is Hermitian, so $`x^*Ax=y^*Ey`$ with $`y=Bx`$, and $`y^*Ey=\sum_k|y_k|^2(1\pm\tau i)`$ has $`|\mathop{\mathrm{Im}}\nolimits |\le\tau\mathop{\mathrm{Re}}\nolimits `$. Since $`\tau\le\tan(\pi/16)`$, it lies in the sector.
- **The function is bounded by one.** On the sector $`\mathop{\mathrm{Re}}\nolimits z^8\ge0`$, and for $`\mathop{\mathrm{Re}}\nolimits u\ge0`$, $`\mathop{\mathrm{Re}}\nolimits g\gt0`$ one has $`|u-g|\le|u+\bar g|`$ and $`u+\bar g\ne0`$: each factor is a Blaschke factor of the right half plane composed with $`z^8`$.
- **The supremum.** $`\varphi_{\pi/16}(y)\le197/125`$ for all $`y\gt0`$. With $`a=e^{\alpha y}`$ and $`w=a+1/a\ge2`$, and $`\sin(\pi/16)\le0.1951`$, clearing the square root reduces the claim to the nonnegativity of a polynomial of degree eight in $`w`$; with $`w=2+z`$ it is a positive multiple of a square plus a positive constant plus $`z^3`$ times a polynomial with positive coefficients.
- **The exact comparison.** After scaling by powers of ten, $`A`$, $`p(A)`$ and $`q(A)`$ have Gaussian integer entries, $`\det q(A)\ne0`$, and $`p(A)q(A)^{-1}x=p(A)w`$. An exact comparison of squared norms of Gaussian integer vectors gives $`197^2\|q(A)w\|^2\lt125^2\|p(A)w\|^2`$.

The data were found by a deterministic local search and rounded (two decimals, $`\tau`$ to four); they are a fixed certificate, not a formula. Numerically $`\|p(A)q(A)^{-1}x\|/\|x\|\approx1.5784`$, while $`\sup\varphi_{\pi/16}\approx1.57498\le197/125=1.576`$.

## Formal verification

Lean proves the theorem and the three lemmas (numerical range, the bound $`|p|\le|q|`$, the bound $`197/125`$ for $`\varphi_{\pi/16}`$). The comparison of the two squared norms, their positivity, the determinant of the scaled denominator and the hermiticity of $`B`$ are evaluated by the kernel for the fixed data. The remarks (the quotations of Putinar and Tsikalas, the form of Crouzeix's matrices, the numerical values and how the data were found) are not checked in Lean; Crouzeix 2004 is cited, not read, as quoted by Putinar and Tsikalas.

[Main theorem: a 3×3 matrix above the supremum at π/16](lean/SectorThree/Main.lean#L194 "SectorThree.main") · [The bound 197/125 for the function](lean/SectorThree/Phi.lean#L106 "SectorThree.phi_le") · [The exact comparison of squared norms](lean/SectorThree/Data.lean#L59 "SectorThree.key_ineq") · [The numerical range lies in the sector](lean/SectorThree/Main.lean#L94 "SectorThree.numRange_Ac")

[Guide](GUIDE.pdf) · [Research note](sector-three-by-three-excess.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SectorThree`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
