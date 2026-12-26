# The smallest Chebyshev ratio of a harmonic cubic form in three variables

We settle the case of three variables of Conjecture 6.8 of V. Tkachev: on $`\mathbb R^3`$ the least ratio of the squared maximum on the unit sphere to the mean square of a nonzero harmonic cubic form is $`35/9`$, and the forms attaining it are exactly $`c\,x_1x_2x_3`$ composed with an orthogonal map, $`c\ne0`$. The conjecture reads "$`\kappa_3=\frac{35}9`$ and $`\kappa_4=\frac{32}9`$, and the minimum in (1.3) is attained exactly on the $`O(n)`$-orbits (up to scale) of $`x_1x_2x_3`$ (Pol(1,2)) and of the Lawson cubic (Pol(2,2)), respectively" [Source paper, Conjecture 6.8](https://arxiv.org/abs/2610.13532v1); this result is its first half, $`n=3`$. The half $`n=4`$ is proved, together with this one, in the separate result of this collection on dimensions three and four, dated 4 December 2026, which already proved $`n=3`$ and $`n=4`$. Independently, Zixuan He's public posting "The global Chebyshev optimum for harmonic ternary cubics", dated 10 December 2026 ([Synapse page](https://synapsesocial.com/papers/6b1ce58ba1d630fa6412be4c); DOI [10.5281/zenodo.25039178](https://doi.org/10.5281/zenodo.25039178)), states the same $`n=3`$ result.

## Result

For a nonzero harmonic cubic form $`p`$ on $`\mathbb R^n`$ (a homogeneous cubic polynomial with $`\Delta p=0`$) let

```math
R(p)=\frac{\max_{S^{n-1}}p^2}{\int_{S^{n-1}}p^2\,d\sigma},
```

with $`\sigma`$ the normalized surface measure, and let $`\kappa_n`$ be the least value of $`R`$.

**Theorem.** The least value of $`R`$ on the nonzero harmonic cubic forms on $`\mathbb R^3`$ is $`35/9`$. A nonzero harmonic cubic form $`p`$ on $`\mathbb R^3`$ has $`R(p)=35/9`$ if and only if $`p(x)=c\,q(Ax)`$ for some $`c\ne0`$, some linear isometry $`A`$ and $`q=x_1x_2x_3`$.

Both halves are exact: the bound $`R\ge35/9`$ holds for every nonzero form, and the minimizers form a single orbit. For $`q`$ itself, $`\max_{S^2}q^2=1/27`$ at $`x_1^2=x_2^2=x_3^2=1/3`$ and the mean of $`q^2`$ is $`1/105`$.

## How the proof works

- **Normal form at the pole.** Rotate a point where $`|p|`$ is maximal to $`(1,0,0)`$ and divide by the value there. Harmonicity (three linear relations on ten coefficients) and the vanishing of the tangential derivatives at a maximum leave
  ```math
  x_1^3-\tfrac32x_1(x_2^2+x_3^2)-3b\,x_1\bigl(\cos\kappa\,(x_2^2-x_3^2)+2\sin\kappa\,x_2x_3\bigr)+c\bigl(\cos\beta\,(x_2^3-3x_2x_3^2)+\sin\beta\,(3x_2^2x_3-x_3^3)\bigr)
  ```
  with $`b,c\ge0`$. On the meridian at angle $`\varphi`$ it is the binary cubic $`x^3-3qxs^2+rs^3`$ with $`q=\tfrac12+b\cos(2\varphi-\kappa)`$ and $`r=c\cos(3\varphi-\beta)`$.
- **The mean square.** Writing means over the sphere as Gaussian integrals of homogeneous functions, the mean of $`p^2`$ is $`(15+36b^2+24c^2)/105`$, so for the normalized form $`R(p)=105/(15+12(3b^2+2c^2))`$. The whole problem becomes the inequality $`3b^2+2c^2\le1`$.
- **One meridian, one inequality.** If $`x^3-3qxs^2+rs^3\le1`$ on the circle $`x^2+s^2=1`$ and $`q\gt -\tfrac12`$, then testing the two points $`x=-q/(1+q)`$, $`s=\pm\sqrt{1+2q}/(1+q)`$ gives $`r^2\le(1-q)^2(1+2q)`$. A point of the meridian $`\varphi=\kappa/2`$ gives $`b\le\tfrac12`$.
- **Choosing meridians.** For $`b\le\tfrac25`$ one of the three directions with $`\cos^2(3\varphi-\beta)=1`$ has $`\cos(2\varphi-\kappa)\ge\tfrac12`$ (a three-term product identity), and the meridian inequality there gives $`2c^2\le1-3b^2-b/5`$. For $`b\ge\tfrac25`$ the two directions $`\kappa/2\pm\pi/12`$ are added. In both cases $`3b^2+2c^2\le1`$, with equality only at $`b=0`$, $`c^2=\tfrac12`$.
- **The equality case.** At $`b=0`$, $`c=1/\sqrt2`$ the normal form equals $`3\sqrt3\,x_1x_2x_3`$ in the orthonormal coordinates with rows $`\tfrac1{\sqrt3}(1,\sqrt2\cos\alpha_k,\sqrt2\sin\alpha_k)`$, $`\alpha_k=(\beta+2\pi k)/3`$. So $`R=35/9`$ forces the orbit, and on the orbit $`R=(1/27)/(1/105)=35/9`$.

## Formal verification

Lean proves the theorem in the form "$`35/9`$ is the least element of the set of ratios of nonzero harmonic cubic forms on $`\mathbb R^3`$, and a nonzero harmonic cubic form has ratio $`35/9`$ exactly when it is $`c\,q(Ax)`$ with $`c\ne0`$ and a linear isometry $`A`$", with the supremum of $`|p|`$ on the unit sphere of Euclidean space and the average of $`p^2`$ for the surface measure. Every lemma is proved: invariance under isometries, the normal form, the Gaussian means, the meridian inequality, the choice of meridians and the product identity. Outside Lean are the remarks on the literature: in Tkachev's paper $`\kappa_3\ge5/2`$ (Proposition 6.5, from Agrachev, Kozhasov and Uschmajew, whose paper is cited, not read) and the strict local minimality of $`x_1x_2x_3`$ modulo rotations and scaling (Theorem E); a normal form at a maximum for octupolar potentials of liquid crystals, with the boundary of the forms whose maximum is the pole, is in Chen, Qi and Virga, after Gaeta and Virga (cited, not read); by our reading the ratio is not considered there. Our literature search of 11 December 2026 found no proof of the equality; independently, Zixuan He's public posting "The global Chebyshev optimum for harmonic ternary cubics", dated 10 December 2026 ([Synapse page](https://synapsesocial.com/papers/6b1ce58ba1d630fa6412be4c); DOI [10.5281/zenodo.25039178](https://doi.org/10.5281/zenodo.25039178), whose Zenodo record was removed on 18 December 2026), states the same $`n=3`$ result, and the collection's companion result on dimensions three and four, dated 4 December 2026, already proved $`n=3`$ and $`n=4`$.

[The smallest ratio in three variables and its minimizers](lean/HarmonicCubic/Main.lean#L293 "HarmonicCubic.main") · [The bound 3b² + 2c² ≤ 1 with its equality case](lean/HarmonicCubic/Extremal.lean#L89 "HarmonicCubic.extremal") · [The inequality on one meridian](lean/HarmonicCubic/Extremal.lean#L20 "HarmonicCubic.meridian")

[Guide](GUIDE.pdf) · [Research note](harmonic-cubic-chebyshev-ratio.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HarmonicCubic`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
