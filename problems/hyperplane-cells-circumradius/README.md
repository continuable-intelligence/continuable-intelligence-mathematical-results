# Reconstruction in the unit ball from n one-bit measurements

We prove a precise form, stated by us, of the minimax error of one-bit measurements when there are at most as many measurements as dimensions: for $`n\ge2`$, the smallest error with which every point of the closed unit ball of $`\mathbb R^n`$ can be reconstructed from the signs of $`n`$ affine functionals, minimized over the functionals, their thresholds and the decoder, is $`\sqrt{1-1/n}`$, and with fewer than $`n`$ functionals it is $`1`$. Knudson, Saab and Ward consider given vectors without thresholds, sparse vectors of norm at most one and decoders with values in the cell, and write that "the overall optimal error $`\varepsilon_{opt}`$ is the radius of the largest cell" [Source paper, §1.2](https://arxiv.org/abs/1404.6853). We did not find this minimum with exact constants in the literature (search of 24 November 2026).

## Result

For vectors $`a_1,\ldots,a_m\in\mathbb R^n`$ and thresholds $`\tau_1,\ldots,\tau_m\in\mathbb R`$, the measurement of $`x`$ is the bit vector $`Q(x)\in\{0,1\}^m`$ with $`Q(x)_i=1`$ exactly when $`\langle a_i,x\rangle+\tau_i\ge0`$. A decoder is any map $`\Delta:\{0,1\}^m\to\mathbb R^n`$. Let $`R(n,m)`$ be the infimum of all $`\rho`$ such that for some $`a_i`$, $`\tau_i`$ and $`\Delta`$

```math
|x-\Delta(Q(x))|\le\rho\qquad\text{for all }x\in\mathbb R^n\text{ with }|x|\le1 .
```

**Theorem.** Let $`n\ge2`$. Then $`R(n,n)=\sqrt{1-1/n}`$, and $`R(n,m)=1`$ for every $`m\lt n`$, including $`m=0`$. These infima are attained.

Attained means that some vectors, thresholds and decoder reach the value. For $`m=n`$ the coordinate hyperplanes $`a_i=e_i`$, $`\tau_i=0`$ do so, with the decoder that returns the vector with coordinates $`\pm1/n`$, the sign of the $`i`$-th coordinate given by the $`i`$-th bit. For $`m\lt n`$ the decoder $`\Delta=0`$ does so. Geometrically, $`m`$ hyperplanes cut the ball into cells, and $`R(n,m)`$ is the infimum, over arrangements, of the largest radius of the smallest balls that contain the cells. In dimension one a single measurement achieves the error $`1/2`$, while the formula would give $`0`$, so the assumption $`n\ge2`$ is needed.

## How the proof works

Write $`b_i=-\tau_i`$, so that the $`i`$-th hyperplane is $`\langle a_i,x\rangle=b_i`$.

- **Cells lie in balls of radius $`\rho`$.** If a decoder has error at most $`\rho`$, every closed cell that has a point of the ball strictly off all hyperplanes lies in a ball of radius $`\rho`$: each point of the closed cell is a limit of points carrying exactly the bits of that cell.
- **Fewer than $`n`$ measurements.** Then some $`v\ne0`$ is orthogonal to every $`a_i`$. The antipodal points $`\pm v/|v|`$ have the bits of $`0`$ and lie at distance $`2`$, so $`\rho\ge1`$; the decoder $`0`$ reaches $`1`$.
- **Unit vectors with a short average.** If unit vectors $`q_i`$ lie within $`\rho`$ of a point $`y`$ and $`s=\sum_iw_iq_i`$ is a convex combination, then $`\rho^2\ge1-|s|^2`$, because $`\rho^2\ge\sum_iw_i|q_i-y|^2=1-|s|^2+|s-y|^2`$.
- **Normalization.** For $`m=n`$ one may assume the $`a_i`$ linearly independent (otherwise $`\rho\ge1`$ as above; every bound $`\rho\ge1`$ below exceeds $`\sqrt{1-1/n}`$) and $`b_i\le0`$ (flipping $`(a_i,b_i)`$ to $`(-a_i,-b_i)`$ only permutes the cells). With the dual basis $`\langle a_j,w_i\rangle=\delta_{ij}`$, the hyperplanes meet in the single point $`c=\sum_ib_iw_i`$.
- **Common point far from the centre.** If $`|c|\ge1`$, the cell containing $`0`$ also contains $`\pm c/|c|`$, so $`\rho\ge1`$. If $`|c|\lt1`$, the line $`c+\mathbb Rw_i`$ meets the sphere in $`p_i=c+s_iw_i`$ and $`p_i'=c+s_i'w_i`$ with $`s_i\gt0\gt s_i'`$; with $`t_i=-b_i/s_i\ge0`$ one has $`\sum_it_i(p_i-c)=-c`$. If $`T=\sum_it_i\ge1`$, this exhibits $`0`$ as a convex combination of unit vectors of one cell, and again $`\rho\ge1`$.
- **Water filling and a choice of chord ends.** If $`T\lt1`$, choose the level $`0\lt\tau\le1/n`$ with $`\sum_i\max(t_i,\tau)=1`$ and put $`\lambda_i=\max(t_i,\tau)`$. The points $`\mu_i=c+(t_i/\lambda_i)(p_i-c)`$ of the chords $`[p_i',p_i]`$ satisfy $`\sum_i\lambda_i\mu_i=0`$, and each term $`\lambda_i^2(1-|\mu_i|^2)`$ is at most $`\tau^2`$: it vanishes when $`t_i\ge\tau`$, because then $`\mu_i=p_i`$. The averaging identity $`\alpha|v+wp|^2+(1-\alpha)|v+wp'|^2=|v+w\mu|^2+w^2(1-|\mu|^2)`$ for $`\mu=\alpha p+(1-\alpha)p'`$, applied one index at a time, picks ends $`q_i\in\{p_i,p_i'\}`$ with $`|\sum_i\lambda_iq_i|^2\le n\tau^2\le1/n`$. The $`q_i`$ lie in one cell, which contains $`c`$, so $`\rho^2\ge1-1/n`$.
- **Upper bound.** For the coordinate hyperplanes and $`y_i=\pm1/n`$ as above, $`x_iy_i=|x_i|/n\ge x_i^2/n`$ and $`|y|^2=1/n`$, so $`|x-y|^2\le(1-2/n)|x|^2+1/n\le1-1/n`$ for $`n\ge2`$ and $`|x|\le1`$.

For $`n=2`$ the coordinate lines cut the disc into four quarter discs. The quarter disc with $`x_1,x_2\ge0`$ has the corners $`(0,0)`$, $`(1,0)`$, $`(0,1)`$, all at distance $`\sqrt{1/2}`$ from the decoder point $`(1/2,1/2)`$, and the upper bound with $`n=2`$ reads $`|x-y|^2\le1/2`$ on the whole disc. The lower bound picks the two unit vectors $`e_1,e_2`$ of this cell, whose average has squared length $`1/2`$, and gives $`\rho^2\ge1/2`$.

## Formal verification

Lean proves the theorem as stated: for every $`n\ge2`$, $`\sqrt{1-1/n}`$ is the least element of the set of worst-case errors achievable with $`n`$ measurements, and $`1`$ is the least element for every $`m\lt n`$. It also proves each lemma of the argument: cells in balls, the orthogonal-vector bound, the bound by a short average, the averaging identity that chooses the chord ends, the water-filling level and the existence of the chord ends. In the plane it checks the value $`\sqrt{1/2}`$, and in dimension one the achievability of the error $`1/2`$. Outside Lean, the note argues the description of the infimum as the largest circumradius of the cells; the works of Knudson, Saab and Ward, of Massimino and Davenport and of Cañete, Fernández and Márquez are cited; and that the question with exact constants was not found in a search of 24 November 2026 is our reading of the literature.

[Smallest worst-case error for at most n measurements](lean/HyperplaneCells/Main.lean#L597 "HyperplaneCells.main") · [Lower bound for n measurements](lean/HyperplaneCells/Main.lean#L292 "HyperplaneCells.lower_bound") · [The coordinate hyperplanes attain the bound](lean/HyperplaneCells/Main.lean#L541 "HyperplaneCells.upper_bound") · [Fewer measurements than the dimension](lean/HyperplaneCells/Main.lean#L284 "HyperplaneCells.one_le_of_lt")

[Guide](GUIDE.pdf) · [Research note](hyperplane-cells-circumradius.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `HyperplaneCells`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
