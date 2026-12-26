# Eigenvalues and singular values of a product of two sectorial matrices

We prove a precise form, stated by us, of the comparison between the product $`AB`$ of two sectorial matrices and the product $`\mathop{\mathrm{Re}}\nolimits A\mathop{\mathrm{Re}}\nolimits B`$ of their real parts: with numerical ranges in the sectors $`|\arg z|\le\alpha`$ and $`|\arg z|\le\beta`$, $`\alpha,\beta\lt\pi/2`$, the best constant in the upper bound for the product of the $`k`$ largest moduli of eigenvalues is $`(\cos\alpha\cos\beta)^{-k}`$, the best constant in the lower bound for the $`k`$ smallest is $`1`$, the opposite bounds hold with explicit constants that are best for $`n=2`$, $`k=1`$, and the products of the $`k`$ largest singular values, $`1\le k\lt n`$, admit no upper constant and no positive lower constant unless both angles are zero. The problem comes from a list of open problems drawn from the research literature. Drury and Lin bound the singular values of one sectorial matrix by those of its real part and leave a reversed inequality "as a research problem" [Related setting, Section 4](https://doi.org/10.7153/oam-08-64), and Mao, Qiu, Ringh and Wang ask whether the magnitudes of the eigenvalues of $`AB`$ obey a containment like their arguments [Related question, Section 2.4](https://repository.hkust.edu.hk/ir/Record/1783.1-116180); those questions are not answered here. As the note argues, the upper bound for the largest and the lower bound for the smallest moduli, without sharpness, follow quickly from a decomposition of Zhang and the inequalities of Weyl and Horn (cited, not read; as quoted by Wang, Chen, Khong and Qiu, arXiv:1904.07211v2, Section 1, from Marshall, Olkin and Arnold, 9.E.1 and 9.H.1); the sharpness, the opposite bounds and the singular-value statement were not found in the sources we read (search of 24 November 2026).

## Result

For an $`n\times n`$ complex matrix let $`W(A)=\{x^*Ax:x^*x=1\}`$, $`\mathop{\mathrm{Re}}\nolimits A=\frac12(A+A^*)`$, and $`A\in\mathcal S_\alpha`$ if $`\mathop{\mathrm{Re}}\nolimits x^*Ax\gt0`$ and $`|\mathop{\mathrm{Im}}\nolimits x^*Ax|\le\tan\alpha\mathop{\mathrm{Re}}\nolimits x^*Ax`$ for all $`x\ne0`$. Then the eigenvalues of $`\mathop{\mathrm{Re}}\nolimits A\mathop{\mathrm{Re}}\nolimits B`$ are positive. $`P_k(M)`$ and $`p_k(M)`$ are the products of the $`k`$ largest and of the $`k`$ smallest moduli of eigenvalues, with multiplicity, and $`Q_k(M)`$ the product of the $`k`$ largest singular values. For $`F\in\{P_k,p_k,Q_k\}`$, $`c`$ is an upper constant if $`F(AB)\le c\,F(\mathop{\mathrm{Re}}\nolimits A\mathop{\mathrm{Re}}\nolimits B)`$ for all $`A\in\mathcal S_\alpha`$, $`B\in\mathcal S_\beta`$ of order $`n`$, and a lower constant if $`c\,F(\mathop{\mathrm{Re}}\nolimits A\mathop{\mathrm{Re}}\nolimits B)\le F(AB)`$ for all of them.

**Theorem.** Let $`0\le\alpha,\beta\lt\pi/2`$, $`n\ge1`$, $`0\le k\le n`$ and $`S=(1+(n-1)\sin\alpha)(1+(n-1)\sin\beta)`$.
(i) The least upper constant of $`P_k`$ is $`(\cos\alpha\cos\beta)^{-k}`$.
(ii) The greatest lower constant of $`p_k`$ is $`1`$.
(iii) The least upper constant of $`Q_n`$ is $`(\cos\alpha\cos\beta)^{-n}`$, and its greatest lower constant is $`1`$.
(iv) $`S^{-k}`$ is a lower constant of $`P_k`$, and $`(\cos\alpha\cos\beta)^{-n}S^{n-k}`$ is an upper constant of $`p_k`$.
Let moreover $`1\le k\lt n`$.
(v) Every lower constant of $`P_k`$ is at most $`((1+\sin\alpha)(1+\sin\beta))^{-1}`$, and every upper constant of $`p_k`$ is at least $`((1-\sin\alpha)(1-\sin\beta))^{-1}`$.
(vi) If $`\alpha\gt0`$ or $`\beta\gt0`$, then $`Q_k`$ has no upper constant and no positive lower constant.
(vii) If $`n=2`$ and $`k=1`$, the two bounds in (v) are the greatest lower constant of $`P_1`$ and the least upper constant of $`p_1`$.

In particular, if $`1\le k\lt n`$ and one angle is positive, $`1`$ is not a lower constant of $`P_k`$: the lower bound (ii) fails for the largest moduli. For $`n\ge3`$ and $`1\le k\lt n`$ the best opposite constants lie between the bounds of (iv) and (v).

## How the proof works

- **Compound matrices.** The $`k`$-th compound $`\wedge^kM`$, the matrix of minors of order $`k`$, is multiplicative, has norm $`Q_k(M)\le\|M\|^k`$, and satisfies $`P_k(M)\le\|\wedge^kM\|`$ with equality for Hermitian $`M`$, while $`P_{n-k}(M)\,p_k(M)=|\det M|`$.
- **The normal form.** $`A=RZR`$ with $`R=(\mathop{\mathrm{Re}}\nolimits A)^{1/2}`$ and $`Z`$ unitarily similar to $`\mathop{\mathrm{diag}}\nolimits (1+i\ell_j)`$, $`|\ell_j|\le\tan\alpha`$, so $`\|\wedge^kZ\|\le(\cos\alpha)^{-k}`$ and $`\|\wedge^kZ\|\le|\det Z|`$. With $`B=TYT`$, $`AB`$ has the characteristic polynomial of $`Z(RT)Y(TR)`$ and $`\mathop{\mathrm{Re}}\nolimits A\mathop{\mathrm{Re}}\nolimits B`$ that of $`(TR)^*(TR)`$, so $`P_k(AB)\le\|\wedge^kZ\|\|\wedge^kY\|P_k(\mathop{\mathrm{Re}}\nolimits A\mathop{\mathrm{Re}}\nolimits B)`$. This gives (i) and, through determinants, (ii); scalar matrices $`(1+i\tan\alpha)I`$ and $`I`$ show sharpness.
- **The opposite bounds.** A congruence $`X`$ makes $`XAX^*`$ and $`(X^{-1})^*BX^{-1}`$ upper triangular at once. After scaling the diagonal to modulus one, an off-diagonal entry of a triangular sectorial matrix is at most $`2\sin\alpha`$, so its real part has norm at most $`1+(n-1)\sin\alpha`$; compounds then give (iv).
- **Extremal examples.** Two-by-two blocks $`\begin{bmatrix}1&ix\\ix&h\end{bmatrix}`$ with $`x^2\le h\tan^2\alpha`$ and $`\begin{bmatrix}1&0\\2e\sin\alpha&e^2\end{bmatrix}`$, padded with diagonal entries, give (v) and, for $`e\to0`$, the unbounded ratios of (vi). For $`n=2`$ the constants of (iv) equal the bounds of (v), which is (vii).

For $`\alpha=\beta=\pi/6`$ and $`n=2`$ (our substitution into these formulas): the extremal pair of (v) has $`A_2B_2`$ with the double eigenvalue $`4/9`$ while $`\mathop{\mathrm{Re}}\nolimits A_2\mathop{\mathrm{Re}}\nolimits B_2=\mathop{\mathrm{diag}}\nolimits (1,1/9)`$. So for $`P_1`$ the best constants are $`4/9`$ below and $`4/3`$ above, and for $`p_1`$ they are $`1`$ below and $`4`$ above.

## Formal verification

Lean proves the theorem with all seven parts, as least and greatest elements of the sets of admissible constants, the corollary, all lemmas (compounds, the normal form, the simultaneous triangular congruence, the entry bound, the blocks) and the facts of the setting. Not claimed in Lean: the best constants of (iv) for $`n\ge3`$, cases of equality, infinite dimension, and the remarks on the literature: the results of Drury and Lin, Lin, Zhang, Wang, Chen, Khong and Qiu, and Mao, Qiu, Ringh and Wang are cited; the inequalities of Weyl and Horn are cited, not read, as quoted by Wang, Chen, Khong and Qiu from Marshall, Olkin and Arnold. That (i) and (ii) without the sharpness of the constants follow from Zhang's decomposition and these inequalities is argued in the note.

[Main theorem: the seven parts](lean/SectorialProduct/Main.lean#L238 "SectorialProduct.main") · [Best upper constant for the k largest moduli](lean/SectorialProduct/Main.lean#L90 "SectorialProduct.isLeast_largest") · [The extremal two-by-two pair](lean/SectorialProduct/Families.lean#L157 "SectorialProduct.exists_extremal") · [Singular values are not comparable](lean/SectorialProduct/Singular.lean#L178 "SectorialProduct.upperConstants_singular")

[Guide](GUIDE.pdf) · [Research note](sectorial-product-eigenvalues.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SectorialProduct`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
