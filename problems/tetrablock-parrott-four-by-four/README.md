# A Parrott triple of 4 × 4 matrices for which the closed tetrablock is spectral but not completely spectral

We prove a precise form, stated by us, of the theorem of Mandal and Ray on Parrott triples for the tetrablock: for the explicit matrices $`A=(\frac34E_{12},\frac34E_{21},\frac12I)`$ in $`M_2(\mathbb C)`$, the commuting triple $`T_j=\left(\begin{smallmatrix}0&A_j\\0&0\end{smallmatrix}\right)`$ on $`\mathbb C^2\oplus\mathbb C^2`$ has the closed tetrablock $`\overline{\mathbb E}`$ as a spectral set but not as a complete spectral set, and it has no dilation to the restriction of a commuting normal triple with joint spectrum in $`\overline{\mathbb E}`$. Mandal and Ray prove that such matrices exist in $`M_n`$ for some $`n`$, and conclude that rational dilation fails on the tetrablock [Source paper, Theorem 0.1](https://arxiv.org/abs/2609.37698v1); their size comes from Pisier's theorem $`\mathrm{MIN}(Y)\ne\mathrm{MAX}(Y)`$ for the three-dimensional space $`Y=\ell^1_2\oplus_\infty\mathbb C`$ (cited, not read; as cited by Mandal and Ray), which supplies no witness. No source we read asks for the size, and the statement with $`2\times2`$ blocks is ours. An explicit Parrott triple for the tetrablock was not found by the recorded search of 10 December 2026; the closest explicit examples, for the closed tridisc and a seven-dimensional generalized tetrablock, and for the hexablock and the pentablock, are those of Gupta, Mandal, Pal and Paul and of Pal and Tomar.

## Result

The tetrablock is

```math
\mathbb E=\{x\in\mathbb C^3:\ 1-x_1z-x_2w+x_3zw\ne0\ \text{for all } z,w\in\overline{\mathbb D}\},
```

and $`\overline{\mathbb E}`$ is its closure. Following Mandal and Ray, a compact set $`X\subset\mathbb C^3`$ is a *spectral set* for a commuting triple $`T`$ on a Hilbert space $`H`$ if for all polynomials $`p,q`$ with $`q\ne0`$ on $`X`$ the operator $`q(T)`$ is invertible and $`\|p(T)q(T)^{-1}\|\le\sup_X|p/q|`$. It is a *complete spectral set* if the same holds for every $`k\times k`$ matrix $`F=(p_{ij}/q_{ij})`$ of such quotients, with the operator norm of $`[p_{ij}(T)q_{ij}(T)^{-1}]`$ on $`H^k`$ on the left and $`\sup_{z\in X}\|F(z)\|`$, the norm on $`\ell^2_k`$, on the right. A triple $`N`$ on $`K`$ *dilates* $`T`$ along an isometry $`V:H\to K`$ if $`T^\alpha=V^*N^\alpha V`$ for every monomial; joint spectra are taken relative to all bounded operators on $`K`$; the distinguished boundary $`b\mathbb E`$ is the intersection of all closed subsets of $`\overline{\mathbb E}`$ on which every function continuous on $`\overline{\mathbb E}`$ and holomorphic on $`\mathbb E`$ attains its maximum modulus.

**Theorem 1.** There are $`A_1,A_2,A_3\in M_2(\mathbb C)`$, for instance $`A=(\frac34E_{12},\frac34E_{21},\frac12I)`$, such that the triple $`T_j=\left(\begin{smallmatrix}0&A_j\\0&0\end{smallmatrix}\right)`$ on $`\mathbb C^2\oplus\mathbb C^2`$

1. commutes, and has $`\overline{\mathbb E}`$ as a spectral set;
2. does not have $`\overline{\mathbb E}`$ as a complete spectral set;
3. has no normal dilation with joint spectrum in $`b\mathbb E`$;
4. has no dilation to the restriction of a commuting normal triple with joint spectrum in $`\overline{\mathbb E}`$.

Clause 3 is the failure of rational dilation for this triple, and clause 4 is stronger. Dilations are asked for polynomials only and the joint spectrum is taken relative to all bounded operators, the smallest choice, so the two negative clauses are at least as strong as the normal $`b\mathbb E`$-dilation of the source. The theorem is a statement about the size: $`T`$ acts on $`\mathbb C^4`$. It is not forced by the definitions: for $`A=0`$ the triple is $`0`$, $`\overline{\mathbb E}`$ is a spectral and a complete spectral set for it, and it dilates to itself (Proposition 13).

## How the proof works

Write $`[c,M]`$ for the operator $`\left(\begin{smallmatrix}cI&M\\0&cI\end{smallmatrix}\right)`$ on $`\mathbb C^2\oplus\mathbb C^2`$, and let $`\rho=\frac34`$.

- **Nilpotent calculus (Lemma 3).** All products $`T_iT_j`$ vanish, so the triple commutes and $`p(T)=[p(0),\sum_j\partial_jp(0)A_j]`$ for every polynomial $`p`$; $`[c,M]`$ is invertible when $`c\ne0`$, and the same formula holds for $`p/q`$ with $`q(0)\ne0`$.
- **Block norms (Lemma 4).** If $`C\|M\|\le C^2-|c|^2`$, then $`\|[c,M]\|\le C`$, by Cauchy–Schwarz.
- **Discs in the tetrablock (Lemma 5).** For $`|u|,|v|\le1`$ and $`|\lambda|\lt 1`$, $`1-u\lambda z-v\lambda w+uv\lambda^2zw=(1-u\lambda z)(1-v\lambda w)\ne0`$, so $`(u\lambda,v\lambda,uv\lambda^2)\in\mathbb E`$; likewise $`(0,0,\lambda)\in\mathbb E`$. The Schwarz–Pick lemma along these discs gives, for $`f=p/q`$ with $`|f|\lt C`$ on $`\overline{\mathbb E}`$, $`C(|\partial_1f(0)|+|\partial_2f(0)|)\le C^2-|f(0)|^2`$ and $`C|\partial_3f(0)|\le C^2-|f(0)|^2`$.
- **The witness is an $`\ell^1_2\oplus_\infty\mathbb C`$ contraction (Proposition 2).** If $`|c_1|+|c_2|\le D`$ and $`|c_3|\le D`$, then $`\|c_1A_1+c_2A_2+c_3A_3\|\le D`$. The matrix is $`\left(\begin{smallmatrix}c_3/2&3c_1/4\\3c_2/4&c_3/2\end{smallmatrix}\right)`$, and the quadratic inequality behind the bound is checked on the whole triangle of admissible moduli by a positivity certificate.
- **The spectral clause (Proposition 6).** The three facts above give $`\|p(T)q(T)^{-1}\|\le C+\varepsilon`$ for every $`C\ge\sup_{\overline{\mathbb E}}|p/q|`$ and every $`\varepsilon\gt 0`$.
- **Two inequalities on $`\overline{\mathbb E}`$ (Lemmas 7 and 8).** From the definition of $`\mathbb E`$: $`|x_1-x_3w|\le|1-x_2w|`$ and $`|x_2-x_3w|\le|1-x_1w|`$ for $`|w|\le1`$, hence $`|x_1-\bar x_2x_3|+|x_2-\bar x_1x_3|\le1-|x_3|^2`$ and $`|x_i|\le1`$. With $`L(x)=\left(\begin{smallmatrix}0&x_1\\x_2&0\end{smallmatrix}\right)`$, a Gram identity then gives $`\|(\rho x_3I+L(x))u\|\le\|(I+\rho L(x))u\|`$ for every $`u\in\mathbb C^2`$.
- **One matrix polynomial (Proposition 9).** With $`y=\rho^2x_1x_2`$, $`S=1+y+y^2+y^3`$ and

```math
N=\begin{pmatrix}\rho(x_3-x_1x_2)&x_1(1-\rho^2x_3)\\ x_2(1-\rho^2x_3)&\rho(x_3-x_1x_2)\end{pmatrix},\qquad P=NS,
```

  the substitution $`u=(v_0-\rho x_1v_1,\ v_1-\rho x_2v_0)`$ turns $`P(x)v`$ into $`S(\rho x_3I+L(x))u`$ and $`(I+\rho L(x))u`$ into $`(1-y)v`$, so $`\|P(x)\|\le|1-y^4|\le1+(\frac9{16})^4`$ on $`\overline{\mathbb E}`$.
- **Not completely spectral (Proposition 10).** Since $`N(0)=0`$ and $`S(0)=1`$, the block operator $`[P_{ij}(T)]`$ has blocks $`[0,M_{ij}]`$ with $`M=\left(\begin{smallmatrix}\rho A_3&A_1\\A_2&\rho A_3\end{smallmatrix}\right)`$, and it maps $`((0,e_1),(0,e_2))`$ to $`\frac98((e_1,0),(e_2,0))`$, so its norm is at least $`\frac98`$.
- **No dilation (Lemma 11, Proposition 12).** For a commuting normal triple $`N`$ with joint spectrum in $`\overline{\mathbb E}`$, the Gelfand transform passes the bound $`\|P(z)\|\le1+(\frac9{16})^4`$ from the points of the spectrum to the operator matrix $`[P_{ij}(N)]`$. A dilation to the restriction of $`N`$ makes $`N`$ itself a dilation of $`T`$, compression does not increase norms, and $`\frac98`$ exceeds the bound. Since $`\overline{\mathbb E}`$ is compact, it is a closed boundary, so $`b\mathbb E\subseteq\overline{\mathbb E}`$, and clause 3 follows from clause 4.

On the witness the numbers are explicit. Here $`\rho A_3=\frac38I`$, so $`M_{00}e_1+M_{01}e_2=(\frac38+\frac34)e_1=\frac98e_1`$ and $`M_{10}e_1+M_{11}e_2=(\frac34+\frac38)e_2=\frac98e_2`$, while $`(\frac9{16})^4=\frac{6561}{65536}\lt \frac18`$: the operator side is at least $`\frac98=1.125`$ and the function side at most $`\frac{72097}{65536}\lt 1.1002`$. Proposition 2 also records the dual picture: for $`B=(E_{12},E_{21},I)`$, $`\sum_jB_j\otimes A_j`$ has the eigenvalue $`\frac54`$ on $`e_1\otimes e_1+e_2\otimes e_2`$, the matrix form of the failure that the polynomial $`P`$ makes concrete.

## Formal verification

Lean proves Theorem 1 as the existential statement with $`2\times2`$ blocks, the triple acting on the Euclidean space $`\mathbb C^{2+2}`$, the dilation space and the space of the normal extension ranging over independent universes, and subspaces given by isometric embeddings. It proves every numbered statement of the note: the witness bounds and the dual eigenvalue (Proposition 2), the calculus, the block norms and the derivative bounds (Lemmas 3–5), the spectral clause (Proposition 6), the inequalities on the closed tetrablock and the Gram bound (Lemmas 7 and 8), the bound on $`P`$ and the failure of the complete spectral clause (Propositions 9 and 10), the matrix bound for normal triples (Lemma 11), both negative dilation clauses (Proposition 12) and the check with $`A=0`$ (Proposition 13). The polynomial calculus, the joint spectra of commuting normal operators, the Schwarz–Pick step and the passage from a dilation of a restriction to a dilation are copied from our formalization for the pentablock. Cited from the literature and outside the Lean project: Theorem 0.1, Corollary 3.3, the definitions, the tetrablock (0.1), the slices of Proposition 2.1, the inequalities (2.3), the function $`F_\rho`$ of Theorem 2.6, Theorem 2.8, the formula (2.25), the Parrott-like homomorphism (3.1)–(3.7), Lemma 3.1 and Theorem 3.2 of Mandal and Ray; the counterexample of Pal (2015) to a condition stated to be necessary for a class of $`\mathbb E`$-contractions; the tetrablock-isometric lift of Ball and Sau; the explicit $`4\times4`$ Parrott triple for the closed tridisc and the generalized tetrablock of Gupta, Mandal, Pal and Paul; the explicit counterexamples on the hexablock and the pentablock of Pal and Tomar. Cited, not read, as cited by Mandal and Ray: Corollary 3.9 of Pisier's book on operator spaces (behind their Corollary 3.3), the theorem of Paulsen stated as their Theorem 3.2, and the inequalities (2.3), (2.4) and the distinguished boundary (2.5) of Abouhajar, White and Young; the inequalities (2.3) and the bound $`|x_i|\le1`$ on $`\overline{\mathbb E}`$ are proved here from the definition of $`\mathbb E`$, and the bound on $`P`$ is proved without the distinguished boundary. Argued in the note, outside Lean: the operator-space form of Proposition 2, that by (2.25), Proposition 2.1 and Corollary 2.7 of Mandal and Ray, applied to our $`A`$ and $`B`$, the map $`e_j\mapsto A_j`$ is a contraction $`\ell^1_2\oplus_\infty\mathbb C\to M_2`$ that is not $`2`$-contractive on $`\mathrm{MIN}(\ell^1_2\oplus_\infty\mathbb C)`$. Reading of the source: that no source read asks for the size $`n`$, and that an explicit Parrott triple for $`\mathbb E`$ was not found by the recorded search of 10 December 2026.

[The explicit Parrott triple: spectral, not completely spectral, no dilation](lean/TetrablockParrott/YesMain.lean#L158 "TetrablockParrott.main") · [The closed tetrablock is a spectral set for the triple](lean/TetrablockParrott/YesSpectral.lean#L301 "TetrablockParrott.isRationalSpectralSet_witness") · [The complete spectral clause fails](lean/TetrablockParrott/YesComplete.lean#L138 "TetrablockParrott.not_isCompleteRationalSpectralSet_witness") · [The bound on the matrix polynomial over the closed tetrablock](lean/TetrablockParrott/YesComplete.lean#L42 "TetrablockParrott.norm_pPoly_le")

[Guide](GUIDE.pdf) · [Research note](tetrablock-parrott-four-by-four.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `TetrablockParrott`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
