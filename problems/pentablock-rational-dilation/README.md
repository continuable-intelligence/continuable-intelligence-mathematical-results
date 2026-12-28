# Rational dilation fails on the pentablock

The commuting triple $`(E_{12},2E_{13},0)`$ of $`3\times3`$ matrices has the closed pentablock as a spectral set for polynomials and rational functions. It admits no dilation to a commuting normal triple with joint spectrum in the closed pentablock. This gives a negative answer to [Pal and Tomar's question](https://arxiv.org/abs/2309.15080v3) (§1 and §7) about dilation to a pentablock isometry. Our result entered the catalogue on 4 December 2026. S. Pal and N. Tomar independently establish failure of rational dilation on the pentablock and the hexablock in [On rational dilation on two domains associated with the μ-synthesis, arXiv:2612.14194v1](https://arxiv.org/abs/2612.14194v1) (9 December 2026, Theorem 1.4).

Both proofs use the known obstruction for the Euclidean ball. In their Example 2.4 the row $`(a,s/2)`$ has norm $`\sqrt{5}/2`$ at $`(E_{12},E_{13},0)`$. At our triple the same row has norm $`\sqrt{2}`$. In our reading, Proposition 2.18 and Theorem 4.2(3) of their [earlier paper](https://arxiv.org/abs/2309.15080v3) already give the unscaled example as a pentablock contraction without a pentablock isometric dilation. The joint spectrum of a normal triple is read as the spectrum in the algebra of all operators; the literal reading by the polynomial joint spectrum would leave no dilation even for the zero triple, and since our spectrum is the smallest one, the theorem excludes the dilations of every reading.

## Result

With $`\pi(M)=(m_{21},\mathop{\mathrm{tr}}\nolimits M,\det M)`$ and the operator norm on $`M_2(\mathbb C)`$, the pentablock of Agler, Lykova and Young is $`\mathbb P=\{\pi(M):\|M\|\lt1\}\subset\mathbb C^3`$, and $`\overline{\mathbb P}=\{\pi(M):\|M\|\le1\}`$. Its distinguished boundary is

```math
b\mathbb P=\bigl\{(a,s,p):\ |a|^2+\tfrac14|s|^2=1,\ |p|=1,\ s=\bar s\,p\bigr\}.
```

A commuting triple $`T`$ is a $`\mathbb P`$-contraction if $`\|f(T)\|\le\sup_{\overline{\mathbb P}}|f|`$ for every polynomial $`f`$. The joint spectrum $`\sigma(N)`$ of a commuting tuple on $`L`$ is the set of $`\lambda`$ for which $`\sum_i(N_i-\lambda_i)B_i=1`$ has no solution in $`\mathcal B(L)`$. A $`\mathbb P`$-unitary is a commuting normal triple with $`\sigma(N)\subseteq b\mathbb P`$, a $`\mathbb P`$-isometry is its restriction to a joint invariant subspace, and $`V`$ on $`K\supseteq H`$ dilates $`T`$ if $`A^iS^jP^k=P_HX^iY^jZ^k|_H`$ for all $`i,j,k\ge0`$.

**Theorem.** On $`\mathbb C^3`$ let $`T=(A,S,P)=(E_{12},2E_{13},0)`$.
(i) $`T`$ is a $`\mathbb P`$-contraction. More strongly, if $`p,q`$ are polynomials and $`q`$ has no zero on $`\overline{\mathbb P}`$, then $`q(T)`$ is invertible and $`\|p(T)q(T)^{-1}\|\le\sup_{\overline{\mathbb P}}|p/q|`$.
(ii) $`T`$ has no dilation, on any Hilbert space, to the restriction to a joint invariant subspace of a commuting normal triple $`N`$ with $`\sigma(N)\subseteq\overline{\mathbb P}`$. In particular, $`T`$ has no $`\mathbb P`$-isometric dilation.

No minimality of the dilation and no condition on its last component is assumed. Moreover $`\overline{\mathbb P}`$ is a spectral set but not a complete spectral set for $`T`$: the row $`(a,s/2)`$ has norm at most one on $`\overline{\mathbb P}`$, while $`\|(A,S/2)\|=\sqrt2`$. By Arveson's theorem (cited, not read; as cited by Jindal and Kumar and by Pal and Tomar in their work on the hexablock) this is, as we read it, another form of the failure of rational dilation.

## How the proof works

- **A necessary condition.** If $`M`$ is a contraction and $`(a,s,p)=\pi(M)`$, then $`|a|^2+\frac14|s|^2\le|a|^2+\frac12(|m_{11}|^2+|m_{22}|^2)\le1`$ from the first column and the second row. A normal triple with $`\sigma(N)\subseteq\overline{\mathbb P}`$ has all its character values there, so $`N_1N_1^*+\frac14N_2N_2^*\le1`$, and compressing gives $`AA^*+\frac14SS^*\le1`$ for anything it dilates.
- **The obstruction (ii).** For the triple, $`AA^*+\frac14SS^*=E_{12}E_{21}+E_{13}E_{31}=2E_{11}`$, which is not $`\le1`$.
- **Discs in the pentablock.** For $`|\alpha|^2+|\beta|^2=1`$ the matrix $`\begin{pmatrix}\beta&-\bar\alpha u\\ \alpha&\beta\end{pmatrix}`$, with $`|u|=1`$ and $`u\bar\beta=\beta`$, is unitary, so $`\lambda\mapsto(\lambda\alpha,2\lambda\beta,\lambda^2\delta)`$ maps the disc into $`\overline{\mathbb P}`$. Schwarz–Pick at the centre gives $`C|\alpha\partial_af(0)+2\beta\partial_sf(0)|\le C^2-|f(0)|^2`$ whenever $`|f|\lt C`$ on $`\overline{\mathbb P}`$.
- **The spectral set (i).** All products of two of $`A,S,P`$ vanish, so $`f(T)=f(0)1+\partial_af(0)E_{12}+2\partial_sf(0)E_{13}`$ for every rational $`f=p/q`$ with $`q`$ zero-free on $`\overline{\mathbb P}`$, and the derivative bound with Cauchy–Schwarz gives $`\|f(T)v\|\le C\|v\|`$.
- **The joint spectrum.** $`\sigma(N)`$ lies in the joint spectrum relative to every algebra of operators and, for normal $`N`$, equals the set of character values of the generated $`C^*`$-algebra. Read with the polynomial joint spectrum, the definition of a $`\mathbb P`$-unitary would exclude every dilation of the zero triple, which by our reading has one, $`(U,0,W)`$ with two shifts on $`\ell^2(\mathbb Z^2)`$.

On the triple, the row $`(A,S/2)`$ sends $`(x,y)`$ to $`(x_2+y_3,0,0)`$, so its norm is $`\sqrt2`$, attained at $`x=e_2`$, $`y=e_3`$, and $`AA^*+\frac14SS^*`$ exceeds the identity by $`E_{11}`$; for the ball example $`(E_{12},E_{13},0)`$ the same operator is $`\frac54E_{11}`$.

## Formal verification

Lean proves the theorem in both forms, the main statement as a pentablock contraction on $`\mathbb C^3`$ without a pentablock isometric dilation and the strong one with rational functions and all normal extensions, with the dilation space and the space of the normal extension ranging over independent universes and subspaces given by isometric embeddings. It proves the three lemmas, the propositions on the row, the ball example, the joint spectrum and the shift, the formula for the distinguished boundary, and the failure of the complete spectral set condition. Cited from the literature, not formalized: the Euclidean-ball example of Misra, Pal and Varughese; Example 6.1 and Corollary 6.10 of Meyer; the method of Parrott; Proposition 2.18, Theorem 4.2(3), Lemma 2.15, Theorems 7.5, 7.6 and Proposition 7.8 of Pal and Tomar; the results of Mandal and Ray on the tetrablock, of Pal and Tomar on the hexablock, of Pal and Paul and of Su and Tomar. Cited, not read: the works of Misra and of Misra and Sastry, as credited by Misra, Pal and Varughese; the bound of Paulsen, as used by Meyer; Arveson's theorem, as cited by Jindal and Kumar and by Pal and Tomar in their work on the hexablock; Agler's theorem, as quoted by Bhowmik; and the standard fact that the joint spectrum of a commuting normal tuple is its Taylor spectrum, which is not used. Reading of the source: that the facts of Pal and Tomar give $`(E_{12},E_{13},0)`$ as a pentablock contraction without a pentablock isometric dilation, and that the factor $`2`$ comes from their Lemma 2.15; that by Arveson's theorem the failure of the complete spectral set condition is another form of the failure of rational dilation; that no implication from the tetrablock to the pentablock was found in the sources cited, and that a sentence of Pal and Tomar transfers a failure on the pentablock to the hexablock; and the remark of Pal and Tomar identifying the polynomial joint spectrum with the Taylor joint spectrum.

The two main statements quantify the triple existentially. The proof of `main_strong` uses the displayed triple, and `statement_of_strong` keeps that same witness when it derives `main`.

[The triple (E₁₂, 2E₁₃, 0)](lean/PentablockDilation/Contraction.lean#L215 "PentablockDilation.triple") · [Commutativity](lean/PentablockDilation/Contraction.lean#L218 "PentablockDilation.triple_commute") · [Rational spectral set for this triple](lean/PentablockDilation/Contraction.lean#L312 "PentablockDilation.isRationalSpectralSet_triple") · [Absence of a dilation in the closed pentablock](lean/PentablockDilation/Main.lean#L42 "PentablockDilation.not_hasDilationIn_triple") · [Failure of complete spectrality](lean/PentablockDilation/Extras.lean#L349 "PentablockDilation.not_isCompleteSpectralSet_triple")

[Existence of a counterexample to rational dilation](lean/PentablockDilation/Main.lean#L56 "PentablockDilation.main_strong") · [Passage to the isometric dilation problem](lean/PentablockDilation/Sanity.lean#L170 "PentablockDilation.statement_of_strong") · [Existence of a contraction without isometric dilation](lean/PentablockDilation/Main.lean#L60 "PentablockDilation.main") · [The necessary condition for dilations](lean/PentablockDilation/NoDilation.lean#L70 "PentablockDilation.HasDilationIn.bound") · [The distinguished boundary](lean/PentablockDilation/Boundary.lean#L460 "PentablockDilation.distinguishedBoundary_pentablock")

[Guide](GUIDE.pdf) · [Research note](pentablock-rational-dilation.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `PentablockDilation`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
