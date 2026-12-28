# When the isoholonomic bound is attained for isospectral mixed states

We prove a precise form, stated by us, of the question when the isoholonomic inequality for closed curves of isospectral mixed states is an equality: on $`\mathbb C^N`$, for states of rank $`n`$ whose distinct eigenvalues have multiplicities $`m_1,\dots,m_l`$, the bound is attained for every element of the gauge group if and only if $`N\ge n+\max_jm_j`$, and a given element $`\Gamma`$ is attained if and only if some orthogonal projection $`R`$ of $`\mathbb C^N`$ satisfies $`e^{-2\pi i E_j^*RE_j}=\Gamma_j`$ for every block. Sönnerborn proves the inequality and its attainment for every element of the gauge group when $`N\ge2n`$ [Source paper](https://arxiv.org/abs/2506.10215). The problem comes from a list of open problems drawn from the research literature; for a single eigenvalue ($`l=1`$) Sönnerborn asked when the bound is tight [Question for one eigenvalue, Section IV](https://arxiv.org/abs/2404.05844), and that case was answered, with the exact least length, in [a note of 8 November 2026](https://github.com/headllesslulu/shortest-holonomy-loops) and in our earlier note *The exact isoholonomic minimum in finite dimension*. For $`l\ge2`$ we did not find the criteria (2) and (3) below in the literature (search of 24 November 2026).

## Result

Let $`p_1,\dots,p_l\gt 0`$ be distinct, let $`m_1,\dots,m_l`$ be multiplicities and $`n=\sum_jm_j`$. A state $`\rho=\sum_jp_jE_jE_j^*`$ on $`\mathbb C^N`$ is given by mutually orthogonal orthonormal frames $`E_j:\mathbb C^{m_j}\to\mathbb C^N`$. A closed curve of such states, $`\rho_t=\sum_jp_jF_j(t)F_j(t)^*`$ for $`0\le t\le T`$, is given with its horizontal lift: $`F_j^*F_j'=0`$ for every $`j`$ and $`F_j(0)=E_j`$. Its holonomy is $`\Gamma=(\Gamma_j)`$ with $`F_j(T)=E_j\Gamma_j`$, and its length is $`\int_0^T\bigl(\sum_jp_j\|F_j'\|^2\bigr)^{1/2}dt`$ in the Hilbert–Schmidt norm. Curves are continuously differentiable, with one-sided derivatives at the ends. If $`\Gamma_j\in U(m_j)`$ has the eigenvalues $`e^{i\theta_{ja}}`$, $`0\le\theta_{ja}\lt2\pi`$, Sönnerborn's isoholonomic inequality reads

```math
\text{length}^2\ \ge\ \sum_jp_j\sum_{a=1}^{m_j}\theta_{ja}(2\pi-\theta_{ja}).
```

An element $`\Gamma`$ of the gauge group $`U(m_1)\times\dots\times U(m_l)`$ is *attained* if some curve with the given initial frames $`E_j`$ and the holonomy $`\Gamma`$ has equality.

**Theorem.** Let $`E_j`$ be any initial frames.
(1) The inequality holds for every curve.
(2) $`\Gamma`$ is attained if and only if there is an orthogonal projection $`R`$ of $`\mathbb C^N`$ with $`e^{-2\pi iE_j^*RE_j}=\Gamma_j`$ for all $`j`$, and if and only if there is a Hermitian $`S`$ of order $`n`$, $`0\le S\le1`$, with at most $`N-n`$ eigenvalues in $`(0,1)`$, whose diagonal blocks satisfy $`e^{-2\pi iS_{jj}}=\Gamma_j`$.
(3) All $`\Gamma\in U(m_1)\times\dots\times U(m_l)`$ are attained if and only if $`N\ge n+\max_jm_j`$.
(4) If $`N=n`$ and all $`m_j=1`$, then $`\Gamma`$ is attained if and only if $`\prod_j\Gamma_j=1`$.

The threshold in (3) is exact: if $`N\lt n+\max_jm_j`$, the element with $`\Gamma_k=-1`$ on a block of largest multiplicity and $`\Gamma_j=1`$ elsewhere is not attained. As corollaries, every $`\Gamma`$ is attained when all $`m_j=1`$ and $`N\ge n+1`$; for $`l=1`$ every $`\Gamma`$ is attained if and only if $`N\ge2m_1`$ (a known case); and if $`N=n\ge1`$ some $`\Gamma`$ is not attained.

## How the proof works

- **One column.** Let $`f`$ be a unit vector curve with $`\langle f,f'\rangle=0`$ and $`f(T)=e^{-2\pi iq}f(0)`$, $`0\le q\le1`$, whose speed is $`L\tau'`$ for a nondecreasing parameter $`\tau`$ from $`0`$ to $`1`$. Then $`Y=e^{\pi i(2q-1)\tau}f`$ runs on the unit sphere from $`Y(0)`$ to $`-Y(0)`$ with speed $`(\pi^2(2q-1)^2+L^2)^{1/2}\tau'`$, so $`\pi^2(2q-1)^2+L^2\ge\pi^2`$, that is $`L^2\ge4\pi^2q(1-q)`$. In the case of equality $`Y`$ is half a great circle and $`f=e^{-2\pi iq\tau}(A+e^{2\pi i\tau}B)`$ with constant vectors $`A,B`$.
- **Many columns.** The Cauchy–Schwarz inequality gives $`\bigl(\int(\sum_xw_x\|f_x'\|^2)^{1/2}\bigr)^2\ge\sum_xw_x\bigl(\int\|f_x'\|\bigr)^2`$, and the column bound applies to each term. In the case of equality the speeds are multiples of one function, the columns share one parameter, and orthonormality of the columns at every time forces $`\langle A_x,B_y\rangle=0`$ and $`\langle A_x,A_y\rangle+\langle B_x,B_y\rangle=\delta_{xy}`$.
- **The inequality and the necessity in (2).** In eigenbases of the $`\Gamma_j`$ the columns of the frames satisfy these hypotheses with weights $`p_j`$ and phases $`0\le q_{ja}\lt1`$, which gives (1). For a curve of equality, $`S=(\langle B_x,B_y\rangle)`$ satisfies $`0\le S\le1`$; the spans of the $`A_x`$ and of the $`B_x`$ are orthogonal, so $`n+\mathop{\mathrm{rank}}\nolimits (S-S^2)=\mathop{\mathrm{rank}}\nolimits S+\mathop{\mathrm{rank}}\nolimits (1-S)\le N`$; horizontality makes $`S_{jj}`$ diagonal with entries $`q_{ja}`$, so $`e^{-2\pi iS_{jj}}=\Gamma_j`$.
- **Curves of equality.** For an orthogonal projection $`R`$ and $`P_j=E_j^*RE_j`$, the curves $`F_j(t)=e^{2\pi itR/T}E_je^{-2\pi itP_j/T}`$ are horizontal, close up because $`e^{2\pi iR}=1`$, have the holonomy $`e^{-2\pi iP_j}`$ and the constant value $`\sum_jp_j\|F_j'\|^2=\frac{4\pi^2}{T^2}\sum_jp_j\mathop{\mathrm{tr}}\nolimits (P_j-P_j^2)`$, which gives equality.
- **Every element for $`N\ge n+\mu`$, $`\mu=\max_jm_j`$.** Numbers $`0\le d_i\le1`$ with an integer sum are the diagonal of an orthogonal projection (a case of the Schur–Horn theorem, proved by rotations in two coordinates). Put the phase $`q_{ja}`$ into the group $`a`$, add to each of the $`\mu`$ groups one number in $`[0,1]`$ that makes its sum an integer, and take the direct sum of the projections. It has order $`n+\mu`$, and its compressions to the blocks are diagonal because a block has at most one phase in each group.
- **Exactness of the threshold.** Let $`m_k=\mu`$, $`\Gamma_k=-1`$ and $`\Gamma_j=1`$ for $`j\ne k`$. Then $`S_{kk}=\tfrac12`$ and each $`S_{jj}`$, $`j\ne k`$, is a projection; a vector of block $`j`$ fixed or killed by $`S_{jj}`$ is fixed or killed by $`S`$, since $`0\le S\le1`$. So $`\mathop{\mathrm{rank}}\nolimits (S-S^2)=\mu`$ and $`n+\mu\le N`$.
- **Full rank with simple eigenvalues.** For $`N=n`$ and all $`m_j=1`$, $`S`$ must be a projection whose diagonal equals the phases modulo integers; its trace is an integer, so $`\prod_j\Gamma_j=1`$, and the diagonal theorem gives the converse.

A worked example, by substitution into the theorem and into the curves of equality (our substitution, checked by hand): take $`l=2`$, $`m_1=m_2=1`$, so $`n=2`$, and $`\Gamma=(-1,1)`$, whose bound is $`p_1\pi^2`$. For $`N=2`$, part (4) says that $`\Gamma`$ is not attained, since $`\Gamma_1\Gamma_2=-1`$. For $`N=3`$, with $`E_1=e_1`$, $`E_2=e_2`$ and the projection $`R`$ onto $`(e_1+e_3)/\sqrt2`$, the compressions are $`\tfrac12`$ and $`0`$, and the curves of equality are $`F_1(t)=\cos(\pi t/T)\,e_1+i\sin(\pi t/T)\,e_3`$, a half great circle from $`e_1`$ to $`-e_1`$, and $`F_2(t)=e_2`$; the length is $`\pi\sqrt{p_1}`$. Sönnerborn's condition $`N\ge2n`$ would ask for $`N\ge4`$.

## Formal verification

Lean proves the four parts of the theorem for all distinct positive eigenvalues, all multiplicities, all $`N`$, all initial frames and every $`T\gt0`$, together with the corollary and the lemmas of the argument: the column bound with its equality case, the bound for several columns, the curves of equality built from a projection, and the diagonal theorem for projections. In Lean a curve is given with its horizontal lift; the existence of horizontal lifts is cited from Sönnerborn. Sönnerborn's results and the earlier answers for $`l=1`$, quoted in the remark on the literature, are cited, not formalized; that the diagonal theorem is a case of the Schur–Horn theorem (no text of Schur or Horn is cited) and that the case $`l=1`$ of the corollary follows from the earlier answers are argued in the note.

**Shared Lean code.** The proof of the spectral logarithm in `IsoholonomicMixed/Spectrum` adapts the Lean development in `Isoholonomic/Frames/IsoholonomicSpectrum` from the [minimum-length study](../isoholonomic-exact-minimum/).

[Main theorem: the inequality, both criteria, the threshold and the full-rank case](lean/IsoholonomicMixed/Main.lean#L363 "IsoholonomicMixed.main") · [A projection gives a curve of equality](lean/IsoholonomicMixed/Loop.lean#L82 "IsoholonomicMixed.attained_of_projection") · [Numbers of the unit interval with an integer sum are the diagonal of a projection](lean/IsoholonomicMixed/Carpenter.lean#L224 "IsoholonomicMixed.carpenter") · [At full rank some element is not attained](lean/IsoholonomicMixed/Corollaries.lean#L46 "IsoholonomicMixed.not_attained_full_rank")

[Guide](GUIDE.pdf) · [Research note](isoholonomic-mixed-tightness.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `IsoholonomicMixed`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
