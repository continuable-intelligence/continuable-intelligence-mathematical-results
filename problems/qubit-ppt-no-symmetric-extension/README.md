# Qubit-qudit states with positive partial transpose and no symmetric extension on the qudit, for every n ≥ 6

We prove, in a precise form that we state, that on a qubit and a qudit positive partial transpose does not imply a symmetric extension on the qudit: for every $`n\ge6`$ there is a state $`\rho`$ on $`\mathbb C^2\otimes\mathbb C^n`$ with $`\rho^{T_A}\ge0`$ that has no symmetric extension to two copies of $`\mathbb C^n`$. Myhr and Lütkenhaus define symmetric extensions and write that a state with maximally mixed marginal $`\rho_A`$ corresponds to a channel through the Choi–Jamiołkowski isomorphism, and that the symmetric extendible ones correspond to anti-degradable channels [Myhr and Lütkenhaus, Sec. I](https://arxiv.org/abs/0812.3667v1); Paddock and Chen state this as "A channel $`\Psi`$ is antidegradable if and only if its Choi–Jamiolkowski representation admits a symmetric extension" [Paddock and Chen, Lemma 3](https://arxiv.org/abs/1712.03399v1). Smith and Yard describe the two known classes of zero-capacity channels, the symmetric channels and the channels that produce only states with positive partial transpose [Smith and Yard](https://arxiv.org/abs/0807.4935v2). On the side of states these lead to the question whether every state on $`\mathbb C^2\otimes\mathbb C^n`$ with positive partial transpose has a symmetric extension to two copies of $`\mathbb C^n`$; no source we read poses it in this form, and the exact statement is ours. A state on $`\mathbb C^2\otimes\mathbb C^n`$ with positive partial transpose and no symmetric extension on $`\mathbb C^n`$, for any $`n`$, was not found by the recorded search of 11 December 2026.

## Result

An operator on $`\mathbb C^2\otimes\mathbb C^n`$ is a matrix indexed by pairs $`(a,i)`$, $`a\in\{0,1\}`$ for the qubit $`A`$ and $`i\in\{0,\dots,n-1\}`$ for the qudit $`B`$; $`e_{a,i}=e_a\otimes e_i`$. A *state* is a positive semidefinite matrix of trace one. The partial transpose on $`A`$ is $`\langle a,i|\rho^{T_A}|b,j\rangle=\langle b,i|\rho|a,j\rangle`$. On $`\mathbb C^2\otimes\mathbb C^n\otimes\mathbb C^n`$, with $`B'`$ the second copy of $`B`$, the exchange $`F`$ of $`B`$ and $`B'`$ and the partial trace over $`B'`$ act by

```math
\langle (a,i),l|(1\otimes F)\sigma(1\otimes F)|(b,j),k\rangle=\langle (a,l),i|\sigma|(b,k),j\rangle,\qquad \langle s|\mathop{\mathrm{tr}}\nolimits_{B'}\sigma|t\rangle=\sum_l\langle s,l|\sigma|t,l\rangle .
```

A *symmetric extension* of $`\rho`$ is a positive semidefinite $`\sigma`$ on $`\mathbb C^2\otimes\mathbb C^n\otimes\mathbb C^n`$ with $`(1\otimes F)\sigma(1\otimes F)=\sigma`$ and $`\mathop{\mathrm{tr}}\nolimits_{B'}\sigma=\rho`$.

**Theorem 1.** For every $`n\ge6`$ there is a state $`\rho`$ on $`\mathbb C^2\otimes\mathbb C^n`$ with $`\rho^{T_A}\ge0`$ that has no symmetric extension.

For $`n=6`$ the state is explicit and rational. Let $`m=(4,2,1,1,1,1,1)`$, $`H=\mathrm{diag}(m)`$, $`t=(1,\frac94,\frac{19}6,\frac{19}6,\frac94,1)`$, $`T=\mathrm{diag}(t)`$ and $`\Delta\colon\mathbb C^7\to\mathbb C^2\otimes\mathbb C^6`$, $`\Delta e_p=\sum_{a+i=p}e_{a,i}`$; then

```math
\rho=(1\otimes T)\,\Delta H\Delta^*\,(1\otimes T),\qquad \rho_{(a,i),(b,j)}=\begin{cases}t_it_j\,m_{a+i},& a+i=b+j,\\ 0,&\text{otherwise,}\end{cases}
```

is positive semidefinite, its partial transpose is positive semidefinite, and it has no symmetric extension; dividing by its trace gives the state. Zero padding along $`\{0,\dots,5\}\subset\{0,\dots,n-1\}`$ gives every $`n\ge6`$.

The property refuted in Theorem 1 holds for some states in every dimension: for states $`\alpha`$ on $`\mathbb C^2`$ and $`\beta`$ on $`\mathbb C^n`$, $`\alpha\otimes\beta`$ has positive partial transpose and the symmetric extension $`\alpha\otimes\beta\otimes\beta`$. For $`n=1`$ every positive semidefinite operator has a symmetric extension, so the conclusion fails there. The partial transpose on $`B`$ is the transpose of $`\rho^{T_A}`$, so the condition does not depend on the factor transposed. For $`n=2`$ and $`n=3`$, Doherty, Parrilo and Spedalieri write that the positive partial transpose criterion characterizes separability on $`\mathbb C^2\otimes\mathbb C^2`$ and $`\mathbb C^2\otimes\mathbb C^3`$ and that there their hierarchy of symmetric extensions with positive partial transpose "collapses to the first step" [Doherty, Parrilo and Spedalieri, conclusion](https://arxiv.org/abs/quant-ph/0308032v3). Padding and normalization carry a state as in Theorem 1 from $`\mathbb C^2\otimes\mathbb C^k`$ to every $`\mathbb C^2\otimes\mathbb C^n`$ with $`n\ge k`$, so a negative answer at $`n=4`$ gives one at $`n=5`$; the dimensions $`4`$ and $`5`$ are the next question.

Theorem 1 does not prescribe the qubit marginal $`\mathop{\mathrm{tr}}\nolimits_B\rho`$. By the correspondence quoted above from Myhr and Lütkenhaus and from Paddock and Chen, a state as in Theorem 1 with $`\mathop{\mathrm{tr}}\nolimits_B\rho=\frac12\,1`$ is the Choi state of a channel from $`\mathbb C^2`$ to $`\mathbb C^n`$ whose Choi state has positive partial transpose and which is not antidegradable; the statement of Theorem 1 with this marginal is its channel form.

## How the proof works

- **A moment structure.** $`G=\Delta H\Delta^*`$ has the entry $`m_{a+i}`$ where $`a+i=b+j`$ and $`0`$ elsewhere, and $`G^{T_A}=M(H)`$ with $`M(K)_{(a,i),(b,j)}=K_{i+b,\,j+a}`$. A sum of squares settles the sign:

```math
M(H)=u_0u_0^*+\sum_{i=1}^{4}u_iu_i^*+e_{0,1}e_{0,1}^*+e_{0,5}e_{0,5}^*+2\,e_{1,0}e_{1,0}^*,\qquad u_0=2e_{0,0}+e_{1,1},\quad u_i=e_{0,i}+e_{1,i+1}.
```

Since $`T`$ is real and diagonal, $`\rho`$ and $`\rho^{T_A}=(1\otimes T)M(H)(1\otimes T)`$ are congruences of $`H\ge0`$ and $`M(H)\ge0`$.

- **Kernel vectors pin the diagonal.** If $`\sigma\ge0`$ and $`w=\alpha e_X-\beta e_Y`$ with real $`\alpha,\beta`$ satisfies $`\langle w,(\mathop{\mathrm{tr}}\nolimits_{B'}\sigma)w\rangle=0`$, then every term $`\langle w\otimes e_l,\sigma(w\otimes e_l)\rangle`$ vanishes, so $`w\otimes e_l`$ lies in the kernel of $`\sigma`$ and $`\beta^2\sigma_{(Y,l),(Y,l)}=\alpha^2\sigma_{(X,l),(X,l)}`$. For $`q=1,\dots,5`$ and $`p=q-1`$ the vector $`w=t_pe_{0,q}-t_qe_{1,p}`$ has $`\langle w,\rho w\rangle=0`$.
- **Only the diagonal of an extension is used.** Put $`D(a,i,l)=\sigma_{((a,i),l),((a,i),l)}\ge0`$ and $`D(a,i,l)=t_i^2t_l^2\,\mu(a,i,l)`$. The exchange gives $`\mu(a,i,l)=\mu(a,l,i)`$ and the five kernel vectors give $`\mu(1,p,l)=\mu(0,p+1,l)`$; together they connect all triples of the same weight, so $`\mu(a,i,l)=\mu_{a+i+l}`$ with $`\mu_0,\dots,\mu_{11}\ge0`$. The partial trace at $`(0,0),\dots,(0,5)`$ and $`(1,5)`$ becomes

```math
m_p=\sum_{l=0}^{5}t_l^2\,\mu_{p+l}\qquad(p=0,\dots,6).
```

- **The system has no nonnegative solution.** For $`c=(1847,-9049,28091,-40617,38380,-23121,7925)`$,

```math
-52=\sum_pc_pm_p=\sum_{s=0}^{11}\Bigl(\sum_{p+l=s}c_pt_l^2\Bigr)\mu_s ,
```

while every inner coefficient, a coefficient of $`q(z)x(z)`$ with $`q=\sum_pc_pz^p`$ and $`x=\sum_lt_l^2z^l`$, is positive, the least being $`\frac{4823}{16}`$; the right side is therefore nonnegative. In Lean this step is one call of `linarith` on the exchange, kernel and partial trace relations and the signs $`D\ge0`$ at the $`72`$ diagonal positions: the tactic finds a nonnegative rational combination of them that is contradictory, and Lean's kernel checks it.

- **Padding reflects extensions.** For an injection $`e`$ of $`\{0,\dots,k-1\}`$ into $`\{0,\dots,n-1\}`$, padding by zeros preserves positivity and commutes with the partial transpose. If the padded operator has a symmetric extension $`\sigma`$, the exchange and the zero diagonal of the padded operator make every diagonal entry of $`\sigma`$ with $`l`$ outside the image of $`e`$ vanish, hence the whole row and column; the compression of $`\sigma`$ along $`e`$ in both copies is then a symmetric extension of the original.
- **Normalization.** A positive semidefinite operator with positive partial transpose and no symmetric extension has positive trace, since the zero operator has the extension $`0`$; dividing by the trace changes none of the three properties.

The state was located by floating-point semidefinite programming (the conic solver Clarabel) over states of the form $`(1\otimes T)\Delta K\Delta^*(1\otimes T)`$, a form suggested by the description of qubit–qudit states with positive partial transpose by Chen and Djoković, and then rounded to the rational data above. Neither a floating-point number nor the vector $`c`$ enters the Lean proof of Theorem 1.

## Formal verification

Lean proves Theorem 1 with the definitions above written out (state, partial transpose on the qubit, exchange of the two copies of the qudit, partial trace over the second copy, symmetric extension). It proves every numbered statement of the note: that product states $`\alpha\otimes\beta`$ have positive partial transpose and the symmetric extension $`\alpha\otimes\beta\otimes\beta`$ in every dimension, that every positive semidefinite operator at $`n=1`$ has a symmetric extension, and that the partial transpose on $`B`$ is the transpose of the one on $`A`$; the moment identity and the factorization $`M(H)=A^*A`$ with a $`9\times12`$ matrix $`A`$ of entries in $`\{0,1,2\}`$; positivity of $`\rho`$ and of $`\rho^{T_A}`$; the kernel lemma and the non-extendibility of the state on $`\mathbb C^2\otimes\mathbb C^6`$; padding, its reflection of symmetric extensions, and normalization. Lean also checks two facts that the proof of Theorem 1 does not use: the identity $`M^{T_A}=(\sigma_y\otimes1)(1\otimes\mathop{\mathrm{tr}}\nolimits_AM-M)(\sigma_y\otimes1)`$ for every operator $`M`$ on $`\mathbb C^2\otimes\mathbb C^n`$, a form of the reduction criterion, and the dual vector $`c`$ in exact rational arithmetic, with $`\sum_pc_pm_p=-52`$ and every coefficient of $`q(z)x(z)`$ at least $`\frac{4823}{16}`$. The location of the state by the semidefinite solver is a description of the method; Lean checks the rational data themselves.

Cited from the literature and outside the Lean project: the definition of a symmetric extension and the correspondence between symmetric extendible states with maximally mixed marginal and anti-degradable channels, from Section I of Myhr and Lütkenhaus and from Definition 1 and Lemma 3 of Paddock and Chen; the two classes of zero-capacity channels and the positive capacity of some pairs from the two classes, from Smith and Yard; the statements of Doherty, Parrilo and Spedalieri that all separable states have the extensions of their hierarchy (symmetric extensions with positive partial transpose), that the positive partial transpose criterion characterizes separability on $`\mathbb C^2\otimes\mathbb C^2`$ and $`\mathbb C^2\otimes\mathbb C^3`$ and that the hierarchy collapses there to its first step; their numerical tests, in an earlier paper, of extensions to two copies of the first factor (the qubit on $`\mathbb C^2\otimes\mathbb C^4`$) with partial transpose conditions for entangled states with positive partial transpose on $`\mathbb C^2\otimes\mathbb C^4`$ and $`\mathbb C^3\otimes\mathbb C^3`$; the numerical results of Terhal, Doherty and Schwab, Table II, that the two-parameter family of bound entangled states of Horodecki and Lewenstein on $`\mathbb C^3\otimes\mathbb C^3`$ has no $`(2,1)`$- and no $`(1,2)`$-symmetric extensions; the description of qubit–qudit states with positive partial transpose by Chen and Djoković, which suggested the form of the state; and the definition of degradable and anti-degradable channels, from Section II of Wolf and Pérez-García, [Phys. Rev. A 75, 012303 (2007)](https://doi.org/10.1103/PhysRevA.75.012303), to which Myhr and Lütkenhaus refer for the correspondence. Cited, not read: the criterion of Peres and the theorem of M., P. and R. Horodecki, as quoted by Doherty, Parrilo and Spedalieri. Reading of the sources: no source read poses the question of Theorem 1 in this form; the extensions of the earlier paper of Doherty, Parrilo and Spedalieri are on the first factor (the qubit on $`\mathbb C^2\otimes\mathbb C^4`$) and carry partial transpose conditions, while Theorem 1 concerns extensions on the qudit without such conditions; the text of Wolf and Pérez-García does not mention symmetric extensions. The record of the search of 11 December 2026 covers the works above, further works named in the note, the works citing Myhr and Lütkenhaus listed by OpenAlex, the works citing the separability criteria of Doherty, Parrilo and Spedalieri listed by Semantic Scholar, the titles of the works citing Doherty, Parrilo and Spedalieri, Myhr and Lütkenhaus and Chen et al. listed by OpenCitations, and repositories on GitHub.

[A state with positive partial transpose and no symmetric extension on the qudit, for every n ≥ 6](lean/QubitPPTExtension/Main.lean#L72 "QubitPPTExtension.main") · [The explicit state on the qubit and a six-dimensional qudit has no symmetric extension](lean/QubitPPTExtension/SixFails.lean#L211 "QubitPPTExtension.rhoSix_not_bSymExtendible") · [Its partial transpose is positive semidefinite](lean/QubitPPTExtension/SixFails.lean#L205 "QubitPPTExtension.ptA_rhoSix_posSemidef") · [Zero padding keeps non-extendibility](lean/QubitPPTExtension/Padding.lean#L182 "QubitPPTExtension.not_bSymExtendible_padB")

[Guide](GUIDE.pdf) · [Research note](qubit-ppt-no-symmetric-extension.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `QubitPPTExtension`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
