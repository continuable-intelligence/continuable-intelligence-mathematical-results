# Equivalence of the trace-preserving and the general pair forms of the PPT squared question on 4 × 4 matrices

We prove, in a precise form that we state, that for linear maps of the complex $`4\times4`$ matrices every pair of PPT trace-preserving maps composes to an entanglement breaking map if and only if every pair of PPT maps does, because every PPT map is a PPT trace-preserving map composed with a congruence $`X\mapsto MXM^*`$. The form without trace preservation, with entanglement breaking read as separability of the Choi matrix, is the PPT squared conjecture, Version 2, of Christandl, Müller-Hermes and Wolf at $`d_1=d_2=d_3=4`$ [Christandl, Müller-Hermes and Wolf, Section IV.A, Conjecture IV.1](https://arxiv.org/abs/1807.01266v2); Kennedy, Manor and Paulsen write that "M. Christandl conjectured that the composition of any trace preserving PPT map with itself is entanglement breaking" and state the conjecture for pairs of PPT maps [Kennedy, Manor and Paulsen, abstract and Conjecture 1.1](https://arxiv.org/abs/1710.08475v2), and Rahaman, Jaques and Paulsen state without proof that it is enough to prove the conjecture for unital and trace-preserving PPT maps which have trivial multiplicative domain [Rahaman, Jaques and Paulsen, Section 7](https://arxiv.org/abs/1801.05542v2). The theorem proves the weaker, trace-preserving form of that reduction at the fixed dimension $`(4,4,4)`$; the equivalence of the trace-preserving form and the general form at a fixed dimension was not found by the recorded search of 17 and 18 December 2026, and the exact statement is ours. The PPT squared question itself is open, also for $`4\times4`$ matrices; the theorem reduces one of its forms to the other and decides neither.

## Result

Let $`M_4`$ be the complex $`4\times4`$ matrices and $`E_{ij}`$ the matrix units. For a linear map $`\Phi\colon M_4\to M_4`$ the Choi matrix $`C_\Phi=\sum_{i,j}E_{ij}\otimes\Phi(E_{ij})`$ has the entries $`C_\Phi[(i,k),(j,l)]=\Phi(E_{ij})_{kl}`$, and the partial transpose of a matrix indexed by pairs is $`\Gamma(C)[(i,k),(j,l)]=C[(i,l),(j,k)]`$. The map $`\Phi`$ is *PPT* if $`C_\Phi`$ and $`\Gamma(C_\Phi)`$ are positive semidefinite, *entanglement breaking* if $`C_\Phi=\sum_{r=1}^{n}(v_r\otimes w_r)(v_r\otimes w_r)^*`$ for some $`n`$ and vectors $`v_r,w_r\in\mathbb C^4`$, and *trace preserving* if $`\mathop{\mathrm{tr}}\nolimits\Phi(X)=\mathop{\mathrm{tr}}\nolimitsX`$ for all $`X`$; $`\mathrm{Ad}_M(X)=MXM^*`$. The matrix $`\Gamma(C_\Phi)`$ is the Choi matrix of $`\vartheta\circ\Phi`$, $`\vartheta`$ the transposition, so by Choi's theorem (cited, not read; as cited by Christandl, Müller-Hermes and Wolf, Section I.C) PPT means completely positive and completely copositive, as in the conjecture. Christandl, Müller-Hermes and Wolf define entanglement breaking by separability of $`(\mathrm{id}\otimes T)(X)`$ for every positive $`X`$. For trace-preserving maps, the form of the question with trace preservation, this is separability of the Choi matrix by the theorem of Horodecki, Shor and Ruskai (cited, not read); for maps without a trace condition, the general form, separability of the Choi matrix is the definition used here. Both sides of the theorem use this one predicate.

**Theorem.** The following are equivalent.

- **(T)** For all PPT, trace-preserving linear maps $`\Phi,\Psi\colon M_4\to M_4`$, the map $`\Psi\circ\Phi`$ is entanglement breaking.
- **(G)** For all PPT linear maps $`\Phi,\Psi\colon M_4\to M_4`$, the map $`\Psi\circ\Phi`$ is entanglement breaking.

Equivalently, a pair of PPT maps of $`M_4`$ whose composition is not entanglement breaking exists if and only if a pair of PPT, trace-preserving maps of $`M_4`$ with this property exists. The theorem rests on a normalisation.

**Proposition.** Every PPT map $`\Phi\colon M_4\to M_4`$ is $`\Phi=\Phi'\circ\mathrm{Ad}_M`$ for some $`M\in M_4`$ and some PPT, trace-preserving $`\Phi'`$.

The proposition is exact: $`\Phi'`$ and $`M`$ are given by a closed formula from the spectral decomposition of the matrix of the functional $`X\mapsto\mathop{\mathrm{tr}}\nolimits\Phi(X)`$, with no perturbation and no limit, and $`M`$ need not be invertible.

The hypotheses of both sides can be met and neither side is automatic. With $`R(X)=\frac14\mathop{\mathrm{tr}}\nolimits(X)\,1`$ and $`\tau(X)=\mathop{\mathrm{tr}}\nolimits(X)\,1`$, the map $`R`$ is PPT and trace preserving and $`R\circ R`$ is entanglement breaking; $`\tau`$ is PPT and not trace preserving, so (G) quantifies over more pairs than (T); the identity is trace preserving and not PPT, and $`\mathrm{id}\circ\mathrm{id}`$ is not entanglement breaking.

The theorem lets either form serve as the target at $`d_1=d_2=d_3=4`$. It concerns pairs of maps; the single map composed with itself, Conjecture I.1 of Christandl, Müller-Hermes and Wolf, is a further question.

## How the proof works

- **The trace functional.** Let $`A_\Phi\in M_4`$ have the entries $`(A_\Phi)_{ij}=\sum_kC_\Phi[(j,k),(i,k)]`$. Summing the Choi formula over the diagonal gives $`\mathop{\mathrm{tr}}\nolimits\Phi(Z)=\mathop{\mathrm{tr}}\nolimits(A_\Phi Z)`$, and $`u^*A_\Phi u=\sum_kg_k^*C_\Phi g_k`$ with $`g_k=\bar u\otimes e_k`$, so $`A_\Phi`$ is positive semidefinite when $`C_\Phi`$ is.
- **Support.** If $`C_\Phi\ge0`$ and $`A_\Phi u=0`$, then each nonnegative term $`g_k^*C_\Phi g_k`$ vanishes, so $`C_\Phi g_k=0`$. Hence, if $`A_\Phi Ue_s=0`$ whenever $`q_s\ne0`$, then $`\Phi(U\mathop{\mathrm{diag}}\nolimits(q)W)=0`$ and $`\Phi(W\mathop{\mathrm{diag}}\nolimits(q)U^*)=0`$ for all $`W`$.
- **Congruences.** $`C_{\Phi\circ\mathrm{Ad}_N}=(N^T\otimes1)C_\Phi(N^T\otimes1)^*`$ and the same holds for the partial transposes; $`C_{\mathrm{Ad}_B\circ\Phi}=(1\otimes B)C_\Phi(1\otimes B)^*`$ and $`\Gamma(C_{\mathrm{Ad}_B\circ\Phi})=(1\otimes\bar B)\Gamma(C_\Phi)(1\otimes\bar B)^*`$. So composition with a congruence on either side keeps PPT. If $`C_T=\sum_r(v_r\otimes w_r)(v_r\otimes w_r)^*`$, then $`C_{T\circ\mathrm{Ad}_M}=\sum_r(M^Tv_r\otimes w_r)(M^Tv_r\otimes w_r)^*`$, so composition with $`\mathrm{Ad}_M`$ on the right keeps entanglement breaking, with no invertibility of $`M`$.
- **A filler for the kernel.** For $`q\in\mathbb C^4`$ the map $`F_q(Y)=\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{diag}}\nolimits(q)Y)\,E_{00}`$ has the diagonal Choi matrix with $`q_i`$ at $`(i,0)`$, which the partial transpose fixes; so $`F_q`$ is PPT for $`q\ge0`$, and $`\mathop{\mathrm{tr}}\nolimitsF_q(Y)=\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{diag}}\nolimits(q)Y)`$. A sum of PPT maps is PPT.
- **Normalisation.** Write $`A_\Phi=U\mathop{\mathrm{diag}}\nolimits(d)U^*`$ with $`U`$ unitary and $`d\ge0`$; put $`s_i=\sqrt{d_i}`$, $`e_i=s_i^{-1}`$ if $`d_i\gt 0`$ and $`e_i=0`$ otherwise, and $`q_i=1`$ if $`d_i=0`$ and $`q_i=0`$ otherwise. Then

```math
N=U\mathop{\mathrm{diag}}\nolimits(e),\qquad M=\mathop{\mathrm{diag}}\nolimits(s)U^*,\qquad \Phi'(Y)=\Phi(NYN^*)+\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{diag}}\nolimits(q)Y)\,E_{00}.
```

  The map $`\Phi'=\Phi\circ\mathrm{Ad}_N+F_q`$ is PPT by the two previous steps. Since $`N^*A_\Phi N=\mathop{\mathrm{diag}}\nolimits(1-q)`$, $`\mathop{\mathrm{tr}}\nolimits\Phi'(Y)=\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{diag}}\nolimits(1-q)Y)+\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{diag}}\nolimits(q)Y)=\mathop{\mathrm{tr}}\nolimitsY`$. Finally $`NM=1-Q`$ with $`Q=U\mathop{\mathrm{diag}}\nolimits(q)U^*`$ and $`\mathop{\mathrm{diag}}\nolimits(q)M=0`$, so

```math
\Phi'(MXM^*)=\Phi\bigl((1-Q)X(1-Q)\bigr)=\Phi(X)-\Phi(QX)-\Phi(XQ)+\Phi(QXQ),
```

  and the support step, applied with $`A_\Phi Ue_s=0`$ for $`q_s\ne0`$, makes the last three terms vanish: $`\Phi'\circ\mathrm{Ad}_M=\Phi`$.
- **The equivalence.** (G) implies (T) by dropping the trace hypotheses. If (T) holds and $`\Phi,\Psi`$ are PPT, normalise $`\Psi=\Psi'\circ\mathrm{Ad}_B`$; the map $`\mathrm{Ad}_B\circ\Phi`$ is PPT, so $`\mathrm{Ad}_B\circ\Phi=\Phi'\circ\mathrm{Ad}_C`$ with $`\Phi'`$ PPT and trace preserving. Then $`\Psi\circ\Phi=(\Psi'\circ\Phi')\circ\mathrm{Ad}_C`$; $`\Psi'\circ\Phi'`$ is entanglement breaking by (T), and so is $`\Psi\circ\Phi`$ by the congruence step.

The examples are checked by their Choi matrices. $`C_\tau=1`$ and $`\Gamma(1)=1`$, while $`\mathop{\mathrm{tr}}\nolimits\tau(1)=16\ne4`$; $`C_R=\frac14\,1`$, $`R\circ R=R`$ and $`\frac14\,1=\sum_{i,k}(\frac12e_i\otimes e_k)(\frac12e_i\otimes e_k)^*`$. For the identity, $`\Gamma(C_{\mathrm{id}})`$ has the entry $`1`$ at $`((0,1),(1,0))`$ and $`0`$ at $`((0,1),(0,1))`$, which violates the $`2\times2`$ minor condition; and if $`C_{\mathrm{id}}=\sum_r(v_r\otimes w_r)(v_r\otimes w_r)^*`$, the zero entry at $`((0,1),(0,1))`$ forces $`v_r(0)w_r(1)=0`$ for every $`r`$, so the entry at $`((0,0),(1,1))`$, which is $`1`$, would be $`\sum_rv_r(0)w_r(0)\overline{v_r(1)w_r(1)}=0`$.

## Formal verification

Lean proves the theorem with the definitions above written out: the Choi matrix, the partial transpose in the output factor, PPT as positive semidefiniteness of both, entanglement breaking as a finite sum of projections on product vectors, and trace preservation. It proves every numbered statement of the accompanying note: the trace functional and the positivity of $`A_\Phi`$, the support lemma, the three congruence lemmas, the filler map and the sums of PPT maps, the normalisation $`\Phi=\Phi'\circ\mathrm{Ad}_M`$, the equivalence, and the examples $`R`$, $`\tau`$ and the identity; it also proves the identity $`\Gamma(C_\Phi)=C_{\vartheta\circ\Phi}`$. The spectral theorem for Hermitian matrices is Mathlib's. The definitions of the Choi matrix, the partial transpose, PPT and entanglement breaking, the facts on entries of positive semidefinite matrices, and part of the checks of the examples are adapted from an earlier formalization by the authors.

Cited from the literature and outside the Lean project: Conjecture IV.1 (Version 2), the definitions of completely copositive maps, entanglement breaking maps and quantum channels, and the sentence on Choi's theorem, from Sections I and IV.A of Christandl, Müller-Hermes and Wolf; the conjecture for trace-preserving PPT maps (abstract) and for pairs of PPT maps (Conjecture 1.1) from Kennedy, Manor and Paulsen; the sentence of Section 7 of Rahaman, Jaques and Paulsen, stated there without proof; and, for the mechanism only, the support identity and the normalization of the partial trace by a local congruence in the proof of Theorem D of Correia (Zenodo, version 3.0 of 11 December 2026), used there for a different theorem. Cited, not read: Choi's theorem, as cited by Christandl, Müller-Hermes and Wolf, Section I.C; and the theorem of Horodecki, Shor and Ruskai, used only to read the definition of entanglement breaking for trace-preserving maps, which both sides of the theorem share as separability of the Choi matrix. Argued in the note: that PPT in the sense above is "completely positive and completely copositive" under Choi's theorem. Reading of the sources: the theorem is the weaker, trace-preserving form, at fixed dimension $`(4,4,4)`$, of the reduction that Rahaman, Jaques and Paulsen state; the equivalence of the two forms at a fixed dimension was not found by the recorded search of 17 and 18 December 2026.

[Trace-preserving and general PPT pairs on 4 × 4 matrices are equivalent](lean/CptpBridgeFour/Main.lean#L18 "CptpBridgeFour.main") · [Every PPT map is a PPT trace-preserving map composed with a congruence](lean/CptpBridgeFour/Normalize.lean#L207 "CptpBridgeFour.normalize") · [Composition with a congruence on the right keeps entanglement breaking](lean/CptpBridgeFour/Congr.lean#L103 "CptpBridgeFour.eb_comp_adMap") · [The partial transpose of the Choi matrix is the Choi matrix of the transposed map](lean/CptpBridgeFour/ChoiTranspose.lean#L16 "CptpBridgeFour.partialTranspose_choi")

[Guide](GUIDE.pdf) · [Research note](ppt-squared-four-cptp-bridge.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CptpBridgeFour`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
