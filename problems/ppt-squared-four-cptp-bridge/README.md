# From PPT maps to trace-preserving PPT maps in dimension four

The [PPT squared question for pairs](https://arxiv.org/abs/1807.01266v2) asks whether the composition of two completely positive, completely copositive maps must break entanglement. On complex $`4\times4`$ matrices, does it matter if both maps must also preserve the trace?

In higher dimensions the unrestricted pair conjecture is false. OpenAI's preprint dated 27 September 2026 (public 6 October 2026), Theorems 1.2–1.3, constructs two PPT maps on $`M_{10}(\mathbb C)`$ whose composition is not entanglement breaking and a trace-preserving PPT channel on $`M_{21}(\mathbb C)`$ whose square is not entanglement breaking. Correia's v3.0 (11 December 2026) records that these counterexamples refute the unrestricted conjecture in local dimension 10 for map pairs and dimension 14 for single trace-preserving channels, leaving complex dimension four as the first open dimension; Correia and Faisal (arXiv:2612.27195, 16 December 2026) restate that the four-dimensional case remains under study. This record concerns only complex dimension four.

## Our contribution

We prove that the two formulations are equivalent in dimension four. Every PPT map factors as $`\Phi'\circ\mathrm{Ad}_M`$, where $`\Phi'`$ is a trace-preserving PPT map and $`\mathrm{Ad}_M(X)=MXM^*`$. Even when the matrix representing the trace functional is singular, an explicit correction on its kernel keeps the dimension fixed. Applying this construction twice converts any counterexample into a pair of channels on the same space.

[Kennedy, Manor and Paulsen](https://arxiv.org/abs/1710.08475v2) discuss the single-map and pair formulations. [Rahaman, Jaques and Paulsen, Section 7](https://arxiv.org/abs/1801.05542v2) state a stronger reduction without proof. We prove the trace-preserving reduction for pairs in dimension four. [Correia, Theorem D](https://doi.org/10.5281/zenodo.25098858) uses the support identity in a normalization that restricts to the range of the marginal. Our construction extends the normalization to the full space.

## Result

Let $`M_4`$ be the complex $`4\times4`$ matrices with matrix units $`E_{ij}`$. For a complex-linear map $`\Phi\colon M_4\to M_4`$, write $`C_\Phi=\sum_{i,j}E_{ij}\otimes\Phi(E_{ij})`$ for its Choi matrix. The partial transpose on the output factor is $`\Gamma(C)[(i,k),(j,l)]=C[(i,l),(j,k)]`$.

- The map is **PPT** if both $`C_\Phi`$ and $`\Gamma(C_\Phi)`$ are positive semidefinite. The latter is the Choi matrix of the transpose composed with $`\Phi`$.
- It is **entanglement breaking** here if $`C_\Phi`$ is separable, meaning a finite sum of matrices $`(v\otimes w)(v\otimes w)^*`$ with $`v,w\in\mathbb C^4`$.
- It is **trace preserving** if $`\mathrm{tr}(\Phi(X))=\mathrm{tr}(X)`$ for every $`X`$.

**Theorem.** The following are equivalent.

- **(T)** For all PPT, trace-preserving linear maps $`\Phi,\Psi\colon M_4\to M_4`$, the map $`\Psi\circ\Phi`$ is entanglement breaking.
- **(G)** For all PPT linear maps $`\Phi,\Psi\colon M_4\to M_4`$, the map $`\Psi\circ\Phi`$ is entanglement breaking.

Equivalently, a pair of PPT maps of $`M_4`$ whose composition is not entanglement breaking exists if and only if a pair of PPT, trace-preserving maps of $`M_4`$ with this property exists. The theorem rests on a normalisation.

**Proposition.** Every PPT map $`\Phi\colon M_4\to M_4`$ is $`\Phi=\Phi'\circ\mathrm{Ad}_M`$ for some $`M\in M_4`$ and some PPT, trace-preserving $`\Phi'`$.

The proposition is exact: $`\Phi'`$ and $`M`$ are given by a closed formula from the spectral decomposition of the matrix of the functional $`X\mapsto\mathop{\mathrm{tr}}\nolimits\Phi(X)`$, with no perturbation and no limit, and $`M`$ need not be invertible.

The hypotheses of both sides can be met and neither side is automatic. With $`R(X)=\frac14\mathop{\mathrm{tr}}\nolimits(X)\,1`$ and $`\tau(X)=\mathop{\mathrm{tr}}\nolimits(X)\,1`$, the map $`R`$ is PPT and trace preserving and $`R\circ R`$ is entanglement breaking; $`\tau`$ is PPT and not trace preserving, so (G) quantifies over more pairs than (T); the identity is trace preserving and not PPT, and $`\mathrm{id}\circ\mathrm{id}`$ is not entanglement breaking.

The theorem lets either form serve as the target at $`d_1=d_2=d_3=4`$, and the question at $`(4,4,4)`$ in either pair form remains open. It concerns pairs of maps; the single map composed with itself, Conjecture I.1 of Christandl, Müller-Hermes and Wolf, is a further question at $`d=4`$. The unrestricted two-map conjecture (Conjecture IV.1) is false in local dimension 10 (OpenAI's 27 September 2026 manuscript, Theorem 1.2; Correia v3.0, 11 December 2026), and the trace-preserving single-channel form fails in higher dimensions (local dimension 14 as recorded by Correia; dimension 21 in OpenAI's Theorem 1.3), so complex dimension four is the first open dimension (Correia and Faisal, arXiv:2612.27195, 16 December 2026).

## How the proof works

- **The trace functional.** Let $`A_\Phi\in M_4`$ have the entries $`(A_\Phi)_{ij}=\sum_kC_\Phi[(j,k),(i,k)]`$. Summing the Choi formula over the diagonal gives $`\mathop{\mathrm{tr}}\nolimits\Phi(Z)=\mathop{\mathrm{tr}}\nolimits(A_\Phi Z)`$, and $`u^*A_\Phi u=\sum_kg_k^*C_\Phi g_k`$ with $`g_k=\bar u\otimes e_k`$, so $`A_\Phi`$ is positive semidefinite when $`C_\Phi`$ is.
- **Support.** If $`C_\Phi\ge0`$ and $`A_\Phi u=0`$, then each nonnegative term $`g_k^*C_\Phi g_k`$ vanishes, so $`C_\Phi g_k=0`$. Hence, if $`A_\Phi Ue_s=0`$ whenever $`q_s\ne0`$, then $`\Phi(U\mathop{\mathrm{diag}}\nolimits(q)W)=0`$ and $`\Phi(W\mathop{\mathrm{diag}}\nolimits(q)U^*)=0`$ for all $`W`$.
- **Congruences.** $`C_{\Phi\circ\mathrm{Ad}_N}=(N^T\otimes1)C_\Phi(N^T\otimes1)^*`$ and the same holds for the partial transposes; $`C_{\mathrm{Ad}_B\circ\Phi}=(1\otimes B)C_\Phi(1\otimes B)^*`$ and $`\Gamma(C_{\mathrm{Ad}_B\circ\Phi})=(1\otimes\bar B)\Gamma(C_\Phi)(1\otimes\bar B)^*`$. So composition with a congruence on either side keeps PPT. If $`C_T=\sum_r(v_r\otimes w_r)(v_r\otimes w_r)^*`$, then $`C_{T\circ\mathrm{Ad}_M}=\sum_r(M^Tv_r\otimes w_r)(M^Tv_r\otimes w_r)^*`$, so composition with $`\mathrm{Ad}_M`$ on the right keeps entanglement breaking, with no invertibility of $`M`$.
- **A filler for the kernel.** For $`q\in\mathbb C^4`$ the map $`F_q(Y)=\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{diag}}\nolimits(q)Y)\,E_{00}`$ has the diagonal Choi matrix with $`q_i`$ at $`(i,0)`$, which the partial transpose fixes; so $`F_q`$ is PPT for $`q\ge0`$, and $`\mathop{\mathrm{tr}}\nolimits F_q(Y)=\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{diag}}\nolimits(q)Y)`$. A sum of PPT maps is PPT.
- **Normalisation.** Write $`A_\Phi=U\mathop{\mathrm{diag}}\nolimits(d)U^*`$ with $`U`$ unitary and $`d\ge0`$; put $`s_i=\sqrt{d_i}`$, $`e_i=s_i^{-1}`$ if $`d_i\gt 0`$ and $`e_i=0`$ otherwise, and $`q_i=1`$ if $`d_i=0`$ and $`q_i=0`$ otherwise. Then

```math
N=U\mathop{\mathrm{diag}}\nolimits(e),\qquad M=\mathop{\mathrm{diag}}\nolimits(s)U^*,\qquad \Phi'(Y)=\Phi(NYN^*)+\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{diag}}\nolimits(q)Y)\,E_{00}.
```

  The map $`\Phi'=\Phi\circ\mathrm{Ad}_N+F_q`$ is PPT by the two previous steps. Since $`N^*A_\Phi N=\mathop{\mathrm{diag}}\nolimits(1-q)`$, $`\mathop{\mathrm{tr}}\nolimits\Phi'(Y)=\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{diag}}\nolimits(1-q)Y)+\mathop{\mathrm{tr}}\nolimits(\mathop{\mathrm{diag}}\nolimits(q)Y)=\mathop{\mathrm{tr}}\nolimits Y`$. Finally $`NM=1-Q`$ with $`Q=U\mathop{\mathrm{diag}}\nolimits(q)U^*`$ and $`\mathop{\mathrm{diag}}\nolimits(q)M=0`$, so

```math
\Phi'(MXM^*)=\Phi\bigl((1-Q)X(1-Q)\bigr)=\Phi(X)-\Phi(QX)-\Phi(XQ)+\Phi(QXQ),
```

  and the support step, applied with $`A_\Phi Ue_s=0`$ for $`q_s\ne0`$, makes the last three terms vanish: $`\Phi'\circ\mathrm{Ad}_M=\Phi`$.
- **The equivalence.** (G) implies (T) by dropping the trace hypotheses. If (T) holds and $`\Phi,\Psi`$ are PPT, normalise $`\Psi=\Psi'\circ\mathrm{Ad}_B`$; the map $`\mathrm{Ad}_B\circ\Phi`$ is PPT, so $`\mathrm{Ad}_B\circ\Phi=\Phi'\circ\mathrm{Ad}_C`$ with $`\Phi'`$ PPT and trace preserving. Then $`\Psi\circ\Phi=(\Psi'\circ\Phi')\circ\mathrm{Ad}_C`$; $`\Psi'\circ\Phi'`$ is entanglement breaking by (T), and so is $`\Psi\circ\Phi`$ by the congruence step.

The examples are checked by their Choi matrices. $`C_\tau=1`$ and $`\Gamma(1)=1`$, while $`\mathop{\mathrm{tr}}\nolimits\tau(1)=16\ne4`$; $`C_R=\frac14\,1`$, $`R\circ R=R`$ and $`\frac14\,1=\sum_{i,k}(\frac12e_i\otimes e_k)(\frac12e_i\otimes e_k)^*`$. For the identity, $`\Gamma(C_{\mathrm{id}})`$ has the entry $`1`$ at $`((0,1),(1,0))`$ and $`0`$ at $`((0,1),(0,1))`$, which violates the $`2\times2`$ minor condition; and if $`C_{\mathrm{id}}=\sum_r(v_r\otimes w_r)(v_r\otimes w_r)^*`$, the zero entry at $`((0,1),(0,1))`$ forces $`v_r(0)w_r(1)=0`$ for every $`r`$, so the entry at $`((0,0),(1,1))`$, which is $`1`$, would be $`\sum_rv_r(0)w_r(0)\overline{v_r(1)w_r(1)}=0`$.

## Formal verification

Lean uses a single definition of entanglement breaking for both formulations, namely separability of the Choi matrix. The proof establishes the equivalence and the factorization, leaving the common answer to the two questions open.

Lean proves every numbered statement in the paper using only `propext`, `Classical.choice` and `Quot.sound`. The [formalization notes](lean/README.md) give the full correspondence.

| Statement | What it says | Lean declaration |
| --- | --- | --- |
| Theorem 1 | Equivalence of the two pair formulations | [`Main.lean:18`](lean/CptpBridgeFour/Main.lean#L18 "CptpBridgeFour.main") `main` |
| Lemma 4 | Vanishing on the kernel, left factor | [`Support.lean:103`](lean/CptpBridgeFour/Support.lean#L103 "CptpBridgeFour.map_kernel_left") `map_kernel_left` |
| Lemma 4 | Vanishing on the kernel, right factor | [`Support.lean:121`](lean/CptpBridgeFour/Support.lean#L121 "CptpBridgeFour.map_kernel_right") `map_kernel_right` |
| Lemma 5 | Input congruence preserves entanglement breaking | [`Congr.lean:103`](lean/CptpBridgeFour/Congr.lean#L103 "CptpBridgeFour.eb_comp_adMap") `eb_comp_adMap` |
| Lemma 6 | The correction on the kernel is PPT | [`Normalize.lean:71`](lean/CptpBridgeFour/Normalize.lean#L71 "CptpBridgeFour.fillMap_ppt") `fillMap_ppt` |
| Proposition 7 | Exact factorization without changing dimension | [`Normalize.lean:207`](lean/CptpBridgeFour/Normalize.lean#L207 "CptpBridgeFour.normalize") `normalize` |
| Definitions | Partial transpose of the Choi matrix | [`ChoiTranspose.lean:16`](lean/CptpBridgeFour/ChoiTranspose.lean#L16 "CptpBridgeFour.partialTranspose_choi") `partialTranspose_choi` |

[Guide](GUIDE.pdf) · [Research note](ppt-squared-four-cptp-bridge.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CptpBridgeFour`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
