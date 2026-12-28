# Minimal realizations of a switched linear system with a known switching signal

We prove, in a precise form stated by us, that the dimensions of a minimal realization of a switched linear system with jumps, mode-dependent state dimensions and a fixed switching signal are unique: an explicit formula gives the least dimension of every mode, and one realization attains these numbers in all modes at once. Hossain and Trenn write that "it is not clear that the sequence of reduced state dimensions is unique for a minimal realization", and they believe that their reduction, which uses only the mode sequence, is minimal for almost all switching times. [Source paper, §2.1 and §6](https://doi.org/10.1016/j.automatica.2023.111065)

[M. Engelaar’s thesis](https://fse.studenttheses.ub.rug.nl/25519/) studies a related formulation with free initial states and componentwise minimality. The result below concerns the fixed switching signal and the input–output map specified here.

## Result

The system has switching times $`s_0\lt s_1\lt \dots\lt s_{m+1}`$, dwell times $`\tau_k=s_{k+1}-s_k`$ and, in mode $`k`$,

```math
\dot x_k=A_kx_k+B_ku\ \text{ on }(s_k,s_{k+1}),\qquad x_k(s_k^+)=J_kx_{k-1}(s_k^-),\qquad y=C_kx_k\ \text{ on }[s_k,s_{k+1}),
```

with $`x_k\in\mathbb R^{n_k}`$ and zero initial value. Two systems with the same numbers of inputs and outputs are realizations of each other for the signal if they have the same output on $`[s_0,s_{m+1})`$ for every locally integrable input; the matrices of a realization may depend on the signal. A realization is minimal if $`\sum_kn_k`$ is least.

Write $`\langle A|L\rangle=\sum_jA^jL`$ and $`\langle L|A\rangle=\bigcap_j(A^j)^{-1}L`$ for the smallest $`A`$-invariant subspace containing $`L`$ and the largest one inside $`L`$. Let $`\mathcal R_k=\langle A_k|\mathop{\mathrm{im}}\nolimits B_k\rangle`$ and $`\mathcal U_k=\langle\ker C_k|A_k\rangle`$. The reachable spaces $`\mathcal M_k`$ and the unobservable spaces $`\mathcal N_k`$ of Hossain and Trenn are

```math
\mathcal M_0=\mathcal R_0,\quad \mathcal M_k=\mathcal R_k+e^{A_k\tau_k}J_k\mathcal M_{k-1},\qquad
\mathcal N_m=\mathcal U_m,\quad \mathcal N_k=\mathcal U_k\cap e^{-A_k\tau_k}J_{k+1}^{-1}\mathcal N_{k+1}.
```

Put $`Z_0=0`$, $`Z_k=J_k\mathcal M_{k-1}`$, $`\mathcal N'_m=\mathbb R^{n_m}`$, $`\mathcal N'_k=J_{k+1}^{-1}\mathcal N_{k+1}`$ for $`k\lt m`$, $`P_k=\mathcal R_k+\langle A_k|Z_k\rangle`$, $`W_k=\langle\mathcal N'_k|A_k\rangle`$, and

```math
d_k=\bigl[\dim(P_k+\mathcal U_k)-\dim(\mathcal R_k+\mathcal U_k)\bigr]+\bigl[\dim\mathcal R_k-\dim(\mathcal R_k\cap\mathcal U_k\cap W_k)\bigr]+\delta_k,
```

```math
\delta_k=\dim\bigl(e^{A_k\tau_k}((Z_k+\mathcal R_k)\cap\mathcal U_k)+(\mathcal R_k\cap\mathcal U_k)+\mathcal N'_k\bigr)-\dim\bigl((\mathcal R_k\cap\mathcal U_k)+\mathcal N'_k\bigr).
```

**Theorem 1.** Every realization has at least $`d_k`$ states in mode $`k`$, for every $`k\le m`$, and some realization has exactly $`d_k`$ states in mode $`k`$ for all $`k\le m`$. Consequently every minimal realization has the dimensions $`(d_0,\dots,d_m)`$.

**Theorem 2.** Let $`0\le\alpha_k\lt \beta_k`$ and fix $`s_0`$. A system that is a realization for all signals with $`\tau_k\in(\alpha_k,\beta_k)`$ has at least $`\overline d_k`$ states in mode $`k`$, where $`\overline d_k`$ is the dimension that the reduction of Hossain and Trenn keeps in mode $`k`$. Some system with exactly $`\overline d_k`$ states is a realization for all signals.

Always $`d_k\le\overline d_k`$ and $`d_k\le n_k`$. For one switch $`d_k=\overline d_k`$ for all dwell times, so the belief of Hossain and Trenn holds there for all switching times. In their Example 19, with two switches, $`(d_0,d_1,d_2)=(1,2,1)`$ if $`\cos\tau_1\ne0`$ and $`(1,1,1)`$ if $`\cos\tau_1=0`$, while the reduction keeps $`\overline d_1=3`$; so for a fixed signal it is not minimal for any signal of that example.

In [Example 19, p. 7](https://stephantrenn.net/wp-content/uploads/2024/02/HossTren23a.pdf#page=7), Hossain and Trenn state that their reduction is minimal for $`\tau_1\ne k\pi/2`$. Under their fixed-signal Definition 1, $`\tau_1=\pi/4`$ already contradicts this claim. The middle mode needs only two states. In fact, its minimum drops to one precisely at $`\tau_1=(2j+1)\pi/2`$ for integers $`j\ge0`$, and the reduction always keeps three. The [direct calculation](../fixed-signal-realization/) gives the full reduced profile $`(1,3,1)`$ from equations (11)–(12), since the final unobservable space is the plane $`\ker C_2`$. Failure at every fixed signal also refutes the separate conjecture in §6 about almost all switching times. Theorem 2 concerns a single realization required to work throughout an open box.

## How the proof works

- **Difference system.** Two realizations of each other give a system with state $`(x,\hat x)`$ and output $`C_kx-\hat C_k\hat x`$ that is zero for every input. For such a system, $`\mathcal R_k\subseteq\mathcal U_k\cap\mathcal N'_k`$, $`\mathcal M_k\subseteq\mathcal N'_k`$ and $`Z_k\subseteq\mathcal N_k`$. Its reachable and unobservable spaces project onto those of the two factors.
- **A counting lemma.** If $`G\subseteq E\times F`$ and $`(x,\hat x)\in G`$, $`\hat x\in\hat N`$ imply $`x\in N`$, then $`\dim(G_1+N)-\dim N\le\dim(G_2+\hat N)-\dim\hat N`$ for the projections $`G_1,G_2`$. Three applications give the three summands of $`d_k`$ as lower bounds for three parts of $`\dim\hat X_k`$, and the three parts add up to $`\dim\hat X_k`$.
- **The realization.** In each mode an explicit block on $`K'\oplus L'\oplus S`$ has dimension exactly $`d_k`$. Here $`K'`$ complements $`\mathcal R\cap\mathcal U\cap W`$ in $`\mathcal R`$, $`L'`$ has dimension $`\dim(P_k+\mathcal U_k)-\dim(\mathcal R_k+\mathcal U_k)`$, and $`S`$ has dimension $`\delta_k`$. Invariant relations between the original and the new states, and jump maps chosen modulo $`\mathcal N'_k`$, carry equal outputs from mode to mode.
- **An open box of dwell times.** If the output is zero for all dwell times in a box, varying $`\tau_{k+1}`$ over an open interval turns $`e^{A\tau}x\in L`$ into $`A^jx\in L`$ for all $`j`$. This gives the extended reachable spaces inside the restricted unobservable spaces of Hossain and Trenn, and hence the bound $`\overline d_k`$. The quotient of the extended reachable space by its unobservable part attains it for all signals.

## Formal verification

Lean proves Theorems 1 and 2, the properties of $`d_k`$, the case of one switch, the dimensions of Example 19 and every lemma of the note, for systems with $`p`$ inputs, $`q`$ outputs and arbitrary dimensions, including dimension zero. The modes are numbered from $`0`$, and the jump from mode $`k`$ to mode $`k+1`$ has the index $`k`$. The remark of the note on the literature is not part of the formal proof. After a translation, Theorem 2 for all dwell times is a special case of Theorem 3 of Petreczky and van Schuppen on linear hybrid systems; the open box, spaces of dimension zero and locally integrable inputs are what the note adds. For one switch Hossain and Trenn stated minimality of a reduction without proof (PAMM 2021) and sketched a proof subject to a conjecture (ECC 2021), and the first two brackets of $`d_k`$ have the form of Woerdeman's least rank of a partially given $`2\times2`$ block matrix, an analogue of the case $`\delta_k=0`$. The dimensions of Example 19 for a fixed signal were obtained earlier, with another proof, in an earlier note of ours. A search dated 24 November 2026 did not find the formula for $`d_k`$, the uniqueness of the dimensions, or the case of a box.

[Least dimensions for a fixed signal, attained at once](lean/SwitchedMinimal/Main.lean#L12 "SwitchedMinimal.main") · [Dimensions of the reduction for an open box of dwell times](lean/SwitchedMinimal/Main.lean#L28 "SwitchedMinimal.uniform_main") · [One switch: the two numbers agree](lean/SwitchedMinimal/Extras.lean#L80 "SwitchedMinimal.Switched.minDim_one_switch") · [Example 19: the reduction is not minimal](lean/SwitchedMinimal/Extras.lean#L92 "SwitchedMinimal.example19_not_minimal")

[Guide](GUIDE.pdf) · [Research note](switched-minimal-realization.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SwitchedMinimal`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
