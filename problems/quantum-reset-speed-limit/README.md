# The minimum time of reset dynamics between two quantum states

We prove a precise form, stated by us, of the quantum speed limit for reset dynamics $`\dot\rho=\kappa_t(\Phi_t(\rho)-\rho)`$ with quantum channels $`\Phi_t`$ and a rate $`0\le\kappa_t\le1`$ on $`\mathbb C^d`$: a state $`\sigma`$ is reachable from $`\rho`$ in time $`T`$ if and only if $`e^{-T}\rho\le\sigma`$, so the minimum time is the max-relative entropy $`D_{\max}(\rho\Vert\sigma)`$, attained by one constant channel; with a free Hamiltonian the infimum of the times is $`\max_i\ln(\lambda_i(\rho)/\lambda_i(\sigma))`$ over the eigenvalues in decreasing order. The classical case, for Kolmogorov generators on the probability simplex, is Theorem 8 at $`\alpha=\infty`$ of Fernández de Bobadilla, Hontarenko, Müller-Rigat and Życzkowski, who mention "the quantum counterpart of the problem" [Classical case, Theorem 8 and Corollary 8.1](https://arxiv.org/abs/2609.38382v1). The problem comes from a list of open problems drawn from the research literature; Campaioli, Pollock and Modi write that for general open dynamics "an attainable speed limit for arbitrary processes is yet to be found" [Related setting](https://arxiv.org/abs/1806.08742v5). At the time of the record (11 December 2026), in the sources we read we found neither the quantum question for this class of generators nor the formula; the replacement path used for sufficiency appears, without optimality, in the proof of Theorem 4.3 of [Cai, Govindarajan and Junge](https://arxiv.org/abs/2504.04883v2). After the record and before the 24 December 2026 snapshot, arXiv:2612.31474v1 (18 December 2026), "On Lindblad dynamics under normalized generators", by Fernández de Bobadilla, Hontarenko, Müller-Rigat and Życzkowski, an unrefereed preprint by the same four authors as the classical source, appeared; its Example "Replacer dynamics" (Eqs. (7)-(8) and footnote 1) gives the max-relative-entropy minimum time only for unit-strength ($`\kappa=1`$) time-independent replacer Lindbladians (constant replacement channels) with invertible target $`\sigma`$ (or a support-qualified reading), a subclass of the present model. Theorems 1 and 2 here add the finite-time reachability criterion for arbitrary channels and rates and the free-Hamiltonian spectral infimum; the preprint postdates the record, is unrefereed, and no priority claim is made.

## Result

A state is a positive semidefinite $`d\times d`$ matrix of trace one, ordered by the Loewner order. A channel is a completely positive trace-preserving linear map; a PTP map is positive and trace-preserving. A rate on $`[0,T]`$ is an integrable $`\kappa\ge0`$, and $`K_t=\int_0^t\kappa_s\,ds`$. A trajectory from $`\rho`$ with source $`S`$ solves

```math
r(t)=\rho+\int_0^t\kappa_s\,(S_s-r_s)\,ds\qquad(0\le t\le T).
```

$`\sigma`$ is reachable from $`\rho`$ in time $`T\ge0`$ if some Borel rate with values in $`[0,1]`$, some Borel family of channels $`\Phi_t`$ and a trajectory with source $`\Phi_t(r_t)`$ lead from $`\rho`$ to $`r(T)=\sigma`$; the minimum time is the infimum of such $`T`$ in $`[0,\infty]`$. The max-relative entropy is $`D_{\max}(\rho\Vert\sigma)=\inf\{l:\rho\le e^l\sigma\}`$.

**Theorem 1.** Let $`\rho,\sigma`$ be states.
(a) For $`T\ge0`$, $`\sigma`$ is reachable from $`\rho`$ in time $`T`$ if and only if $`e^{-T}\rho\le\sigma`$, that is, $`D_{\max}(\rho\Vert\sigma)\le T`$.
(b) The minimum time is $`D_{\max}(\rho\Vert\sigma)`$, attained when finite.
(c) For any rate and any trajectory from $`\rho`$ whose source is positive semidefinite almost everywhere, $`r(T)=\sigma`$ implies $`e^{-K_T}\rho\le\sigma`$.
(d) If the $`\Phi_t`$ are PTP for almost every $`t`$, with no condition on the dependence on $`t`$, every $`r(t)`$ is a state and $`r(T)=\sigma`$ implies $`e^{-K_T}\rho\le\sigma`$.
(e) If $`e^{-K_T}\rho\le\sigma`$, some state $`\tau`$ gives a trajectory with the constant channel $`X\mapsto\mathop{\mathrm{tr}}\nolimits (X)\tau`$ and $`r(T)=\sigma`$.

With a free Hamiltonian, $`\dot r=-i[H_t,r]+\kappa_t(S_t-r)`$ with Hermitian, Borel and integrable $`H_t`$ of unbounded norm, and $`D(\rho\Vert\sigma)=\max_i\ln(\lambda_i(\rho)/\lambda_i(\sigma))`$ for the eigenvalues $`\lambda_1\ge\dots\ge\lambda_d`$ (with $`0/0=0`$, $`a/0=\infty`$ for $`a\gt0`$, $`\ln0=-\infty`$):

**Theorem 2.** For $`T\gt0`$, $`\sigma`$ is reachable with a Hamiltonian in time $`T`$ if and only if $`e^{-T}\lambda_i(\rho)\le\lambda_i(\sigma)`$ for all $`i`$; at $`T=0`$ only $`\sigma=\rho`$ is. The infimum of the times is $`D(\rho\Vert\sigma)`$, attained when $`0\lt D(\rho\Vert\sigma)\lt\infty`$. The necessity holds for any rate and Hamiltonian with a positive semidefinite source, and the sufficiency uses a constant Hamiltonian and replacement channels.

So a prescribed rate reaches $`\sigma`$ exactly when $`\int_0^T\kappa\ge D_{\max}(\rho\Vert\sigma)`$, and two different pure states never reach each other. When the spectra agree, every positive time suffices with a Hamiltonian, and the infimum $`0`$ is attained only for $`\sigma=\rho`$.

## How the proof works

- **Necessity.** For a vector $`v`$, $`\frac d{dt}\bigl(e^{K_t}\langle v,r_tv\rangle\bigr)=e^{K_t}\kappa_t\langle v,S_tv\rangle\ge0`$ almost everywhere, so $`e^{K_T}r(T)\ge r(0)`$, which is (c).
- **States stay states under PTP maps.** The trace is constant. With $`c=2d`$ and $`\Phi_t(1)\le d\cdot1`$, a lower bound $`r_t\ge-Me^{cK_t}1`$ improves to $`r_t\ge-\tfrac M2e^{cK_t}1`$ by the same decay argument, and iterating from a norm bound gives $`r_t\ge0`$; applied to $`i(r-r^*)`$ it gives $`r=r^*`$. Then the source is positive and (c) applies, which is (d).
- **Sufficiency by one reset.** If $`K=K_T\gt0`$, the state $`\tau=(\sigma-e^{-K}\rho)/(1-e^{-K})`$ and $`r_t=\tau+e^{-K_t}(\rho-\tau)`$ solve $`\dot r=\kappa(\tau-r)`$ from $`\rho`$ to $`\sigma`$; this is (e). With $`\kappa=1`$ and $`K_T=T`$, (a) and (b) follow, since the set $`\{l:\rho\le e^l\sigma\}`$ is closed and $`D_{\max}\ge0`$ by comparing traces.
- **A Hamiltonian rotates the frame.** With the propagator $`\dot U=-iH_tU`$, $`U^*rU`$ is a trajectory without Hamiltonian, so $`e^{-K_T}\rho\le U_T^*\sigma U_T`$, and the Courant–Fischer comparison turns this into $`e^{-K_T}\lambda_i(\rho)\le\lambda_i(\sigma)`$. Conversely a unitary $`W`$ mapping the ordered eigenbasis of $`\rho`$ to that of $`\sigma`$ is $`e^{-iTH}`$ for a Hermitian $`H`$, and the reset of Theorem 1 in the rotating frame finishes the proof.

A worked example (our substitution into Theorem 1): on a qubit let $`\rho=\mathop{\mathrm{diag}}\nolimits (\frac34,\frac14)`$ and $`\sigma=\mathop{\mathrm{diag}}\nolimits (\frac14,\frac34)`$. Then $`\rho\le e^l\sigma`$ if and only if $`e^l\ge3`$, so the minimum time is $`\ln3\approx1.0986`$. With $`\kappa=1`$ and $`T=\ln3`$ the reset state is $`\tau=(\sigma-\frac13\rho)/\frac23=\mathop{\mathrm{diag}}\nolimits (0,1)`$, and $`r_t=\mathop{\mathrm{diag}}\nolimits (\frac34e^{-t},1-\frac34e^{-t})`$ reaches $`\sigma`$ exactly at $`t=\ln3`$. With a Hamiltonian the ordered spectra of $`\rho`$ and $`\sigma`$ agree, so every positive time suffices.

## Formal verification

Lean proves Theorems 1 and 2 with all their clauses for every pair of states on every finite-dimensional space, the positivity lemma and the eigenvalue lemma, and the consequences on prescribed rates, the constant channel that attains the minimum time, two different pure states, equal spectra and time zero. Channels are completely positive in the sense of mathlib; the existence of the propagator and of a Hermitian generator of a unitary are proved in the project. The results quoted in the remark on the literature, including the classical case and the 18 December 2026 preprint, are cited, not formalized; the readings of the cited normalisations and of the classical case as the diagonal case of Theorem 1 are ours.

[Main theorem: reachable set and minimum time with channels](lean/ResetSpeedLimit/Main.lean#L192 "ResetSpeedLimit.main") · [With a free Hamiltonian: the spectral infimum](lean/ResetSpeedLimit/Hamiltonian.lean#L225 "ResetSpeedLimit.main_hamiltonian") · [The minimum time is attained by one constant channel](lean/ResetSpeedLimit/Extras.lean#L51 "ResetSpeedLimit.minTime_attained_constant") · [States stay states under positive trace-preserving maps](lean/ResetSpeedLimit/Positivity.lean#L249 "ResetSpeedLimit.isState_of_positiveTP")

[Guide](GUIDE.pdf) · [Research note](quantum-reset-speed-limit.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ResetSpeedLimit`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
