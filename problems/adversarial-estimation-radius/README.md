# Worst-case error of state estimation with bounded noise and corrupted sensors

We prove a precise form, stated by us, of the exact worst-case error in static state estimation with bounded noise and corrupted sensors: the largest Chebyshev radius of the sets of states compatible with an output equals half their largest diameter, for all dimensions, all matrices, every number of corrupted sensors and every noise level. Yilin Mo and Richard M. Murray studied the static minimax problem and, under their rank assumptions, bounded this error between $`\delta\max_K\sqrt{\sigma(P_K)}`$ and $`\sqrt2`$ times that value [CCC 2015, Theorem 2, equations (2) and (3)](https://doi.org/10.1109/ChiCC.2015.7260376). Under their hypotheses our theorem makes the lower side exact. We did not find the theorem or the closed form in the literature.

**Prior work**

- In April 2014, Miroslav Pajic, James Weimer, Nicola Bezzo, Paulo Tabuada, Oleg Sokolsky, Insup Lee and George J. Pappas studied a dynamical system with componentwise bounds on process and measurement noise and a fixed set of compromised sensors. See [Robustness of attack-resilient state estimators](https://doi.org/10.1109/ICCPS.2014.6843720), ACM/IEEE International Conference on Cyber-Physical Systems (ICCPS), pp. 163–174.
- In July 2015, Yilin Mo and Richard M. Murray cited that work as [19] in [Multi-dimensional state estimation in adversarial environment](https://doi.org/10.1109/ChiCC.2015.7260376), 34th Chinese Control Conference (CCC), pp. 4761–4766. For a static vector state and a Euclidean noise ball, their Theorem 2 gives the supremum of compatible-set diameters in (2) and the two-sided minimax error bound in (3).
- In December 2015, Miroslav Pajic, Paulo Tabuada, Insup Lee and George J. Pappas obtained error bounds for estimators based on $`\ell_0`$ and $`\ell_1`$ minimization in the dynamical setting. See [Attack-resilient state estimation in the presence of noise](https://doi.org/10.1109/CDC.2015.7403135), 54th IEEE Conference on Decision and Control (CDC), pp. 5827–5832.

## Result

A state $`x\in\mathbb R^n`$ is observed through $`y=Hx+Gw+a`$ with $`H\in\mathbb R^{m\times n}`$, $`G\in\mathbb R^{m\times m}`$, noise $`\|w\|\le\delta`$ and an attack $`a`$ with at most $`l`$ nonzero entries. The compatible states of an output $`y`$ are

```math
X(y)=\{x:\ \exists\,w,a,\ \|w\|\le\delta,\ |\mathop{\mathrm{supp}}\nolimits a|\le l,\ y=Hx+Gw+a\}.
```

With the Chebyshev radius $`r(S)=\inf_c\sup_{x\in S}\|x-c\|`$ and the diameter $`d(S)`$, both in $`[0,\infty]`$ and $`0`$ for the empty set, the best worst-case error of an estimator is $`e^*=\sup_y r(X(y))`$.

**Theorem.** For all $`m,n,l`$, all $`H`$, $`G`$ and every $`\delta\ge0`$,

```math
\sup_{y} r(X(y))=\tfrac12\sup_{y} d(X(y))\qquad\text{in }[0,\infty].
```

For a single set only $`r\ge d/2`$ holds, and it can be strict. The theorem says that the largest radius over all outputs never exceeds half the largest diameter. In particular $`e^*=\infty`$ exactly when the compatible sets have unbounded diameters. If $`G`$ has full rank, $`2l\le m`$ and every $`H_K`$ with $`|K|=m-2l`$ has full column rank, Mo and Murray's formula for the largest diameter gives the closed form $`e^*=\delta\max_{|K|=m-2l}\sqrt{\sigma(P_K)}`$, with $`P_K=(H_K^{\mathsf T}(G_KG_K^{\mathsf T})^{-1}H_K)^{-1}`$ and $`\sigma`$ the spectral radius. The factor $`\sqrt2`$ that Jung's theorem (cited, not read; as used by Mo and Murray) left in their upper bound is not needed.

## How the proof works

- **Lower half.** For every set, $`d(S)\le 2\sup_{x\in S}\|x-c\|`$ by the triangle inequality, so $`d/2\le r`$.
- **Doubled displacements.** Let $`\gamma`$ be the largest $`\|z\|`$ for which a noise $`v`$ with $`\|v\|\le\delta`$ makes $`Hz-Gv`$ vanish off $`2l`$ sensors. Splitting those $`2l`$ sensors into two attacks of size $`l`$ puts $`z`$ and $`-z`$ in one compatible set, so $`\gamma\le\frac12\sup_y d(X(y))`$.
- **Witnesses control distances.** Two compatible states with witness noises $`w,w'`$ satisfy $`\|x-x'\|\le(\gamma/\delta)\|w-w'\|`$, because their difference, scaled, is a displacement of the kind that defines $`\gamma`$.
- **Radius transfer.** If $`\|x_i-x_j\|\le L\|u_i-u_j\|`$ and $`\|u_i\|\le\rho`$, the points $`x_i`$ lie in one ball of radius $`L\rho`$. The proof maximizes the variance $`\sum_ip_i\|x_i\|^2-\|\sum_ip_ix_i\|^2`$ over probability vectors and takes the weighted mean as the center. Infinite families follow by compactness. Applied to the witnesses ($`L=\gamma/\delta`$, $`\rho=\delta`$), every $`X(y)`$ lies in a ball of radius $`\gamma\le\frac12\sup_yd`$.

The variance step replaces the Kirszbraun–Valentine extension theorem (cited, not read), from which, as the note argues, the radius transfer also follows; Lean avoids that theorem.

For example, take one scalar state observed by three sensors, $`H=(1,1,1)^{\mathsf T}`$, $`G=I`$, $`\delta=1`$ and $`l=1`$. Then $`\gamma=1`$. For $`y=(0,1,-1)`$ the compatible set is $`[0,1]\cup[-1,0]=[-1,1]`$, with diameter $`2`$ and radius $`1`$, so $`e^*=1`$. This agrees with the closed form, since every $`P_K`$ with $`|K|=1`$ equals $`1`$.

## Formal verification

Lean proves the theorem in $`[0,\infty]`$ for all dimensions, matrices, attack sizes and $`\delta\ge0`$, together with the radius transfer, the two halves and the witness bound. It also proves Mo and Murray's formula for the largest diameter under their hypotheses and the resulting closed form for $`e^*`$. Outside Lean are the quotations from Mo and Murray (cited), Jung's theorem (cited, not read; as used by Mo and Murray) and the Kirszbraun–Valentine theorem (cited, not read), the note's own argued remark that the radius transfer also follows from the latter, and our reading of Mo and Murray's proof of their Theorem 2.

[Largest radius equals half the largest diameter](lean/AdversarialRadius/Main.lean#L182 "AdversarialRadius.main") · [Radius transfer](lean/AdversarialRadius/Radius.lean#L144 "AdversarialRadius.exists_center") · [Mo and Murray's diameter formula](lean/AdversarialRadius/MoMurray.lean#L219 "AdversarialRadius.moMurray_diameter") · [Closed form of the worst-case error](lean/AdversarialRadius/MoMurray.lean#L231 "AdversarialRadius.worstCase_closedForm")

[Guide](GUIDE.pdf) · [Research note](adversarial-estimation-radius.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `AdversarialRadius`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
