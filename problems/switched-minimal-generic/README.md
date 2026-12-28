# The minimal dimensions of a switched linear system for almost all switching times

We prove, in a precise form stated by us, a dichotomy for the switching-time reduction of Hossain and Trenn: for every switched linear system with jumps the dimensions of the minimal realizations are the same numbers for almost all switching signals, so the reduction is minimal for almost all signals, or for almost all signals it is not minimal. The problem comes from a list of open problems drawn from the research literature. Hossain and Trenn write that they "believe, that our method results in a minimal realization for almost all switching times, however, a definite answer to this question is still ongoing research". [Source paper, §6](https://doi.org/10.1016/j.automatica.2023.111065)

## Result

The systems are those of Hossain and Trenn: switching times $`s_0\lt s_1\lt \dots\lt s_{m+1}`$ and, in mode $`k`$,

```math
\dot x_k=A_kx_k+B_ku\ \text{ on }(s_k,s_{k+1}),\qquad x_k(s_k^+)=J_kx_{k-1}(s_k^-),\qquad y=C_kx_k\ \text{ on }[s_k,s_{k+1}),
```

with $`x_k\in\mathbb R^{n_k}`$ and zero initial value. A realization for the signal $`(s_k)`$ has the same output for all locally integrable inputs; it is minimal if $`\sum_kn_k`$ is least. The reduction of Hossain and Trenn does not use the switching times and keeps $`\overline d_k`$ states in mode $`k`$. "For almost all signals" means both: for Lebesgue almost all dwell times $`\tau_k=s_{k+1}-s_k\gt 0`$, $`k=0,\dots,m`$, and, for every fixed $`s_0`$ and $`s_{m+1}`$, for Lebesgue almost all $`(s_1,\dots,s_m)`$ with $`s_0\lt s_1\lt \dots\lt s_{m+1}`$.

**Theorem.** For every system there are numbers $`g_0,\dots,g_m`$ such that for almost all signals the minimal realizations have the dimensions $`(g_0,\dots,g_m)`$. Consequently either $`(\overline d_0,\dots,\overline d_m)`$ are the dimensions of the minimal realizations for almost all signals, or for almost all signals no minimal realization has them, and some realization has a smaller total dimension.

More precisely, there is a real analytic function $`f\ne0`$ on $`\mathbb R^m`$ such that the minimal dimensions are $`(g_k)`$ whenever $`f(s_1,\dots,s_m)\ne0`$, and they depend on $`\tau_1,\dots,\tau_{m-1}`$ only. The two cases exclude each other. For one switch the first case holds. For Example 19 of Hossain and Trenn the second case holds, and some signals have minimal dimensions below the generic $`(g_0,g_1,g_2)=(1,2,1)`$. So "almost all" cannot be replaced by "all" in the first assertion.

The last sentence of [Example 19, p. 7](https://stephantrenn.net/wp-content/uploads/2024/02/HossTren23a.pdf#page=7) asserts minimality for $`\tau_1\ne k\pi/2`$. Yet at $`\tau_1=\pi/4`$ the fixed-signal minimum in the middle mode is two and the reduction keeps three. The [fixed-signal formula](../switched-minimal-realization/) gives a minimum of one exactly at the positive odd multiples of $`\pi/2`$, and two everywhere else. Thus the reduction fails to be minimal for every signal in this example. This also disproves the separate conjecture in §6 that it is minimal for almost all switching times.

## Why the dimensions are generic

- **A formula for each signal.** By a theorem of our earlier note, which the Lean project contains, the minimal dimensions for a fixed signal are numbers $`d_k`$ built from sums, intersections, images and preimages of subspaces under the matrices $`e^{A_k\tau_k}`$, $`J_k`$, $`B_k`$, $`C_k`$, and from invariant hulls. They do not depend on $`\tau_0`$ and $`\tau_m`$.
- **Analytic families of subspaces.** Call a property of $`\tau`$ generic if it holds off the zero set of an analytic $`f\ne0`$. A family $`L(\tau)=\mathop{\mathrm{im}}\nolimits M(\tau)`$ with $`M`$ analytic has generically constant dimension. With constant matrices $`a,b`$ and $`d=\det(bMa)\ne0`$, the matrix $`d-Ma\mathop{\mathrm{adj}}\nolimits (bMa)b`$ has kernel $`\mathop{\mathrm{im}}\nolimits M`$, and $`d-a\mathop{\mathrm{adj}}\nolimits (bMa)bM`$ has image $`\ker M`$. So images and kernels trade places analytically, and sums, intersections, images, preimages and invariant hulls of analytic families are analytic.
- **Zero sets are null.** The zero set of an analytic $`f\ne0`$ on $`\mathbb R^N`$ is a Lebesgue null set, by induction on $`N`$ and Fubini's theorem. Hence each $`d_k`$ equals a constant $`g_k`$ off one null set, both in the switching times and, through a surjective linear change of variables, in the dwell times.
- **The dichotomy.** Either $`(\overline d_k)=(g_k)`$ or not. The reduced system realizes the behaviour for every signal (Theorem 17 of Hossain and Trenn, also proved in Lean), so in the second case its total dimension is not least for almost all signals.

In Example 19, $`d_1=2`$ when $`\cos(s_2-s_1)\ne0`$ and $`d_1=1`$ on the null set $`\cos(s_2-s_1)=0`$, while the reduction keeps $`\overline d_1=3`$. So $`(g_0,g_1,g_2)=(1,2,1)`$ and the second case holds.

## Formal verification

Lean proves the theorem for all numbers of inputs, outputs and switches and all dimensions, with "almost all signals" in both senses above. It also proves the analytic function of the refinement, the exclusion of the two cases, the case of one switch, Example 19 and the three lemmas on analytic zero sets, adjugate projections and analytic families of subspaces. The minimal-dimension formula of our earlier note is copied into the project with its proof. The comparison with the observability dichotomy of Tanwani, Shim and Liberzon and the other statements about the literature are not part of the formal proof.

[Minimal dimensions are generic; the dichotomy](lean/SwitchedGeneric/Main.lean#L213 "SwitchedGeneric.main") · [An analytic function off whose zeros the dimensions are constant](lean/SwitchedGeneric/Sanity.lean#L564 "SwitchedGeneric.exists_generic_isMinimalProfile") · [Example 19 is in the second case](lean/SwitchedGeneric/Sanity.lean#L501 "SwitchedGeneric.example19_second_case") · [One switch is in the first case](lean/SwitchedGeneric/Sanity.lean#L494 "SwitchedGeneric.one_switch_first_case")

[Guide](GUIDE.pdf) · [Research note](switched-minimal-generic.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `SwitchedGeneric`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
