# The rigid energy of the exact four-cluster Kuramoto configuration and its cubic saddle

We prove a precise algebraic statement that we formulated for the exactly clustered case of [Remark 1 of Lepsveridze and Zhang](https://arxiv.org/abs/2608.20010). At a quarter-turn equilibrium satisfying the second-order condition, no edges join opposite clusters and each consecutive pair shares the same number $`m`$ of edges. Under rigid cluster rotations the energy is $`4m+4m\sin\frac A2\sin\frac C2\sin\frac D2`$ with cubic term $`\frac m2ACD`$. For three independent linear forms on a Euclidean three-space, their product on the unit sphere has finitely many critical points and positive Morse index at each one of nonnegative value. Our Lean theorem makes no claim about the flow or the measure of its basins.

Two preprints submitted on 16 December 2026 address the dynamics. [Ting-Chun Huang’s Proposition 11.1](https://arxiv.org/abs/2612.29420v1) proves that on any connected graph the union of the basins of nonsynchronous square equilibria has Lebesgue measure zero. Huang’s Theorem 1.1 and [Kevin P. O’Keeffe’s Theorem 1](https://arxiv.org/abs/2612.25900v1) independently give the same sharp static and dynamical threshold $`\mu_0=0.69290770636958636\ldots`$. Huang’s [Lean 4 formalization](https://github.com/tch-netizen/kuramoto-critical-connectivity) takes the Łojasiewicz gradient inequality and the Kurdyka–Mostowski–Parusiński limiting-secant theorem as explicit hypotheses for the dynamical result.

The energy identity, its cubic term and the critical points of the cubic on the sphere appear in [O’Keeffe, Section III and Appendix D](https://arxiv.org/abs/2612.02130v1), posted on 1 December 2026. Those calculations and our Lean proof of 26 November 2026 were obtained independently.

## Result

Let $`G`$ be a finite simple graph on $`V=\{1,\dots,n\}`$ with adjacency matrix $`w`$ and

```math
E_G(\theta)=\tfrac12\sum_{u,v}w_{uv}\bigl(1-\cos(\theta_u-\theta_v)\bigr),\qquad \theta\in\mathbb R^n .
```

Condition (2) is $`\sum_vw_{uv}\sin(\theta_u-\theta_v)=0`$ for every $`u`$; condition (3) is $`\sum_{u,v}w_{uv}\cos(\theta_u-\theta_v)|F(u)-F(v)|^2\ge0`$ for every $`F:V\to\mathbb C`$. For a partition $`V=B_0\sqcup B_1\sqcup B_2\sqcup B_3`$ (indices modulo $`4`$) let $`\theta^*_v=\pi j/2`$ on $`B_j`$, let $`m_{ab}`$ be the number of edges between $`B_a`$ and $`B_b`$, let $`\theta^*(s)_v=\pi j/2+s_j`$ on $`B_j`$ for $`s\in\mathbb R^4`$, and put $`A=s_2-s_0`$, $`C=s_1-s_3`$, $`D=s_0+s_2-s_1-s_3`$.

**Theorem 1.** Let $`\theta^*`$ satisfy (2) and (3).

- (i) $`m_{a,a+2}=0`$ for every $`a`$, the four numbers $`m_{a,a+1}`$ are equal to one number $`m`$, and for every $`s\in\mathbb R^4`$

```math
E_G(\theta^*(s))=4m+4m\sin\tfrac A2\sin\tfrac C2\sin\tfrac D2 .
```

- (ii) $`E_G(\theta^*(s))=4m+\frac m2ACD+O(|s|^4)`$ as $`s\to0`$.
- (iii) $`A,C,D`$ are linearly independent and vanish at $`s=(1,1,1,1)`$.
- (iv) For every three-dimensional Euclidean space and linearly independent linear forms $`l_0,l_1,l_2`$, let $`P=l_0l_1l_2`$ and $`p=P|_S`$ on the unit sphere $`S`$. At every critical point $`u`$ of $`p`$ with $`p(u)\ge0`$ there is a unit $`z\perp u`$ with $`\frac{d^2}{dt^2}P(u\cos t+z\sin t)|_{t=0}<0`$; and $`p`$ has finitely many critical points, all isolated.

Part (iv) verifies the condition on $`p`$ in the second item of Definition 1.1 of Achour, Hryniewicz and Westdickenberg and the isolation required for tameness. It applies to $`A,C,D`$ on the quotient of $`\mathbb R^4`$ by the common rotation direction $`(1,1,1,1)`$. The theorem does not assert that $`\theta^*`$ is a tamed weakly strict saddle of $`E_G`$ on the full torus.

**The dynamical question.** Under (2), (3) and $`m_{01}>0`$, the state $`\theta^*`$ is a nonsynchronous square equilibrium with positive semidefinite Hessian. Let $`W(\theta^*)`$ consist of the initial points in $`\mathbb R^n`$ whose negative gradient flow approaches the orbit $`\{\theta^*+c(1,\dots,1):c\in\mathbb R\}`$. The mean phase is conserved, so such trajectories converge to a point of the orbit. On connected graphs [Huang’s Proposition 11.1](https://arxiv.org/abs/2612.29420v1) gives measure zero even for the union of all nonsynchronous square basins. The vertices at any single corner may form several connected components.

**Consequence for any graph.** Choose a connected component containing an edge from $`B_0`$ to $`B_1`$. The flow splits over components, and the restriction of $`\theta^*`$ to this component is still a nonsynchronous square equilibrium. Thus $`W(\theta^*)`$ lies in the product of a null set on the chosen component with the remaining phase space. It has Lebesgue measure zero by Fubini’s theorem. This deduction uses Huang’s proposition and is outside our Lean proof.

## How the proof works

- **Structure (Lemma 2, from the proof of Lemma 11 of Lepsveridze and Zhang).** For $`u\in B_j`$ the terms of (2) are $`0`$ for neighbours in $`B_j\cup B_{j+2}`$, $`+1`$ in $`B_{j-1}`$ and $`-1`$ in $`B_{j+1}`$; summing over $`B_j`$ gives $`m_{j,j-1}=m_{j,j+1}`$. In (3) the test functions $`F=\cos(\pi j/2)`$ and $`F=\sin(\pi j/2)`$ on $`B_j`$ give the sums $`-8m_{02}\ge0`$ and $`-8m_{13}\ge0`$.
- **The rigid energy.** Only edges between neighbouring clusters contribute, each $`1+\sin d_j`$ with $`d_j=s_{j+1}-s_j`$, so $`E_G(\theta^*(s))=4m+m\sum_j\sin d_j`$. Since $`\sum_jd_j=0`$, $`d_0+d_1=A`$, $`d_1+d_2=-C`$ and $`d_0+d_2=-D`$, the identity $`\sin a+\sin b+\sin c+\sin d=4\sin\frac{a+b}2\sin\frac{b+c}2\sin\frac{a+c}2`$ for $`a+b+c+d=0`$ gives (i), and $`\sin x=x+O(x^3)`$ gives (ii).
- **Saddle on the sphere.** Along $`\gamma(t)=u\cos t+z\sin t`$ the second derivative of $`P`$ is $`D^2P(u)(z,z)-3P(u)`$. If $`P(u)=0`$, exactly one coordinate $`x_i=l_i(u)`$ is nonzero, and a tangent $`z`$ with $`l_j(z)l_k(z)`$ of sign opposite to $`x_i`$ gives $`2x_il_j(z)l_k(z)<0`$. If $`P(u)>0`$, $`P(u)`$ times the second derivative is minus a sum of three squares minus $`3P(u)^2`$.
- **Finitely many critical points.** With the dual basis $`e_k`$, a critical point with $`P\ne0`$ has $`l_k(u)\langle u,e_k\rangle=\frac13`$; for two such points with the same signs, AM-GM gives $`2\langle u,v\rangle\ge\frac13\sum_k(r_k+r_k^{-1})\ge2`$, so $`u=v`$. The sign vector is injective on the critical set, which is therefore finite.

On the four-cycle with one vertex in each cluster ($`m=1`$), the rotation $`s=(t,-t,0,0)`$ of Lemma 11 gives $`A=C=-t`$, $`D=2t`$ and the energy $`4+2\sin t\,(1-\cos t)`$, with cubic term $`t^3`$: below $`4`$ for $`-\pi<t<0`$, equal to $`2`$ at $`t=-\pi/2`$.

## Formal verification

Lean proves the four clauses of Theorem 1 as one statement, for every graph on $`\mathrm{Fin}\,n`$, every partition into four clusters given as a map to $`\mathbb Z/4`$, and every three-dimensional real inner product space; the critical points of $`p`$ are the unit vectors at which the derivative of $`P`$ along every great circle vanishes, and the $`O(|s|^4)`$ is Mathlib's big-O at $`0`$. It also proves Lemmas 2 and 3, Proposition 4, and the checks: the one-cluster configuration, the four-cycle with both conditions and $`m=1`$, and its energy $`4+2\sin t(1-\cos t)`$.

**External results.** The energy, conditions (2) and (3), Lemma 11, Theorem 1 and Remark 1 are from [Lepsveridze and Zhang](https://arxiv.org/abs/2608.20010). See also [Achour, Hryniewicz and Westdickenberg](https://arxiv.org/abs/2511.23268v2), Definition 1.1 and Theorems 1.3, 1.5 and 1.6.

For $`n\ge2`$ let $`\delta(G)`$ be the minimum degree. The preprints submitted on 16 December 2026 by [Huang (Theorem 1.1)](https://arxiv.org/abs/2612.29420v1) and [O’Keeffe (Theorem 1)](https://arxiv.org/abs/2612.25900v1) give the sharp threshold $`\mu_0`$ for $`\delta(G)/(n-1)`$. At or above this threshold every local minimum is synchronous and almost every initial condition leads to synchrony. Huang’s Proposition 11.1 gives the joint null-basin result for connected graphs without a degree bound. For the threshold theorem, Huang proves both conclusions under the weaker sufficient condition $`(\delta(G)+1)/n\ge\mu_0`$. Section 15.1 of his paper specifies the two analytic hypotheses of the external Lean proof of the dynamics. These results supersede the earlier sufficient bound $`\delta(G)\ge0.717n-1`$ in [O’Keeffe, Theorem 1, 1 December](https://arxiv.org/abs/2612.02130v1), conditional on the certificates of Theorems 2 and 3 of [his companion paper](https://arxiv.org/abs/2611.40684v1).

**Comparison.** The two conventions for the leading term in Definition 1.1 of Achour, Hryniewicz and Westdickenberg differ by the positive factor $`k!`$, which does not affect part (iv). Section III and Appendix D of O’Keeffe’s 1 December preprint give the sine identity, its cubic term and the fourteen critical points on the sphere for any positive definite metric, six on the axes and one in each octant. Our Lean proof establishes finiteness and isolation. The exact count, the full Hessian at $`\theta^*`$, invariance of the rigid torus, a centre-manifold reduction and all external static and dynamical results are outside this formalization.

[The four clauses](lean/KuramotoFourCluster/Main.lean#L14 "KuramotoFourCluster.main") · [Rigid energy](lean/KuramotoFourCluster/Rigid.lean#L197 "KuramotoFourCluster.rigid_clause") · [Cubic term](lean/KuramotoFourCluster/Rigid.lean#L307 "KuramotoFourCluster.taylor_clause") · [Saddle and tameness on the sphere](lean/KuramotoFourCluster/Sphere.lean#L429 "KuramotoFourCluster.sphere_clause") · [Energy on the four-cycle](lean/KuramotoFourCluster/Sanity.lean#L95 "KuramotoFourCluster.cycle_escape")

[Guide](GUIDE.pdf) · [Research note](kuramoto-four-cluster-saddle.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `KuramotoFourCluster`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
