# The largest minimal support of a Wasserstein barycenter of three uniform three-point measures

We prove a precise form, stated by us, of the question of how few atoms a Wasserstein barycenter of uniform discrete measures can be guaranteed to have, for three measures on three points: $`s(3,3)=7`$. Three uniform three-point measures in any dimension always have a barycenter carried by at most seven points, and an explicit configuration in $`\mathbb R^{18}`$ has no barycenter carried by six points. The upper bound is the case $`N=n=3`$ of the support bound $`\sum_i|\mathop{\mathrm{supp}}\nolimits \mu_i|-N+1`$ of Anderes, Borgwardt and Miller [Prior bound, Theorem 2](https://arxiv.org/abs/1507.07218), proved again here. We did not find the value of $`s(3,3)`$ in the literature (search of 26 November 2026).

## Result

For points $`x_0,x_1,x_2\in\mathbb R^d`$, repetitions allowed, $`\mu_x=\frac13\sum_a\delta_{x_a}`$. With $`W_2^2(\mu,\nu)`$ the least quadratic transport cost over couplings, a barycenter of $`\mu_x,\mu_y,\mu_z`$ is a probability measure $`\nu`$ minimizing $`\sum W_2^2(\mu_i,\nu)`$. A measure is carried by $`k`$ points if it vanishes off a set of at most $`k`$ points. Let $`s(N,n)`$ be the supremum, over dimensions and over $`N`$ uniform $`n`$-point measures, of the least $`k`$ for which some barycenter is carried by $`k`$ points.

**Theorem.**
- (i) For every $`d`$ and all $`x,y,z\in(\mathbb R^d)^3`$, the measures $`\mu_x,\mu_y,\mu_z`$ have a barycenter carried by $`7`$ points.
- (ii) There are $`x,y,z\in(\mathbb R^{18})^3`$, each with distinct points, such that no barycenter of $`\mu_x,\mu_y,\mu_z`$ is carried by $`6`$ points.

Hence $`s(3,3)=7`$, and the supremum is attained. In (ii) barycenters are not assumed to be finitely supported.

## How the proof works

- **Plans on cells.** A cell is a triple $`(a,b,c)`$ with mean $`m_e=\frac13(x_a+y_b+z_c)`$ and cost $`D_e=\sum|p-m_e|^2`$ over its three points. A plan is a nonnegative weight on the $`27`$ cells with all nine slice sums equal to $`\frac13`$. The measure $`\sum_eg_e\delta_{m_e}`$ has total cost at most $`\sum_eg_eD_e`$, and every probability measure, after its couplings are split by the three source points, costs at least the value of some plan.
- **Seven cells suffice.** The nine slice sums satisfy two linear relations, so seven determine the rest. A cost-minimizing plan with more than seven cells has a kernel direction that removes a cell without raising the cost. This gives (i).
- **A dual certificate for seven.** For explicit $`3\times3`$ matrices $`F^1,F^2,F^3`$, the function $`f_{abc}=F^1_{ab}+F^2_{ac}+F^3_{bc}`$ vanishes on seven cells $`S`$ and is at least $`\frac37`$ elsewhere. Points in $`\mathbb R^{18}`$ with inner products $`-\frac32F^k`$ make $`D_e`$ equal $`f_e`$ plus terms that are constant over plans. Every plan off $`S`$ therefore pays at least $`\frac37`$ per unit of mass, and the solution of the seven slice equations on $`S`$ forces each cell of $`S`$ to keep mass.
- **Missing a mean costs.** The seven means $`m_e`$, $`e\in S`$, are distinct. A barycenter on six points misses one, at distance $`r\gt0`$, and its cost exceeds the plan optimum by at least $`\min(\frac1{84},\frac{r^2}6)`$. This contradicts minimality.

The optimal plan puts mass $`\frac29`$ on the cells $`000`$ and $`111`$ and $`\frac19`$ on $`012,202,220,122,221`$. Every slice sums to $`\frac13`$, and for example $`f_{000}=\frac67-\frac47-\frac27=0`$ while $`f_{010}=0-\frac47+1=\frac37`$.

## Formal verification

Lean proves both parts of the theorem for the measure-theoretic definitions: uniform measures as sums of Dirac masses, couplings, $`W_2^2`$ as an infimum and barycenters among all probability measures. It also proves every lemma: the mean identity, the compactness and sparsification of plans, the splitting and gluing of couplings, the certificate on the configuration and the injectivity of the means. The remark on the literature is outside Lean. It covers the bound of Anderes–Borgwardt–Miller, the example and corollary of Emami and Pass, the Birkhoff–von Neumann theorem (cited, not read; as recalled by Emami and Pass), and the multi-marginal description going back to Agueh and Carlier (cited, not read) and to Anderes, Borgwardt and Miller.

The lower bound in `main` leaves the dimension and the points existential. The proof of `lower` takes the three families below in dimension 18. The injectivity proofs show that each family contains three distinct points.

[The upper and lower bounds for s(3,3)](lean/BarycenterSupport/Main.lean#L16 "BarycenterSupport.main") · [Seven points suffice](lean/BarycenterSupport/Barycenter.lean#L214 "BarycenterSupport.first_conjunct") · [The witnesses used in the lower bound](lean/BarycenterSupport/Lower.lean#L113 "BarycenterSupport.lower") · [No barycenter on six points for these families](lean/BarycenterSupport/Lower.lean#L41 "BarycenterSupport.lower_config") · [The dual certificate](lean/BarycenterSupport/Config.lean#L85 "BarycenterSupport.rigid")

[First family in dimension 18](lean/BarycenterSupport/Points.lean#L38 "BarycenterSupport.px") · [Distinctness in the first family](lean/BarycenterSupport/Points.lean#L118 "BarycenterSupport.px_injective") · [Second family in dimension 18](lean/BarycenterSupport/Points.lean#L41 "BarycenterSupport.py") · [Distinctness in the second family](lean/BarycenterSupport/Points.lean#L123 "BarycenterSupport.py_injective") · [Third family in dimension 18](lean/BarycenterSupport/Points.lean#L44 "BarycenterSupport.pz") · [Distinctness in the third family](lean/BarycenterSupport/Points.lean#L128 "BarycenterSupport.pz_injective")

[Guide](GUIDE.pdf) · [Research note](barycenter-support-three.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `BarycenterSupport`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
