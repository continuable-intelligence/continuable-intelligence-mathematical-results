# The Polyak subgradient step with an underestimated optimal value: the exact radius on sharp convex functions

We prove a precise form, stated by us, of the question how far the Polyak subgradient step stays from the minimizers when it is run with the target $`f_*-\delta`$ below the minimal value: on convex $`G`$-Lipschitz functions whose set of minimizers is $`s`$-sharp, with the method stopped at a minimizer, the upper limit of the distance to the minimizers is at most $`\delta/s`$ along every orbit, this radius is attained, and the excess of the squared distance over $`(\delta/s)^2`$ contracts at each step by the factor $`1-s^2/G^2`$, which is exact for one step in dimension at least two. The problem comes from a list of open problems drawn from the research literature; in the sources we read we did not find the question of the exact radius, and the formulation is ours. Polyak's Theorem 4 (1969) bounds the best iterate for a target below $`f_*`$, and Orabona and D'Orazio show that the same step is repelled from a sharp minimizer and leave open which surrogates admit "tight neighbourhoods of convergence" [Related setting, Proposition 6 and §7](https://arxiv.org/abs/2505.20219v2).

## Result

Let $`E`$ be a real inner product space and $`0\lt s\le G`$. The class $`\mathcal F_{s,G}`$ consists of the convex $`G`$-Lipschitz functions $`f:E\to\mathbb R`$ with a nonempty set $`X_*`$ of minimizers, minimal value $`f_*`$, and $`f(x)-f_*\ge s\,d(x)`$ for all $`x`$, where $`d(x)=\mathrm{dist}(x,X_*)`$. For $`\delta\ge0`$ an orbit is a sequence with $`x_{k+1}=x_k-\frac{f(x_k)-(f_*-\delta)}{\|g_k\|^2}g_k`$ for some subgradient $`g_k\in\partial f(x_k)`$ when $`x_k\notin X_*`$, and $`x_{k+1}=x_k`$ when $`x_k\in X_*`$. Put $`\rho=\delta/s`$ and $`q=1-s^2/G^2`$.

**Theorem.** Let $`0\lt s\le G`$.

- (a) Let $`\delta\ge0`$. For every $`f\in\mathcal F_{s,G}`$ and every orbit,

```math
d(x_k)^2\le\rho^2+q^k\bigl(d(x_0)^2-\rho^2\bigr)_+\quad(k\ge0),\qquad \limsup_{k\to\infty}d(x_k)\le\rho .
```

- (b) Let $`\delta\gt 0`$ and $`E\ne\{0\}`$. Some $`f\in\mathcal F_{s,G}`$ with $`X_*=\{0\}`$, least Lipschitz constant $`G`$ and largest sharpness constant $`s`$ has an orbit avoiding $`X_*`$ from every $`x_0\ne0`$, and every orbit avoiding $`X_*`$ has $`d(x_k)=\rho`$ for all $`k\ge2`$.
- (c) Let $`\delta\ge0`$ and $`\dim E\ge2`$. For every $`r\gt \rho`$ some $`f\in\mathcal F_{s,G}`$ has a step $`x\mapsto x'`$ with $`d(x)=r`$ and $`d(x')^2-\rho^2=q\,(r^2-\rho^2)`$.

So for $`\delta\gt 0`$ the largest upper limit of the distance over the class, all starts and all choices of subgradients is exactly $`\delta/s`$, independent of $`G`$. In dimension one the factor $`q`$ is never attained when $`s\lt G`$. In function values the radius is $`G\delta/s`$, attained by a function whose minimizers form a hyperplane. Without the stopping rule no radius exists: on $`\mathbb R`$ an orbit can return to distance $`R`$ every second step, for any $`R`$.

## How the proof works

- **One step.** With $`D=f(x)-f_*`$, the subgradient inequality $`\langle g,x-y\rangle\ge D`$ at every minimizer $`y`$ gives $`\|x'-y\|^2\le\|x-y\|^2-(D^2-\delta^2)/\|g\|^2`$, and the same for $`d`$.
- **Contraction above the radius.** If $`D\ge\delta`$, then $`\|g\|\le G`$ and $`D\ge sd`$ give $`d'^2-\rho^2\le q(d^2-\rho^2)`$. If $`D\lt \delta`$, then $`\|g\|\ge D/d`$ gives $`d'^2\le\delta^2d^2/D^2\le\rho^2`$. Iterating gives (a).
- **The matching function.** $`f(x)=\varphi(\|x\|)`$ with $`\varphi(r)=\max(sr,\ Gr-G\rho-\delta)`$ is in the class with exact constants. All its subgradients are radial; the first step enters the ball of radius $`\rho`$, and from the punctured ball every step has slope $`s`$ and lands on the sphere of radius $`\rho`$. This gives (b).
- **The exact factor.** With orthonormal $`e_1,e_2`$ and $`g=se_1+\sqrt{G^2-s^2}\,e_2`$, the function $`\max(s\|x\|,\langle g,x\rangle)`$ has the subgradient $`g`$ at $`re_1`$, and the step with it gives equality in the one-step bound, which is (c). In dimension one equality would need $`\langle g,x-y\rangle=Gd\gt sd`$, a contradiction.
- **Stopping is needed.** For $`f(x)=s\,\mathrm{dist}(x,[-\rho,0])`$ the step from $`R`$ lands at $`-\rho`$, and the subgradient $`-\delta/(R+\rho)\in[-s,0]`$ there sends it back to $`R`$.

A substitution of ours into the matching function: for $`s=1`$, $`G=2`$, $`\delta=1`$ the radius is $`1`$ and the factor $`3/4`$. On the line, $`f(x)=\max(|x|,2|x|-3)`$ sends $`5`$ to $`1`$ (subgradient $`2`$, step $`(7+1)/2=4`$), and then $`1\mapsto-1\mapsto1`$ (subgradient $`\pm1`$, step $`2`$): the orbit settles on the sphere of radius $`\rho=1`$.

## Formal verification

Lean verifies the three parts of the theorem in every real inner product space, with all choices of subgradients, and the statements after it: the largest radius over the class, and the limit along the orbits of (b). It also verifies the one-step inequality and the contraction lemma, that the orbits of the matching function can land at the minimizer from some starting point, the strict inequality in dimension one, the failure of every radius without the stopping rule, the radius $`G\delta/s`$ in function values, and the implication from Polyak's best-iterate bound to the radius of the best iterate. Read in the literature: Theorems 3 and 4 of Polyak and their proofs, Proposition 6 and Section 7 of Orabona and D'Orazio, the relaxed sharp minimum of Ablaev, Makarenko, Stonyakin, Alkousa and Baran, and Propositions 3.3 and 3.4 of Nedić and Bertsekas. Cited, not read: the extension of Polyak's result by Allen, Helgason, Kennington and Shetty (1987), of which only the abstract was read.

[Exact radius and exact one-step factor](lean/PolyakMisspecified/Main.lean#L16 "PolyakMisspecified.main") · [Upper bound on every orbit](lean/PolyakMisspecified/Upper.lean#L170 "PolyakMisspecified.upper") · [The radius is attained](lean/PolyakMisspecified/Attained.lean#L329 "PolyakMisspecified.attained") · [No radius without stopping](lean/PolyakMisspecified/Sanity.lean#L250 "PolyakMisspecified.no_radius_without_stopping")

[Guide](GUIDE.pdf) · [Research note](polyak-target-misspecification.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `PolyakMisspecified`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
