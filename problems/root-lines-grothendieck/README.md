# The classical bound of the Fishburn–Reeds matrices

We give an independent proof, formalized in Lean, of an already established theorem on the Fishburn–Reeds family recorded by Marton, Diviánszky, Bene and Vértesi: for the Gram matrix $`P`$ of the $`k(k-1)`$ lines of the root system $`D_k`$ and every $`k\ge3`$, the ratio of the $`k`$-dimensional vector-strategy value of $`P-\frac23I`$ to its classical bound is $`(3k-5)/(2k-3)`$. Pokutta's note [The exact classical value of the Fishburn-Reeds matrices](https://lemmata.iol.berlin/fishburn-reeds-classical-bound) (Lemmata, v1 2026-11-22, last 2026-11-29) proves the exact classical and vector values and this ratio in every dimension $`d\ge2`$, with the kernel-checked Lean theorem `Lemmata.FishburnReedsClassicalBound.fixed_shift` in [ZIB-IOL/lemmata](https://github.com/ZIB-IOL/lemmata/blob/7ef78a67b09046bc2adc6dd978eeb8e3f29efe0a/lean/Lemmata/FishburnReedsClassicalBound/Main.lean); the note precedes this record's first commit on 11 December 2026. Pokutta's companion [shifts page](https://lemmata.iol.berlin/fishburn-reeds-classical-bound/shifts) shows $`P-I`$ improves on $`P-\frac23I`$ for every $`d\ge7`$, gives $`35/24`$ and $`28/19`$ in dimensions seven and eight, and determines the optimal uniform shifts in dimensions seven through ten. Marton, Diviánszky, Bene and Vértesi write that for this family "the ratio of the $`k`$-dimensional vector-strategy value to the classical bound is conjectured to be $`(3k-5)/(2k-3)`$" [Source paper, Section 4.1](https://arxiv.org/abs/2611.22893v1); according to them and to Designolle, Vértesi and Pokutta, the cases $`k=3,\dots,10`$ had been computed. We also prove that for every $`k\ge8`$ the factor $`\frac23`$ is not the best diagonal modification; this is weaker than the prior non-optimality of the standard shift for every $`d\ge7`$ and optimal shifts in dimensions seven through ten. For $`d=8`$ this contradicts a statement of [Designolle, Vértesi and Pokutta, Section III.B](https://arxiv.org/abs/2409.03739v4) on the matrices $`P-\lambda\mathbf 1`$, though not the values of their Table I; the prior shifts page already shows the standard $`\frac23`$ shift is suboptimal in dimensions seven and eight, so this contradiction for $`d=7`$ and $`d=8`$ was already known.

## Result

For $`k\ge2`$ let $`\Lambda_k`$ be the $`k(k-1)`$ pairs $`l=(\{i\lt j\},\pm)`$, let $`v_l=(e_i\pm e_j)/\sqrt2\in\mathbb R^k`$ and $`P_{lm}=\langle v_l,v_m\rangle`$. For a real square matrix $`M`$ the classical bound $`L_1(M)`$ is the largest value of $`\sum_{l,m}M_{lm}a_lb_m`$ over signs $`a_l,b_m\in\{1,-1\}`$, and $`Q_d(M)`$ is the supremum of $`\sum_{l,m}M_{lm}\langle x_l,y_m\rangle`$ over unit vectors $`x_l,y_m`$ of $`\mathbb R^d`$.

**Theorem 1.** Let $`k\ge3`$. Then

```math
L_1\!\left(P-\tfrac23I\right)=\frac{k(k-1)(2k-3)}3,\qquad Q_k\!\left(P-\tfrac23I\right)=\frac{k(k-1)(3k-5)}3,
```

the first attained by equal signs, the second by $`x_l=y_l=v_l`$, and unit vectors of $`\mathbb R^d`$ give no larger value for any $`d`$. Hence the ratio is $`(3k-5)/(2k-3)`$.

**Theorem 2.** For every $`k\ge8`$ there is a $`t\gt \frac23`$ with $`Q_k(P-tI)/L_1(P-tI)\gt (3k-5)/(2k-3)`$.

Both values in Theorem 1 are exact: the bounds hold for all signs and all unit vectors, and they are attained. The ratio $`Q_d(M)/L_1(M)`$ is the lower bound on the Grothendieck constant $`K_G(d)`$ that a matrix $`M`$ gives. Theorem 2 does not determine the best $`t`$, and the cases $`k\le7`$ of it are not treated; it is weaker than the prior results of Pokutta's note and its [shifts page](https://lemmata.iol.berlin/fishburn-reeds-classical-bound/shifts), which prove the standard shift $`\frac23`$ is suboptimal for every $`d\ge7`$ and determine the optimal uniform shifts in dimensions seven through ten (with $`P-I`$ giving $`35/24`$ and $`28/19`$ in dimensions seven and eight).

## How the proof works

- **Signed tournaments.** For signs $`a`$ and $`i\lt j`$ put $`x_{ij}=\frac12(a_{ij+}+a_{ij-})`$, $`x_{ji}=\frac12(a_{ij+}-a_{ij-})`$; exactly one of them is nonzero, in $`\{\pm1\}`$. With $`X_i=\sum_jx_{ij}`$ and the same for $`b`$ (array $`y`$, sums $`Y_i`$), the value is $`2\sum_iX_iY_i-2t\sum_{i,j}x_{ij}y_{ij}`$, because $`\sum_la_lv_l=\sqrt2\sum_iX_ie_i`$.
- **Local states and a triangle inequality.** Each pair $`\{i,j\}`$ is a draw, a null or decisive according to the positions and signs of the nonzero entries of $`x`$ and $`y`$, and $`t_{ij}=|x_{ij}+y_{ij}|\in\{0,1,2\}`$. For every triple of indices a weighted sum of the products $`t_{ij}t_{il}`$ and of penalties for draws and nulls is at most $`12`$; the proof is a check of the finitely many states of three pairs. For every vertex a quadratic expression $`s_i`$ in the numbers of draws and nulls at $`i`$ and $`V_i=X_i-Y_i`$ is nonnegative, by parity of $`V_i`$.
- **Summing.** From $`4X_iY_i\le T_i^2-V_i^2`$ with $`T_i=\sum_jt_{ij}`$, summing the triangle inequality over ordered triples and adding the vertex terms gives $`24A-16B\le4k(k-1)(2k-3)`$ for $`A=\sum_iX_iY_i`$, $`B=\sum_{i,j}x_{ij}y_{ij}`$, with slack equal to a nonnegative combination of the $`s_i`$ and of the triangle defects. At $`t=\frac23`$ the value is $`2A-\frac43B`$, which gives the classical bound; equal signs have $`X_i=Y_i=k-i`$ and attain it.
- **Vectors.** The lines form a tight frame: $`\sum_l\langle v_l,s\rangle^2=(k-1)|s|^2`$. Hence $`\sum(P-tI)_{lm}\langle x_l,y_m\rangle\le k(k-1)(k-1-t)`$ for unit vectors of every dimension when $`2t\le k-1`$, with equality for $`x_l=y_l=v_l`$.
- **Theorem 2.** If the classical bound is attained, the slack vanishes, which excludes nulls and puts every index in zero or two draws, so $`2B\ge k(k-1)-2k`$. With $`K=k(k-1)`$ and $`t=\frac23+1/(24K)`$, the classical value drops by at least $`(K-2k)/(24K)`$ while the vector value drops by exactly $`\frac1{24}`$, and the ratio grows when $`(3k-5)(K-2k)\gt K(2k-3)`$, that is $`k^2-9k+12\gt 0`$, which holds for $`k\ge8`$.

For $`k=3`$ there are six lines, the classical bound of $`P-\frac23I`$ is $`6`$ and the vector value is $`8`$, so the ratio is $`4/3`$. Equal signs give the transitive tournament with $`X=(2,1,0)`$, $`A=5`$, $`B=3`$ and value $`2\cdot5-\frac43\cdot3=6`$; the lines themselves give $`\sum_{l,m}P_{lm}^2-\frac23\cdot6=12-4=8`$.

## Formal verification

Lean proves Theorems 1 and 2 with $`L_1`$ and $`Q_d`$ defined as suprema over signs and over unit vectors of every $`\mathbb R^d`$, and all lemmas and propositions of the note; the finitely many states of three pairs in the triangle inequality are checked by case analysis of the states, a fixed list that does not grow with $`k`$. This is an independent formalization of the theorem proved earlier by Pokutta, whose note [The exact classical value of the Fishburn-Reeds matrices](https://lemmata.iol.berlin/fishburn-reeds-classical-bound) (Lemmata, v1 2026-11-22, last 2026-11-29) has the kernel-checked Lean theorem `Lemmata.FishburnReedsClassicalBound.fixed_shift` for the exact classical and vector values and the ratio in every dimension $`d\ge2`$. Argued in the note, outside Lean: that equality in the gap inequality holds for tournaments whose draws form disjoint triangles of consecutive indices. Reading of the source: Theorem 2 for $`d=8`$ contradicts the statement of Designolle, Vértesi and Pokutta on the matrices $`P-\lambda\mathbf 1`$ and not their Table I; the companion [shifts page](https://lemmata.iol.berlin/fishburn-reeds-classical-bound/shifts) of Pokutta's note already shows $`P-I`$ improves on $`P-\frac23I`$ for every $`d\ge7`$ and determines the optimal uniform shifts in dimensions seven through ten, so the contradiction for $`d=7`$ and $`d=8`$ was already known and Theorem 2 is weaker than those results. Cited from the literature (read): the sentence of Marton, Diviánszky, Bene and Vértesi and their attribution of the cases $`k=9,10`$; the sentences of Designolle, Vértesi and Pokutta and their cases $`k=6,7,8`$; the note of Pokutta and its shifts page, with the Lean declaration `fixed_shift`. Cited, not read: the paper of Fishburn and Reeds, who used modified Gram matrices of root lines and computed $`k=3,4,5`$, known through the two works above.

[Classical bound and ratio for every k ≥ 3](lean/RootLines/Main.lean#L105 "RootLines.main") · [A better diagonal modification for every k ≥ 8](lean/RootLines/Main.lean#L126 "RootLines.main_parameter") · [Gap inequality for signed tournaments](lean/RootLines/Count.lean#L287 "RootLines.gap") · [Vector value of the root lines](lean/RootLines/Vectors.lean#L152 "RootLines.vector_le")

[Guide](GUIDE.pdf) · [Research note](root-lines-grothendieck.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `RootLines`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
