# Lower bounds for commuting dilation constants from finite matrix witnesses

We prove a precise form, stated by us, of lower bounds for the universal commuting dilation constants $`C_d`$: a tuple of $`n\times n`$ matrices tested against a second tuple certifies a lower bound for its dilation constant, and finite witnesses built from Harper matrices give $`C_2\ge4/2.591046794\gt 1.5437775995`$ and $`C_d\gt 1.0916156\sqrt d`$ for every even $`d\gt 0`$. The question is that of Gerhold, Scherer and Shalit: "For some time now it has been an open problem to determine the precise value of $`C_d`$ for all $`d`$" [Source paper, abstract and Section 1](https://arxiv.org/abs/2510.12540). No value of $`C_d`$ is determined here. As the note observes, the two numerical bounds also follow at once from the estimate $`\|h_{2\pi\cdot181/437}\|\lt2.591046794`$ of [Shchukin and van Loock](https://arxiv.org/abs/2611.23265) combined with the bound $`4/\|h_\theta\|`$ of [Gerhold and Shalit](https://arxiv.org/abs/1902.10362) and the block theorem of [Thompson](https://arxiv.org/abs/2606.12506); what the note adds is a finite matrix proof of them, the witness inequality, the Harper criterion and integer certificates.

## Result

For a tuple $`T=(T_1,\dots,T_d)`$ of bounded operators on a Hilbert space $`H`$, $`c(T)`$ is the infimum of the $`c`$ such that there are a Hilbert space $`K\supseteq H`$ and commuting normal operators $`N_i`$ on $`K`$ with $`\|N_i\|\le c`$ and $`T_i=P_HN_i|_H`$; $`C_d`$ is the infimum of the $`c`$ that serve all $`d`$-tuples of contractions. For matrices $`A_1,\dots,A_d`$ put

```math
m(A)=\sup_{z\in\mathbb T^d}\lambda_{\max}\Bigl(\mathop{\mathrm{Re}}\nolimits \sum_iz_iA_i\Bigr),\qquad \mathop{\mathrm{Re}}\nolimits M=\tfrac12(M+M^*).
```

**Theorem 1.** For all tuples $`U`$, $`A`$ of $`n\times n`$ matrices with $`m(A)\gt0`$,

```math
c(U)\ \ge\ \frac{\mathop{\mathrm{Re}}\nolimits \sum_i\mathop{\mathrm{tr}}\nolimits (A_iU_i)}{n\,m(A)} .
```

**Theorem 2.** Let $`r\ge1`$, $`\gcd(p,r)=1`$, $`t\in\mathbb R`$, and let $`w\gt0`$ on $`\mathbb Z/r`$ satisfy $`w_{j-1}+w_{j+1}+2\cos(2\pi pj/r)\,w_j\le t\,w_j`$ for all $`j`$. Then $`C_{2k}\ge\sqrt k\,\frac4t`$ and $`C_{2k+1}\ge\sqrt{k(4/t)^2+1}`$ for all $`k\ge0`$.

**Theorem 3.** The hypothesis of Theorem 2 holds for $`p/r=5/12`$, $`t=2.59462`$ and for $`p/r=181/437`$, $`t=2.591046794`$. Hence $`C_2\ge4/2.591046794\gt1.5437775995`$, $`C_{2k}\ge\sqrt k\,4/2.591046794`$, $`C_{2k+1}\ge\sqrt{k(4/2.591046794)^2+1}`$, and $`C_d\gt1.0916156\sqrt d`$ for even $`d\gt0`$.

These are lower bounds only. Gerhold and Shalit obtain $`C_2\ge4/\varphi^2=1.527\dots`$ from the almost Mathieu operator at $`\theta=4\pi/5`$. For odd $`d\le2797`$ Thompson's bound $`\sqrt{1.1916d-0.1227}`$, which uses the numerical value $`C_3\gtrsim1.858`$, is larger than the odd bound of Theorem 3.

**Upper bounds.** [Ian Thompson, arXiv:2606.12506v1](https://arxiv.org/abs/2606.12506v1) (10 June 2026, Theorems A and B(i)) proved $`C_2\le2/\sqrt\varphi`$, where $`\varphi`$ is the golden ratio, and $`\sqrt d\lt C_d\lt\sqrt{2d}`$ for $`d\ge2`$. After the 11 December 2026 release of this note, [Atanu Dhang and Mithun Mukherjee, arXiv:2612.30405v1](https://arxiv.org/abs/2612.30405v1) (18 December 2026, Theorem 3.2) improved the pair bound to $`C_2\le\pi/2`$. Their Remark 3.3 applies Thompson’s recursion (Theorem 3.6) to obtain $`C_3\le2.0243`$. Combining the pair bound with Theorem 3 here gives $`4/2.591046794\le C_2\le\pi/2`$. The exact value is not determined by these estimates.

## How the proof works

- **Positivity over a commutative algebra.** If $`G=G^*`$ is a matrix over a unital commutative $`C^*`$-algebra and every character maps it to a positive semidefinite matrix, then $`G`$ is positive in the matrix algebra, hence a square $`F^*F`$, because a matrix over the algebra is invertible when its determinant is.
- **The witness inequality (Theorem 1).** If $`c`$ serves $`U`$, the dilating operators $`N_i`$ generate a commutative $`C^*`$-algebra by Fuglede's theorem, and its characters take values $`|\zeta_i|\le c`$. On the polydisc, the convex hull of the torus, $`\mathop{\mathrm{Re}}\nolimits \sum_i\zeta_iA_i^{\mathsf T}\le c\,m(A)`$. Applying the positivity to $`c\,m(A)-\mathop{\mathrm{Re}}\nolimits \sum_iA_i^{\mathsf T}\otimes N_i`$ with the vectors $`e_k\in\mathbb C^n`$ gives $`\mathop{\mathrm{Re}}\nolimits \sum_i\mathop{\mathrm{tr}}\nolimits (A_iU_i)\le c\,m(A)\,n`$. This is the weak duality of the semidefinite program of Gerhold, Scherer and Shalit.
- **Adding blocks.** A witness is a pair $`(U,A)`$ with unitary $`U_i`$, $`m(A)\le1`$ and $`\mathop{\mathrm{Re}}\nolimits \sum\mathop{\mathrm{tr}}\nolimits (A_iU_i)\ge vn`$. Witnesses for $`C_d\ge v`$ and $`C_{d'}\ge v'`$ combine, with tensor factors $`\sigma_x`$ and $`\sigma_z`$ and weights $`v/s`$, $`v'/s`$, $`s=\sqrt{v^2+v'^2}`$, into one for $`C_{d+d'}\ge s`$: the two real parts anticommute, so the square of their sum is at most $`1`$.
- **The Harper form.** Under the hypothesis of Theorem 2, with $`q=e^{2\pi ip/r}`$, for all $`x\in\mathbb C^r`$ and $`|\alpha|,|\beta|\le1`$: $`2\mathop{\mathrm{Re}}\nolimits (\alpha\sum_j\overline{x_j}x_{j+1})+2\mathop{\mathrm{Re}}\nolimits (\beta\sum_jq^j|x_j|^2)\le t\sum_j|x_j|^2`$. For $`\beta=1`$ it follows from $`2|x_j||x_{j+1}|\le\frac{w_{j+1}}{w_j}|x_j|^2+\frac{w_j}{w_{j+1}}|x_{j+1}|^2`$ and the supersolution; the Fourier transform of $`\mathbb Z/r`$ exchanges the two sums and moves the phase $`\beta`$ to the shift.
- **Theorem 2.** Take the cyclic shift $`U_1`$, $`(U_1x)_j=x_{j-1}`$, the diagonal $`U_2=\mathop{\mathrm{diag}}\nolimits (q^{-j})`$ and $`A_i=\frac2tU_i^*`$. The Harper form gives $`m(A)\le1`$, and $`\sum\mathop{\mathrm{tr}}\nolimits (A_iU_i)=\frac4tr`$, so $`C_2\ge4/t`$; adding blocks, and $`C_1\ge1`$, gives the even and odd bounds.
- **Certificates (Theorem 3).** For $`5/12`$ a supersolution with six different integers of size $`10^8`$ works, since the cosines are $`0,\pm\frac12,\pm\frac{\sqrt3}2,\pm1`$. For $`181/437`$ a supersolution with $`219`$ different integers of size $`10^{10}`$, symmetric under $`j\mapsto-j`$, works; the cosines and sines of the multiples of $`2\pi\cdot181/437`$ are computed by the addition theorem in integers scaled by $`10^{14}`$, the first pair enclosed by Taylor's formula and rational bounds for $`\pi`$, and the $`218`$ inequalities become inequalities between integers. Finally $`4/(2.591046794\sqrt2)\gt1.0916156`$.

At the angle $`5/12`$ the supersolution of the Lean project starts with $`w_0=10^8`$ and $`w_1=w_{11}=29730979`$; at $`j=0`$, where $`2\cos0=2`$, the inequality reads $`29730979+29730979+2\cdot10^8=259461958\le2.59462\cdot10^8=259462000`$. The resulting witness is a pair of $`12\times12`$ unitaries with $`C_2\ge4/2.59462=1.54165\dots`$.

## Formal verification

Lean proves Theorems 1, 2 and 3, the three lemmas and the certificates, with the definitions of $`c(T)`$ and $`C_d`$ above (compressions of commuting normal operators on an arbitrary Hilbert space containing $`H`$): the bounds at the angle $`5/12`$ are one main theorem, those at $`181/437`$ the second, and the $`218`$ integer inequalities of the second certificate are evaluated by the kernel. Of the remark on the sources Lean proves only the comparison with Thompson's odd bound for odd $`d\le2797`$. The elementary dilation at scale $`2d`$ (`CommutingDilation.isUniversalBound_two_mul`) shows that the set defining $`C_d`$ is nonempty. The quoted results of Gerhold and Shalit, Thompson, Shchukin and van Loock, and Dhang and Mukherjee, including the sharper upper estimates, are outside this Lean project.

[Main theorem: the witness inequality, the Harper criterion and the bounds at 5/12](lean/CommutingDilation/Main.lean#L149 "CommutingDilation.main") · [The bounds at 181/437](lean/CommutingDilation/Cert437.lean#L417 "CommutingDilation.main437") · [Witnesses for two tuples combine](lean/CommutingDilation/Block.lean#L280 "CommutingDilation.HasWitness.add") · [Thompson's odd bound is larger for odd d up to 2797](lean/CommutingDilation/ThompsonOdd.lean#L17 "CommutingDilation.thompson_odd_gt")

[Guide](GUIDE.pdf) · [Research note](commuting-dilation-lower-bound.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `CommutingDilation`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
