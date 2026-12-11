# Minimum time on SU(2) with a drift that has a component in p

We prove a precise form, stated by us, of the minimum-time problem on $`SU(2)`$ when the drift has a component in the off-diagonal part $`\mathfrak p`$: for the system $`\dot X=X(A+u)`$ with continuous controls in the unit ball of $`\mathfrak p`$ and any drift with $`A_{\mathfrak p}\ne0`$, the minimum time to $`e^{tV_\star}`$, $`V_\star=A+A_{\mathfrak p}/\|A_{\mathfrak p}\|`$, is exactly $`t`$ for $`0\le t\le\pi/\|V_\star\|`$; and for the drift $`(8/\sqrt{11})\,i+j`$ the end point $`-1`$, reached in minimum time $`t=\pi/\|V_\star\|`$, lies neither in $`\mathcal R_U(t)\,e^{tA}`$ nor in $`e^{tA}\mathcal R_U(t)`$. For a drift in the block-diagonal part $`\mathfrak k`$, D'Alessandro, Sheller and Zhu compute the minimum time on $`SU(3)`$ as "the smallest $`t`$ such that $`t=t_{min}(e^{-\hat At}U_f)`$" [Related setting, Proposition 5.1](https://doi.org/10.1063/5.0008034), and Albertini and D'Alessandro write the reachable set as $`\mathcal R_X(t)=e^{At}\mathcal R_U(t)`$ [Related setting, Remark 4.1](https://arxiv.org/abs/1606.09280v1). The problem comes from a list of open problems drawn from the research literature; in all the sources read the drift lies in $`\mathfrak k`$ or the control is unrestricted, and we did not find a question about a drift with a component in $`\mathfrak p`$ in the form treated here.

## Result

$`SU(2)`$ is the group of unit quaternions $`q=q_0+q_1i+q_2j+q_3k`$ with $`\|q\|^2=q_0^2+q_1^2+q_2^2+q_3^2`$; $`\mathfrak{su}(2)`$ is the imaginary quaternions, $`\mathfrak k=\mathbb Ri`$, $`\mathfrak p=\mathop{\mathrm{span}}\nolimits \{j,k\}`$, and $`A=A_{\mathfrak k}+A_{\mathfrak p}`$. In the reading $`z+wj\mapsto\left(\begin{smallmatrix}z&w\\-\bar w&\bar z\end{smallmatrix}\right)`$, $`\mathfrak k`$ is diagonal and $`\mathfrak p`$ off-diagonal. For $`A\in\mathfrak{su}(2)`$ and $`T\ge0`$ a trajectory on $`[0,T]`$ is a pair $`(u,X)`$ with $`u`$ continuous, $`u(s)\in\mathfrak p`$, $`\|u(s)\|\le1`$, $`X(0)=1`$ and

```math
\dot X(s)=X(s)\bigl(A+u(s)\bigr)\qquad(s\in[0,T]).
```

$`\mathcal R_A(T)`$ is the set of end points $`X(T)`$, $`\mathcal R_U(T)=\mathcal R_0(T)`$ is the reachable set without drift, and the minimum time $`T^*(X_f)`$ is the least $`T\ge0`$ with $`X_f\in\mathcal R_A(T)`$. For $`A_{\mathfrak p}\ne0`$ put $`V_\star=A+A_{\mathfrak p}/\|A_{\mathfrak p}\|`$ and $`\rho=\|V_\star\|`$.

**Theorem 1.** Let $`A\in\mathfrak{su}(2)`$ with $`A_{\mathfrak p}\ne0`$ and $`0\le t\le\pi/\rho`$. Then $`T^*(e^{tV_\star})=t`$: the point $`e^{tV_\star}`$ belongs to $`\mathcal R_A(t)`$ and to no $`\mathcal R_A(T)`$ with $`0\le T\lt t`$.

**Theorem 2.** Let $`A=(8/\sqrt{11})\,i+j`$ and $`t=\pi/\rho`$. Then $`e^{tV_\star}=-1`$, $`T^*(-1)=t`$, and for every $`Y\in\mathcal R_U(t)`$

```math
Y\,e^{tA}\ne-1\qquad\text{and}\qquad e^{tA}\,Y\ne-1 .
```

So, for this drift with $`A_{\mathfrak k}\ne0`$ and $`A_{\mathfrak p}\ne0`$, the point reached in minimum time lies outside $`\mathcal R_U(t)\,e^{tA}\cup e^{tA}\mathcal R_U(t)`$ at the minimum time itself: the moving-target description of the drift-in-$`\mathfrak k`$ case does not carry over. The hypothesis $`A_{\mathfrak p}\ne0`$ is needed in Theorem 1: for $`A=0`$ the point $`1`$ is reachable at time $`0`$.

## How the proof works

- **Speed bound.** $`\rho^2=\|A_{\mathfrak k}\|^2+(\|A_{\mathfrak p}\|+1)^2`$, and $`\|A+u\|\le\rho`$ for every $`u\in\mathfrak p`$ with $`\|u\|\le1`$, by the Cauchy–Schwarz inequality; the constant control $`u=A_{\mathfrak p}/\|A_{\mathfrak p}\|`$ attains it.
- **Angles grow at most at the speed.** A trajectory stays on the unit sphere, because $`A+u`$ is imaginary, and its speed is $`\|A+u\|\le\rho`$. A comparison of right Dini derivatives, with the chord estimates $`\|x-y\|=2\sin(\angle(x,y)/2)`$ and $`\angle-\angle^3/24\le\|x-y\|`$, gives $`\angle(X(s_1),X(s_2))\le\rho(s_2-s_1)`$.
- **Theorem 1.** The constant control gives $`X(s)=e^{sV_\star}`$, so $`e^{tV_\star}\in\mathcal R_A(t)`$. Since $`\mathop{\mathrm{Re}}\nolimits e^{tV}=\cos(t\|V\|)`$, the angle from $`1`$ to $`e^{tV_\star}`$ is $`t\rho`$ when $`t\rho\le\pi`$; any trajectory reaching it at time $`T`$ has $`t\rho\le\rho T`$.
- **Two coordinates without drift.** Write $`Y=z+wj`$, $`\theta(Y)=\arccos|z|`$ and $`\psi(Y)=y_1/|z|`$. Along a driftless trajectory $`\theta(Y(s))\le\min\{s,\theta_f+T-s\}`$, and the derivative of $`\psi`$ is at most $`\tan m`$ in absolute value where $`\theta\le m\lt\pi/2`$. Integrating the two comparisons gives, for $`\theta(Y(T))\le\theta_f\le T`$ and $`M=(T+\theta_f)/2\lt\pi/2`$,

  ```math
  |\psi(Y(T))|\le\log\cos\theta_f-2\log\cos M .
  ```
- **Theorem 2.** For $`A=(8/\sqrt{11})\,i+j`$: $`\rho^2=108/11`$, $`\|A\|^2=75/11`$, $`6\|A\|=5\rho`$ and $`1\le t\le1.004`$. Each of the two equations forces $`Y=-e^{-tA}=:Y_\star`$, and $`t\|A\|=5\pi/6`$ gives $`|z|^2=3/4+16/75=289/300`$, $`\psi(Y_\star)=8/17`$ and $`\theta(Y_\star)\le1/5`$. With $`M=(t+1/5)/2\le0.602`$, $`\cos^2M\ge0.67`$ and $`\log x\le x-1`$, the right side of the bound is at most $`0.9800834/0.67-1\lt8/17`$, so $`Y_\star\notin\mathcal R_U(t)`$.

In numbers (our substitution into these formulas): $`\rho=\sqrt{108/11}\approx3.1334`$, $`t=\pi/\rho\approx1.0026`$, $`\theta(Y_\star)=\arccos(17/\sqrt{300})\approx0.1927`$, while a driftless trajectory ending at that $`\theta`$ has $`|\psi|\le0.362`$, below $`\psi(Y_\star)=8/17\approx0.4706`$.

## Formal verification

Lean proves Theorems 1 and 2, the corollary that combines them, the proposition on the hypothesis $`A_{\mathfrak p}\ne0`$ and all lemmas, for the quaternion system, the reachable sets with continuous controls and the minimum time defined above; the main statement contains Theorem 1 for every drift with $`A_{\mathfrak p}\ne0`$ and the existence of a drift as in Theorem 2, whose explicit form is a separate theorem. The remarks on the sources, the matrix reading of the quaternions and the comparison with essentially bounded controls and with the Zermelo problem are not part of the Lean project.

[Main theorem: the minimum time on the ray and a drift where the moving target fails](lean/DriftMinTime/Main.lean#L14 "DriftMinTime.main") · [Minimum time t on the ray of V⋆](lean/DriftMinTime/Ray.lean#L93 "DriftMinTime.rayMinimumTime") · [The drift (8/√11) i + j](lean/DriftMinTime/Extras.lean#L34 "DriftMinTime.movingTarget_qA") · [The bound for ψ without drift](lean/DriftMinTime/Moving.lean#L232 "DriftMinTime.abs_psi_end_le")

[Guide](GUIDE.pdf) · [Research note](drift-p-minimum-time.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `DriftMinTime`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
