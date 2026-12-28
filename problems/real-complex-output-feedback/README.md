# Real and complex static output feedback

For each $`n\ge1`$, there exists a real plant with $`n`$ states, one input and one output that is stabilized by a complex static output feedback gain and by no real gain if and only if $`n\ge3`$. The threshold is unchanged if the plant must be controllable and observable or if the numbers of inputs and outputs are any prescribed positive integers. The problem comes from a list of open problems drawn from the research literature; the question of which state dimensions admit such plants was not found in the sources we read, and the formulation is ours. Real and complex gains are compared in the theory of pole placement, for example by Rosenthal and Sottile. [Related setting: real and complex output feedback](https://arxiv.org/abs/math/9702218)

## Result

Consider the plant $`\dot x=Ax+Bu`$, $`y=Cx`$ with real $`A\in\mathbb R^{n\times n}`$, $`B\in\mathbb R^{n\times1}`$, $`C\in\mathbb R^{1\times n}`$, and the static output feedback $`u=ky`$. A gain $`k`$, real or complex, stabilizes the plant if every eigenvalue of $`A+kBC`$ has negative real part. With $`a(s)=\det(sI-A)`$ and $`b(s)=-C\mathop{\mathrm{adj}}\nolimits (sI-A)B`$, the closed-loop characteristic polynomial is $`a(s)+k\,b(s)`$.

**Theorem 1.** For $`n\ge1`$ the following are equivalent: (i) some real plant with one input, one output and $`n`$ states is stabilized by a complex gain and by no real gain; (ii) some controllable and observable such plant is; (iii) $`n\ge3`$.

**Theorem 3.** For all $`n,m,p\ge1`$, some real plant with $`m`$ inputs, $`p`$ outputs and $`n`$ states is stabilized by a complex gain matrix and by no real one if and only if $`n\ge3`$; the same holds for controllable and observable plants.

A complex gain has a real reading: $`k=\xi+i\eta`$ stabilizes the plant exactly when the coupled real feedback $`u_1=\xi y_1-\eta y_2`$, $`u_2=\eta y_1+\xi y_2`$ stabilizes two copies of it. The plants for $`n\ge3`$ are not stabilized by real dynamic compensators with a stable state matrix either.

## How the proof works

- **One state.** The real part of $`A+kBC`$ is $`A+(\mathop{\mathrm{Re}}\nolimits k)BC`$, so $`\mathop{\mathrm{Re}}\nolimits k`$ stabilizes whenever $`k`$ does.
- **Two states.** For a Hurwitz complex $`2\times2`$ matrix with trace $`T`$ and determinant $`D`$, $`\mathop{\mathrm{Re}}\nolimits T\lt 0`$ and $`(\mathop{\mathrm{Re}}\nolimits T)^2\mathop{\mathrm{Re}}\nolimits D+\mathop{\mathrm{Re}}\nolimits T\mathop{\mathrm{Im}}\nolimits T\mathop{\mathrm{Im}}\nolimits D-(\mathop{\mathrm{Im}}\nolimits D)^2\gt 0`$. The left side equals $`\mathop{\mathrm{Re}}\nolimits u\mathop{\mathrm{Re}}\nolimits v\bigl((\mathop{\mathrm{Re}}\nolimits u+\mathop{\mathrm{Re}}\nolimits v)^2+(\mathop{\mathrm{Im}}\nolimits u-\mathop{\mathrm{Im}}\nolimits v)^2\bigr)`$ for the eigenvalues $`u,v`$. Trace and determinant of $`A+kBC`$ are affine in $`k`$ with real coefficients $`t+k\tau`$ and $`d+k\delta`$. If $`\tau\delta\ge0`$, the real part of the gain stabilizes. If $`\tau\delta\lt 0`$, a large real gain of the sign of $`\delta`$ does.
- **Three or more states.** Let $`w=e^{i\pi/n}`$, so $`w^n=-1`$ and $`\mathop{\mathrm{Re}}\nolimits w=\cos(\pi/n)\gt 0`$ exactly when $`n\ge3`$. Define real $`a,b`$ by $`(s+w)^n=a(s)+i\,b(s)`$, and take the companion realization. Then the gain $`i`$ gives the characteristic polynomial $`(s+w)^n`$, with all eigenvalues $`-w`$ in the open left half-plane. For real $`k`$, $`a+kb`$ is real, monic and equals $`-1`$ at $`0`$, so it has a positive root.
- **Minimality.** The eigenvector tests give controllability at once, and observability because $`a(z)=b(z)=0`$ would make both $`-w`$ and $`-\bar w`$ equal to $`z`$.
- **Several inputs and outputs.** For $`n\ge3`$, zero columns and rows pad the plant. For $`n=2`$ the two-state argument extends: a complex gain matrix $`K_1+iK_2`$ with $`\det(BK_2C)\ne0`$ is replaced by a real gain giving the closed loop $`-I`$.

For $`n=3`$, $`w=(1+i\sqrt3)/2`$, $`a(s)=s^3+\tfrac32s^2-\tfrac32s-1`$ and $`b(s)=\tfrac{3\sqrt3}{2}(s^2+s)`$. The gain $`i`$ puts all three closed-loop eigenvalues at $`-(1+i\sqrt3)/2`$, while every real gain leaves a positive root of $`a+kb`$, which equals $`-1`$ at $`s=0`$.

## Formal verification

Lean proves Theorems 1 and 3 and the lemma on $`2\times2`$ Hurwitz matrices. It also proves the closed-loop polynomial and $`\deg b\le n-1`$ for every single-input single-output plant, and the construction with its spectrum. The remarks on the coupled copies, on the plants for $`n=3`$ and $`n=2`$, and on dynamic compensators are proved too. Only the remarks on the literature are outside Lean. The note observes that, for the plants above, the remark on dynamic compensators and the failure of real gains are special cases of the parity interlacing property, a necessary condition for stabilization by a stable real compensator (Faruqi and Chatterjee, Definition 1); the conditions of Youla, Bongiorno and Lu are cited, not read, as cited by Faruqi and Chatterjee. The complexity question of Blondel and Tsitsiklis and its recent NP-hardness proofs concern real gains and are not touched.

[State dimensions with a complex-only stabilizable plant](lean/OutputFeedbackGap/Main.lean#L187 "OutputFeedbackGap.main") · [Several inputs and outputs](lean/OutputFeedbackGap/Several.lean#L200 "OutputFeedbackGap.hasGapOf_iff") · [The two-by-two Hurwitz inequality](lean/OutputFeedbackGap/Small.lean#L21 "OutputFeedbackGap.IsHurwitz.two") · [The plant for three states](lean/OutputFeedbackGap/Extras.lean#L324 "OutputFeedbackGap.plant_three")

[Guide](GUIDE.pdf) · [Research note](real-complex-output-feedback.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `OutputFeedbackGap`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
