# Two frequencies that exclude a Zames–Falb multiplier

We prove, in a precise form stated by us, that the frequency-domain duality inequalities of Zhang, Carrasco and Heath can need two frequencies: explicit stable discrete-time plants with a short finite impulse response admit no Zames–Falb multiplier, and two frequencies certify this while no single frequency does, both for monotone and for odd monotone nonlinearities. The problem comes from a list of open problems drawn from the research literature. Zhang, Carrasco and Heath call the single-frequency condition "the best possible limitation … at a single frequency", and several frequencies improve it numerically in one of their examples. For monotone nonlinearities, rational plants of second order with this property are known from recent work on the heavy-ball method. [Related setting: duality bounds for discrete-time Zames–Falb multipliers](https://arxiv.org/abs/2008.11975)

## Result

Let $`\mathcal M`$ be the set of all $`M(e^{j\omega})=1-\sum_{i\in\mathbb Z}h_ie^{-j\omega i}`$ with real $`h_i\ge0`$, $`h_0=0`$, $`\sum h_i\le1`$, and $`\mathcal M_{\mathrm{odd}}`$ the set of those with real $`h_i`$, $`h_0=0`$, $`\sum|h_i|\le1`$. A multiplier $`M`$ is suitable for the plant $`G`$ if $`\mathop{\mathrm{Re}}\nolimits (M(e^{j\omega})G(e^{j\omega}))\gt 0`$ for all $`\omega\in[0,\pi]`$. For frequencies $`0\lt \omega_1\lt \dots\lt \omega_N\le\pi`$ and weights $`\lambda_r\ge0`$, not all zero, put

```math
c_i=\sum_{r=1}^N\lambda_r\mathop{\mathrm{Re}}\nolimits \bigl(G(e^{j\omega_r})e^{-j\omega_ri}\bigr)\qquad(i\in\mathbb Z).
```

Zhang, Carrasco and Heath prove that there is no suitable $`M\in\mathcal M`$ if $`c_0\le c_i`$ for all $`i`$, and no suitable $`M\in\mathcal M_{\mathrm{odd}}`$ if $`c_0\le-|c_i|`$ for all $`i`$. The frequencies exclude $`\mathcal M`$, respectively $`\mathcal M_{\mathrm{odd}}`$, if such weights exist. For $`N=1`$ these are conditions on the phase of $`G(e^{j\omega_1})`$.

**Theorem 1.** Let $`G(z)=8+2z^{-1}+12z^{-2}+4z^{-3}+7z^{-4}+3z^{-5}`$. There is no suitable $`M\in\mathcal M`$; the frequencies $`\tfrac\pi3,\tfrac{2\pi}3`$ with weights $`1,\tfrac13`$ exclude $`\mathcal M`$; no single frequency in $`(0,\pi]`$ excludes $`\mathcal M`$.

**Theorem 2.** Let $`G(z)=3+5z^{-2}+6z^{-4}+4z^{-6}+2z^{-8}`$. There is no suitable $`M\in\mathcal M_{\mathrm{odd}}`$; the frequencies $`\tfrac\pi4,\tfrac{3\pi}4`$ with equal weights exclude $`\mathcal M_{\mathrm{odd}}`$; no single frequency in $`(0,\pi]`$ excludes $`\mathcal M_{\mathrm{odd}}`$.

The frequency responses of both plants avoid $`(-\infty,0]`$, since a single frequency where $`G`$ is real and nonpositive would already exclude both classes. The lack of a Zames–Falb multiplier does not by itself make the Lur'e system unstable for some nonlinearity.

## How the proof works

- **Soundness.** For a suitable $`M`$, $`0\lt \sum_r\lambda_r\mathop{\mathrm{Re}}\nolimits (M(e^{j\omega_r})G(e^{j\omega_r}))=c_0-\sum_ih_ic_i`$. This is at most $`c_0(1-\sum h_i)\le0`$ in the first case and $`c_0(1-\sum|h_i|)\le0`$ in the second.
- **Two frequencies, first plant.** $`G(e^{j\pi/3})=-3-2\sqrt3j`$ and $`G(e^{2j\pi/3})=3\sqrt3j`$. With $`x=\pi i/3`$ one gets $`c_i=-3\cos x-2\sqrt3\sin x+2\sqrt3\sin x\cos x`$, so $`c_0=-3`$ and $`c_i-c_0=(1-\cos x)(3-2\sqrt3\sin x)\ge0`$.
- **No single frequency, first plant.** A single $`\omega`$ would need both $`\mathop{\mathrm{Re}}\nolimits (G(e^{j\omega})(1-e^{\pm j\omega}))\le0`$. With $`c=\cos\omega`$ these are $`(1-c)`$ times explicit polynomials of degrees $`4`$ and $`5`$ in $`c`$. The first is positive for $`-1\le c\le\tfrac13`$ and the second for $`\tfrac13\le c\lt 1`$, by explicit sums of positive terms.
- **The odd plant.** $`G(e^{j\pi/4})=-1-j`$ and $`G(e^{3j\pi/4})=-1+j`$ give $`c_i^2=4(1+p)(1-p)^2`$ with $`p=\sin2x\in\{0,\pm1\}`$, so $`|c_i|\le2=-c_0`$. For a single frequency, with $`y=\cos2\omega`$ and two explicit polynomials $`R,Q`$, the conditions force $`R\le0`$ and contradict $`R+2|c|(1+|c|)Q\gt 0`$.

For the first plant, $`c_i`$ is periodic in $`i`$ with period $`6`$ and takes the values $`-3,-3,-3,3,6,0`$ for $`i=0,\dots,5`$, so $`c_0=-3`$ is the least value, as the duality bound requires.

## Formal verification

Lean proves both theorems, the proposition (real frequency responses, the multiplier $`M=1`$, the plant $`-1`$, the values at $`\omega=0`$) and both lemmas, with multipliers as summable sequences on $`\mathbb Z`$ and frequency responses as complex functions. The remark of the note is not part of the formal proof. For the class $`\mathcal M`$ two frequencies are already needed for rational plants of second order: Proposition 3.13 of Pasechnyuk-Vilensky and Takáč, in the language of the heavy-ball method, gives such parameters with the frequencies $`4\pi/13,6\pi/13`$, and Fotopoulos, Helcig, Deck and Alsbach give an example with two modes. Theorem 1 is a short example with a finite impulse response. For the class $`\mathcal M_{\mathrm{odd}}`$ a search dated 24 November 2026 found only the numerical improvement in Example 1 of Zhang, Carrasco and Heath. In continuous time two frequencies with a rational ratio give limitations beyond a single one (Heath, Carrasco and Zhang).

Both `main` and `odd_main` state existence of a plant. The proofs give its coefficients and the two weighted frequencies explicitly. In each case the frequency lemma verifies the admissibility of the pair, and the weighted inequality proves exclusion for every integer shift.

[Theorem 1 for the monotone class](lean/ZamesFalbFrequencies/Main.lean#L258 "ZamesFalbFrequencies.main") · [Coefficients of plant A](lean/ZamesFalbFrequencies/Main.lean#L24 "ZamesFalbFrequencies.plantA") · [Frequencies π/3 and 2π/3 with weights 1 and 1/3](lean/ZamesFalbFrequencies/Main.lean#L132 "ZamesFalbFrequencies.twoFreq_A") · [Weighted value at shift zero for A](lean/ZamesFalbFrequencies/Main.lean#L115 "ZamesFalbFrequencies.weighted_A_zero") · [Weighted inequality for A](lean/ZamesFalbFrequencies/Main.lean#L119 "ZamesFalbFrequencies.weighted_A_le") · [No single frequency excludes the class for A](lean/ZamesFalbFrequencies/Main.lean#L184 "ZamesFalbFrequencies.not_single_A") · [Dual bound for monotone multipliers](lean/ZamesFalbFrequencies/Sound.lean#L68 "ZamesFalbFrequencies.not_hasSuitable")

[Theorem 2 for the odd class](lean/ZamesFalbFrequencies/Main.lean#L512 "ZamesFalbFrequencies.odd_main") · [Coefficients of plant B](lean/ZamesFalbFrequencies/Main.lean#L268 "ZamesFalbFrequencies.plantB") · [Frequencies π/4 and 3π/4 with equal weights](lean/ZamesFalbFrequencies/Main.lean#L344 "ZamesFalbFrequencies.twoFreq_B") · [Weighted inequality for B](lean/ZamesFalbFrequencies/Main.lean#L318 "ZamesFalbFrequencies.weighted_B_le") · [No single frequency excludes the odd class for B](lean/ZamesFalbFrequencies/Main.lean#L434 "ZamesFalbFrequencies.not_single_B") · [Dual bound for odd multipliers](lean/ZamesFalbFrequencies/Sound.lean#L82 "ZamesFalbFrequencies.not_hasSuitable_odd")

[Guide](GUIDE.pdf) · [Research note](zames-falb-two-frequencies.pdf) · [Lean project](lean/) · [Formalization notes](lean/README.md)

## Build

The default Lake target is `ZamesFalbFrequencies`. With Git and Elan installed, build it from this problem directory using the pinned Lean 4.33.1 toolchain and dependency manifest.

```sh
cd lean
lake exe cache get
lake build
```
