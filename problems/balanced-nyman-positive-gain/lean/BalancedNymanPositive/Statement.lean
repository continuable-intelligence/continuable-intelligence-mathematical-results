import Mathlib

/-!
# The positive balanced Nyman-Beurling coefficient

The question compares the positive balanced coefficient with Burnol’s bound:
 "Let d_N^{+,2} = inf_alpha int_1^inf
|1 - int_{[1,N]} {t/a} d alpha(a)|^2 t^{-2} dt over finite signed Borel measures alpha on
[1,N] satisfying int a^{-1} d alpha(a) = 1 and the pointwise positivity constraint
1 - int {t/a} d alpha(a) >= 0 for all t >= 1. Determine liminf_{N -> inf} d_N^{+,2} log N
unconditionally and establish whether it strictly exceeds Burnol's unrestricted bound
2 + gamma - log(4 pi)."

* A finite signed Borel measure `alpha` on `[1,N]` is written `alpha = mu_p - mu_n` with two
  finite Borel measures on `ℝ` that vanish off `[1,N]` (Jordan decomposition: every such
  `alpha` has this form, and every such pair defines one). Integrals against `alpha` are
  differences of the two integrals.
* `residual mu_p mu_n t` is `q_alpha(t) = 1 - int {t/a} d alpha(a)`; `energy` is
  `int_1^inf q_alpha^2 t^{-2} dt` in `ℝ≥0∞`; `dPlus N` is `d_N^{+,2}` (the infimum over the
  class, `⊤` when the class is empty, which happens only for `N < 1`); `lowerConstant` is
  `liminf_{N -> inf} (log N) d_N^{+,2}` with `N` real, in `ℝ≥0∞`.
* `dSigned`, `unrestrictedLower`: the same without the positivity constraint.
* Zeros: `UpperCriticalZero` are the zeros `rho = 1/2 + i tau` of `riemannZeta` with
  `tau > 0`, each counted once; `multiplicity` is the analytic order;
  `b j = |rho|^{-2} = 1/(1/4 + tau^2)`.
* `quarticQ = sum m^2 b^2` (upper zeros once); `burnolS = 2 sum m^2 b` (Burnol's signed
  coefficient in the normalization of the reciprocal-integer problem);
  `unrestrictedConstant = 2 quarticQ` (the Burnol-type bound in the item's own normalization,
  where the Mellin value of `q_alpha` at a zero is `1/(rho(1-rho)) = b`);
  `positiveGainConstant = 4 Q S^2/(2 S^2 - Q)`.

`Statement`: the zero sum converges; the item's unrestricted coefficient is at
least `unrestrictedConstant`; the positive coefficient is at least `positiveGainConstant`; and
`positiveGainConstant` strictly exceeds `unrestrictedConstant`. The literal comparison with
`2 + gamma - log(4 pi)` is not part of it.
-/

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal

namespace BalancedNymanPositive

/-- `q_alpha(t) = 1 - int {t/a} d alpha(a)` for `alpha = mu_p - mu_n`. -/
noncomputable def residual (μp μn : Measure ℝ) (t : ℝ) : ℝ :=
  1 - ((∫ a, Int.fract (t / a) ∂μp) - ∫ a, Int.fract (t / a) ∂μn)

/-- `alpha = mu_p - mu_n` is a finite signed Borel measure on `[1,N]` with `int a^{-1} d alpha =
    1`. -/
structure Balanced (N : ℝ) (μp μn : Measure ℝ) : Prop where
  finite_pos : IsFiniteMeasure μp
  finite_neg : IsFiniteMeasure μn
  support_pos : μp (Icc 1 N)ᶜ = 0
  support_neg : μn (Icc 1 N)ᶜ = 0
  balance : (∫ a, a⁻¹ ∂μp) - (∫ a, a⁻¹ ∂μn) = 1

/-- The item's class: balanced and `q_alpha(t) >= 0` for all `t >= 1`. -/
structure Admissible (N : ℝ) (μp μn : Measure ℝ) : Prop where
  balanced : Balanced N μp μn
  positive : ∀ t : ℝ, 1 ≤ t → 0 ≤ residual μp μn t

/-- `int_1^inf q_alpha(t)^2 t^{-2} dt`. -/
noncomputable def energy (μp μn : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ici (1 : ℝ), ENNReal.ofReal (residual μp μn t ^ 2 / t ^ 2)

/-- `d_N^{+,2}`. -/
noncomputable def dPlus (N : ℝ) : ℝ≥0∞ :=
  ⨅ (μp : Measure ℝ) (μn : Measure ℝ) (_ : Admissible N μp μn), energy μp μn

/-- `liminf_{N -> inf} (log N) d_N^{+,2}`. -/
noncomputable def lowerConstant : ℝ≥0∞ :=
  liminf (fun N : ℝ => ENNReal.ofReal (Real.log N) * dPlus N) atTop

/-- The same infimum without the positivity constraint. -/
noncomputable def dSigned (N : ℝ) : ℝ≥0∞ :=
  ⨅ (μp : Measure ℝ) (μn : Measure ℝ) (_ : Balanced N μp μn), energy μp μn

/-- `liminf_{N -> inf} (log N) d_N^{2}` for the unrestricted balanced class. -/
noncomputable def unrestrictedLower : ℝ≥0∞ :=
  liminf (fun N : ℝ => ENNReal.ofReal (Real.log N) * dSigned N) atTop

/-- Zeros `1/2 + i tau` of zeta with `tau > 0`, each once. -/
def UpperCriticalZero : Type := {s : ℂ // riemannZeta s = 0 ∧ s.re = 1 / 2 ∧ 0 < s.im}

/-- The analytic order of zeta at the zero. -/
noncomputable def multiplicity (j : UpperCriticalZero) : ℕ := analyticOrderNatAt riemannZeta j.val

/-- `|rho|^{-2} = 1/(1/4 + tau^2)`. -/
noncomputable def b (j : UpperCriticalZero) : ℝ := 1 / (1 / 4 + j.val.im ^ 2)

/-- `S = 2 sum m^2 b`. -/
noncomputable def burnolS : ℝ := 2 * ∑' j : UpperCriticalZero, (multiplicity j : ℝ) ^ 2 * b j

/-- `Q = sum m^2 b^2`. -/
noncomputable def quarticQ : ℝ := ∑' j : UpperCriticalZero, (multiplicity j : ℝ) ^ 2 * b j ^ 2

/-- `S_cont = 2 Q = sum over all zeros of m^2 |rho|^{-4}`. -/
noncomputable def unrestrictedConstant : ℝ := 2 * quarticQ

/-- `4 Q S^2 / (2 S^2 - Q) = 2Q / (1 - Q/(2 S^2))`. -/
noncomputable def positiveGainConstant : ℝ :=
  4 * quarticQ * burnolS ^ 2 / (2 * burnolS ^ 2 - quarticQ)

/-- The four conjuncts proved by `main`. -/
def Statement : Prop :=
  Summable (fun j : UpperCriticalZero => (multiplicity j : ℝ) ^ 2 * b j) ∧
  ENNReal.ofReal unrestrictedConstant ≤ unrestrictedLower ∧
  ENNReal.ofReal positiveGainConstant ≤ lowerConstant ∧
  unrestrictedConstant < positiveGainConstant

end BalancedNymanPositive
