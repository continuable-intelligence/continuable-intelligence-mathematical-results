import Mathlib
import LiebThirringSum.PartnerLevels

set_option autoImplicit false

/-!
# A trial function from a bound state

Let `V` be continuous and vanish on `|x| ≥ R`, and let `ψ` be a bound state of `-d² - V` at the
level `-μ²`. On `[-L, L]` put `u = ψ - ℓ`, where `ℓ` is the affine function through
`(-L, ψ(-L))` and `(L, ψ(L))`. Then `u(±L) = 0`, and with `s = ℓ'`

`∫ (u'² - V u²) = -μ (ψ(L)² + ψ(-L)²) - 2 L s² - μ² ∫ ψ² + ∫ V (2 ψ ℓ - ℓ²)`.

The tails `ψ(R + t) = ψ(R) e^{-μ t}` make `|ℓ| ≤ m = max |ψ(±L)|` small, and the last integral
is at most `m ∫_{-R}^{R} |V| (2 |ψ| + 1)`, so one explicit `L` gives a negative form.

* `tail_right_eq`, `tail_left_eq`: `ψ(x) e^{μ(x - R)} = ψ(R)` on `[R, ∞)`, and the mirror;
* `abs_tail_right_le`, `abs_tail_left_le`: `|ψ(x)| (μ (x - R) + 1) ≤ |ψ(R)|`, and the mirror;
* `integral_eq_of_vanish`: the integral over `[-L, L]` of a function vanishing on `|x| ≥ R`;
* `abs_affine_le`: the affine interpolant is bounded by its end values;
* `mul_sub_sq_le`: the pointwise bound of the error term;
* `form_affine_identity`: the form of `ψ - ℓ` for any affine `ℓ`;
* `exists_negative_form_of_isBoundState`: the trial function with a negative form.
-/

open MeasureTheory Set

namespace LiebThirringSum

/-- On the right tail `ψ' = -μ ψ`: `ψ(x) e^{μ(x - R)} = ψ(R)` for `x ≥ R`. -/
theorem tail_right_eq {ψ dψ : ℝ → ℝ} {μ R : ℝ} (h1 : ∀ x, HasDerivAt ψ (dψ x) x)
    (hr : ∀ x, R ≤ x → dψ x = -(μ * ψ x)) (x : ℝ) (hx : R ≤ x) :
    ψ x * Real.exp (μ * (x - R)) = ψ R := by
  set g : ℝ → ℝ := fun y => ψ y * Real.exp (μ * (y - R)) with hg
  have hgd : ∀ y, HasDerivAt g
      (dψ y * Real.exp (μ * (y - R)) + ψ y * (Real.exp (μ * (y - R)) * μ)) y := by
    intro y
    have he : HasDerivAt (fun y => Real.exp (μ * (y - R))) (Real.exp (μ * (y - R)) * μ) y := by
      have := (((hasDerivAt_id y).sub_const R).const_mul μ).exp
      simpa using this
    exact (h1 y).mul he
  have hc : ∀ y ∈ Icc R x, g y = g R := by
    apply constant_of_has_deriv_right_zero
    · exact fun y _ => (hgd y).continuousAt.continuousWithinAt
    · intro y hy
      have h := (hgd y).hasDerivWithinAt (s := Ici y)
      rw [hr y hy.1] at h
      convert h using 1
      ring
  have h2 := hc x ⟨hx, le_rfl⟩
  simpa [hg] using h2

/-- On the left tail `ψ' = μ ψ`: `ψ(x) e^{μ(-R - x)} = ψ(-R)` for `x ≤ -R`. -/
theorem tail_left_eq {ψ dψ : ℝ → ℝ} {μ R : ℝ} (h1 : ∀ x, HasDerivAt ψ (dψ x) x)
    (hl : ∀ x, x ≤ -R → dψ x = μ * ψ x) (x : ℝ) (hx : x ≤ -R) :
    ψ x * Real.exp (μ * (-R - x)) = ψ (-R) := by
  set g : ℝ → ℝ := fun y => ψ y * Real.exp (μ * (-R - y)) with hg
  have hgd : ∀ y, HasDerivAt g
      (dψ y * Real.exp (μ * (-R - y)) + ψ y * (Real.exp (μ * (-R - y)) * -μ)) y := by
    intro y
    have he : HasDerivAt (fun y => Real.exp (μ * (-R - y)))
        (Real.exp (μ * (-R - y)) * -μ) y := by
      have := (((hasDerivAt_id y).const_sub (-R)).const_mul μ).exp
      simpa using this
    exact (h1 y).mul he
  have hc : ∀ y ∈ Icc x (-R), g y = g x := by
    apply constant_of_has_deriv_right_zero
    · exact fun y _ => (hgd y).continuousAt.continuousWithinAt
    · intro y hy
      have h := (hgd y).hasDerivWithinAt (s := Ici y)
      rw [hl y hy.2.le] at h
      convert h using 1
      ring
  have h2 := hc (-R) ⟨hx, le_rfl⟩
  simp only [hg, sub_self, mul_zero, Real.exp_zero, mul_one] at h2
  exact h2.symm

/-- The right tail decays at least like `1 / (μ (x - R) + 1)`. -/
theorem abs_tail_right_le {ψ dψ : ℝ → ℝ} {μ R : ℝ} (h1 : ∀ x, HasDerivAt ψ (dψ x) x)
    (hr : ∀ x, R ≤ x → dψ x = -(μ * ψ x)) (x : ℝ) (hx : R ≤ x) :
    |ψ x| * (μ * (x - R) + 1) ≤ |ψ R| := by
  have e := tail_right_eq h1 hr x hx
  calc |ψ x| * (μ * (x - R) + 1) ≤ |ψ x| * Real.exp (μ * (x - R)) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (abs_nonneg _)
    _ = |ψ R| := by rw [← e, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- The left tail decays at least like `1 / (μ (-R - x) + 1)`. -/
theorem abs_tail_left_le {ψ dψ : ℝ → ℝ} {μ R : ℝ} (h1 : ∀ x, HasDerivAt ψ (dψ x) x)
    (hl : ∀ x, x ≤ -R → dψ x = μ * ψ x) (x : ℝ) (hx : x ≤ -R) :
    |ψ x| * (μ * (-R - x) + 1) ≤ |ψ (-R)| := by
  have e := tail_left_eq h1 hl x hx
  calc |ψ x| * (μ * (-R - x) + 1) ≤ |ψ x| * Real.exp (μ * (-R - x)) :=
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (abs_nonneg _)
    _ = |ψ (-R)| := by rw [← e, abs_mul, abs_of_pos (Real.exp_pos _)]

/-- A continuous function vanishing on `|x| ≥ R` has the same integral over `[-L, L]` and over
`[-R, R]` for `0 ≤ R ≤ L`. -/
theorem integral_eq_of_vanish {f : ℝ → ℝ} {R L : ℝ} (hf : Continuous f) (hR : 0 ≤ R)
    (hRL : R ≤ L) (h0 : ∀ x, R ≤ |x| → f x = 0) :
    ∫ x in (-L)..L, f x = ∫ x in (-R)..R, f x := by
  have hi : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have hl : ∫ x in (-L)..(-R), f x = ∫ x in (-L)..(-R), (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact h0 x (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
  have hr : ∫ x in R..L, f x = ∫ x in R..L, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hRL] at hx
    exact h0 x (by rw [abs_of_nonneg (by linarith [hx.1])]; exact hx.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-L) (-R)) (hi (-R) L),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-R) R) (hi R L), hl, hr]
  simp

/-- The affine function through `(-L, a)` and `(L, b)` is bounded on `[-L, L]` by
`max |a| |b|`. -/
theorem abs_affine_le {a b L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc (-L) L) :
    |(a + b) / 2 + (b - a) / (2 * L) * x| ≤ max |a| |b| := by
  have hL' : L ≠ 0 := hL.ne'
  have e : (a + b) / 2 + (b - a) / (2 * L) * x =
      (L - x) / (2 * L) * a + (L + x) / (2 * L) * b := by
    field_simp
    ring
  have h1 : 0 ≤ (L - x) / (2 * L) := div_nonneg (by linarith [hx.2]) (by linarith)
  have h2 : 0 ≤ (L + x) / (2 * L) := div_nonneg (by linarith [hx.1]) (by linarith)
  have hs : (L - x) / (2 * L) + (L + x) / (2 * L) = 1 := by
    field_simp
    ring
  rw [e]
  calc |(L - x) / (2 * L) * a + (L + x) / (2 * L) * b|
      ≤ |(L - x) / (2 * L) * a| + |(L + x) / (2 * L) * b| := abs_add_le _ _
    _ = (L - x) / (2 * L) * |a| + (L + x) / (2 * L) * |b| := by
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
    _ ≤ (L - x) / (2 * L) * max |a| |b| + (L + x) / (2 * L) * max |a| |b| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) h2)
    _ = max |a| |b| := by rw [← add_mul, hs, one_mul]

/-- The pointwise bound of the error term: for `|l| ≤ m ≤ 1`,
`v (2 p l - l²) ≤ m |v| (2 |p| + 1)`. -/
theorem mul_sub_sq_le {v p l m : ℝ} (hl : |l| ≤ m) (hm1 : m ≤ 1) :
    v * (2 * p * l - l ^ 2) ≤ m * (|v| * (2 * |p| + 1)) := by
  have hm0 : 0 ≤ m := le_trans (abs_nonneg _) hl
  have hpl : |p * l| = |p| * |l| := abs_mul p l
  have h1 : -|p * l| ≤ p * l := neg_abs_le _
  have h2 : p * l ≤ |p * l| := le_abs_self _
  have hl2 : l ^ 2 = |l| ^ 2 := (sq_abs l).symm
  have a1 : |p| * |l| ≤ |p| * m := mul_le_mul_of_nonneg_left hl (abs_nonneg p)
  have b1 : |l| * |l| ≤ |l| * m := mul_le_mul_of_nonneg_left hl (abs_nonneg l)
  have b2 : |l| * m ≤ m * m := mul_le_mul_of_nonneg_right hl hm0
  have b3 : m * m ≤ m * 1 := mul_le_mul_of_nonneg_left hm1 hm0
  have a2 : |l| ^ 2 ≤ m := by nlinarith
  have hw : |2 * p * l - l ^ 2| ≤ m * (2 * |p| + 1) := by
    rw [abs_le]
    constructor <;> nlinarith [abs_nonneg l, sq_nonneg l, abs_nonneg p]
  calc v * (2 * p * l - l ^ 2) ≤ |v * (2 * p * l - l ^ 2)| := le_abs_self _
    _ = |v| * |2 * p * l - l ^ 2| := abs_mul _ _
    _ ≤ |v| * (m * (2 * |p| + 1)) := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
    _ = m * (|v| * (2 * |p| + 1)) := by ring

/-- The form of `ψ - (c + s x)` on `[a, b]` for a solution of `ψ'' = (μ² - V) ψ`:
`∫ ((ψ' - s)² - V (ψ - ℓ)²) = [ψ ψ' - 2 s ψ + s² x]_a^b - μ² ∫ ψ² + ∫ V (2 ψ ℓ - ℓ²)`. -/
theorem form_affine_identity {V ψ dψ : ℝ → ℝ} {μ : ℝ} (hV : Continuous V)
    (h1 : ∀ x, HasDerivAt ψ (dψ x) x) (h2 : ∀ x, HasDerivAt dψ ((μ ^ 2 - V x) * ψ x) x)
    (a b c s : ℝ) :
    ∫ x in a..b, ((dψ x - s) ^ 2 - V x * (ψ x - (c + s * x)) ^ 2) =
      (ψ b * dψ b - 2 * s * ψ b + s ^ 2 * b) - (ψ a * dψ a - 2 * s * ψ a + s ^ 2 * a) -
        μ ^ 2 * (∫ x in a..b, ψ x ^ 2) +
          ∫ x in a..b, V x * (2 * ψ x * (c + s * x) - (c + s * x) ^ 2) := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hdc : Continuous dψ := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  have hG : ∀ x ∈ uIcc a b, HasDerivAt (fun y => ψ y * dψ y - 2 * s * ψ y + s ^ 2 * y)
      (dψ x ^ 2 - V x * ψ x ^ 2 + μ ^ 2 * ψ x ^ 2 - 2 * s * dψ x + s ^ 2) x := by
    intro x _
    exact ((((h1 x).mul (h2 x)).sub ((h1 x).const_mul (2 * s))).add
      ((hasDerivAt_id' x).const_mul (s ^ 2))).congr_deriv (by ring)
  have hc1 : Continuous fun x =>
      dψ x ^ 2 - V x * ψ x ^ 2 + μ ^ 2 * ψ x ^ 2 - 2 * s * dψ x + s ^ 2 := by fun_prop
  have hc2 : Continuous fun x => μ ^ 2 * ψ x ^ 2 := by fun_prop
  have hc3 : Continuous fun x => V x * (2 * ψ x * (c + s * x) - (c + s * x) ^ 2) := by fun_prop
  have hibp : ∫ x in a..b, (dψ x ^ 2 - V x * ψ x ^ 2 + μ ^ 2 * ψ x ^ 2 - 2 * s * dψ x + s ^ 2) =
      (ψ b * dψ b - 2 * s * ψ b + s ^ 2 * b) - (ψ a * dψ a - 2 * s * ψ a + s ^ 2 * a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hc1.intervalIntegrable a b)
  have hsub : ∫ x in a..b, ((dψ x ^ 2 - V x * ψ x ^ 2 + μ ^ 2 * ψ x ^ 2 - 2 * s * dψ x + s ^ 2) -
      μ ^ 2 * ψ x ^ 2) = (∫ x in a..b, (dψ x ^ 2 - V x * ψ x ^ 2 + μ ^ 2 * ψ x ^ 2 -
        2 * s * dψ x + s ^ 2)) - μ ^ 2 * ∫ x in a..b, ψ x ^ 2 := by
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
      intervalIntegral.integral_const_mul]
  have hadd : ∫ x in a..b, (((dψ x ^ 2 - V x * ψ x ^ 2 + μ ^ 2 * ψ x ^ 2 - 2 * s * dψ x + s ^ 2) -
      μ ^ 2 * ψ x ^ 2) + V x * (2 * ψ x * (c + s * x) - (c + s * x) ^ 2)) =
      (∫ x in a..b, ((dψ x ^ 2 - V x * ψ x ^ 2 + μ ^ 2 * ψ x ^ 2 - 2 * s * dψ x + s ^ 2) -
        μ ^ 2 * ψ x ^ 2)) +
        ∫ x in a..b, V x * (2 * ψ x * (c + s * x) - (c + s * x) ^ 2) :=
    intervalIntegral.integral_add ((hc1.sub hc2).intervalIntegrable a b)
      (hc3.intervalIntegrable a b)
  rw [← hibp, ← hsub, ← hadd]
  exact intervalIntegral.integral_congr fun x _ => by ring

/-- A bound state of `-d² - V` gives, on one explicit `[-L, L]` with `L ≥ R`, a function
vanishing at `±L` with negative Dirichlet form `∫ (u'² - V u²) < 0`. -/
theorem exists_negative_form_of_isBoundState {V ψ : ℝ → ℝ} {R μ : ℝ} (hV : Continuous V)
    (hR : 0 < R) (hsupp : ∀ x, R ≤ |x| → V x = 0) (hψ : IsBoundState V R μ ψ) :
    ∃ L, R ≤ L ∧ ∃ u du : ℝ → ℝ, ContinuousOn du (uIcc (-L) L) ∧
      (∀ x ∈ uIcc (-L) L, HasDerivAt u (du x) x) ∧ u (-L) = 0 ∧ u L = 0 ∧
      ∫ x in (-L)..L, (du x ^ 2 - V x * u x ^ 2) < 0 := by
  obtain ⟨hμ, ⟨x0, hx0⟩, dψ, h1, h2, hl, hr⟩ := hψ
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have hdc : Continuous dψ := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  set L0 := R + |x0| with hL0
  have hL0pos : 0 < L0 := by positivity
  set I0 := ∫ x in (-L0)..L0, ψ x ^ 2 with hI0
  have hI0pos : 0 < I0 :=
    intervalIntegral.integral_pos (by linarith) (hψc.pow 2).continuousOn
      (fun x _ => sq_nonneg _)
      ⟨x0, ⟨by linarith [neg_abs_le x0], by linarith [le_abs_self x0]⟩,
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hx0))⟩
  set C := ∫ x in (-R)..R, |V x| * (2 * |ψ x| + 1) with hC
  have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg (by linarith) (fun x _ => by positivity)
  set δ := min 1 (μ ^ 2 * I0 / (C + 1)) with hδ
  have hδpos : 0 < δ := lt_min one_pos (by positivity)
  set A := |ψ R| + |ψ (-R)| with hA
  have hA0 : 0 ≤ A := by positivity
  set L := L0 + A / (μ * δ) with hL
  have hL0L : L0 ≤ L := le_add_of_nonneg_right (by positivity)
  have hRL : R ≤ L := by linarith [abs_nonneg x0]
  have hLpos : 0 < L := by linarith
  have hμLR : μ * (L - R) = μ * |x0| + A / δ := by
    rw [hL, hL0]
    field_simp
    ring
  have hsmall : ∀ y, 0 ≤ y → y * (μ * (L - R) + 1) ≤ A → y < δ := by
    intro y hy0 hy
    by_contra hge
    push Not at hge
    have h3 : δ * (A / δ + 1) ≤ y * (μ * (L - R) + 1) := by
      apply mul_le_mul hge _ (by positivity) hy0
      rw [hμLR]
      nlinarith [abs_nonneg x0]
    have h4 : δ * (A / δ + 1) = A + δ := by
      field_simp
    linarith
  have hLs : |ψ L| < δ := by
    apply hsmall _ (abs_nonneg _)
    exact le_trans (abs_tail_right_le h1 hr L hRL) (le_add_of_nonneg_right (abs_nonneg _))
  have hLs' : |ψ (-L)| < δ := by
    apply hsmall _ (abs_nonneg _)
    have h := abs_tail_left_le h1 hl (-L) (by linarith)
    rw [show -R - -L = L - R by ring] at h
    exact le_trans h (le_add_of_nonneg_left (abs_nonneg _))
  set m := max |ψ (-L)| |ψ L| with hm
  have hmδ : m < δ := max_lt hLs' hLs
  have hm1 : m ≤ 1 := le_trans hmδ.le (min_le_left _ _)
  have hm0 : 0 ≤ m := le_trans (abs_nonneg _) (le_max_left _ _)
  have hmC : m * C < μ ^ 2 * I0 := by
    have h5 : m * (C + 1) < μ ^ 2 * I0 := by
      have h6 : m < μ ^ 2 * I0 / (C + 1) := lt_of_lt_of_le hmδ (min_le_right _ _)
      rwa [lt_div_iff₀ (by linarith)] at h6
    nlinarith
  set c := (ψ (-L) + ψ L) / 2 with hc
  set s := (ψ L - ψ (-L)) / (2 * L) with hs
  have hsL : 2 * L * s = ψ L - ψ (-L) := by
    rw [hs]
    field_simp
  refine ⟨L, hRL, fun x => ψ x - (c + s * x), fun x => dψ x - s,
    (hdc.sub continuous_const).continuousOn, fun x _ => ?_, ?_, ?_, ?_⟩
  · exact ((h1 x).sub (((hasDerivAt_id' x).const_mul s).const_add c)).congr_deriv (by ring)
  · simp only [hc, hs]
    field_simp
    ring
  · simp only [hc, hs]
    field_simp
    ring
  beta_reduce
  rw [form_affine_identity hV h1 h2 (-L) L c s, hr L hRL, hl (-L) (by linarith)]
  have hbd : (ψ L * -(μ * ψ L) - 2 * s * ψ L + s ^ 2 * L) -
      (ψ (-L) * (μ * ψ (-L)) - 2 * s * ψ (-L) + s ^ 2 * -L) =
      -(μ * (ψ L ^ 2 + ψ (-L) ^ 2)) - 2 * L * s ^ 2 := by
    linear_combination (2 * s) * hsL
  have hbd0 : -(μ * (ψ L ^ 2 + ψ (-L) ^ 2)) - 2 * L * s ^ 2 ≤ 0 := by
    have : 0 ≤ μ * (ψ L ^ 2 + ψ (-L) ^ 2) := by positivity
    have : 0 ≤ 2 * L * s ^ 2 := by positivity
    linarith
  have hmass : I0 ≤ ∫ x in (-L)..L, ψ x ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hL0L
      (Filter.Eventually.of_forall fun x => sq_nonneg _) ((hψc.pow 2).intervalIntegrable _ _)
  have hEc : Continuous fun x => V x * (2 * ψ x * (c + s * x) - (c + s * x) ^ 2) := by
    fun_prop
  have hE : ∫ x in (-L)..L, V x * (2 * ψ x * (c + s * x) - (c + s * x) ^ 2) ≤ m * C := by
    rw [integral_eq_of_vanish hEc hR.le hRL (fun x hx => by rw [hsupp x hx, zero_mul]), hC,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (by linarith) (hEc.intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x => m * (|V x| * (2 * |ψ x| + 1))).intervalIntegrable _ _)
    intro x hx
    have hxL : x ∈ Icc (-L) L := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact mul_sub_sq_le (abs_affine_le hLpos hxL) hm1
  have hμ2 : 0 < μ ^ 2 := by positivity
  nlinarith [hbd, hbd0, hmass, hE, hmC]

end LiebThirringSum
