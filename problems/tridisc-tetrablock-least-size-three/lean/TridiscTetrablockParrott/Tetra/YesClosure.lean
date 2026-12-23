import TridiscTetrablockParrott.Tetra.YesSpectral

/-!
# Inequalities on the closed tetrablock

From the definition: for `x` in the closed tetrablock and `|w| ≤ 1`,
`|x₁ - x₃ w| ≤ |1 - x₂ w|` and `|x₂ - x₃ w| ≤ |1 - x₁ w|` (`[MR]` (2.3); coordinates `0, 1, 2`
in Lean). At `|w| = 1` they give `2 |x₂ - x̄₁ x₃| ≤ 1 + |x₂|² - |x₁|² - |x₃|²` and the symmetric
one, and from these `|x₃| ≤ 1`, `|x₁| + |x₂| ≤ 1 + |x₃|`, `|x₁|² + |x₂|² ≤ 1 + |x₃|²`.
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate

namespace TridiscTetrablockParrott.Tetra

theorem le_of_mem_tetrablock {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖x 0 - x 2 * w‖ ≤ ‖1 - x 1 * w‖ := by
  by_contra h
  push Not at h
  have ha : x 0 - x 2 * w ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  apply hx ((1 - x 1 * w) / (x 0 - x 2 * w)) w ?_ hw
  · rw [show 1 - x 0 * ((1 - x 1 * w) / (x 0 - x 2 * w)) - x 1 * w +
        x 2 * ((1 - x 1 * w) / (x 0 - x 2 * w)) * w =
        (1 - x 1 * w) - (1 - x 1 * w) / (x 0 - x 2 * w) * (x 0 - x 2 * w) by ring,
      div_mul_cancel₀ _ ha, sub_self]
  · rw [norm_div, div_le_one (norm_pos_iff.2 ha)]
    exact h.le

theorem le_of_mem_tetrablock' {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖x 1 - x 2 * w‖ ≤ ‖1 - x 0 * w‖ := by
  by_contra h
  push Not at h
  have ha : x 1 - x 2 * w ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  apply hx w ((1 - x 0 * w) / (x 1 - x 2 * w)) hw ?_
  · rw [show 1 - x 0 * w - x 1 * ((1 - x 0 * w) / (x 1 - x 2 * w)) +
        x 2 * w * ((1 - x 0 * w) / (x 1 - x 2 * w)) =
        (1 - x 0 * w) - (1 - x 0 * w) / (x 1 - x 2 * w) * (x 1 - x 2 * w) by ring,
      div_mul_cancel₀ _ ha, sub_self]
  · rw [norm_div, div_le_one (norm_pos_iff.2 ha)]
    exact h.le

theorem le_of_mem_closure {x : Fin 3 → ℂ} (hx : x ∈ closure tetrablock) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖x 0 - x 2 * w‖ ≤ ‖1 - x 1 * w‖ ∧ ‖x 1 - x 2 * w‖ ≤ ‖1 - x 0 * w‖ := by
  have hc1 : IsClosed {y : Fin 3 → ℂ | ‖y 0 - y 2 * w‖ ≤ ‖1 - y 1 * w‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hc2 : IsClosed {y : Fin 3 → ℂ | ‖y 1 - y 2 * w‖ ≤ ‖1 - y 0 * w‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact ⟨closure_minimal (fun y hy => le_of_mem_tetrablock hy hw) hc1 hx,
    closure_minimal (fun y hy => le_of_mem_tetrablock' hy hw) hc2 hx⟩

theorem norm_le_one_of_mem_closure {x : Fin 3 → ℂ} (hx : x ∈ closure tetrablock) :
    ‖x 0‖ ≤ 1 ∧ ‖x 1‖ ≤ 1 := by
  have hc1 : IsClosed {y : Fin 3 → ℂ | ‖y 0‖ ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
  have hc2 : IsClosed {y : Fin 3 → ℂ | ‖y 1‖ ≤ 1} := isClosed_le (by fun_prop) (by fun_prop)
  exact ⟨closure_minimal (fun y hy => (norm_fst_lt_one hy).le) hc1 hx,
    closure_minimal (fun y hy => (norm_snd_lt_one hy).le) hc2 hx⟩

/-- `|1 - b w|² - |a - c w|² = 1 + |b|² - |a|² - |c|² - 2 Re (w (b - ā c))` for `|w| = 1`. -/
theorem sq_sub_sq_unimodular (a b c w : ℂ) (hw : ‖w‖ = 1) :
    ‖1 - b * w‖ ^ 2 - ‖a - c * w‖ ^ 2 =
      1 + ‖b‖ ^ 2 - ‖a‖ ^ 2 - ‖c‖ ^ 2 - 2 * (w * (b - conj a * c)).re := by
  have hw2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := congrArg (· ^ 2) hw
    simp only [one_pow, Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination (b.re ^ 2 + b.im ^ 2 - c.re ^ 2 - c.im ^ 2) * hw2

/-- `2 |x₂ - x̄₁ x₃| ≤ 1 + |x₂|² - |x₁|² - |x₃|²` on the closed tetrablock. -/
theorem two_mul_norm_le {x : Fin 3 → ℂ} (hx : x ∈ closure tetrablock) :
    2 * ‖x 1 - conj (x 0) * x 2‖ ≤ 1 + ‖x 1‖ ^ 2 - ‖x 0‖ ^ 2 - ‖x 2‖ ^ 2 ∧
      2 * ‖x 0 - conj (x 1) * x 2‖ ≤ 1 + ‖x 0‖ ^ 2 - ‖x 1‖ ^ 2 - ‖x 2‖ ^ 2 := by
  constructor
  · obtain ⟨w, hw, hw'⟩ := exists_rotate (x 1 - conj (x 0) * x 2)
    have h := (le_of_mem_closure hx hw.le).1
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have e := sq_sub_sq_unimodular (x 0) (x 1) (x 2) w hw
    rw [hw', Complex.ofReal_re] at e
    linarith
  · obtain ⟨w, hw, hw'⟩ := exists_rotate (x 0 - conj (x 1) * x 2)
    have h := (le_of_mem_closure hx hw.le).2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    have e := sq_sub_sq_unimodular (x 1) (x 0) (x 2) w hw
    rw [hw', Complex.ofReal_re] at e
    linarith

/-- The scalar consequences used for the bound of `F_ρ`. -/
theorem closure_bounds {x : Fin 3 → ℂ} (hx : x ∈ closure tetrablock) :
    ‖x 0 - conj (x 1) * x 2‖ + ‖x 1 - conj (x 0) * x 2‖ ≤ 1 - ‖x 2‖ ^ 2 ∧
      ‖x 0‖ ≤ 1 ∧ ‖x 1‖ ≤ 1 ∧ ‖x 2‖ ≤ 1 ∧ ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 ≤ 1 + ‖x 2‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := two_mul_norm_le hx
  obtain ⟨hp, hq⟩ := norm_le_one_of_mem_closure hx
  have hsum : ‖x 0 - conj (x 1) * x 2‖ + ‖x 1 - conj (x 0) * x 2‖ ≤ 1 - ‖x 2‖ ^ 2 := by linarith
  have hs : ‖x 2‖ ≤ 1 := by
    have n1 := norm_nonneg (x 0 - conj (x 1) * x 2)
    have n2 := norm_nonneg (x 1 - conj (x 0) * x 2)
    have : ‖x 2‖ ^ 2 ≤ 1 := by linarith
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
  -- `|x₁| - |x₂| |x₃| ≤ |x₁ - x̄₂ x₃|` gives `|x₂| - |x₃| ≤ 1 - |x₁|`
  have hlow : ‖x 0‖ - ‖x 1‖ * ‖x 2‖ ≤ ‖x 0 - conj (x 1) * x 2‖ := by
    have := norm_sub_norm_le (x 0) (conj (x 1) * x 2)
    rwa [norm_mul, Complex.norm_conj] at this
  have hpq : ‖x 0‖ + ‖x 1‖ ≤ 1 + ‖x 2‖ := by
    have hsq : (‖x 1‖ - ‖x 2‖) ^ 2 ≤ (1 - ‖x 0‖) ^ 2 := by nlinarith
    have := (abs_le_of_sq_le_sq' hsq (by linarith)).2
    linarith
  refine ⟨hsum, hp, hq, hs, ?_⟩
  rcases le_or_gt (‖x 0‖ + ‖x 1‖) 1 with h | h
  · nlinarith [norm_nonneg (x 0), norm_nonneg (x 1), norm_nonneg (x 2)]
  · have : (‖x 0‖ + ‖x 1‖ - 1) ^ 2 ≤ ‖x 2‖ ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hq)]

end TridiscTetrablockParrott.Tetra
