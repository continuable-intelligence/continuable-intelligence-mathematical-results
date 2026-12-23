import TridiscTetrablockParrott.Tridisc.YesSpectral

/-!
# The second gradient coordinate of a normal form on the closed symmetrized tridisc

For a quotient `p / q` with `q` free of zeros on `Γ₃` and `|p / q| < C` there,
the gradient `t = slT (nfP C p q) (nfQ C p q)` of the normal form satisfies
`|t 1| ≤ 5/6 − (3/2) |t 0|²`. The first Schur inequality of the weighted slices through
`π₃(1, 1, 1) = (3, 3, 1)` and `π₃(1, 1, −1) = (1, −1, −1)` (`t_conditions` at `w = 1` and
`w = −1`) reads `|3 t₁ + 9 b| ≤ 1 − 9 |t₀|²` and `|−t₁ + b| ≤ 1 − |t₀|²`, where `b` is the
coefficient of `s₁²`; the identity `12 t₁ = (3 t₁ + 9 b) − 9 (−t₁ + b)` eliminates `b`.
-/

set_option autoImplicit false

namespace TridiscTetrablockParrott.RowThree

/-- The elimination of `b` between the two slices. -/
theorem outer_elim {t0 t1 b : ℂ}
    (h1 : ‖t1 * (1 + 2 * 1) + b * (2 + 1) ^ 2‖ ≤ 1 - ‖t0 * (2 + 1)‖ ^ 2)
    (hm : ‖t1 * (1 + 2 * -1) + b * (2 + -1) ^ 2‖ ≤ 1 - ‖t0 * (2 + -1)‖ ^ 2) :
    ‖t1‖ ≤ 5 / 6 - 3 / 2 * ‖t0‖ ^ 2 := by
  have e1 : t1 * (1 + 2 * 1) + b * (2 + 1) ^ 2 = 3 * t1 + 9 * b := by ring
  have e2 : t1 * (1 + 2 * -1) + b * (2 + -1) ^ 2 = -t1 + b := by ring
  have e3 : ‖t0 * (2 + 1)‖ = 3 * ‖t0‖ := by
    rw [norm_mul, show (2 + 1 : ℂ) = 3 by norm_num, Complex.norm_ofNat, mul_comm]
  have e4 : ‖t0 * (2 + -1)‖ = ‖t0‖ := by
    rw [show (2 + -1 : ℂ) = 1 by norm_num, mul_one]
  rw [e1, e3] at h1
  rw [e2, e4] at hm
  have e : (12 : ℂ) * t1 = (3 * t1 + 9 * b) - 9 * (-t1 + b) := by ring
  have hn : ‖(12 : ℂ) * t1‖ ≤ ‖3 * t1 + 9 * b‖ + ‖(9 : ℂ) * (-t1 + b)‖ := by
    rw [e]
    exact norm_sub_le _ _
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_ofNat] at hn
  nlinarith

/-- **Schwarz estimate at the origin**: `|t 1| ≤ 5/6 − (3/2) |t 0|²` for the gradient of the normal form. -/
theorem outer2 {p q : MvPolynomial (Fin 3) ℂ} {C : ℝ}
    (hq : ∀ z ∈ closedSymmetrizedTridisc, MvPolynomial.eval z q ≠ 0)
    (hC : ∀ z ∈ closedSymmetrizedTridisc,
      ‖MvPolynomial.eval z p / MvPolynomial.eval z q‖ < C) :
    ‖Tridisc.slT (Tridisc.nfP C p q) (Tridisc.nfQ C p q) 1‖ ≤
      5 / 6 - 3 / 2 * ‖Tridisc.slT (Tridisc.nfP C p q) (Tridisc.nfQ C p q) 0‖ ^ 2 := by
  obtain ⟨hcur, -, -⟩ := Tridisc.t_conditions hq hC
  exact outer_elim (hcur 1 (by simp)).1 (hcur (-1) (by simp)).1

end TridiscTetrablockParrott.RowThree
