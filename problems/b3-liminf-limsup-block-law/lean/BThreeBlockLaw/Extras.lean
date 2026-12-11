import BThreeBlockLaw.Main

set_option autoImplicit false

namespace BThreeBlockLaw

open Filter Topology

/-! ### Two readings used in the note

Statements around `Statement` that leave it and its fingerprint unchanged: the block law is empty
at `l = 0`, the
set in which Theorem 1 places `l`, and Helm's theorem in its asymptotic form. -/

/-- At `l = 0` the inequality of `Statement` holds for every set of natural numbers: the law
constrains only sets with `l > 0`. -/
theorem law_of_lowerLimit_eq_zero (A : Set ℕ) (h : lowerLimit A = 0) (I : ℕ) :
    lowerLimit A ^ 3 * blockSum (upperLimit A / lowerLimit A) I ≤ 6 := by
  rw [h]
  norm_num

/-- Theorem 1 with the bound on the normalised count: the lower limit of an infinite `B₃` set
lies in `Λ(L) = {x ∈ [0, L] : x = 0 ∨ ∀ I, x ^ 3 S_I(L / x) ≤ 6}` with `L` the upper limit. -/
theorem lowerLimit_mem {A : Set ℕ} (hA : IsBThree A) (hinf : A.Infinite) :
    0 ≤ lowerLimit A ∧ lowerLimit A ≤ upperLimit A ∧ (lowerLimit A = 0 ∨
      ∀ I : ℕ, lowerLimit A ^ 3 * blockSum (upperLimit A / lowerLimit A) I ≤ 6) :=
  ⟨lowerLimit_nonneg hA, lowerLimit_le_upperLimit hA, Or.inr (main A hA hinf)⟩

/-- Helm's theorem (1996) in its asymptotic form, a Lean formalization of a published theorem
credited to Helm: no infinite `B₃` set has `|A ∩ [1, N]| / N ^ (1/3) → α` with `α > 0`. From
`helm`, since a limit `α` is both the lower and the upper limit. -/
theorem not_tendsto_ratio {A : Set ℕ} (hA : IsBThree A) (hinf : A.Infinite) {α : ℝ}
    (hα : 0 < α) : ¬ Tendsto (ratio A) atTop (𝓝 α) := by
  intro h
  have hl : lowerLimit A = α := h.liminf_eq
  have hL : upperLimit A = α := h.limsup_eq
  rcases helm A hA hinf with h0 | hlt
  · linarith
  · rw [hl, hL] at hlt
    exact lt_irrefl _ hlt

end BThreeBlockLaw
