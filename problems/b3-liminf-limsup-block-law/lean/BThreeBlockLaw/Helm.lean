import BThreeBlockLaw.Bounded

set_option autoImplicit false

namespace BThreeBlockLaw

/-- Helm's theorem (M. Helm, J. Number Theory 58 (1996) 124-129, as cited by Parobek; reproved in
dhhjejjd/erdos-b3-density and in Parobek's manuscript, Theorem 2.4): no infinite `B₃` set has
`|A ∩ [1, N]| ~ α N ^ (1/3)` with `α > 0`; with `0 ≤ l ≤ L` this reads `l = 0 ∨ l < L`. A published
theorem: not a statement of this project, but a named corollary of `Statement` and
`DivergenceStatement` with the bound on the normalised count (`helm_of_statements`; `helm` in
`Main.lean`); a Lean formalization of a published theorem, credited to Helm, not a result of this
project. -/
def HelmStatement : Prop :=
  ∀ A : Set ℕ, IsBThree A → A.Infinite → lowerLimit A = 0 ∨ lowerLimit A < upperLimit A

/-- The step from the two statements to Helm's theorem at a set with `0 < l`: `l ≤ L` holds for
every `B₃` set (`lowerLimit_le_upperLimit`), and if `l = L` the ratio is `1` and the
block law contradicts the divergence of `S_I(1)`. -/
theorem lt_of_statements (hS : Statement) (hD : DivergenceStatement) (A : Set ℕ)
    (hA : IsBThree A) (hinf : A.Infinite) (hpos : 0 < lowerLimit A) :
    lowerLimit A < upperLimit A := by
  refine lt_of_le_of_ne (lowerLimit_le_upperLimit hA) fun heq => ?_
  have hl3 : 0 < lowerLimit A ^ 3 := pow_pos hpos 3
  obtain ⟨I, hI⟩ := hD (6 / lowerLimit A ^ 3)
  have h := hS A hA hinf I
  rw [← heq, div_self hpos.ne'] at h
  rw [div_lt_iff₀ hl3] at hI
  linarith [mul_comm (blockSum 1 I) (lowerLimit A ^ 3)]

/-- Helm's theorem from the two statements and `0 ≤ l`, `l ≤ L`. -/
theorem helm_of_statements (hS : Statement) (hD : DivergenceStatement) : HelmStatement := by
  intro A hA hinf
  rcases (lowerLimit_nonneg hA).eq_or_lt with h | h
  · exact Or.inl h.symm
  · exact Or.inr (lt_of_statements hS hD A hA hinf h)

end BThreeBlockLaw
