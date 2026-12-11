import AdversarialRadius.Main

set_option autoImplicit false

/-!
# Sanity checks for the definitions
-/

namespace AdversarialRadius

open scoped ENNReal

/-- The hypotheses of the statement are satisfiable. -/
theorem main_witness :
    ∃ (m n _l : ℕ) (_H : Matrix (Fin m) (Fin n) ℝ) (_G : Matrix (Fin m) (Fin m) ℝ) (δ : ℝ)
      (_ : 0 ≤ δ), True :=
  ⟨0, 0, 0, 0, 0, 0, le_rfl, trivial⟩

/-- The empty set has Chebyshev radius zero. -/
theorem chebRadius_empty {n : ℕ} : chebRadius (∅ : Set (V n)) = 0 := by
  simp [chebRadius]

/-- Without noise and without corrupted sensors the compatible states are the solutions of
`y = H x`. -/
theorem compatible_zero {m n : ℕ} (H : Matrix (Fin m) (Fin n) ℝ) (G : Matrix (Fin m) (Fin m) ℝ)
    (y : V m) : compatible H G 0 0 y = {x : V n | (y : Fin m → ℝ) = H.mulVec x} := by
  ext x
  constructor
  · rintro ⟨w, a, hw, ha, hy⟩
    have hw0 : w = 0 := norm_le_zero_iff.1 hw
    have ha0 : (a : Fin m → ℝ) = 0 := by
      funext i
      have h0 := Finset.filter_eq_empty_iff.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 ha))
      simpa using h0 (Finset.mem_univ i)
    simpa [hw0, ha0] using hy
  · intro hx
    exact ⟨0, 0, by simp, by simp, by simpa using hx⟩

end AdversarialRadius
