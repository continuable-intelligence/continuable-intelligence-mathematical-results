import BasesSpark.Main

set_option autoImplicit false

/-!
# Sanity checks for the definitions
-/

namespace BasesSpark

open scoped InnerProductSpace

/-- The hypotheses of the statement on the number of bases are satisfiable. -/
theorem main_witness : (∃ (L : ℕ) (_ : 3 ≤ L), True) ∧
    (∃ (L : ℕ) (_ : 3 ≤ L) (_ : IsPrimePow (L - 1)), True) ∧
    ∃ (L : ℕ) (_ : 3 ≤ L) (_ : ∃ r : ℕ, L - 1 = 2 ^ r), True :=
  ⟨⟨3, le_rfl, trivial⟩, ⟨3, le_rfl, Nat.prime_two.isPrimePow, trivial⟩,
    ⟨3, le_rfl, ⟨1, rfl⟩, trivial⟩⟩

/-- Three real bases of dimension four, the first case. -/
theorem extremal_three : Extremal ℝ 3 4 := extremal_real_twoPow (r := 1) le_rfl rfl

/-- Seven bases exist although `6` is not a prime power. -/
theorem extremal_seven : ∃ N, Extremal ℝ 7 N := (main.1 7 (by norm_num)).1

/-- The spark of a dictionary with two equal columns is at most two: repeated columns count as
linearly dependent. -/
theorem spark_le_two_of_eq {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : κ → E} {c c' : κ} (h : c ≠ c') (hD : D c = D c') {z : ℕ} (hz : IsSpark ℝ D z) : z ≤ 2 := by
  classical
  refine hz.2 ⟨{c, c'}, Finset.card_pair h, fun hli => ?_⟩
  have := hli.injective (a₁ := ⟨c, by simp⟩) (a₂ := ⟨c', by simp⟩) hD
  exact h (congrArg Subtype.val this)

end BasesSpark
