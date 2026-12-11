import QubitMubBlocks.Main

/-!
# Consistency of the definitions
-/

set_option autoImplicit false

open Matrix Complex
open scoped ComplexOrder InnerProductSpace

namespace QubitMubBlocks

/-- In dimension at most three every pair is block diagonal (one block). -/
theorem blockThree_of_le_three {d : ℕ} (hd : d ≤ 3) (a b : Bases d) : BlockThree a b := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun _ => 0, fun _ _ _ => le_rfl, fun k => ?_,
    fun i j h => absurd rfl h⟩
  exact (Finset.card_filter_le _ _).trans (by simpa using hd)

/-- The value of Eq. (80) is below `1`, the robustness of two equal bases, for `d ≥ 1`. -/
theorem qMUBValue_lt_one {d : ℕ} (hd : 0 < d) : qMUBValue d < 1 := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h : √2 / (d + √2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  rw [qMUBValue]
  linarith

/-- Two equal bases have robustness `1`. -/
theorem robustness_self {d : ℕ} (a : Bases d) :
    robustness (measurement a) (measurement a) = 1 := by
  have e : ∀ i, depolarise 1 (measurement a) i = measurement a i := fun i => by
    rw [show depolarise 1 (measurement a) i = QubitMub.depolarise 1 (QubitMub.measurement a) i
      from rfl, QubitMub.depolarise_measurement]
    simp
    rfl
  have hJ : JointlyMeasurable (depolarise 1 (measurement a)) (depolarise 1 (measurement a)) := by
    refine ⟨fun i j => if i = j then measurement a i else 0, fun i j => ?_, fun i => ?_,
      fun j => ?_⟩
    · dsimp only
      split_ifs
      · exact QubitMub.posSemidef_measurement a i
      · exact PosSemidef.zero
    · rw [e, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    · rw [e, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  exact le_antisymm (csSup_le ⟨1, zero_le_one, le_rfl, hJ⟩ fun _ h => h.2.1)
    (le_csSup ⟨1, fun _ h => h.2.1⟩ ⟨zero_le_one, le_rfl, hJ⟩)

/-- Two equal bases form a block-diagonal pair (blocks of size one), so the least value of
`Statement` is not the value of every pair of the class. -/
theorem blockThree_self {d : ℕ} (a : Bases d) : BlockThree a a := by
  refine ⟨Equiv.refl _, Equiv.refl _, fun i => (i : ℕ), fun _ _ h => h, fun k => ?_,
    fun i j h => ?_⟩
  · refine (Finset.card_le_one.2 fun i hi j hj => ?_).trans (by norm_num)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact Fin.ext (hi.trans hj.symm)
  · rw [Equiv.refl_apply, Equiv.refl_apply]
    refine (orthonormal_iff_ite.1 a.orthonormal i j).trans (if_neg fun e => h ?_)
    rw [e]

/-- The hypotheses of `Statement` are satisfiable: a pair qMUB of `ℂ⁴` (blocks `{0, 1}`, `{2}`,
`{3}`). -/
theorem statement_witness :
    (∃ (d : ℕ) (a b : Bases d), ∃ _ : BlockThree a b, True) ∧
    (∃ d : ℕ, ∃ _ : 2 ≤ d, ∃ a b : Bases d, ∃ _ : IsQMUB a b, True) ∧
    ∃ d : ℕ, ∃ _ : 2 ≤ d, True := by
  obtain ⟨a, b, hab⟩ := exists_isQMUB (n := 2)
  exact ⟨⟨4, a, b, blockThree_of_isQMUB hab, trivial⟩, ⟨4, by norm_num, a, b, hab, trivial⟩,
    4, by norm_num, trivial⟩

end QubitMubBlocks
