import PairMortalityOrbit.Trap

/-!
# `main : Statement`

Conjunct 1: `mortal_of_orbit` and `orbit_of_mortal` (Orbit.lean). Conjunct 2: `not_mortal_of_trap`
(Trap.lean). Conjunct 3: the words `m = 0` (`js = []`) and `m = 1` (`js = [j]`) of the orbit form,
whose upper-left entries are `h₁₁` and `h₁₁² + (1 - ρʲ) h₁₂ h₂₁`.
-/

set_option autoImplicit false

namespace PairMortalityOrbit

open Matrix PairMortalityThree

theorem mortal_of_witness (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ)
    (h : H 0 0 = 0 ∨ ∃ j : ℕ, 1 ≤ j ∧ H 0 0 ^ 2 + (1 - ρ ^ j) * H 0 1 * H 1 0 = 0) :
    Mortal ({pairA ρ, pairB H} : Set (Matrix (Fin 3) (Fin 3) ℚ)) := by
  apply mortal_of_orbit
  rcases h with h | ⟨j, hj, h⟩
  · exact ⟨[], by simp, by simpa using h⟩
  · refine ⟨[j], by simpa using hj, ?_⟩
    rw [← h]
    simp [diagStep, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
    ring

theorem main : Statement :=
  ⟨fun ρ H hH => ⟨orbit_of_mortal ρ H hH, mortal_of_orbit ρ H⟩,
    fun p ρ H hp hT => not_mortal_of_trap p ρ H hp hT,
    fun ρ H h => mortal_of_witness ρ H h⟩

end PairMortalityOrbit
