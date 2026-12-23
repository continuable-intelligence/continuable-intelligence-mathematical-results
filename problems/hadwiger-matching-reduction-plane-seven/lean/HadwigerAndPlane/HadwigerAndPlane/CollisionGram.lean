import Mathlib
import HadwigerAndPlane.CollisionLedger
import HadwigerAndPlane.CollisionWalsh

set_option autoImplicit false

/-!
# The Gram character mean on a retained cell pair

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Section 7-246. Proofs are ours, from mathlib alone; the Lean code of the
claim is not used.

* `gram_character_mean_le`: with images in `𝔽₂^(t N)`, `t ≥ 1`, independent laws of point mass
  at most `2 ^ (-.95 t N)` (eq:cell-pmax) and weights of absolute value at most one, the character
  mean is at most `2 ^ (-.45 N)` in absolute value (`walsh_pmax` with `gram_character_exp`).

No `decide`, no `fin_cases`, no `omega`.
-/

namespace HadwigerAndPlane

/-- eq:gram-character-bound on a retained cell pair: the character mean is at most
`2 ^ (-.45 N)` in absolute value. -/
theorem gram_character_mean_le (t N : ℕ) (ht : 1 ≤ t) (μ ν a b : (Fin (t * N) → ZMod 2) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (hp : ∀ x, μ x ≤ 2 ^ (-(95 / 100) * (t : ℝ) * N)) (hν : ∀ y, 0 ≤ ν y)
    (hν1 : ∑ y, ν y = 1) (hq : ∀ y, ν y ≤ 2 ^ (-(95 / 100) * (t : ℝ) * N))
    (ha : ∀ x, |a x| ≤ 1) (hb : ∀ y, |b y| ≤ 1) :
    |∑ x, ∑ y, μ x * a x * (ν y * b y) * chi2 (x ⬝ᵥ y)| ≤ 2 ^ (-(45 / 100) * (N : ℝ)) := by
  have hg := gram_character_exp (t := (t : ℝ)) (N := (N : ℝ)) (by exact_mod_cast ht)
    (Nat.cast_nonneg N)
  refine (walsh_pmax μ ν a b _ _ hμ hμ1 hp hν hν1 hq ha hb).trans (le_of_eq_of_le ?_ hg.2)
  rw [← hg.1, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  congr 1
  rw [show ((2 : ℝ) ^ (t * N)) = (2 : ℝ) ^ ((t : ℝ) * N) by
      rw [← Real.rpow_natCast]
      push_cast
      rfl,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

end HadwigerAndPlane
