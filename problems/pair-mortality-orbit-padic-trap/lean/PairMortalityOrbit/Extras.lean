import PairMortalityOrbit.Statement

/-!
# The layers `m = 1, 2` of the orbit form (outside `Statement` and its fingerprint)

With `e = h₁₁ h₁₂ h₂₁` and `f = h₁₂ h₂₁ h₂₂`:

* `layer_one`: the word `H D(1 - ρⁱ) H` has upper-left entry `h₁₁² + (1 - ρⁱ) h₁₂ h₂₁`;
* `layer_two`: the word `H D(1 - ρⁱ) H D(1 - ρʲ) H` has upper-left entry
  `α + β ρⁱ + β ρʲ + δ ρ^{i+j}` with `α = h₁₁³ + 2e + f`, `β = -(e + f)`, `δ = f`;
* `layer_two_disc`: `α δ - β² = h₁₁² h₁₂ h₂₁ det H`.

These are the coefficients that describe the solution set of the `m = 2` layer.
-/

set_option autoImplicit false

namespace PairMortalityOrbit

open Matrix

theorem layer_one (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (i : ℕ) :
    (H * ([i].map fun k => diagStep (1 - ρ ^ k) * H).prod) 0 0 =
      H 0 0 ^ 2 + (1 - ρ ^ i) * H 0 1 * H 1 0 := by
  simp [diagStep, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct]
  ring

theorem layer_two (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ) (i j : ℕ) :
    (H * ([i, j].map fun k => diagStep (1 - ρ ^ k) * H).prod) 0 0 =
      (H 0 0 ^ 3 + 2 * (H 0 0 * H 0 1 * H 1 0) + H 0 1 * H 1 0 * H 1 1)
        - (H 0 0 * H 0 1 * H 1 0 + H 0 1 * H 1 0 * H 1 1) * ρ ^ i
        - (H 0 0 * H 0 1 * H 1 0 + H 0 1 * H 1 0 * H 1 1) * ρ ^ j
        + H 0 1 * H 1 0 * H 1 1 * ρ ^ (i + j) := by
  simp [diagStep, Matrix.mul_apply, Fin.sum_univ_two, vecMul, dotProduct, pow_add]
  ring

theorem layer_two_disc (H : Matrix (Fin 2) (Fin 2) ℚ) :
    (H 0 0 ^ 3 + 2 * (H 0 0 * H 0 1 * H 1 0) + H 0 1 * H 1 0 * H 1 1) * (H 0 1 * H 1 0 * H 1 1)
      - (H 0 0 * H 0 1 * H 1 0 + H 0 1 * H 1 0 * H 1 1) ^ 2 =
        H 0 0 ^ 2 * H 0 1 * H 1 0 * H.det := by
  rw [det_fin_two]
  ring

end PairMortalityOrbit
