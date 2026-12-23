import TridiscTetrablockParrott.Statement

/-!
# Weighted slices of the closed symmetrized tridisc

`Γ₃` is balanced for the weights `(1, 2, 3)`: for `|ζ| ≤ 1` and `s ∈ Γ₃` the point
`ζ · s = (ζ s₁, ζ² s₂, ζ³ s₃)` lies in `Γ₃` (`wact_mem`), because `ζ · π₃(z) = π₃(ζ z)`.
So for a function `f` bounded on `Γ₃` every slice `ζ ↦ f(ζ · s)` is bounded on the closed unit
disc; its Taylor coefficients are `a₁ s₁`, `a₂ s₂ + b s₁²`, `a₃ s₃ + c s₁ s₂ + d s₁³`, … with
`a = ∇f(0)` and `b, c, d` the same for every `s`.
-/

set_option autoImplicit false

namespace TridiscTetrablockParrott.Tridisc

/-- The weighted circle action `ζ · s = (ζ s₁, ζ² s₂, ζ³ s₃)`. -/
def wact (ζ : ℂ) (s : Fin 3 → ℂ) : Fin 3 → ℂ := ![ζ * s 0, ζ ^ 2 * s 1, ζ ^ 3 * s 2]

/-- `ζ · π₃(z) = π₃(ζ z)`. -/
theorem wact_symmetrize (ζ : ℂ) (z : Fin 3 → ℂ) :
    wact ζ (symmetrize z) = symmetrize fun i => ζ * z i := by
  funext i
  fin_cases i <;> simp [wact, symmetrize] <;> ring

/-- **Weighted balance (Lemma 7 (a) of the note).** `Γ₃` is `(1, 2, 3)`-balanced. -/
theorem wact_mem {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {s : Fin 3 → ℂ} (hs : s ∈ closedSymmetrizedTridisc) :
    wact ζ s ∈ closedSymmetrizedTridisc := by
  obtain ⟨z, hz, rfl⟩ := hs
  refine ⟨fun i => ζ * z i, fun i => ?_, (wact_symmetrize ζ z).symm⟩
  rw [norm_mul]
  exact mul_le_one₀ hζ (norm_nonneg _) (hz i)

end TridiscTetrablockParrott.Tridisc
