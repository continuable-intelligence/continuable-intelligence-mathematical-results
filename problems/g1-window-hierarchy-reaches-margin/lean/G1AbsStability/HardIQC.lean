import G1AbsStability.Statement
import G1AbsStability.Cone

set_option autoImplicit false

/-!
# Node L0: the windows of a slope-restricted loop are similarly ordered

For `φ ∈ Δ₁(0, κ)` with `κ > 0` put `x = v - φ(v)/κ` and `y = φ(v)` (the loop transform of
arXiv:2210.14992v1 and arXiv:2607.23599v1, Example 2). Both are nondecreasing functions of `v`
vanishing at `v = 0`, so every finite window of samples, extended by the label `N` with `v = 0`,
is ordered by one permutation for `x` and for `y` together: the permutation that sorts the
`v`-window (arXiv:2607.23599v1, Lemma 4, "trivial"; here proved).
-/

namespace G1AbsStability

/-- `x = v - φ(v)/κ` is nondecreasing in `v`. -/
theorem SlopeRestricted.xmono {κ : ℝ} {φ : ℝ → ℝ} (hκ : 0 < κ) (h : SlopeRestricted κ φ) :
    Monotone (fun v => v - φ v / κ) := by
  intro a b hab
  rcases hab.lt_or_eq with hlt | heq
  · have h2 := (h.2 a b hlt).2
    have : (φ b - φ a) / κ ≤ b - a := by rw [div_le_iff₀ hκ]; linarith
    simp only
    have e : b - φ b / κ - (a - φ a / κ) = (b - a) - (φ b - φ a) / κ := by ring
    linarith
  · simp [heq]

/-- `y = φ(v)` is nondecreasing in `v`. -/
theorem SlopeRestricted.ymono {κ : ℝ} {φ : ℝ → ℝ} (h : SlopeRestricted κ φ) : Monotone φ := by
  intro a b hab
  rcases hab.lt_or_eq with hlt | heq
  · linarith [(h.2 a b hlt).1]
  · simp [heq]

/-- **L0.** For `κ > 0`, `φ ∈ Δ₁(0, κ)` and a window `v` whose last label carries `0`, the windows
`x = v - φ(v)/κ` and `y = φ(v)` lie in the cone of the permutation that sorts `v`. -/
theorem inCone_sort {N : ℕ} {κ : ℝ} {φ : ℝ → ℝ} (hκ : 0 < κ) (h : SlopeRestricted κ φ)
    (v : Fin (N + 1) → ℝ) (hv : v (Fin.last N) = 0) :
    InCone (Tuple.sort v) (fun i => v i - φ (v i) / κ) (fun i => φ (v i)) := by
  have hs : Monotone (v ∘ Tuple.sort v) := Tuple.monotone_sort v
  refine ⟨by simp [hv, h.1], by simp [hv, h.1], ?_, ?_⟩
  · exact (h.xmono hκ).comp hs
  · exact h.ymono.comp hs

/-- **L0, cone form.** Some permutation orders both windows. -/
theorem exists_inCone {N : ℕ} {κ : ℝ} {φ : ℝ → ℝ} (hκ : 0 < κ) (h : SlopeRestricted κ φ)
    (v : Fin (N + 1) → ℝ) (hv : v (Fin.last N) = 0) :
    ∃ σ : Equiv.Perm (Fin (N + 1)),
      InCone σ (fun i => v i - φ (v i) / κ) (fun i => φ (v i)) :=
  ⟨_, inCone_sort hκ h v hv⟩

end G1AbsStability
