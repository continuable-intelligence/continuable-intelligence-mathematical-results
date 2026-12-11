import G1AbsStability.Statement
import G1AbsStability.K73.SmallGain

set_option autoImplicit false

/-!
# Bridge to the period-three orbit at the slope 73/34 and well-posedness for every function

The definitions `G1Out`, `SlopeRestricted`, `Loop` have the same bodies as those of the package
`kalman-discrete-period-three` of the collection (`KalmanPeriodThree`, copied under `K73/`), so the
two readings agree by `Iff.rfl`. The loop
is total for every function `φ` (`total`, the forward solution of that package) and causal
(`causal`: two solutions whose inputs agree up to time `N` agree up to time `N`).
-/

namespace G1AbsStability

theorem g1Out_iff (v x : ℕ → ℝ) : G1Out v x ↔ KalmanPeriodThree.G1Out v x := Iff.rfl

theorem slopeRestricted_iff (κ : ℝ) (φ : ℝ → ℝ) :
    SlopeRestricted κ φ ↔ KalmanPeriodThree.SlopeRestricted κ φ := Iff.rfl

theorem loop_iff (φ : ℝ → ℝ) (u₁ u₂ e₁ e₂ : ℕ → ℝ) :
    Loop φ u₁ u₂ e₁ e₂ ↔ KalmanPeriodThree.Loop φ u₁ u₂ e₁ e₂ := Iff.rfl

/-- Every input pair has a response: the forward solution. -/
theorem total (φ : ℝ → ℝ) : Total φ := fun u₁ u₂ =>
  ⟨_, _, KalmanPeriodThree.loop_forward φ u₁ u₂⟩

/-- Two solutions whose inputs agree up to time `N` agree up to time `N`. -/
theorem loop_prefix {φ : ℝ → ℝ} {N : ℕ} {u₁ u₂ e₁ e₂ u₁' u₂' e₁' e₂' : ℕ → ℝ}
    (he : Loop φ u₁ u₂ e₁ e₂) (he' : Loop φ u₁' u₂' e₁' e₂')
    (hu : ∀ t ≤ N, u₁ t = u₁' t ∧ u₂ t = u₂' t) :
    ∀ t ≤ N, e₁ t = e₁' t ∧ e₂ t = e₂' t := by
  obtain ⟨⟨e0, e1, es⟩, ee⟩ := he
  obtain ⟨⟨f0, f1, fs⟩, ff⟩ := he'
  simp only at e0 e1 es f0 f1 fs
  have key : ∀ t, (t ≤ N → e₁ t = e₁' t ∧ e₂ t = e₂' t) ∧
      (t + 1 ≤ N → e₁ (t + 1) = e₁' (t + 1) ∧ e₂ (t + 1) = e₂' (t + 1)) := by
    intro t
    induction t with
    | zero =>
      have a : 0 ≤ N → e₁ 0 = e₁' 0 ∧ e₂ 0 = e₂' 0 := by
        intro h0
        obtain ⟨h1, h2⟩ := hu 0 h0
        have a2 : e₂ 0 = e₂' 0 := by linarith
        exact ⟨by rw [ee 0, ff 0, a2, h1], a2⟩
      refine ⟨a, fun h1 => ?_⟩
      obtain ⟨b1, -⟩ := a (by omega)
      obtain ⟨c1, c2⟩ := hu 1 h1
      have a2 : e₂ 1 = e₂' 1 := by rw [b1] at e1; linarith
      exact ⟨by rw [ee 1, ff 1, a2, c1], a2⟩
    | succ n ih =>
      refine ⟨ih.2, fun h2 => ?_⟩
      obtain ⟨a1, a2⟩ := ih.1 (by omega)
      obtain ⟨b1, b2⟩ := ih.2 (by omega)
      obtain ⟨c1, c2⟩ := hu (n + 1 + 1) h2
      have s1 := es n
      have s2 := fs n
      have d2 : e₂ (n + 1 + 1) = e₂' (n + 1 + 1) := by
        have hu1 := hu n (by omega)
        have hu2 := hu (n + 1) (by omega)
        rw [a1, b1] at s1
        simp only [show n + 2 = n + 1 + 1 from rfl] at s1 s2
        nlinarith [hu1.2, hu2.2]
      exact ⟨by rw [ee, ff, d2, c1], d2⟩
  exact fun t ht => (key t).1 ht

/-- The loop of `G₁` and every function `φ` is causal. -/
theorem causal (φ : ℝ → ℝ) : Causal φ := by
  intro N u₁ u₂ e₁ e₂ u₁' u₂' e₁' e₂' he he' hu
  refine ⟨e₁', e₂', he', fun t ht => ?_⟩
  obtain ⟨h1, h2⟩ := loop_prefix he he' hu t ht
  exact ⟨h1.symm, h2.symm⟩

end G1AbsStability
