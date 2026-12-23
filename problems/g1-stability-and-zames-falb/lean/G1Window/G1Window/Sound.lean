import G1Window.Basic
import G1AbsStability.Upper

set_option autoImplicit false

/-!
# Soundness of the window test and the upper bound `κ_N(G₁) ≤ 73/34`

* `robustlyStable_of_windowTest`: Corollary 1 of arXiv:2607.23599v1 with (9) for `G₁`, in the
  kernel: a feasible window test at `κ > 0` gives `RobustlyStable κ` (the copied
  `robustlyStable_of_cert9`, with the margin of the negative definite matrix of (7)).
* `windowTest_lt`: a feasible test forces `κ < 73/34` (the period-three free oscillation, copied
  module `Upper`); `kappaWin_le`: `κ_N(G₁) ≤ 73/34` for every `N`.
-/

namespace G1Window

open Matrix G1AbsStability

/-- **Soundness of the window test** (Corollary 1 with (9)). -/
theorem robustlyStable_of_windowTest {N : ℕ} {κ : ℝ} (hκ : 0 < κ) (h : WindowTest N κ) :
    RobustlyStable κ := by
  obtain ⟨M, rfl, Q, X, -, hL, hX, -, hcone⟩ := h
  obtain ⟨ε, hε, hm⟩ := exists_margin _ hL
  refine robustlyStable_of_cert9 (M := M) hκ Q X hε ?_ (form_of_posSemidef hX) Set.univ
    (fun σ => Or.inl trivial) (fun σ _ => ?_)
  · refine hS_of_vform κ Q X ε fun v => ?_
    have := hm v
    simp only [sub_eq_add_neg, vform_add, vform_neg, vform_smul, vform_one] at this ⊢
    linarith
  · obtain ⟨P, Nn, h1, h2, h3⟩ := hcone σ
    exact ⟨P, Nn, h1, form_of_posSemidef h2, h3⟩

/-- A feasible window test forces `κ < 73/34`. -/
theorem windowTest_lt {N : ℕ} {κ : ℝ} (hκ : 0 < κ) (h : WindowTest N κ) : κ < 73 / 34 :=
  lt_of_robustlyStable (robustlyStable_of_windowTest hκ h)

theorem bddAbove_win (N : ℕ) : BddAbove {κ : ℝ | 0 < κ ∧ WindowTest N κ} :=
  ⟨73 / 34, fun _ hκ => (windowTest_lt hκ.1 hκ.2).le⟩

/-- `κ_N(G₁) ≤ 73/34` for every window length. -/
theorem kappaWin_le (N : ℕ) : kappaWin N ≤ 73 / 34 :=
  Real.sSup_le (fun _ hκ => (windowTest_lt hκ.1 hκ.2).le) (by norm_num)

end G1Window
