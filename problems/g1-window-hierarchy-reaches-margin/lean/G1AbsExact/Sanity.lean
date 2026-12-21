import G1AbsExact.Statement
import G1AbsStability.Upper

set_option autoImplicit false

/-!
# Satisfiability and non-triviality of `Statement`

* `statement_witness`: the telescope of `main` (the slope bound `κ` ranges over `ℝ`;
  the two sides of the equivalence are witnessed separately below).
* `lhs_witness`: the hypotheses inside `RobustlyStable κ` (a member `φ` of `Δ₁(0, κ)`, a solution of
  the loop, and the hypotheses of `Causal φ`: two solutions whose inputs agree up to time `N`) hold
  together at one instance for every `κ ≥ 0`.
* `member_linear`: the class `Δ₁(0, κ)` contains the linear `φ(x) = c x` for `0 ≤ c ≤ κ`.
* Neither side of the equivalence is constant in `κ`: `robustlyStable_zero_holds` (the left side
  holds at `κ = 0` on the nonempty class `Δ₁(0, 0) = {0}`, and `0 < 73/34`) and
  `not_robustlyStable_boundary` (it fails at `κ = 73/34`, and `¬ 73/34 < 73/34`).
* `forward_direction`: the direction `RobustlyStable κ → κ < 73/34` and `κ_abs(G₁) ≤ 73/34` are
  proved in the copied modules (our project on the interval `107/50 ≤ κ_abs(G₁) ≤ 73/34`);
  the content proved in this project is `κ < 73/34 → RobustlyStable κ` on `[107/50, 73/34)`.
-/

namespace G1AbsExact

open G1AbsStability

/-- The telescope of `main`: a slope bound exists. -/
theorem statement_witness : ∃ _ : ℝ, True :=
  ⟨2, trivial⟩

/-- Every linear `φ(x) = c x` with `0 ≤ c ≤ κ` is a member of `Δ₁(0, κ)`. -/
theorem member_linear (κ c : ℝ) (hc : 0 ≤ c) (hcκ : c ≤ κ) :
    SlopeRestricted κ (fun x => c * x) :=
  slopeRestricted_linear κ c hc hcκ

/-- The hypotheses inside `RobustlyStable κ` hold together at one instance for every `κ ≥ 0`:
`φ = 0`, the zero solution twice, inputs agreeing up to every `N`. -/
theorem lhs_witness {κ : ℝ} (hκ : 0 ≤ κ) :
    SlopeRestricted κ (fun _ => 0) ∧ Loop (fun _ => 0) 0 0 0 0 ∧
      ∀ N : ℕ, ∀ t ≤ N, (0 : ℕ → ℝ) t = (0 : ℕ → ℝ) t ∧ (0 : ℕ → ℝ) t = (0 : ℕ → ℝ) t := by
  refine ⟨?_, loop_zero _ rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
  have h := slopeRestricted_linear κ 0 le_rfl hκ
  simpa using h

/-- The left side holds at `κ = 0`, where the right side holds too. -/
theorem robustlyStable_zero_holds : RobustlyStable 0 ∧ (0 : ℝ) < 73 / 34 :=
  ⟨robustlyStable_zero, by norm_num⟩

/-- The left side fails at `κ = 73/34`, where the right side fails too. -/
theorem not_robustlyStable_boundary : ¬ RobustlyStable (73 / 34) ∧ ¬ (73 / 34 : ℝ) < 73 / 34 :=
  ⟨not_robustlyStable le_rfl, lt_irrefl _⟩

/-- The proved half of `Statement` (copied modules): robust stability forces `κ < 73/34`, and
`κ_abs(G₁) ≤ 73/34`. -/
theorem forward_direction :
    (∀ κ : ℝ, RobustlyStable κ → κ < 73 / 34) ∧ kappaAbs ≤ 73 / 34 :=
  ⟨fun _ h => lt_of_robustlyStable h, kappaAbs_le⟩

end G1AbsExact
