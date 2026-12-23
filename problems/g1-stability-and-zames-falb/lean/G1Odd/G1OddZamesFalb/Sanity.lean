import G1OddZamesFalb.Stability.Linear
import G1OddZamesFalb.Test.Witnesses

set_option autoImplicit false

/-!
# Sanity of the statement

The hypotheses of `main` are `0 < κ` and those inside the two sides of `(P ↔ Q) ∧ (Q ↔ R)`; each
gets a witness here.

* `statement_witness`: the slope range `0 < κ` is inhabited (`κ = 2`).
* `oddMember_linear`, `oddMember_sat`: the class quantified in `OddRobustlyStable κ` (members of
  `Δ₁(0, κ)` that are odd) contains every linear `φ(x) = c x` with `0 ≤ c ≤ κ` and the saturation
  `φ(x) = κ · max (-1) (min 1 x)`, which is not linear; so the odd class is not reduced to the
  linear members.
* `lhs_witness`: the hypotheses inside `OddRobustlyStable κ` (`SlopeRestricted κ φ`, `IsOddFun φ`,
  `Loop φ u₁ u₂ e₁ e₂`, and the hypotheses of `Causal φ`: two loops whose inputs agree up to time
  `N`) hold together at one instance for every `κ ≥ 0`.
* `rhs_witness`: the hypotheses inside `OddOZFTest` (`IsOddMultiplier h`, `ω ∈ [0, 2π]`) hold at
  `h = 0`, `ω = 0`.
* Neither side is trivially true or trivially false: `oddRobustlyStable_zero` (robust stability
  over the nonempty odd class `Δ₁(0, 0) = {0}`), `not_oddRobustlyStable_boundary` (it fails at
  `κ = 37/17`); `oddOZFTest_zero_plant` and `not_oddOZFTest_zero_plant_neg` for the test.
* `side_condition_needed`: the side condition `0 < κ` cannot be dropped: at `κ = -1` the class is
  empty, `OddRobustlyStable (-1)` holds vacuously and `-1 < 37/17`, while the odd test fails.
-/

namespace G1OddZamesFalb

open G1AbsStability

/-- The hypothesis `0 < κ` of `main` is satisfiable. -/
theorem statement_witness : ∃ κ : ℝ, ∃ (_ : 0 < κ), True :=
  ⟨2, by norm_num, trivial⟩

/-- Every linear `φ(x) = c x` with `0 ≤ c ≤ κ` is an odd member of `Δ₁(0, κ)`. -/
theorem oddMember_linear (κ c : ℝ) (hc : 0 ≤ c) (hcκ : c ≤ κ) :
    SlopeRestricted κ (fun x => c * x) ∧ IsOddFun (fun x => c * x) :=
  ⟨slopeRestricted_linear κ c hc hcκ, fun x => by ring⟩

/-- The saturation `x ↦ max (-1) (min 1 x)`. -/
noncomputable def sat (x : ℝ) : ℝ := max (-1) (min 1 x)

/-- The saturation `φ(x) = κ · max (-1) (min 1 x)` is an odd member of `Δ₁(0, κ)` for `κ ≥ 0`. -/
theorem oddMember_sat {κ : ℝ} (hκ : 0 ≤ κ) :
    SlopeRestricted κ (fun x => κ * sat x) ∧ IsOddFun (fun x => κ * sat x) := by
  refine ⟨⟨by norm_num [sat], fun a b hab => ?_⟩, fun x => ?_⟩
  · have h0 : 0 ≤ sat b - sat a := by
      simp only [sat, max_def, min_def]
      split_ifs <;> linarith
    have h1 : sat b - sat a ≤ b - a := by
      simp only [sat, max_def, min_def]
      split_ifs <;> linarith
    constructor
    · rw [← mul_sub]
      exact mul_nonneg hκ h0
    · rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left h1 hκ
  · have e : sat (-x) = -sat x := by
      simp only [sat, max_def, min_def]
      split_ifs <;> linarith
    simp only [e, mul_neg]

/-- The hypotheses inside `OddRobustlyStable κ` hold together at one instance: the odd member
`φ = 0` of `Δ₁(0, κ)`, the zero loop, and two zero loops whose inputs agree up to every time. -/
theorem lhs_witness (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ φ : ℝ → ℝ, SlopeRestricted κ φ ∧ IsOddFun φ ∧ Loop φ 0 0 0 0 ∧
      ∀ N : ℕ, ∀ t ≤ N, (0 : ℕ → ℝ) t = (0 : ℕ → ℝ) t ∧ (0 : ℕ → ℝ) t = (0 : ℕ → ℝ) t := by
  obtain ⟨hs, ho⟩ := oddMember_linear κ 0 le_rfl hκ
  refine ⟨fun x => 0 * x, hs, ho, loop_zero _ (by simp), fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- The hypotheses inside `OddOZFTest` hold at `h = 0` and `ω = 0`. -/
theorem rhs_witness :
    ZamesFalbFrequencies.IsOddMultiplier 0 ∧ (0 : ℝ) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
  ⟨isOddMultiplier_zero, zero_mem_Icc⟩

/-- Robust stability over the odd members holds at `κ = 0`, where the class is `{0}`. -/
theorem oddRobustlyStable_zero : OddRobustlyStable 0 :=
  OddRobustlyStable.of_robustlyStable robustlyStable_zero

/-- Robust stability over the odd members fails at `κ = 37/17` (the linear member). -/
theorem not_oddRobustlyStable_boundary : ¬ OddRobustlyStable (37 / 17) :=
  not_oddRobustlyStable le_rfl

/-- The side condition `0 < κ` cannot be dropped: at `κ = -1` the class is empty and robust
stability holds vacuously, `-1 < 37/17`, and the odd test fails for `G₁`. -/
theorem side_condition_needed :
    OddRobustlyStable (-1) ∧ (-1 : ℝ) < 37 / 17 ∧ ¬ OddOZFTest ZamesFalbDiscrete.G1 (-1) := by
  refine ⟨OddRobustlyStable.of_robustlyStable (robustlyStable_of_neg (-1) (by norm_num)),
    by norm_num, not_oddOZFTest_of_dc ?_⟩
  rw [G1_one]
  norm_num

end G1OddZamesFalb
