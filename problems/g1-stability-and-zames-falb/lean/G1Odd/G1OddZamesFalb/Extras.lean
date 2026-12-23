import G1OddZamesFalb.Stability.Threshold
import G1OddZamesFalb.Sanity

set_option autoImplicit false

/-!
# The linear members and the degenerate slope bound `κ = 0`

Two facts that the note states next to the main theorem.

* `linearStable_of_lt`, `not_linearStable`, `kappaLin_eq`, `kappaAbsOdd_eq_kappaLin`: the loop of
  the linear member `φ(x) = c x` is stable (total, causal and bounded) for every `0 ≤ c < 37/17`
  and unbounded for every `c ≥ 37/17`. So the threshold of the linear members,
  `kappaLin = sup {κ > 0 | the loop of every c x with 0 ≤ c ≤ κ is stable}`, is `37/17`, and it
  equals the threshold `kappaAbsOdd` of robust stability over the odd members of `Δ₁(0, κ)`.
* `side_condition_needed_zero`: at `κ = 0` the Lean value of `1/κ` is `0`, robust stability over
  the odd members holds (the class is `{0}`) and the odd test fails at `ω = 0`; so the side
  condition `0 < κ` of the main theorem is needed at `κ = 0` as well as at `κ < 0`
  (`side_condition_needed`).
* `disc_eq`: `disc a = 4156576 (a - a*)² + disc a*`, so `a* = 217965/259786` minimises the
  discriminant of the one-tap test (`Test/OneTap.lean`).
-/

namespace G1OddZamesFalb

open G1AbsStability

/-- The loop of the linear member `φ(x) = c x` is stable: total, causal and bounded. -/
def LinearStable (c : ℝ) : Prop :=
  G1AbsStability.Total (fun x => c * x) ∧ G1AbsStability.Causal (fun x => c * x) ∧
    ∃ γ β : ℝ, ∀ u₁ u₂ e₁ e₂ : ℕ → ℝ, Loop (fun x => c * x) u₁ u₂ e₁ e₂ → ∀ N : ℕ,
      cutNorm N e₁ e₂ ≤ γ * cutNorm N u₁ u₂ + β

/-- The threshold of the linear members: the supremum of the slope bounds `κ > 0` for which the
loop of every linear member `c x` with `0 ≤ c ≤ κ` is stable. -/
noncomputable def kappaLin : ℝ :=
  sSup {κ : ℝ | 0 < κ ∧ ∀ c : ℝ, 0 ≤ c → c ≤ κ → LinearStable c}

/-- The loop of `c x` is stable for every `0 ≤ c < 37/17` (an instance of `oddRobustlyStable`). -/
theorem linearStable_of_lt {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 37 / 17) : LinearStable c := by
  set κ := (c + 37 / 17) / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hκ1 : κ < 37 / 17 := by rw [hκ]; linarith
  have hcκ : c ≤ κ := by rw [hκ]; linarith
  obtain ⟨hs, ho⟩ := oddMember_linear κ c hc0 hcκ
  obtain ⟨hwp, γ, hγ⟩ := oddRobustlyStable hκ0 hκ1
  obtain ⟨β, hβ⟩ := hγ _ hs ho
  exact ⟨(hwp _ hs ho).1, (hwp _ hs ho).2, γ, β, hβ⟩

/-- The loop of `c x` is not stable for any `c ≥ 37/17`: the response to the input `u₂ = δ₁`
of energy `1` has unbounded energy (`linResp_energy`). -/
theorem not_linearStable {c : ℝ} (hc : 37 / 17 ≤ c) : ¬ LinearStable c := by
  rintro ⟨-, -, γ, β, hβ⟩
  set R := |γ| + |β| with hR
  obtain ⟨n, hn⟩ := exists_nat_gt (R ^ 2)
  have h := hβ _ _ _ _ (linResp_loop c) (n + 2)
  rw [cutNorm, cutNorm, delta1_energy (n + 1), Real.sqrt_one, mul_one] at h
  have hE := linResp_energy hc n
  have hle : ∑ t ∈ Finset.range (n + 3), linResp c t ^ 2 ≤
      ∑ t ∈ Finset.range (n + 2 + 1), ((c * linResp c t) ^ 2 + linResp c t ^ 2) :=
    Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (c * linResp c t)]
  have hs : Real.sqrt ((n : ℝ) + 1) ≤
      Real.sqrt (∑ t ∈ Finset.range (n + 2 + 1), ((c * linResp c t) ^ 2 + linResp c t ^ 2)) :=
    Real.sqrt_le_sqrt (hE.trans hle)
  have hγβ : γ + β ≤ R := by
    rw [hR]
    linarith [le_abs_self γ, le_abs_self β]
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hsq : R < Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.lt_sqrt hR0]
    linarith
  linarith

/-- The threshold of the linear members is `37/17`. -/
theorem kappaLin_eq : kappaLin = 37 / 17 := by
  have e : {κ : ℝ | 0 < κ ∧ ∀ c : ℝ, 0 ≤ c → c ≤ κ → LinearStable c} = Set.Ioo 0 (37 / 17) := by
    ext κ
    constructor
    · rintro ⟨h0, h⟩
      exact ⟨h0, lt_of_not_ge fun hk => not_linearStable hk (h κ h0.le le_rfl)⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, fun c hc0 hcκ => linearStable_of_lt hc0 (lt_of_le_of_lt hcκ h1)⟩
  rw [kappaLin, e, csSup_Ioo (by norm_num)]

/-- At `G₁` the threshold of robust stability over the odd members of `Δ₁(0, κ)` equals the
threshold of the linear members. -/
theorem kappaAbsOdd_eq_kappaLin : kappaAbsOdd = kappaLin := by
  rw [kappaAbsOdd_eq, kappaLin_eq]

/-- The side condition `0 < κ` of the main theorem is needed at `κ = 0`: robust stability over
the odd members holds, `0 < 37/17`, and the odd test (with the Lean value `1/0 = 0`) fails. -/
theorem side_condition_needed_zero :
    OddRobustlyStable 0 ∧ (0 : ℝ) < 37 / 17 ∧ ¬ OddOZFTest ZamesFalbDiscrete.G1 0 := by
  refine ⟨oddRobustlyStable_zero, by norm_num, not_oddOZFTest_of_dc ?_⟩
  rw [G1_one]
  norm_num

/-- `a*` minimises the discriminant: `disc a = 4156576 (a - a*)² + disc a*`. -/
theorem disc_eq (a : ℝ) : disc a = 4156576 * (a - aStar) ^ 2 + disc aStar := by
  unfold disc aStar
  ring

end G1OddZamesFalb
