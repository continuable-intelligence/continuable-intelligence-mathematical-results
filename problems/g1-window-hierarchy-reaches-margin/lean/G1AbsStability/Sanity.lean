import G1AbsStability.Bridge

set_option autoImplicit false

/-!
# Witnesses and degenerate cases

* `robustlyStable_zero`: on the nonempty class `Δ₁(0, 0) = {0}` the loop is robustly stable with
  the uniform gain `43` (the `ℓ₂` gain of `G₁` is at most `30`, `g1_energy_le`), so `RobustlyStable`
  holds for a nontrivial reason.
* `robustlyStable_of_neg`: for `κ < 0` the class is empty and `RobustlyStable κ` holds vacuously.
* `RobustlyStable.mono`: robust stability passes to smaller slope bounds (the class shrinks).
* `slopeRestricted_of_relation`, `relation_of_slopeRestricted`: a total relation `f ⊆ ℝ × ℝ` with
  `0 ∈ f(0)` whose transform `T_{0,κ,f}` is monotone on pairs (the two-point case of the cyclic
  monotonicity of arXiv:2210.14992v1, Section 2.3) is the graph of a function with
  `SlopeRestricted κ`, for every `κ > 0`; conversely every such graph satisfies the two-point
  condition. So the class quantified in `RobustlyStable κ` contains `Δ₁(0, κ)` of the source.
* `slopeRestricted_linear`, `loop_zero`: members of the class and the zero solution.
-/

namespace G1AbsStability

theorem slopeRestricted_linear (κ c : ℝ) (hc : 0 ≤ c) (hcκ : c ≤ κ) :
    SlopeRestricted κ (fun x => c * x) := by
  refine ⟨by simp, fun a b hab => ⟨?_, ?_⟩⟩
  · nlinarith
  · nlinarith

theorem loop_zero (φ : ℝ → ℝ) (hφ : φ 0 = 0) : Loop φ 0 0 0 0 :=
  ⟨⟨by simp, by simp, fun t => by simp⟩, fun t => by simp [hφ]⟩

theorem not_slopeRestricted_of_neg (κ : ℝ) (hκ : κ < 0) (φ : ℝ → ℝ) :
    ¬ SlopeRestricted κ φ := by
  intro h
  obtain ⟨h1, h2⟩ := h.2 0 1 one_pos
  linarith

/-- Degenerate case: for `κ < 0` the class is empty and `RobustlyStable κ` holds. -/
theorem robustlyStable_of_neg (κ : ℝ) (hκ : κ < 0) : RobustlyStable κ :=
  ⟨fun φ h => (not_slopeRestricted_of_neg κ hκ φ h).elim,
    0, fun φ h => (not_slopeRestricted_of_neg κ hκ φ h).elim⟩

theorem SlopeRestricted.mono {κ κ' : ℝ} {φ : ℝ → ℝ} (h : SlopeRestricted κ φ) (hκ : κ ≤ κ') :
    SlopeRestricted κ' φ := by
  refine ⟨h.1, fun a b hab => ⟨(h.2 a b hab).1, ?_⟩⟩
  have := (h.2 a b hab).2
  nlinarith

/-- Robust stability passes to smaller slope bounds. -/
theorem RobustlyStable.mono {κ κ' : ℝ} (h : RobustlyStable κ') (hκ : κ ≤ κ') :
    RobustlyStable κ := by
  obtain ⟨hw, γ, hγ⟩ := h
  exact ⟨fun φ hφ => hw φ (hφ.mono hκ), γ, fun φ hφ => hγ φ (hφ.mono hκ)⟩

theorem slopeRestricted_zero_eq {φ : ℝ → ℝ} (h : SlopeRestricted 0 φ) (x : ℝ) : φ x = 0 := by
  rcases lt_trichotomy 0 x with hx | hx | hx
  · obtain ⟨h1, h2⟩ := h.2 0 x hx
    rw [h.1] at h1 h2
    linarith
  · rw [← hx]
    exact h.1
  · obtain ⟨h1, h2⟩ := h.2 x 0 hx
    rw [h.1] at h1 h2
    linarith

/-- The class `Δ₁(0, 0)` is `{0}`, and the loop of `G₁` with it is robustly stable with the
uniform gain `43`: a witness on a nonempty class. -/
theorem robustlyStable_zero : RobustlyStable 0 := by
  refine ⟨fun φ _ => ⟨total φ, causal φ⟩, 43, fun φ hφ => ⟨0, fun u₁ u₂ e₁ e₂ hl N => ?_⟩⟩
  obtain ⟨hg, he⟩ := hl
  have he1 : ∀ t, e₁ t = u₁ t := fun t => by rw [he t, slopeRestricted_zero_eq hφ]; ring
  have hx := KalmanPeriodThree.g1_energy_le ((g1Out_iff _ _).mp hg) (N + 1)
  unfold KalmanPeriodThree.energy at hx
  have h2 : ∀ t, e₂ t ^ 2 ≤ 2 * (e₂ t - u₂ t) ^ 2 + 2 * u₂ t ^ 2 := fun t => by
    nlinarith [sq_nonneg (e₂ t - 2 * u₂ t)]
  have hE : ∑ t ∈ Finset.range (N + 1), e₁ t ^ 2 = ∑ t ∈ Finset.range (N + 1), u₁ t ^ 2 :=
    Finset.sum_congr rfl fun t _ => by rw [he1 t]
  have hle : ∑ t ∈ Finset.range (N + 1), (e₁ t ^ 2 + e₂ t ^ 2) ≤
      ∑ t ∈ Finset.range (N + 1), (u₁ t ^ 2 + (2 * (e₂ t - u₂ t) ^ 2 + 2 * u₂ t ^ 2)) :=
    Finset.sum_le_sum fun t _ => by rw [he1 t]; linarith [h2 t]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hle ⊢
  have hU1 : 0 ≤ ∑ t ∈ Finset.range (N + 1), u₁ t ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have hU2 : 0 ≤ ∑ t ∈ Finset.range (N + 1), u₂ t ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have hsum : ∑ t ∈ Finset.range (N + 1), e₁ t ^ 2 + ∑ t ∈ Finset.range (N + 1), e₂ t ^ 2 ≤
      43 ^ 2 * (∑ t ∈ Finset.range (N + 1), u₁ t ^ 2 + ∑ t ∈ Finset.range (N + 1), u₂ t ^ 2) := by
    rw [hE] at hx
    nlinarith
  unfold cutNorm
  simp only [Finset.sum_add_distrib]
  rw [add_zero]
  calc Real.sqrt (∑ t ∈ Finset.range (N + 1), e₁ t ^ 2 + ∑ t ∈ Finset.range (N + 1), e₂ t ^ 2)
      ≤ Real.sqrt (43 ^ 2 * (∑ t ∈ Finset.range (N + 1), u₁ t ^ 2 +
          ∑ t ∈ Finset.range (N + 1), u₂ t ^ 2)) := Real.sqrt_le_sqrt hsum
    _ = 43 * Real.sqrt (∑ t ∈ Finset.range (N + 1), u₁ t ^ 2 +
          ∑ t ∈ Finset.range (N + 1), u₂ t ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The two-point monotonicity of `T_{0,κ,f}` (`y ∈ T(x)` iff `x = z - u/κ`, `y = u`, `u ∈ f(z)`)
forces a total relation with `0 ∈ f(0)` to be the graph of a `[0, κ]`-slope-restricted function. -/
theorem slopeRestricted_of_relation (κ : ℝ) (hκ : 0 < κ) (R : ℝ → ℝ → Prop)
    (htot : ∀ x, ∃ y, R x y) (h0 : R 0 0)
    (hmono : ∀ z₁ w₁ z₂ w₂, R z₁ w₁ → R z₂ w₂ →
      0 ≤ (w₁ - w₂) * ((z₁ - w₁ / κ) - (z₂ - w₂ / κ))) :
    ∃ φ : ℝ → ℝ, SlopeRestricted κ φ ∧ ∀ x y, R x y ↔ y = φ x := by
  choose φ hφ using htot
  have key : ∀ z₁ z₂, 0 ≤ κ * (φ z₁ - φ z₂) * (z₁ - z₂) - (φ z₁ - φ z₂) ^ 2 := by
    intro z₁ z₂
    have h := hmono z₁ (φ z₁) z₂ (φ z₂) (hφ z₁) (hφ z₂)
    have e : (φ z₁ - φ z₂) * ((z₁ - φ z₁ / κ) - (z₂ - φ z₂ / κ)) * κ =
        κ * (φ z₁ - φ z₂) * (z₁ - z₂) - (φ z₁ - φ z₂) ^ 2 := by
      field_simp
      ring
    rw [← e]
    positivity
  have huniq : ∀ x y, R x y → y = φ x := by
    intro x y hxy
    have h := hmono x y x (φ x) hxy (hφ x)
    have e : (y - φ x) * ((x - y / κ) - (x - φ x / κ)) * κ = -(y - φ x) ^ 2 := by
      field_simp
      ring
    have : 0 ≤ -(y - φ x) ^ 2 := by rw [← e]; positivity
    nlinarith [sq_nonneg (y - φ x)]
  refine ⟨φ, ⟨(huniq 0 0 h0).symm, fun a b hab => ?_⟩, fun x y => ⟨huniq x y, ?_⟩⟩
  · have h := key b a
    have hba : 0 < b - a := sub_pos.mpr hab
    constructor
    · by_contra hneg
      rw [not_le] at hneg
      nlinarith [mul_pos (mul_pos hκ hba) (neg_pos.mpr hneg), sq_nonneg (φ b - φ a)]
    · by_contra hbig
      rw [not_le] at hbig
      have hd : 0 < φ b - φ a := lt_trans (mul_pos hκ hba) hbig
      nlinarith [mul_pos hd (sub_pos.mpr hbig)]
  · rintro rfl
    exact hφ x

/-- Conversely, the graph of a `[0, κ]`-slope-restricted function satisfies the two-point
monotonicity of `T_{0,κ,f}`. -/
theorem relation_of_slopeRestricted (κ : ℝ) (hκ : 0 < κ) (φ : ℝ → ℝ)
    (hφ : SlopeRestricted κ φ) (z₁ z₂ : ℝ) :
    0 ≤ (φ z₁ - φ z₂) * ((z₁ - φ z₁ / κ) - (z₂ - φ z₂ / κ)) := by
  have e : (φ z₁ - φ z₂) * ((z₁ - φ z₁ / κ) - (z₂ - φ z₂ / κ)) =
      (φ z₁ - φ z₂) * (κ * (z₁ - z₂) - (φ z₁ - φ z₂)) / κ := by
    field_simp
    ring
  rw [e]
  apply div_nonneg _ hκ.le
  rcases lt_trichotomy z₁ z₂ with h | h | h
  · obtain ⟨h1, h2⟩ := hφ.2 z₁ z₂ h
    nlinarith
  · subst h
    simp
  · obtain ⟨h1, h2⟩ := hφ.2 z₂ z₁ h
    nlinarith

end G1AbsStability
