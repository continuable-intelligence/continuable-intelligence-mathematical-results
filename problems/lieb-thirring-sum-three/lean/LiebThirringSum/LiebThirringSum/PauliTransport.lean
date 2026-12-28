import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Transport of the Pauli product along a window value

For a positive profile `r` with `r'' = 4 r (A - β r^{2/3})` the Pauli product
`Q = A r² - (3β/4) r^{8/3} - r'²/4` has derivative `A' r²`. Hence `Q` is constant on an
interval where the window value `A` is constant, and `A` is stationary wherever `Q` is
locally constant.
-/

open Set Real

namespace LiebThirringSum

/-- The transport law `Q' = A' r²` of the Pauli product. -/
theorem pauli_product_hasDerivAt {r r₁ r₂ A A₁ : ℝ → ℝ} {β x : ℝ} (hr : 0 < r x)
    (h₀ : HasDerivAt r (r₁ x) x) (h₁ : HasDerivAt r₁ (r₂ x) x)
    (hA : HasDerivAt A (A₁ x) x)
    (hode : r₂ x = 4 * r x * (A x - β * r x ^ (2 / 3 : ℝ))) :
    HasDerivAt (fun y ↦ A y * r y ^ 2 - 3 * β / 4 * r y ^ (8 / 3 : ℝ) - r₁ y ^ 2 / 4)
      (A₁ x * r x ^ 2) x := by
  have h83 : HasDerivAt (fun y ↦ r y ^ (8 / 3 : ℝ))
      (r₁ x * (8 / 3 : ℝ) * r x ^ ((8 / 3 : ℝ) - 1)) x :=
    h₀.rpow_const (Or.inl hr.ne')
  have hQ := ((hA.mul (h₀.mul h₀)).sub (h83.const_mul (3 * β / 4))).sub
    ((h₁.mul h₁).div_const 4)
  have hQ₂ := hQ.congr_of_eventuallyEq
    (f₁ := fun y ↦ A y * r y ^ 2 - 3 * β / 4 * r y ^ (8 / 3 : ℝ) - r₁ y ^ 2 / 4)
    (Filter.Eventually.of_forall fun y ↦ by simp only [Pi.mul_apply, Pi.sub_apply]; ring)
  have e53 : r x ^ ((8 / 3 : ℝ) - 1) = r x ^ (2 / 3 : ℝ) * r x := by
    rw [show (8 / 3 : ℝ) - 1 = 2 / 3 + 1 by norm_num, Real.rpow_add_one hr.ne']
  refine hQ₂.congr_deriv ?_
  rw [e53, hode, Pi.mul_apply]
  ring

/-- On an interval where the window value is stationary, the Pauli product is constant. -/
theorem pauli_product_eq_of_window_stationary {r r₁ r₂ A A₁ : ℝ → ℝ} {β a b : ℝ}
    (hab : a ≤ b) (hr : ∀ y ∈ Icc a b, 0 < r y)
    (h₀ : ∀ y ∈ Icc a b, HasDerivAt r (r₁ y) y) (h₁ : ∀ y ∈ Icc a b, HasDerivAt r₁ (r₂ y) y)
    (hA : ∀ y ∈ Icc a b, HasDerivAt A (A₁ y) y)
    (hode : ∀ y ∈ Icc a b, r₂ y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (hA₀ : ∀ y ∈ Ioo a b, A₁ y = 0) :
    A a * r a ^ 2 - 3 * β / 4 * r a ^ (8 / 3 : ℝ) - r₁ a ^ 2 / 4
      = A b * r b ^ 2 - 3 * β / 4 * r b ^ (8 / 3 : ℝ) - r₁ b ^ 2 / 4 := by
  rcases hab.eq_or_lt with h | h
  · rw [h]
  have hd : ∀ y ∈ Icc a b, HasDerivAt
      (fun y ↦ A y * r y ^ 2 - 3 * β / 4 * r y ^ (8 / 3 : ℝ) - r₁ y ^ 2 / 4)
      (A₁ y * r y ^ 2) y := fun y hy ↦
    pauli_product_hasDerivAt (hr y hy) (h₀ y hy) (h₁ y hy) (hA y hy) (hode y hy)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun y ↦ A y * r y ^ 2 - 3 * β / 4 * r y ^ (8 / 3 : ℝ) - r₁ y ^ 2 / 4)
    (fun y ↦ A₁ y * r y ^ 2) h
    (fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ hd y (Ioo_subset_Icc_self hy))
  rw [hA₀ c hc, zero_mul] at hslope
  have hba : b - a ≠ 0 := sub_ne_zero.mpr h.ne'
  rcases div_eq_zero_iff.mp hslope.symm with h₂ | h₂
  · linarith
  · exact absurd h₂ hba

/-- Where the Pauli product is locally constant, the window value is stationary. -/
theorem window_stationary_of_pauli_product_const {r r₁ r₂ A A₁ : ℝ → ℝ} {β x c : ℝ}
    (hr : 0 < r x) (h₀ : HasDerivAt r (r₁ x) x) (h₁ : HasDerivAt r₁ (r₂ x) x)
    (hA : HasDerivAt A (A₁ x) x)
    (hode : r₂ x = 4 * r x * (A x - β * r x ^ (2 / 3 : ℝ)))
    (hQ : ∀ᶠ y in nhds x,
      A y * r y ^ 2 - 3 * β / 4 * r y ^ (8 / 3 : ℝ) - r₁ y ^ 2 / 4 = c) :
    A₁ x = 0 := by
  have hd := pauli_product_hasDerivAt hr h₀ h₁ hA hode
  have hc : HasDerivAt
      (fun y ↦ A y * r y ^ 2 - 3 * β / 4 * r y ^ (8 / 3 : ℝ) - r₁ y ^ 2 / 4) 0 x :=
    (hasDerivAt_const x c).congr_of_eventuallyEq hQ
  have h0 := hd.unique hc
  have hr2 : r x ^ 2 ≠ 0 := pow_ne_zero 2 hr.ne'
  rcases mul_eq_zero.mp h0 with h | h
  · exact h
  · exact absurd h hr2

end LiebThirringSum
