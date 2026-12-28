import Mathlib

set_option autoImplicit false

/-!
# The angular partition of an orthonormal pair and the Gaussian vortex

For a pair `(u₁, u₂)` at a point with values `(a, b)`, `ρ = a² + b² ≠ 0`, gradients `g, h` and
exchange vector `j = a h - b g`, the pieces `χ_k(2φ) (u₁ + i u₂)` of a partition
`∑ χ_k² = 1` of the circle of angles have, with `c_k = χ_k(2φ)` and `d_k = χ_k'(2φ)`,
the gradients `(c_k g + (2 d_k a / ρ) j, c_k h + (2 d_k b / ρ) j)`; `angular_ims` is the pointwise
identity of the angular localisation: the squared gradients of the pieces add up to
`‖g‖² + ‖h‖² + 4 (∑ d_k²) ‖j‖² / ρ`.

`partition_bound`: if each piece has `⟨χ_k⁴⟩ - ⟨χ_k²⟩² ≤ C ⟨χ_k²⟩ ⟨χ_k'²⟩` (an inequality on the
circle, with `p_k = ⟨χ_k²⟩`, `q_k = ⟨χ_k⁴⟩`, `a_k = ⟨χ_k'²⟩`), then
`∑ q_k / (2 p_k) ≤ 1/2 + (C/2) M` whenever `∑ a_k ≤ M`.

`ang_vortex_le`: with `C = 4 + π²/3` and a single-function constant `0 < J ≤ 2π`, the angular bound
`∑ q_k / (2 p_k) - (8π / J) M` is at most `1/2`, and `3/4 < π √3 / J`
(`vortex_constants`).
-/

namespace LiebThirringSum

/-- The pointwise identity of the angular localisation of an orthonormal pair. -/
theorem angular_ims {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
    (a b : ℝ) (g h : E) (c d : Fin n → ℝ) (hc : ∑ k, c k ^ 2 = 1)
    (hcd : ∑ k, c k * d k = 0) (hρ : a ^ 2 + b ^ 2 ≠ 0) :
    ∑ k, (‖c k • g + (2 * d k * a / (a ^ 2 + b ^ 2)) • (a • h - b • g)‖ ^ 2
        + ‖c k • h + (2 * d k * b / (a ^ 2 + b ^ 2)) • (a • h - b • g)‖ ^ 2)
      = ‖g‖ ^ 2 + ‖h‖ ^ 2
        + 4 * (∑ k, d k ^ 2) * ‖a • h - b • g‖ ^ 2 / (a ^ 2 + b ^ 2) := by
  set j := a • h - b • g with hj
  set X := ‖g‖ ^ 2 + ‖h‖ ^ 2 with hX
  set Y := 4 * (a * @inner ℝ E _ g j + b * @inner ℝ E _ h j) / (a ^ 2 + b ^ 2) with hY
  set Z := 4 * ‖j‖ ^ 2 / (a ^ 2 + b ^ 2) with hZ
  have hk : ∀ k, ‖c k • g + (2 * d k * a / (a ^ 2 + b ^ 2)) • j‖ ^ 2
        + ‖c k • h + (2 * d k * b / (a ^ 2 + b ^ 2)) • j‖ ^ 2
      = c k ^ 2 * X + c k * d k * Y + d k ^ 2 * Z := by
    intro k
    rw [hX, hY, hZ]
    simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, hc, hcd, hZ]
  ring

/-- The partition bound: `∑ q_k / (2 p_k) ≤ 1/2 + (C/2) M` from the piecewise variance law
`q_k - p_k² ≤ C p_k a_k`, `∑ p_k = 1` and `∑ a_k ≤ M`. -/
theorem partition_bound {n : ℕ} (p q a : Fin n → ℝ) {C M : ℝ} (hp : ∀ k, 0 < p k)
    (hsum : ∑ k, p k = 1) (hvar : ∀ k, q k - p k ^ 2 ≤ C * p k * a k) (hC : 0 ≤ C)
    (ha : ∑ k, a k ≤ M) :
    ∑ k, q k / (2 * p k) ≤ 1 / 2 + C / 2 * M := by
  have h1 : ∀ k, q k / (2 * p k) ≤ p k / 2 + C / 2 * a k := by
    intro k
    have hp0 := hp k
    rw [div_le_iff₀ (by positivity)]
    have e : (p k / 2 + C / 2 * a k) * (2 * p k) = p k ^ 2 + C * p k * a k := by ring
    rw [e]
    linarith [hvar k]
  calc ∑ k, q k / (2 * p k) ≤ ∑ k, (p k / 2 + C / 2 * a k) :=
        Finset.sum_le_sum fun k _ ↦ h1 k
    _ = (∑ k, p k) / 2 + C / 2 * ∑ k, a k := by
        rw [Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    _ ≤ 1 / 2 + C / 2 * M := by
        rw [hsum]
        have := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ C / 2)
        linarith

/-- For a single-function constant `0 < J ≤ 2π`: `(4 + π²/3)/2 < 8π/J` and `3/4 < π √3 / J`. -/
theorem vortex_constants {J : ℝ} (hJ0 : 0 < J) (hJ : J ≤ 2 * Real.pi) :
    (4 + Real.pi ^ 2 / 3) / 2 < 8 * Real.pi / J ∧ 3 / 4 < Real.pi * Real.sqrt 3 / J := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d2
  have hs : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  constructor
  · rw [lt_div_iff₀ hJ0]
    nlinarith
  · rw [lt_div_iff₀ hJ0]
    nlinarith

/-- The angular bound at the Gaussian vortex: with `C = 4 + π²/3` and `0 < J ≤ 2π`,
`∑ q_k / (2 p_k) - (8π / J) M ≤ 1/2`. -/
theorem ang_vortex_le {n : ℕ} (p q a : Fin n → ℝ) {M J : ℝ} (hp : ∀ k, 0 < p k)
    (hsum : ∑ k, p k = 1)
    (hvar : ∀ k, q k - p k ^ 2 ≤ (4 + Real.pi ^ 2 / 3) * p k * a k)
    (ha : ∑ k, a k ≤ M) (hM : 0 ≤ M) (hJ0 : 0 < J) (hJ : J ≤ 2 * Real.pi) :
    ∑ k, q k / (2 * p k) - 8 * Real.pi / J * M ≤ 1 / 2 := by
  have hb := partition_bound p q a hp hsum hvar (by positivity) ha
  have hc := (vortex_constants hJ0 hJ).1
  have := mul_le_mul_of_nonneg_right hc.le hM
  linarith

end LiebThirringSum
