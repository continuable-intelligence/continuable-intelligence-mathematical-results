import BorceaDegreeFour.Newton

set_option autoImplicit false

/-!
# A root test for a quadratic without the degenerate factor of Schur-Cohn

The test GQ (`exists_root_of_gform`, Lemma 6(b) of the note). For `A J² + B J - C` with `A ≠ 0`
and zeros `k₁, k₂`, `‖B‖² + ‖B² + 4AC‖ = 2‖A‖²(‖k₁‖² + ‖k₂‖²)` (parallelogram law) and
`‖C‖ = ‖A‖‖k₁k₂‖`, so
`‖A‖²R⁴ + ‖C‖² - R²(‖B‖² + ‖B² + 4AC‖)/2 = ‖A‖²(R² - ‖k₁‖²)(R² - ‖k₂‖²)`. If this is `≤ 0`,
some zero has `‖J‖ ≤ R`.
-/

namespace BorceaDegreeFour

/-- The test GQ (Lemma 6(b) of the note): `‖A‖²R⁴ + ‖C‖² ≤ R²(‖B‖² + ‖B² + 4AC‖)/2` and
`A ≠ 0` give a zero `J` of `A J² + B J - C` with `‖J‖ ≤ R`. -/
theorem exists_root_of_gform (A B C : ℂ) (hA : A ≠ 0) (R : ℝ) (hR : 0 ≤ R)
    (h : ‖A‖ ^ 2 * R ^ 4 + ‖C‖ ^ 2 ≤ R ^ 2 * (‖B‖ ^ 2 + ‖B ^ 2 + 4 * A * C‖) / 2) :
    ∃ J : ℂ, A * J ^ 2 + B * J - C = 0 ∧ ‖J‖ ≤ R := by
  obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_eq_mul_self (B ^ 2 + 4 * A * C)
  set k₁ : ℂ := (-B + δ) / (2 * A) with hk₁
  set k₂ : ℂ := (-B - δ) / (2 * A) with hk₂
  have h2A : (2 : ℂ) * A ≠ 0 := mul_ne_zero two_ne_zero hA
  have e₁ : 2 * A * k₁ = -B + δ := by rw [hk₁]; field_simp
  have e₂ : 2 * A * k₂ = -B - δ := by rw [hk₂]; field_simp
  have hs : B = -A * (k₁ + k₂) := by linear_combination (e₁ + e₂) / 2
  have h4 : A * (4 * (C + A * (k₁ * k₂))) = 0 := by
    linear_combination (2 * A * k₂) * e₁ + (-B + δ) * e₂ + hδ
  have hp : C = -A * (k₁ * k₂) := by
    have := (mul_eq_zero.mp h4).resolve_left hA
    linear_combination this / 4
  have hd : B ^ 2 + 4 * A * C = A ^ 2 * (k₁ - k₂) ^ 2 := by rw [hs, hp]; ring
  have hroot : ∀ k : ℂ, A * k ^ 2 + B * k - C = A * ((k - k₁) * (k - k₂)) := by
    intro k; rw [hs, hp]; ring
  have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have e1 : ‖B‖ ^ 2 + ‖B ^ 2 + 4 * A * C‖ = 2 * ‖A‖ ^ 2 * (‖k₁‖ ^ 2 + ‖k₂‖ ^ 2) := by
    have par := parallelogram_law_with_norm ℝ k₁ k₂
    rw [hd, hs, norm_mul, norm_mul, norm_neg, norm_pow, norm_pow]
    nlinarith [par]
  have e2 : ‖C‖ = ‖A‖ * (‖k₁‖ * ‖k₂‖) := by rw [hp, norm_mul, norm_neg, norm_mul]
  have key : ‖A‖ ^ 2 * ((R ^ 2 - ‖k₁‖ ^ 2) * (R ^ 2 - ‖k₂‖ ^ 2)) ≤ 0 := by
    rw [e1, e2] at h; nlinarith [h]
  have hle : (R ^ 2 - ‖k₁‖ ^ 2) * (R ^ 2 - ‖k₂‖ ^ 2) ≤ 0 := by
    by_contra hc
    push Not at hc
    have : 0 < ‖A‖ ^ 2 * ((R ^ 2 - ‖k₁‖ ^ 2) * (R ^ 2 - ‖k₂‖ ^ 2)) := by positivity
    linarith
  by_cases h1 : ‖k₁‖ ≤ R
  · exact ⟨k₁, by rw [hroot]; ring, h1⟩
  · push Not at h1
    refine ⟨k₂, by rw [hroot]; ring, ?_⟩
    by_contra h2
    push Not at h2
    have a1 : R ^ 2 < ‖k₁‖ ^ 2 := by nlinarith [norm_nonneg k₁]
    have a2 : R ^ 2 < ‖k₂‖ ^ 2 := by nlinarith [norm_nonneg k₂]
    nlinarith

end BorceaDegreeFour
