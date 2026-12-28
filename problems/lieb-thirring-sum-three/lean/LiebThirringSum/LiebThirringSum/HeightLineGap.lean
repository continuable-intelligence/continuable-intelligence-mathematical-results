import LiebThirringSum.StationaryLevel

/-!
# The gap of the family certificates on the height line

On the height line `a = 3/26` of the trapezoid family (the line of `softPhi = φ_{13, 3/26}`), the
member `A = 117/11` carries `N = 9` particles per period and `X = A^{5/3} · 139/169`. There both
certificates of the family fail with an exact residual:

* every constant level: `3 N² π² F_P(N) < K₃^cl X³` for every `P`, since the stationary level
  `P = 9` is the largest and `F_9(9) = 285 = ∑_{k ≤ 9} k²` is the free Dirichlet sea of nine
  particles;
* the soft box certificate: `3 N² (∫ W φ² + ∑ λ) < K₃^cl X³`.

So the region of the family certified by the stationary level and by the cone of the soft box does
not contain the whole height line.

* `sineValue_nine`: `F_9(9) = 285`, in the form `sineValue 9 9 = π² · 285`;
* `heightNine_level_residual`, `heightNine_soft_residual`: the two residuals in closed form;
* `heightNine_certificates_fail`: the two residuals at the member `φ_{117/11, 3/26}`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

theorem sineValue_nine : sineValue 9 9 = π ^ 2 * 285 := by
  unfold sineValue
  norm_num

/-- Every constant level fails at `N = 9`, `X³ = (117/11)⁵ (139/169)³`. -/
theorem heightNine_level_residual (P : ℕ) :
    3 * (9 : ℝ) ^ 2 * sineValue P 9 < Kcl3 * ((117 / 11 : ℝ) ^ 5 * (139 / 169) ^ 3) := by
  have h1 := sineValue_le_floor (N := 9) (by norm_num) P
  have hf : ⌊(9 : ℝ)⌋₊ = 9 := Nat.floor_ofNat 9
  rw [hf, sineValue_nine] at h1
  have hπ : π ^ 2 < 98697 / 10000 := by
    have h3 := Real.pi_lt_d6
    have h0 := Real.pi_pos
    nlinarith
  have hK := Kcl3_gt_sharp
  norm_num
  nlinarith

/-- The soft box certificate fails at the same member. -/
theorem heightNine_soft_residual :
    3 * (9 : ℝ) ^ 2 * (16731 / 10 * 9 - 5746 / 5 * (117 / 11 * (1 / 4 - 4 * (3 / 26) / 3))
      - 115258684 / 10000) < Kcl3 * ((117 / 11 : ℝ) ^ 5 * (139 / 169) ^ 3) := by
  have hK := Kcl3_gt_sharp
  norm_num
  nlinarith

/-- At the member `φ_{117/11, 3/26}` of the height line, `N = 9` and both certificates of the
family fail with a negative residual. -/
theorem heightNine_certificates_fail :
    (∫ x in (0 : ℝ)..1, trapPhi (117 / 11) (3 / 26) x ^ 2) = 9 ∧
      (∀ P : ℕ, 3 * (∫ x in (0 : ℝ)..1, trapPhi (117 / 11) (3 / 26) x ^ 2) ^ 2
          * sineValue P (∫ x in (0 : ℝ)..1, trapPhi (117 / 11) (3 / 26) x ^ 2)
        < Kcl3 * (∫ x in (0 : ℝ)..1,
          (trapPhi (117 / 11) (3 / 26) x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3) ∧
      3 * (∫ x in (0 : ℝ)..1, trapPhi (117 / 11) (3 / 26) x ^ 2) ^ 2
          * ((∫ x in (0 : ℝ)..1, softW x * trapPhi (117 / 11) (3 / 26) x ^ 2)
            + ∑ i : Fin 11, softLam i)
        < Kcl3 * (∫ x in (0 : ℝ)..1,
          (trapPhi (117 / 11) (3 / 26) x ^ 2) ^ ((5 : ℝ) / 3)) ^ 3 := by
  have hA : (0 : ℝ) ≤ 117 / 11 := by norm_num
  have ha : (0 : ℝ) < 3 / 26 := by norm_num
  have ha2 : (3 / 26 : ℝ) ≤ 1 / 2 := by norm_num
  have ha8 : (3 / 26 : ℝ) ≤ 1 / 8 := by norm_num
  have hN : (117 / 11 : ℝ) * (1 - 4 * (3 / 26) / 3) = 9 := by norm_num
  have hq : (1 - 20 * (3 / 26 : ℝ) / 13) = 139 / 169 := by norm_num
  rw [trapPhi_sq_integral hA ha ha2, trapPhi_rpow_integral hA ha ha2,
    trapPhi_softW_integral hA ha ha8, softLam_sum, hN, hq, mul_pow, rpow_five_thirds_pow_three hA]
  refine ⟨rfl, heightNine_level_residual, ?_⟩
  have h := heightNine_soft_residual
  linarith

end LiebThirringSum
