import BorceaDegreeFour.Nearest

set_option autoImplicit false

/-!
# K4 when the zero is a geometric median

`exists_critical_cube_le`: `4 ∏_j (a - w_j) = (a - x)(a - y)(a - z)` for the critical points `w_j`
of a quartic with zeros `a, x, y, z`, so the nearest critical point has
`4 ‖a - ζ‖³ ≤ ‖a - x‖ ‖a - y‖ ‖a - z‖`. With AM-GM (`amgm_three`, `le_of_cube_le`) this gives
`‖a - ζ‖ ≤ (‖a - x‖ + ‖a - y‖ + ‖a - z‖)/4`, which is `σ_1(F)` when `a` is a geometric median of the
zeros (`exists_critical_of_median`); the step loses the factor `(16/27)^{1/3}`.
-/

namespace BorceaDegreeFour

open Polynomial

/-- Product of the critical distances: with the zeros `a, x, y, z`, some critical point `ζ` has
`64 ‖a - ζ‖³ ≤ 16 ‖a - x‖ ‖a - y‖ ‖a - z‖` (from `4 ∏ (a - w_j) = (a - x)(a - y)(a - z)`). -/
theorem exists_critical_cube_le (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) :
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ^ 3 ≤ ‖a - x‖ * ‖a - y‖ * ‖a - z‖ := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  have hcard : Multiset.card F.roots = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hr] at hfac
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton,
    Multiset.prod_singleton] at hfac
  set l := F.leadingCoeff
  set Q : ℂ[X] := C 4 * X ^ 3 + C (-(3 * (a + x + y + z))) * X ^ 2
    + C (2 * (a * x + a * y + a * z + x * y + x * z + y * z)) * X
    + C (-(a * x * y + a * x * z + a * y * z + x * y * z)) with hQ_def
  have hder : derivative F = C l * Q := by
    rw [← hfac, hQ_def]
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, sub_zero,
      zero_mul, zero_add, mul_one]
    simp only [map_add, map_mul, map_neg, C_ofNat]
    ring
  have hl : l ≠ 0 := leadingCoeff_ne_zero.mpr hF0
  have hd0 : derivative F ≠ 0 := derivative_ne_zero.mpr (by rw [hF]; norm_num)
  have hQ3 : Q.natDegree = 3 := natDegree_cubic (by norm_num)
  have hQl : Q.leadingCoeff = 4 := leadingCoeff_cubic (by norm_num)
  have hQcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hQfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hQcard
  rw [hQ3] at hQcard
  obtain ⟨w₁, w₂, w₃, hroots⟩ := Multiset.card_eq_three.mp hQcard
  rw [hroots, hQl] at hQfac
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hQfac
  have hev := congrArg (eval a) hQfac
  simp only [hQ_def, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub] at hev
  have hprod : 4 * ((a - w₁) * (a - w₂) * (a - w₃)) = (a - x) * (a - y) * (a - z) := by
    linear_combination hev
  have hn : 4 * (‖a - w₁‖ * ‖a - w₂‖ * ‖a - w₃‖) = ‖a - x‖ * ‖a - y‖ * ‖a - z‖ := by
    have := congrArg norm hprod
    simp only [norm_mul] at this
    simpa using this
  have hcrit : ∀ w : ℂ, w ∈ Q.roots → w ∈ (derivative F).roots := by
    intro w hw
    have hQ0 : Q ≠ 0 := by intro h; rw [h] at hQ3; simp at hQ3
    rw [mem_roots hd0, IsRoot, hder, eval_mul, (mem_roots hQ0).mp hw, mul_zero]
  have n1 := norm_nonneg (a - w₁)
  have n2 := norm_nonneg (a - w₂)
  have n3 := norm_nonneg (a - w₃)
  set m := min (min ‖a - w₁‖ ‖a - w₂‖) ‖a - w₃‖ with hm
  have hm1 : m ≤ ‖a - w₁‖ := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ ‖a - w₂‖ := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ ‖a - w₃‖ := min_le_right _ _
  have hm0 : 0 ≤ m := le_min (le_min n1 n2) n3
  have hcube : m * m * m ≤ ‖a - w₁‖ * ‖a - w₂‖ * ‖a - w₃‖ :=
    mul_le_mul (mul_le_mul hm1 hm2 hm0 n1) hm3 hm0 (mul_nonneg n1 n2)
  have hfin : 4 * m ^ 3 ≤ ‖a - x‖ * ‖a - y‖ * ‖a - z‖ := by rw [← hn]; nlinarith
  have hmem : m = ‖a - w₁‖ ∨ m = ‖a - w₂‖ ∨ m = ‖a - w₃‖ := by
    rcases min_choice (min ‖a - w₁‖ ‖a - w₂‖) ‖a - w₃‖ with h | h
    · rcases min_choice ‖a - w₁‖ ‖a - w₂‖ with h' | h'
      · left; rw [hm, h, h']
      · right; left; rw [hm, h, h']
    · right; right; rw [hm, h]
  rcases hmem with h | h | h
  · exact ⟨w₁, hcrit w₁ (by rw [hroots]; simp), by rw [← h]; exact hfin⟩
  · exact ⟨w₂, hcrit w₂ (by rw [hroots]; simp), by rw [← h]; exact hfin⟩
  · exact ⟨w₃, hcrit w₃ (by rw [hroots]; simp), by rw [← h]; exact hfin⟩

/-- Arithmetic-geometric mean inequality for three nonnegative reals, cubed. -/
lemma amgm_three (p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    27 * (p * q * r) ≤ (p + q + r) ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hp hq) hr) (sq_nonneg (p - q)),
    mul_nonneg (add_nonneg (add_nonneg hp hq) hr) (sq_nonneg (q - r)),
    mul_nonneg (add_nonneg (add_nonneg hp hq) hr) (sq_nonneg (r - p)),
    mul_nonneg hp (sq_nonneg (q - r)), mul_nonneg hq (sq_nonneg (r - p)),
    mul_nonneg hr (sq_nonneg (p - q))]

/-- `4 m³ ≤ p q r` with nonnegative `p, q, r` gives `m ≤ (p + q + r)/4` (with the factor
`(16/27)^{1/3} < 1` to spare). -/
lemma le_of_cube_le (m p q r : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : 4 * m ^ 3 ≤ p * q * r) : m ≤ (p + q + r) / 4 := by
  by_contra hlt
  push Not at hlt
  have hs : 0 ≤ (p + q + r) / 4 := by positivity
  have h3 : ((p + q + r) / 4) ^ 3 < m ^ 3 := pow_lt_pow_left₀ hlt hs (by norm_num)
  have := amgm_three p q r hp hq hr
  have hpqr : 0 ≤ p * q * r := by positivity
  nlinarith

/-- K4 at a geometric median: if the zero `a` minimizes the mean distance to the zeros, then some
critical point lies within `σ_1(F)` of `a` (product of the critical distances, AM-GM). -/
theorem exists_critical_of_median (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) (hmed : ∀ c : ℂ, meanDist F a ≤ meanDist F c) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F := by
  obtain ⟨ζ, hζ, hc⟩ := exists_critical_cube_le F hF a x y z hr
  refine ⟨ζ, hζ, le_trans ?_ (le_pVariance_one F _ hmed)⟩
  have hmd : meanDist F a = (‖a - x‖ + ‖a - y‖ + ‖a - z‖) / 4 := by
    unfold meanDist
    rw [hr, hF]
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton, sub_self, norm_zero, zero_add]
    rw [norm_sub_rev x a, norm_sub_rev y a, norm_sub_rev z a]
    push_cast
    ring
  rw [hmd]
  exact le_of_cube_le _ _ _ _ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hc

end BorceaDegreeFour
