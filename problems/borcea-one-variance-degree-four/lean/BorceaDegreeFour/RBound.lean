import BorceaDegreeFour.Residual

set_option autoImplicit false

/-!
# The `F''/F'` certificate

For pairwise distinct zeros `z_0, …, z_3` put `r_k = ∑_{l ≠ k} 1/(z_k - z_l) = F''(z_k)/(2F'(z_k))`
(`rsum`). Then:

* `le_pVariance_of_rsum`: if `ρ ‖r_k‖ ≤ 3/2` for all four zeros, then `ρ ≤ σ_1(F)`. Dual certificate
  `u_k = (2ρ/3) conj(r_k)`: `‖u_k‖ ≤ 1`, `∑ u_k = 0` (`∑_k r_k = 0`, antisymmetry), and
  `∑_k r_k (z_k - c) = 6` for every center `c` (`rsum_identity`).
* `exists_critical_mul_rsum_le`: some critical point `ζ` has `‖a - ζ‖ ‖r_a‖ ≤ 3/2`, because
  `∑_j 1/(a - w_j) = F''(a)/F'(a) = 2 r_a` over the three critical points.
* `exists_critical_of_rsum_max`: K4 holds at a zero `a` with `‖r_k‖ ≤ ‖r_a‖` for all zeros.
-/

namespace BorceaDegreeFour

open Polynomial

/-- `r = ∑_{l ≠ k} 1/(z_k - z_l)` at the zero `p` with the other zeros `q, s, t`. -/
noncomputable def rsum (p q s t : ℂ) : ℂ := 1 / (p - q) + 1 / (p - s) + 1 / (p - t)

lemma rsum_identity (a x y z c : ℂ) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hxy : x ≠ y)
    (hxz : x ≠ z) (hyz : y ≠ z) :
    rsum a x y z * (a - c) + rsum x a y z * (x - c) + rsum y a x z * (y - c)
      + rsum z a x y * (z - c) = 6 := by
  have h1 : a - x ≠ 0 := sub_ne_zero.mpr hax
  have h2 : a - y ≠ 0 := sub_ne_zero.mpr hay
  have h3 : a - z ≠ 0 := sub_ne_zero.mpr haz
  have h4 : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have h5 : x - z ≠ 0 := sub_ne_zero.mpr hxz
  have h6 : y - z ≠ 0 := sub_ne_zero.mpr hyz
  have h1' : x - a ≠ 0 := sub_ne_zero.mpr hax.symm
  have h2' : y - a ≠ 0 := sub_ne_zero.mpr hay.symm
  have h3' : z - a ≠ 0 := sub_ne_zero.mpr haz.symm
  have h4' : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have h5' : z - x ≠ 0 := sub_ne_zero.mpr hxz.symm
  have h6' : z - y ≠ 0 := sub_ne_zero.mpr hyz.symm
  unfold rsum
  field_simp
  ring

lemma meanDist_four (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) (c : ℂ) :
    meanDist F c = (‖a - c‖ + ‖x - c‖ + ‖y - c‖ + ‖z - c‖) / 4 := by
  unfold meanDist
  rw [hr, hF]
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton]
  push_cast
  ring

/-- One zero's share: `(2ρ/3) ‖r‖ ≤ 1` gives `Re((2ρ/3) r (p - c)) ≤ ‖p - c‖`. -/
lemma rshare_le (r p c : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (h : ρ * ‖r‖ ≤ 3 / 2) :
    ((2 * ρ / 3 : ℝ) * (r * (p - c))).re ≤ ‖p - c‖ := by
  calc ((2 * ρ / 3 : ℝ) * (r * (p - c))).re ≤ ‖((2 * ρ / 3 : ℝ) : ℂ) * (r * (p - c))‖ :=
        Complex.re_le_norm _
    _ = (2 * ρ / 3) * ‖r‖ * ‖p - c‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; ring
    _ ≤ 1 * ‖p - c‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _); linarith
    _ = ‖p - c‖ := one_mul _

/-- The `F''/F'` certificate: `ρ ‖r_k‖ ≤ 3/2` at all four zeros gives `ρ ≤ σ_1(F)`. -/
theorem le_pVariance_of_rsum (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (ha : ρ * ‖rsum a x y z‖ ≤ 3 / 2) (hx : ρ * ‖rsum x a y z‖ ≤ 3 / 2)
    (hy : ρ * ‖rsum y a x z‖ ≤ 3 / 2) (hz : ρ * ‖rsum z a x y‖ ≤ 3 / 2) :
    ρ ≤ pVariance 1 F := by
  apply le_pVariance_one
  intro c
  rw [meanDist_four F hF a x y z hr c]
  have hid := rsum_identity a x y z c hax hay haz hxy hxz hyz
  have key : ((2 * ρ / 3 : ℝ) * (rsum a x y z * (a - c))).re
      + ((2 * ρ / 3 : ℝ) * (rsum x a y z * (x - c))).re
      + ((2 * ρ / 3 : ℝ) * (rsum y a x z * (y - c))).re
      + ((2 * ρ / 3 : ℝ) * (rsum z a x y * (z - c))).re = 4 * ρ := by
    rw [← Complex.add_re, ← Complex.add_re, ← Complex.add_re, ← mul_add, ← mul_add, ← mul_add,
      hid]
    simp only [Complex.re_ofReal_mul]
    norm_num
    ring
  have e1 := rshare_le _ a c ρ hρ ha
  have e2 := rshare_le _ x c ρ hρ hx
  have e3 := rshare_le _ y c ρ hρ hy
  have e4 := rshare_le _ z c ρ hρ hz
  linarith

/-- The critical points against `r_a`: some critical point `ζ` has `‖a - ζ‖ ‖r_a‖ ≤ 3/2`
(`∑_j 1/(a - w_j) = 2 r_a`). -/
theorem exists_critical_mul_rsum_le (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) :
    ∃ ζ ∈ (derivative F).roots, ∀ w ∈ (derivative F).roots, ‖a - ζ‖ ≤ ‖a - w‖ ∧
      ‖a - ζ‖ * ‖rsum a x y z‖ ≤ 3 / 2 := by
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
  have hQ0 : Q ≠ 0 := by intro h; rw [h] at hQ3; simp at hQ3
  have hQcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hQfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hQcard
  rw [hQ3] at hQcard
  obtain ⟨w₁, w₂, w₃, hroots⟩ := Multiset.card_eq_three.mp hQcard
  rw [hroots, hQl] at hQfac
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hQfac
  have hev := congrArg (eval a) hQfac
  simp only [hQ_def, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub] at hev
  have hdev := congrArg (fun p => eval a (derivative p)) hQfac
  simp only [hQ_def, derivative_mul, derivative_C, derivative_sub, derivative_X,
    derivative_add, derivative_X_pow, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    zero_mul, zero_add, sub_zero, mul_one, eval_one, eval_zero] at hdev
  have h1 : a - x ≠ 0 := sub_ne_zero.mpr hax
  have h2 : a - y ≠ 0 := sub_ne_zero.mpr hay
  have h3 : a - z ≠ 0 := sub_ne_zero.mpr haz
  have hprod : 4 * ((a - w₁) * (a - w₂) * (a - w₃)) = (a - x) * (a - y) * (a - z) := by
    linear_combination hev
  have hw1 : a - w₁ ≠ 0 := by
    intro h; apply mul_ne_zero (mul_ne_zero h1 h2) h3; rw [← hprod, h]; ring
  have hw2 : a - w₂ ≠ 0 := by
    intro h; apply mul_ne_zero (mul_ne_zero h1 h2) h3; rw [← hprod, h]; ring
  have hw3 : a - w₃ ≠ 0 := by
    intro h; apply mul_ne_zero (mul_ne_zero h1 h2) h3; rw [← hprod, h]; ring
  have hsum : 1 / (a - w₁) + 1 / (a - w₂) + 1 / (a - w₃) = 2 * rsum a x y z := by
    unfold rsum
    rw [div_add_div _ _ hw1 hw2, div_add_div _ _ (mul_ne_zero hw1 hw2) hw3,
      div_add_div _ _ h1 h2, div_add_div _ _ (mul_ne_zero h1 h2) h3, mul_div_assoc',
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hw1 hw2) hw3) (mul_ne_zero (mul_ne_zero h1 h2) h3)]
    norm_num at hdev
    linear_combination ((a - x) * (a - y) * (a - z) / 4) * hdev
      - (((a - x) * (a - y) + (a - x) * (a - z) + (a - y) * (a - z)) / 2) * hev
  have hcrit : ∀ w : ℂ, w ∈ Q.roots → w ∈ (derivative F).roots := by
    intro w hw
    rw [mem_roots hd0, IsRoot, hder, eval_mul, (mem_roots hQ0).mp hw, mul_zero]
  have hcrit' : ∀ w ∈ (derivative F).roots, w = w₁ ∨ w = w₂ ∨ w = w₃ := by
    intro w hw
    have hw' : (derivative F).eval w = 0 := (mem_roots hd0).mp hw
    rw [hder, eval_mul] at hw'
    have hQw : Q.eval w = 0 := (mul_eq_zero.mp hw').resolve_left (by simpa using hl)
    have : w ∈ Q.roots := (mem_roots hQ0).mpr hQw
    rw [hroots] at this
    simpa using this
  set m := min (min ‖a - w₁‖ ‖a - w₂‖) ‖a - w₃‖ with hm
  have hm1 : m ≤ ‖a - w₁‖ := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ ‖a - w₂‖ := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ ‖a - w₃‖ := min_le_right _ _
  have hp1 : 0 < ‖a - w₁‖ := norm_pos_iff.mpr hw1
  have hp2 : 0 < ‖a - w₂‖ := norm_pos_iff.mpr hw2
  have hp3 : 0 < ‖a - w₃‖ := norm_pos_iff.mpr hw3
  have hm0 : 0 ≤ m := le_min (le_min hp1.le hp2.le) hp3.le
  have hbound : m * ‖rsum a x y z‖ ≤ 3 / 2 := by
    have hn : ‖2 * rsum a x y z‖ ≤ 1 / ‖a - w₁‖ + 1 / ‖a - w₂‖ + 1 / ‖a - w₃‖ := by
      rw [← hsum]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ?_ ?_)) ?_) <;> simp
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by simp] at hn
    have t1 : m * (1 / ‖a - w₁‖) ≤ 1 := by rw [mul_one_div, div_le_one hp1]; exact hm1
    have t2 : m * (1 / ‖a - w₂‖) ≤ 1 := by rw [mul_one_div, div_le_one hp2]; exact hm2
    have t3 : m * (1 / ‖a - w₃‖) ≤ 1 := by rw [mul_one_div, div_le_one hp3]; exact hm3
    nlinarith [mul_le_mul_of_nonneg_left hn hm0]
  have hmin : ∀ w ∈ (derivative F).roots, m ≤ ‖a - w‖ := by
    intro w hw
    rcases hcrit' w hw with rfl | rfl | rfl
    · exact hm1
    · exact hm2
    · exact hm3
  have hmem : m = ‖a - w₁‖ ∨ m = ‖a - w₂‖ ∨ m = ‖a - w₃‖ := by
    rcases min_choice (min ‖a - w₁‖ ‖a - w₂‖) ‖a - w₃‖ with h | h
    · rcases min_choice ‖a - w₁‖ ‖a - w₂‖ with h' | h'
      · left; rw [hm, h, h']
      · right; left; rw [hm, h, h']
    · right; right; rw [hm, h]
  rcases hmem with h | h | h
  · exact ⟨w₁, hcrit w₁ (by rw [hroots]; simp), fun w hw => ⟨h ▸ hmin w hw, h ▸ hbound⟩⟩
  · exact ⟨w₂, hcrit w₂ (by rw [hroots]; simp), fun w hw => ⟨h ▸ hmin w hw, h ▸ hbound⟩⟩
  · exact ⟨w₃, hcrit w₃ (by rw [hroots]; simp), fun w hw => ⟨h ▸ hmin w hw, h ▸ hbound⟩⟩

/-- K4 at a zero with the largest `‖r‖`: if `‖r_k‖ ≤ ‖r_a‖` at the other three zeros, then some
critical point is within `σ_1(F)` of `a`. -/
theorem exists_critical_of_rsum_max (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : ‖rsum x a y z‖ ≤ ‖rsum a x y z‖) (hy : ‖rsum y a x z‖ ≤ ‖rsum a x y z‖)
    (hz : ‖rsum z a x y‖ ≤ ‖rsum a x y z‖) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F := by
  obtain ⟨ζ, hζ, hall⟩ := exists_critical_mul_rsum_le F hF a x y z hr hax hay haz
  have hb := (hall ζ hζ).2
  have h0 := norm_nonneg (a - ζ)
  refine ⟨ζ, hζ, le_pVariance_of_rsum F hF a x y z hr hax hay haz hxy hxz hyz _ h0 hb ?_ ?_ ?_⟩
  · exact (mul_le_mul_of_nonneg_left hx h0).trans hb
  · exact (mul_le_mul_of_nonneg_left hy h0).trans hb
  · exact (mul_le_mul_of_nonneg_left hz h0).trans hb

end BorceaDegreeFour
