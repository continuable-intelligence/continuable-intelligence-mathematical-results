import BorceaDegreeFour.WalshThree
import BorceaDegreeFour.Split

set_option autoImplicit false

/-!
# Laguerre's disk test: three zeros in a disk that does not contain the fourth

Laguerre's theorem in degree three with the zeros inside a closed disk (`laguerre_in`; the
Laguerre quantity `lag` of `Walsh.lean` is concave seen from a point outside the disk,
`lag_avg_three_out`). For a quartic with zeros `a, x, y, z` write `G = (z - x)(z - y)(z - z₀)`;
at a critical point `w`, `G(w) + (w - a) G'(w) = 0`, which is the polar derivative of `G` with pole
`a + 4(w - a)` vanishing at `w`. So if `x, y, z ∈ D(c, R)` and `w ∉ D(c, R)`, then
`a + 4(w - a) ∈ D(c, R)` and `4 |a - w| ≤ |a - c| + R` (the step used in Lemma 15 of the note).
If all three critical points were in the disk, the product identity
`4 ∏ (a - w_j) = (a - x)(a - y)(a - z)` would force `|a - x||a - y||a - z| ≥ 4 (|a - c| - R)^3`.

Corollaries in the two cases of `Split.lean`: the triangle case with the disk about `p` and the
convex case with the disk about the meeting point of the diagonals; in both,
`|a - c| + R ≤ 4 σ_1(F)`. The (1,3) equality object `z(z - 1)^3` is the centre of this regime
(`x = y = z = c`, `R = 0`). The main theorems use only the Laguerre step of this module.
-/

namespace BorceaDegreeFour

open Polynomial

/-- A zero `r` in the closed disk `‖z‖ ≤ R`, seen from `w ≠ r`, has Laguerre quantity `≥ 1`. -/
lemma one_le_lag (R : ℝ) (w r : ℂ) (hr : ‖r‖ ≤ R) (hwr : w - r ≠ 0) :
    1 ≤ lag R w (w - r)⁻¹ := by
  have key := norm_sq_mul_inv w r hwr
  have h2 : ‖r‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg r]
  have h3 : ‖r‖ ^ 2 * ‖(w - r)⁻¹‖ ^ 2 ≤ R ^ 2 * ‖(w - r)⁻¹‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  unfold lag
  nlinarith

/-- Converse: Laguerre quantity `≥ 1` at `(w - ζ)⁻¹` puts `ζ` in the closed disk. -/
lemma norm_le_of_lag (R : ℝ) (hR : 0 ≤ R) (w ζ : ℂ) (hwz : w - ζ ≠ 0)
    (h : 1 ≤ lag R w (w - ζ)⁻¹) : ‖ζ‖ ≤ R := by
  have key := norm_sq_mul_inv w ζ hwz
  have hu : 0 < ‖(w - ζ)⁻¹‖ := norm_pos_iff.mpr (inv_ne_zero hwz)
  unfold lag at h
  have h3 : ‖ζ‖ ^ 2 * ‖(w - ζ)⁻¹‖ ^ 2 ≤ R ^ 2 * ‖(w - ζ)⁻¹‖ ^ 2 := by nlinarith
  have h4 : ‖ζ‖ ^ 2 ≤ R ^ 2 := le_of_mul_le_mul_right h3 (by positivity)
  nlinarith [norm_nonneg ζ]

/-- Concavity of the Laguerre quantity seen from a point outside the disk (three points). -/
lemma lag_avg_three_out (R : ℝ) (hR : 0 ≤ R) (w u₁ u₂ u₃ : ℂ) (hw : R ≤ ‖w‖) :
    (lag R w u₁ + lag R w u₂ + lag R w u₃) / 3 ≤ lag R w ((u₁ + u₂ + u₃) / 3) := by
  have hk : R ^ 2 - ‖w‖ ^ 2 ≤ 0 := by nlinarith
  have hn : ‖(u₁ + u₂ + u₃) / 3‖ ^ 2 ≤ (‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2) / 3 := by
    rw [norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im]
    simp
    nlinarith [sq_nonneg (u₁.re - u₂.re), sq_nonneg (u₁.im - u₂.im),
      sq_nonneg (u₁.re - u₃.re), sq_nonneg (u₁.im - u₃.im),
      sq_nonneg (u₂.re - u₃.re), sq_nonneg (u₂.im - u₃.im)]
  have hre : (w * ((u₁ + u₂ + u₃) / 3)).re = ((w * u₁).re + (w * u₂).re + (w * u₃).re) / 3 := by
    simp [Complex.mul_re]; ring
  unfold lag
  rw [hre]
  nlinarith [mul_le_mul_of_nonpos_left hn hk]

/-- Laguerre's theorem in degree three, zeros inside a closed disk centered at `0`: if
`‖r_k‖ ≤ R`, `‖w‖ > R` and `3 f(w) + (ℓ - w) f'(w) = 0` for `f = (z - r₁)(z - r₂)(z - r₃)`, then
`‖ℓ‖ ≤ R`. -/
lemma laguerre_in (r₁ r₂ r₃ w ℓ : ℂ) (R : ℝ) (hr₁ : ‖r₁‖ ≤ R) (hr₂ : ‖r₂‖ ≤ R)
    (hr₃ : ‖r₃‖ ≤ R) (hw : R < ‖w‖)
    (h : 3 * ((w - r₁) * (w - r₂) * (w - r₃)) + (ℓ - w) *
      ((w - r₂) * (w - r₃) + (w - r₁) * (w - r₃) + (w - r₁) * (w - r₂)) = 0) :
    ‖ℓ‖ ≤ R := by
  have hR : 0 ≤ R := (norm_nonneg r₁).trans hr₁
  have ne : ∀ r : ℂ, ‖r‖ ≤ R → w - r ≠ 0 := by
    intro r hr e; rw [sub_eq_zero] at e; rw [e] at hw; linarith
  have h1 := ne r₁ hr₁
  have h2 := ne r₂ hr₂
  have h3 := ne r₃ hr₃
  have hwl : w - ℓ ≠ 0 := by
    intro e
    have e' : ℓ - w = 0 := by rw [← neg_sub, e, neg_zero]
    rw [e', zero_mul, add_zero] at h
    exact (mul_ne_zero three_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3)) h
  have havg : ((w - r₁)⁻¹ + (w - r₂)⁻¹ + (w - r₃)⁻¹) / 3 = (w - ℓ)⁻¹ := by
    field_simp
    linear_combination (-1 : ℂ) * h
  have l1 := one_le_lag R w r₁ hr₁ h1
  have l2 := one_le_lag R w r₂ hr₂ h2
  have l3 := one_le_lag R w r₃ hr₃ h3
  have lav := lag_avg_three_out R hR w (w - r₁)⁻¹ (w - r₂)⁻¹ (w - r₃)⁻¹ hw.le
  rw [havg] at lav
  exact norm_le_of_lag R hR w ℓ hwl (by linarith)


/-- The three critical points of a quartic with zeros `a, x, y, z`, with the factorization
`4 ∏_j (t - w_j) = G(t) + (t - a) G'(t)`, `G = (t - x)(t - y)(t - z)` (the derivative of the
monic quartic). -/
lemma critical_triple (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) :
    ∃ w₁ w₂ w₃ : ℂ, w₁ ∈ (derivative F).roots ∧ w₂ ∈ (derivative F).roots ∧
      w₃ ∈ (derivative F).roots ∧ ∀ t : ℂ, 4 * ((t - w₁) * (t - w₂) * (t - w₃)) =
        (t - x) * (t - y) * (t - z) +
          (t - a) * ((t - y) * (t - z) + (t - x) * (t - z) + (t - x) * (t - y)) := by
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
  have hcrit : ∀ w : ℂ, w ∈ Q.roots → w ∈ (derivative F).roots := by
    intro w hw
    rw [mem_roots hd0, IsRoot, hder, eval_mul, (mem_roots hQ0).mp hw, mul_zero]
  refine ⟨w₁, w₂, w₃, hcrit w₁ (by rw [hroots]; simp), hcrit w₂ (by rw [hroots]; simp),
    hcrit w₃ (by rw [hroots]; simp), fun t => ?_⟩
  have hev := congrArg (eval t) hQfac
  simp only [hQ_def, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub] at hev
  linear_combination hev

/-- Laguerre's disk test (with the zeros `x, y, z` in a closed disk `D(c, R)` not
containing `a`): every critical point `w` outside the disk has `a + 4(w - a)` in it, hence
`4 ‖a - w‖ ≤ ‖a - c‖ + R`; and if all three critical points were in the disk, then
`4 ∏_j ‖a - w_j‖ = ‖a - x‖ ‖a - y‖ ‖a - z‖` would be at least `4 (‖a - c‖ - R)^3`. So
`‖a - x‖ ‖a - y‖ ‖a - z‖ < 4 (‖a - c‖ - R)^3` gives a critical point with
`4 ‖a - ζ‖ ≤ ‖a - c‖ + R`. At `x = y = z = c`, `R = 0` this is the (1,3) case. -/
theorem exists_critical_of_cluster (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) (c : ℂ) (R : ℝ) (hx : ‖x - c‖ ≤ R)
    (hy : ‖y - c‖ ≤ R) (hz : ‖z - c‖ ≤ R) (hR : R < ‖a - c‖)
    (hprod : ‖a - x‖ * ‖a - y‖ * ‖a - z‖ < 4 * (‖a - c‖ - R) ^ 3) :
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - c‖ + R := by
  obtain ⟨w₁, w₂, w₃, m₁, m₂, m₃, hid⟩ := critical_triple F hF a x y z hr
  have key : ∀ w : ℂ, (w - x) * (w - y) * (w - z) +
      (w - a) * ((w - y) * (w - z) + (w - x) * (w - z) + (w - x) * (w - y)) = 0 →
      R < ‖w - c‖ → 4 * ‖a - w‖ ≤ ‖a - c‖ + R := by
    intro w h0 hw
    have hl := laguerre_in (x - c) (y - c) (z - c) (w - c) (a + 4 * (w - a) - c) R hx hy hz hw
      (by linear_combination 3 * h0)
    calc 4 * ‖a - w‖ = ‖(a + 4 * (w - a) - c) - (a - c)‖ := by
          rw [show (a + 4 * (w - a) - c) - (a - c) = 4 * (w - a) by ring, norm_mul,
            norm_sub_rev w a]
          norm_num
      _ ≤ ‖a + 4 * (w - a) - c‖ + ‖a - c‖ := norm_sub_le _ _
      _ ≤ ‖a - c‖ + R := by linarith
  have z₁ := hid w₁
  have z₂ := hid w₂
  have z₃ := hid w₃
  simp only [sub_self, zero_mul, mul_zero] at z₁ z₂ z₃
  by_cases c₁ : R < ‖w₁ - c‖
  · exact ⟨w₁, m₁, key w₁ z₁.symm c₁⟩
  by_cases c₂ : R < ‖w₂ - c‖
  · exact ⟨w₂, m₂, key w₂ z₂.symm c₂⟩
  by_cases c₃ : R < ‖w₃ - c‖
  · exact ⟨w₃, m₃, key w₃ z₃.symm c₃⟩
  exfalso
  push Not at c₁ c₂ c₃
  have lo : ∀ w : ℂ, ‖w - c‖ ≤ R → ‖a - c‖ - R ≤ ‖a - w‖ := by
    intro w hw
    have := norm_sub_le_norm_sub_add_norm_sub a w c
    linarith
  have l₁ := lo w₁ c₁
  have l₂ := lo w₂ c₂
  have l₃ := lo w₃ c₃
  have hpos : 0 ≤ ‖a - c‖ - R := by linarith
  have ha := hid a
  simp only [sub_self, zero_mul, add_zero] at ha
  have hn : 4 * (‖a - w₁‖ * ‖a - w₂‖ * ‖a - w₃‖) = ‖a - x‖ * ‖a - y‖ * ‖a - z‖ := by
    have := congrArg norm ha
    simp only [norm_mul] at this
    simpa using this
  have hcube : (‖a - c‖ - R) ^ 3 ≤ ‖a - w₁‖ * ‖a - w₂‖ * ‖a - w₃‖ := by
    rw [pow_three, ← mul_assoc]
    exact mul_le_mul (mul_le_mul l₁ l₂ hpos (hpos.trans l₁)) l₃ hpos
      (mul_nonneg (hpos.trans l₁) (hpos.trans l₂))
  linarith


/-- Laguerre's disk test in the triangle case: if `p` lies in the triangle of `a, q, s`,
`R = max(‖q - p‖, ‖s - p‖) < ‖a - p‖` and `‖a - p‖ ‖a - q‖ ‖a - s‖ < 4 (‖a - p‖ - R)^3`, the
conclusion of K4t holds. -/
theorem k4t_of_cluster (F : ℂ[X]) (hF : F.natDegree = 4) (a p q s : ℂ)
    (hr : F.roots = a ::ₘ p ::ₘ q ::ₘ {s})
    (hR : max ‖q - p‖ ‖s - p‖ < ‖a - p‖)
    (hprod : ‖a - p‖ * ‖a - q‖ * ‖a - s‖ < 4 * (‖a - p‖ - max ‖q - p‖ ‖s - p‖) ^ 3) :
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - p‖ + ‖q - p‖ + ‖s - p‖ := by
  obtain ⟨ζ, hζ, h⟩ := exists_critical_of_cluster F hF a p q s hr p (max ‖q - p‖ ‖s - p‖)
    (by rw [sub_self, norm_zero]; exact (norm_nonneg _).trans (le_max_left _ _))
    (le_max_left _ _) (le_max_right _ _) hR hprod
  refine ⟨ζ, hζ, h.trans ?_⟩
  have := max_le_add_of_nonneg (norm_nonneg (q - p)) (norm_nonneg (s - p))
  linarith

/-- Laguerre's disk test in the convex case: if the diagonals `[a, c]`, `[b, d]` meet at
`O = a + s(c - a) = b + t(d - b)`, `R = max(‖b - O‖, ‖c - O‖, ‖d - O‖) < ‖a - O‖` and
`‖a - b‖ ‖a - c‖ ‖a - d‖ < 4 (‖a - O‖ - R)^3`, the conclusion of K4c holds. -/
theorem k4c_of_cluster (F : ℂ[X]) (hF : F.natDegree = 4) (a b c d : ℂ)
    (hr : F.roots = a ::ₘ b ::ₘ c ::ₘ {d}) (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hO : a + (s : ℂ) * (c - a) = b + (t : ℂ) * (d - b))
    (hR : max (max ‖b - (a + (s : ℂ) * (c - a))‖ ‖c - (a + (s : ℂ) * (c - a))‖)
      ‖d - (a + (s : ℂ) * (c - a))‖ < ‖a - (a + (s : ℂ) * (c - a))‖)
    (hprod : ‖a - b‖ * ‖a - c‖ * ‖a - d‖ < 4 * (‖a - (a + (s : ℂ) * (c - a))‖ -
      max (max ‖b - (a + (s : ℂ) * (c - a))‖ ‖c - (a + (s : ℂ) * (c - a))‖)
        ‖d - (a + (s : ℂ) * (c - a))‖) ^ 3) :
    ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  set O := a + (s : ℂ) * (c - a) with hOdef
  set R := max (max ‖b - O‖ ‖c - O‖) ‖d - O‖ with hRdef
  obtain ⟨ζ, hζ, h⟩ := exists_critical_of_cluster F hF a b c d hr O R
    ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
    (le_max_right _ _) hR hprod
  refine ⟨ζ, hζ, h.trans ?_⟩
  have ha : ‖a - O‖ = s * ‖a - c‖ := norm_seg_left a c s hs0
  have hc : ‖c - O‖ = (1 - s) * ‖a - c‖ := norm_seg_right a c s hs1
  have hb : ‖b - O‖ = t * ‖b - d‖ := by rw [hO]; exact norm_seg_left b d t ht0
  have hd : ‖d - O‖ = (1 - t) * ‖b - d‖ := by rw [hO]; exact norm_seg_right b d t ht1
  have n1 := norm_nonneg (a - c)
  have n2 := norm_nonneg (b - d)
  have hR' : R ≤ ‖a - c‖ + ‖b - d‖ - ‖a - O‖ := by
    rw [hRdef]
    refine max_le (max_le ?_ ?_) ?_
    · rw [hb, ha]; nlinarith
    · rw [hc, ha]; nlinarith
    · rw [hd, ha]; nlinarith
  linarith

end BorceaDegreeFour
