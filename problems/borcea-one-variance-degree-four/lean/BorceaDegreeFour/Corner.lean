import BorceaDegreeFour.Slice

set_option autoImplicit false

/-!
# The (1,3) corner is outside the domain of `K4cBoxR` (Lemma 17 of the note)

In the normal form (`b = s - t y`, `d = s + (1 - t) y`, `g = (1 + b + d)/4`, `e₂ = b + d + b d`) put
`p = 2s - 1`, `q = 1 - 2t`. Then exactly `g - s = (q y - p)/4` and
`6 g² - e₂ = ((p + q y)² + 2 (1 + y²))/8`, so with `y = y₁ + i y₂`
`16 (3 ‖g - s‖² + Re (6 g² - e₂)) = 5p² + 4 - 2pq y₁ + (5q² + 4) y₁² + (q² - 4) y₂²`
(`moment_re_identity`), which is at least `(19/4) p² + 4 - 4 ‖y‖²` (`moment_re_lower`, `q² ≤ 1`).
The radius of the test DISK satisfies `boxRho ≤ max(‖y‖, 1 - s)`. Hence the moment failure
hypothesis of `K4cBoxR`, `3 ‖g - s‖² + ‖6 g² - e₂‖ ≤ 3 ρ²`, is violated on the two corner sets
* `s ≥ 7/10`, `‖y‖ ≤ 1/5` (`moment_gt_of_corner_low`), and
* `‖y‖ ≥ 1/5`, `5 ‖y‖ < 6 s - 4` (`moment_gt_of_corner_high`),
so these sets carry no point of the domain of `K4cBoxR` (the corner `s → 1`, `y → 0`, where the
zeros `b, d` approach `c = 1`, the (1,3) object).
-/

namespace BorceaDegreeFour

open ComplexConjugate

/-- Exact real part of the second-moment quantity in the normal form. -/
lemma moment_re_identity (s t : ℝ) (y : ℂ) :
    16 * (3 * ‖(1 + ((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4 - (s : ℂ)‖ ^ 2 +
      (6 * ((1 + ((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4) ^ 2 -
        (((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y) +
          ((s : ℂ) - (t : ℂ) * y) * ((s : ℂ) + (1 - (t : ℂ)) * y))).re) =
      5 * (2 * s - 1) ^ 2 + 4 - 2 * (2 * s - 1) * (1 - 2 * t) * y.re +
        (5 * (1 - 2 * t) ^ 2 + 4) * y.re ^ 2 + ((1 - 2 * t) ^ 2 - 4) * y.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.div_re, Complex.div_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, pow_two, Complex.normSq_apply]
  norm_num
  ring

/-- Lower bound of the second-moment quantity: `q² ≤ 1` and a completed square. -/
lemma moment_re_lower (s t : ℝ) (y : ℂ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (19 / 4) * (2 * s - 1) ^ 2 + 4 - 4 * ‖y‖ ^ 2 ≤
      5 * (2 * s - 1) ^ 2 + 4 - 2 * (2 * s - 1) * (1 - 2 * t) * y.re +
        (5 * (1 - 2 * t) ^ 2 + 4) * y.re ^ 2 + ((1 - 2 * t) ^ 2 - 4) * y.im ^ 2 := by
  have hN : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hq : (1 - 2 * t) ^ 2 ≤ 1 := by nlinarith
  have hpq : (2 * s - 1) ^ 2 * (1 - 2 * t) ^ 2 ≤ (2 * s - 1) ^ 2 :=
    mul_le_of_le_one_right (sq_nonneg _) hq
  rw [hN]
  nlinarith [sq_nonneg (2 * y.re - (2 * s - 1) * (1 - 2 * t) / 2),
    mul_nonneg (sq_nonneg (1 - 2 * t)) (sq_nonneg y.re),
    mul_nonneg (sq_nonneg (1 - 2 * t)) (sq_nonneg y.im)]

/-- The radius of the test DISK is at most `max(‖y‖, 1 - s)`, as one of two cases. -/
lemma boxRho_le_cases (s t : ℝ) (y : ℂ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    boxRho s t y ≤ ‖y‖ ∨ boxRho s t y ≤ 1 - s := by
  have hN := norm_nonneg y
  have h1 : t * ‖y‖ ≤ ‖y‖ := by nlinarith
  have h2 : (1 - t) * ‖y‖ ≤ ‖y‖ := by nlinarith
  unfold boxRho
  rcases le_total ‖y‖ (1 - s) with h | h
  · exact Or.inr (max_le (max_le (h1.trans h) (h2.trans h)) le_rfl)
  · exact Or.inl (max_le (max_le h1 h2) h)

/-- Common step: if `(19/4) p² + 4 - 4 ‖y‖²` beats both `48 ‖y‖²` and `48 (1 - s)²`, the moment
failure hypothesis of `K4cBoxR` is violated. -/
lemma moment_gt_of_bounds (s t : ℝ) (y : ℂ) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hA : 48 * ‖y‖ ^ 2 < (19 / 4) * (2 * s - 1) ^ 2 + 4 - 4 * ‖y‖ ^ 2)
    (hB : 48 * (1 - s) ^ 2 < (19 / 4) * (2 * s - 1) ^ 2 + 4 - 4 * ‖y‖ ^ 2) :
    3 * boxRho s t y ^ 2 <
      3 * ‖(1 + ((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4 - (s : ℂ)‖ ^ 2 +
        ‖6 * ((1 + ((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4) ^ 2 -
          (((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y) +
            ((s : ℂ) - (t : ℂ) * y) * ((s : ℂ) + (1 - (t : ℂ)) * y))‖ := by
  have hid := moment_re_identity s t y
  have hlo := moment_re_lower s t y ht0 ht1
  have hre := Complex.re_le_norm (6 * ((1 + ((s : ℂ) - (t : ℂ) * y) +
    ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4) ^ 2 - (((s : ℂ) - (t : ℂ) * y) +
      ((s : ℂ) + (1 - (t : ℂ)) * y) + ((s : ℂ) - (t : ℂ) * y) * ((s : ℂ) + (1 - (t : ℂ)) * y)))
  have h0 : 0 ≤ boxRho s t y :=
    (show (0 : ℝ) ≤ 1 - s by linarith).trans (le_max_right _ _)
  rcases boxRho_le_cases s t y ht0 ht1 with h | h
  · have : boxRho s t y ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith
  · have : boxRho s t y ^ 2 ≤ (1 - s) ^ 2 := pow_le_pow_left₀ h0 h 2
    nlinarith

/-- The low corner `s ≥ 7/10`, `‖y‖ ≤ 1/5` violates the moment failure hypothesis of `K4cBoxR`. -/
theorem moment_gt_of_corner_low (s t : ℝ) (y : ℂ) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hs : 7 / 10 ≤ s) (hy : ‖y‖ ≤ 1 / 5) :
    3 * boxRho s t y ^ 2 <
      3 * ‖(1 + ((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4 - (s : ℂ)‖ ^ 2 +
        ‖6 * ((1 + ((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4) ^ 2 -
          (((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y) +
            ((s : ℂ) - (t : ℂ) * y) * ((s : ℂ) + (1 - (t : ℂ)) * y))‖ := by
  have hN := norm_nonneg y
  have hy2 : ‖y‖ ^ 2 ≤ 1 / 25 := by nlinarith
  apply moment_gt_of_bounds s t y hs1 ht0 ht1 <;> nlinarith

/-- The high corner `‖y‖ ≥ 1/5`, `5 ‖y‖ < 6 s - 4` violates the moment failure hypothesis of
`K4cBoxR`. -/
theorem moment_gt_of_corner_high (s t : ℝ) (y : ℂ) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hy : 1 / 5 ≤ ‖y‖) (hc : 5 * ‖y‖ < 6 * s - 4) :
    3 * boxRho s t y ^ 2 <
      3 * ‖(1 + ((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4 - (s : ℂ)‖ ^ 2 +
        ‖6 * ((1 + ((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4) ^ 2 -
          (((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y) +
            ((s : ℂ) - (t : ℂ) * y) * ((s : ℂ) + (1 - (t : ℂ)) * y))‖ := by
  have hs : 5 / 6 < s := by linarith
  have hy2 : 25 * ‖y‖ ^ 2 < (6 * s - 4) ^ 2 := by nlinarith
  apply moment_gt_of_bounds s t y hs1 ht0 ht1
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith) (show (0 : ℝ) ≤ s - 5 / 6 by linarith)]
  · nlinarith [mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith) (show (0 : ℝ) ≤ s - 5 / 6 by linarith)]

/-- The remaining inequality (proved as `cornerSplit` in `Pieces.lean`): the domain of
`QuarterSplit` with the two corner sets removed. With the pole `3/16` on `‖y‖ ≤ 1/5`, `s ≤ 7/10`,
and with the pole `1/4` on `‖y‖ ≥ 1/5`, `6 s - 4 ≤ 5 ‖y‖`. -/
def CornerSplit : Prop :=
  ∀ (s t : ℝ) (y b d : ℂ), b = (s : ℂ) - (t : ℂ) * y → d = (s : ℂ) + (1 - (t : ℂ)) * y →
    0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ y.im →
    (1 + ‖y‖) ^ 2 < 8 → (1 + ‖y‖) ^ 2 < 8 * ‖b‖ ^ 2 → (1 + ‖y‖) ^ 2 < 8 * ‖d‖ ^ 2 →
    (1 + ‖y‖) ^ 3 < 16 * (‖b‖ * ‖d‖) →
    ‖6 * ((1 + b + d) / 4) ^ 2 - (b + d + b * d)‖ ≤ 3 * (‖y‖ ^ 2 + (1 - s) ^ 2) →
    (‖y‖ ≤ 1 / 5 → s ≤ 7 / 10 → SliceIneq (3 / 16) b d (1 + ‖y‖)) ∧
      (1 / 5 ≤ ‖y‖ → 6 * s - 4 ≤ 5 * ‖y‖ → SliceIneq (1 / 4) b d (1 + ‖y‖))

/-- Reduction of Lemma 17 of the note: `CornerSplit` closes all of `K4cBoxR`; the corner sets
carry no point of its domain (`moment_gt_of_corner_low`, `moment_gt_of_corner_high`). -/
theorem k4cBoxR_of_cornerSplit (hQ : CornerSplit) : K4cBoxR := by
  intro s t y w₁ w₂ w₃ hs0 hs1 ht0 ht1 hV g1 g2 g3 hP hM _
  have cL : ‖y‖ ≤ 1 / 5 → s ≤ 7 / 10 := fun hy => by
    by_contra hs
    exact absurd hM (not_le.mpr
      (moment_gt_of_corner_low s t y hs1 ht0 ht1 (le_of_lt (lt_of_not_ge hs)) hy))
  have cH : 1 / 5 ≤ ‖y‖ → 6 * s - 4 ≤ 5 * ‖y‖ := fun hy => by
    by_contra hc
    exact absurd hM (not_le.mpr
      (moment_gt_of_corner_high s t y hs1 ht0 ht1 hy (lt_of_not_ge hc)))
  set b : ℂ := (s : ℂ) - (t : ℂ) * y with hb
  set d : ℂ := (s : ℂ) + (1 - (t : ℂ)) * y with hd
  have hX : ‖6 * ((1 + b + d) / 4) ^ 2 - (b + d + b * d)‖ ≤ 3 * (‖y‖ ^ 2 + (1 - s) ^ 2) := by
    have hρ := boxRho_sq_le s t y hs1 ht0 ht1
    nlinarith [sq_nonneg ‖(1 + b + d) / 4 - (s : ℂ)‖]
  have hN := norm_nonneg y
  have main : (‖y‖ ≤ 1 / 5 → s ≤ 7 / 10 → SliceIneq (3 / 16) b d (1 + ‖y‖)) ∧
      (1 / 5 ≤ ‖y‖ → 6 * s - 4 ≤ 5 * ‖y‖ → SliceIneq (1 / 4) b d (1 + ‖y‖)) := by
    rcases le_or_gt 0 y.im with hy | hy
    · exact hQ s t y b d rfl rfl hs0 hs1 ht0 ht1 hy g1 g2 g3 hP hX
    · have cb : conj b = (s : ℂ) - (t : ℂ) * conj y := by
        rw [hb]; simp only [map_sub, map_mul, Complex.conj_ofReal]
      have cd : conj d = (s : ℂ) + (1 - (t : ℂ)) * conj y := by
        rw [hd]; simp only [map_add, map_mul, map_sub, map_one, Complex.conj_ofReal]
      have ny : ‖conj y‖ = ‖y‖ := Complex.norm_conj y
      have nb : ‖conj b‖ = ‖b‖ := Complex.norm_conj b
      have nd : ‖conj d‖ = ‖d‖ := Complex.norm_conj d
      have him : 0 ≤ (conj y).im := by rw [Complex.conj_im]; linarith
      have h := hQ s t (conj y) (conj b) (conj d) cb cd hs0 hs1 ht0 ht1 him
        (by rwa [ny]) (by rwa [ny, nb]) (by rwa [ny, nd]) (by rwa [ny, nb, nd])
        (by rw [moment_conj, ny]; exact hX)
      rw [ny] at h
      have c1 : conj (3 / 16 : ℂ) = 3 / 16 := by simp only [map_div₀, map_ofNat]
      have c2 : conj (1 / 4 : ℂ) = 1 / 4 := by simp only [map_div₀, map_one, map_ofNat]
      exact ⟨fun h5 h7 => sliceIneq_of_conj _ b d _ c1 (h.1 h5 h7),
        fun h5 h7 => sliceIneq_of_conj _ b d _ c2 (h.2 h5 h7)⟩
  rcases le_total ‖y‖ (1 / 5) with h5 | h5
  · refine box_of_slice (3 / 16) b d w₁ w₂ w₃ (1 + ‖y‖) ?_ hV (main.1 h5 (cL h5))
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]; linarith
  · refine box_of_slice (1 / 4) b d w₁ w₂ w₃ (1 + ‖y‖) ?_ hV (main.2 h5 (cH h5))
    rw [norm_div, norm_one, Complex.norm_ofNat]; linarith

/-- With K4t proved, `CornerSplit` alone gives `Statement` (reduction step). -/
theorem statement_of_cornerSplit (hQ : CornerSplit) : Statement :=
  statement_of_k4cBoxR (k4cBoxR_of_cornerSplit hQ)

end BorceaDegreeFour
