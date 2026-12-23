import BorceaDegreeFour.ConvexBox

set_option autoImplicit false

/-!
# Closing tests in the normal form of `K4cBox` (Lemma 15 of the note)

In the normal form `F = t (t - 1)(t - b)(t - d)` with critical points `w₁, w₂, w₃` (`CritVieta`):

* PROD (`box_of_prod`): `4 w₁ w₂ w₃ = b d`, so `‖b‖ ‖d‖ ≤ 4 R^3` puts some `w_j` in the closed disk
  of radius `R` about `0`. At the regular 4-gon it is an equality (`16 ‖b‖ ‖d‖ = 8 = (1 + ‖y‖)^3`).
* DISK (`box_of_disk`): Laguerre's theorem for `Q = (t - 1)(t - b)(t - d)` and a closed disk
  `D(o, ρ) ∋ 1, b, d`. A critical point `w` outside the disk has `3 Q(w) + 3 w Q'(w) = 3 F'(w) = 0`,
  so its Laguerre point `4 w` lies in the disk and `4 ‖w‖ ≤ ‖o‖ + ρ`. Two certificates that not all
  three critical points lie in the disk: the second moment (`not_all_in_of_moment`:
  `Σ ‖w_j - o‖^2 = 3 ‖g - o‖^2 + Σ ‖w_j - g‖^2 ≥ 3 ‖g - o‖^2 + ‖6 g^2 - e₂‖`, `g = e₁/4`) and the
  product (`not_all_in_of_prod`, Laguerre's disk test of `Cluster.lean` in the normal form).
* The split (`k4cBox_of_k4cBoxR`): DISK with `o = s` and `ρ = max(t ‖y‖, (1 - t) ‖y‖, 1 - s)`
  (`‖o‖ + ρ ≤ 1 + ‖y‖`) and PROD with `R = (1 + ‖y‖)/4` are removed from `K4cBox`; what is left is
  `K4cBoxR`.
-/

namespace BorceaDegreeFour

/-- Each critical point is a zero of `F' = 4 t^3 - 3 e₁ t^2 + 2 e₂ t - e₃`. -/
lemma critVieta_root (b d w₁ w₂ w₃ : ℂ) (hV : CritVieta b d w₁ w₂ w₃) :
    4 * w₁ ^ 3 - 3 * (1 + b + d) * w₁ ^ 2 + 2 * (b + d + b * d) * w₁ - b * d = 0 := by
  obtain ⟨v₁, v₂, v₃⟩ := hV
  linear_combination w₁ ^ 2 * v₁ - 2 * w₁ * v₂ + v₃

/-- `CritVieta` is symmetric in the critical points (cyclic shift). -/
lemma critVieta_cycle (b d w₁ w₂ w₃ : ℂ) (hV : CritVieta b d w₁ w₂ w₃) :
    CritVieta b d w₂ w₃ w₁ := by
  obtain ⟨v₁, v₂, v₃⟩ := hV
  exact ⟨by linear_combination v₁, by linear_combination v₂, by linear_combination v₃⟩

/-- The test PROD in the normal form: `‖b‖ ‖d‖ ≤ 4 R^3` gives a critical point with `‖w_j‖ ≤ R`. -/
theorem box_of_prod (b d w₁ w₂ w₃ : ℂ) (R : ℝ) (hR : 0 ≤ R) (hV : CritVieta b d w₁ w₂ w₃)
    (h : ‖b‖ * ‖d‖ ≤ 4 * R ^ 3) : ‖w₁‖ ≤ R ∨ ‖w₂‖ ≤ R ∨ ‖w₃‖ ≤ R := by
  by_contra hc
  push Not at hc
  obtain ⟨c₁, c₂, c₃⟩ := hc
  have hn : 4 * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) = ‖b‖ * ‖d‖ := by
    have := congrArg norm hV.2.2
    simpa [norm_mul] using this
  have h12 : R * R ≤ ‖w₁‖ * ‖w₂‖ := mul_le_mul c₁.le c₂.le hR (hR.trans c₁.le)
  have h123 : R * R * R < ‖w₁‖ * ‖w₂‖ * ‖w₃‖ := by
    calc R * R * R ≤ ‖w₁‖ * ‖w₂‖ * R := mul_le_mul_of_nonneg_right h12 hR
      _ < ‖w₁‖ * ‖w₂‖ * ‖w₃‖ := by
          apply mul_lt_mul_of_pos_left c₃
          exact mul_pos (hR.trans_lt c₁) (hR.trans_lt c₂)
  nlinarith

/-- Laguerre's step of the test DISK: a critical point outside a closed disk `D(o, ρ)` that contains
`1, b, d` has `4 ‖w‖ ≤ ‖o‖ + ρ`. -/
lemma four_le_of_out (b d w₁ w₂ w₃ o : ℂ) (ρ : ℝ) (hV : CritVieta b d w₁ w₂ w₃)
    (h1 : ‖1 - o‖ ≤ ρ) (hb : ‖b - o‖ ≤ ρ) (hd : ‖d - o‖ ≤ ρ) (hw : ρ < ‖w₁ - o‖) :
    4 * ‖w₁‖ ≤ ‖o‖ + ρ := by
  have hr := critVieta_root b d w₁ w₂ w₃ hV
  have hl := laguerre_in (1 - o) (b - o) (d - o) (w₁ - o) (4 * w₁ - o) ρ h1 hb hd hw
    (by linear_combination 3 * hr)
  calc 4 * ‖w₁‖ = ‖(4 * w₁ - o) + o‖ := by
        rw [show (4 * w₁ - o) + o = 4 * w₁ by ring, norm_mul]; norm_num
    _ ≤ ‖4 * w₁ - o‖ + ‖o‖ := norm_add_le _ _
    _ ≤ ‖o‖ + ρ := by linarith

/-- The test DISK in the normal form: if not all three critical points lie in a closed disk
`D(o, ρ)` that contains `1, b, d`, some critical point has `4 ‖w_j‖ ≤ ‖o‖ + ρ`. -/
theorem box_of_disk (b d w₁ w₂ w₃ o : ℂ) (ρ : ℝ) (hV : CritVieta b d w₁ w₂ w₃)
    (h1 : ‖1 - o‖ ≤ ρ) (hb : ‖b - o‖ ≤ ρ) (hd : ‖d - o‖ ≤ ρ)
    (hout : ¬ (‖w₁ - o‖ ≤ ρ ∧ ‖w₂ - o‖ ≤ ρ ∧ ‖w₃ - o‖ ≤ ρ)) :
    4 * ‖w₁‖ ≤ ‖o‖ + ρ ∨ 4 * ‖w₂‖ ≤ ‖o‖ + ρ ∨ 4 * ‖w₃‖ ≤ ‖o‖ + ρ := by
  have hV₂ := critVieta_cycle b d w₁ w₂ w₃ hV
  have hV₃ := critVieta_cycle b d w₂ w₃ w₁ hV₂
  by_cases c₁ : ‖w₁ - o‖ ≤ ρ
  · by_cases c₂ : ‖w₂ - o‖ ≤ ρ
    · have c₃ : ρ < ‖w₃ - o‖ := lt_of_not_ge fun c₃ => hout ⟨c₁, c₂, c₃⟩
      exact Or.inr (Or.inr (four_le_of_out b d w₃ w₁ w₂ o ρ hV₃ h1 hb hd c₃))
    · exact Or.inr (Or.inl (four_le_of_out b d w₂ w₃ w₁ o ρ hV₂ h1 hb hd (lt_of_not_ge c₂)))
  · exact Or.inl (four_le_of_out b d w₁ w₂ w₃ o ρ hV h1 hb hd (lt_of_not_ge c₁))

/-- Second-moment certificate of DISK: with `g = (1 + b + d)/4` (the centroid of the critical
points), `3 ρ^2 < 3 ‖g - o‖^2 + ‖6 g^2 - (b + d + b d)‖` excludes that all three critical points
lie in `D(o, ρ)`. -/
theorem not_all_in_of_moment (b d w₁ w₂ w₃ o : ℂ) (ρ : ℝ) (hV : CritVieta b d w₁ w₂ w₃)
    (h : 3 * ρ ^ 2 < 3 * ‖(1 + b + d) / 4 - o‖ ^ 2 +
      ‖6 * ((1 + b + d) / 4) ^ 2 - (b + d + b * d)‖) :
    ¬ (‖w₁ - o‖ ≤ ρ ∧ ‖w₂ - o‖ ≤ ρ ∧ ‖w₃ - o‖ ≤ ρ) := by
  rintro ⟨c₁, c₂, c₃⟩
  obtain ⟨v₁, v₂, _⟩ := hV
  set g := (1 + b + d) / 4 with hg
  set u₁ := w₁ - g
  set u₂ := w₂ - g
  set u₃ := w₃ - g
  have hsum : u₁ + u₂ + u₃ = 0 := by simp only [u₁, u₂, u₃, hg]; linear_combination v₁ / 4
  have hsq : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 6 * g ^ 2 - (b + d + b * d) := by
    simp only [u₁, u₂, u₃, hg]
    linear_combination (w₁ + w₂ + w₃ + (1 + b + d) / 4) / 4 * v₁ - v₂
  -- `Σ ‖w_j - o‖^2 = 3 ‖g - o‖^2 + Σ ‖u_j‖^2`
  have expand : ∀ u : ℂ, ‖(g - o) + u‖ ^ 2 =
      ‖g - o‖ ^ 2 + 2 * ((starRingEnd ℂ) (g - o) * u).re + ‖u‖ ^ 2 := by
    intro u
    rw [norm_sq_eq_re_im, norm_sq_eq_re_im, norm_sq_eq_re_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]
    ring
  have e₁ : w₁ - o = (g - o) + u₁ := by simp only [u₁]; ring
  have e₂ : w₂ - o = (g - o) + u₂ := by simp only [u₂]; ring
  have e₃ : w₃ - o = (g - o) + u₃ := by simp only [u₃]; ring
  have hre : ((starRingEnd ℂ) (g - o) * u₁).re + ((starRingEnd ℂ) (g - o) * u₂).re +
      ((starRingEnd ℂ) (g - o) * u₃).re = 0 := by
    rw [← Complex.add_re, ← Complex.add_re, ← mul_add, ← mul_add, hsum, mul_zero,
      Complex.zero_re]
  have tri : ‖6 * g ^ 2 - (b + d + b * d)‖ ≤ ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 := by
    rw [← hsq]
    calc ‖u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2‖ ≤ ‖u₁ ^ 2 + u₂ ^ 2‖ + ‖u₃ ^ 2‖ := norm_add_le _ _
      _ ≤ ‖u₁ ^ 2‖ + ‖u₂ ^ 2‖ + ‖u₃ ^ 2‖ := by gcongr; exact norm_add_le _ _
      _ = ‖u₁‖ ^ 2 + ‖u₂‖ ^ 2 + ‖u₃‖ ^ 2 := by simp [norm_pow]
  have s₁ := expand u₁
  have s₂ := expand u₂
  have s₃ := expand u₃
  rw [← e₁] at s₁
  rw [← e₂] at s₂
  rw [← e₃] at s₃
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans c₁
  have q₁ : ‖w₁ - o‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) c₁ 2
  have q₂ : ‖w₂ - o‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) c₂ 2
  have q₃ : ‖w₃ - o‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) c₃ 2
  linarith

/-- Product certificate of DISK (Laguerre's disk test in the normal form): if `ρ < ‖o‖` and
`‖b‖ ‖d‖ < 4 (‖o‖ - ρ)^3`, not all three critical points lie in `D(o, ρ)`. -/
theorem not_all_in_of_prod (b d w₁ w₂ w₃ o : ℂ) (ρ : ℝ) (hV : CritVieta b d w₁ w₂ w₃)
    (hρ : ρ < ‖o‖) (h : ‖b‖ * ‖d‖ < 4 * (‖o‖ - ρ) ^ 3) :
    ¬ (‖w₁ - o‖ ≤ ρ ∧ ‖w₂ - o‖ ≤ ρ ∧ ‖w₃ - o‖ ≤ ρ) := by
  rintro ⟨c₁, c₂, c₃⟩
  have lo : ∀ w : ℂ, ‖w - o‖ ≤ ρ → ‖o‖ - ρ ≤ ‖w‖ := by
    intro w hw
    have := norm_sub_norm_le o w
    rw [norm_sub_rev o w] at this
    linarith
  have l₁ := lo w₁ c₁
  have l₂ := lo w₂ c₂
  have l₃ := lo w₃ c₃
  have hpos : 0 ≤ ‖o‖ - ρ := by linarith
  have hn : 4 * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) = ‖b‖ * ‖d‖ := by
    have := congrArg norm hV.2.2
    simpa [norm_mul] using this
  have hcube : (‖o‖ - ρ) ^ 3 ≤ ‖w₁‖ * ‖w₂‖ * ‖w₃‖ := by
    rw [pow_three, ← mul_assoc]
    exact mul_le_mul (mul_le_mul l₁ l₂ hpos (hpos.trans l₁)) l₃ hpos
      (mul_nonneg (hpos.trans l₁) (hpos.trans l₂))
  linarith

/-- The radius of the test DISK at the diagonal point `o = s`:
`ρ = max(t ‖y‖, (1 - t) ‖y‖, 1 - s)`, the largest distance from `s` to `b`, `d`, `1`. -/
noncomputable def boxRho (s t : ℝ) (y : ℂ) : ℝ := max (max (t * ‖y‖) ((1 - t) * ‖y‖)) (1 - s)

/-- The part of `K4cBox` left by PROD (`R = (1 + ‖y‖)/4`) and by DISK at `o = s`,
`ρ = boxRho s t y`, with its two certificates (second moment, product). -/
def K4cBoxR : Prop :=
  ∀ (s t : ℝ) (y w₁ w₂ w₃ : ℂ), 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
    CritVieta ((s : ℂ) - (t : ℂ) * y) ((s : ℂ) + (1 - (t : ℂ)) * y) w₁ w₂ w₃ →
    (1 + ‖y‖) ^ 2 < 8 →
    (1 + ‖y‖) ^ 2 < 8 * ‖(s : ℂ) - (t : ℂ) * y‖ ^ 2 →
    (1 + ‖y‖) ^ 2 < 8 * ‖(s : ℂ) + (1 - (t : ℂ)) * y‖ ^ 2 →
    (1 + ‖y‖) ^ 3 < 16 * (‖(s : ℂ) - (t : ℂ) * y‖ * ‖(s : ℂ) + (1 - (t : ℂ)) * y‖) →
    3 * ‖(1 + ((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4 - (s : ℂ)‖ ^ 2 +
        ‖6 * ((1 + ((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y)) / 4) ^ 2 -
          (((s : ℂ) - (t : ℂ) * y) + ((s : ℂ) + (1 - (t : ℂ)) * y) +
            ((s : ℂ) - (t : ℂ) * y) * ((s : ℂ) + (1 - (t : ℂ)) * y))‖ ≤ 3 * boxRho s t y ^ 2 →
    (boxRho s t y < s →
      4 * (s - boxRho s t y) ^ 3 ≤ ‖(s : ℂ) - (t : ℂ) * y‖ * ‖(s : ℂ) + (1 - (t : ℂ)) * y‖) →
    4 * ‖w₁‖ ≤ 1 + ‖y‖ ∨ 4 * ‖w₂‖ ≤ 1 + ‖y‖ ∨ 4 * ‖w₃‖ ≤ 1 + ‖y‖

/-- The split of Lemma 15 of the note: PROD and DISK (at `o = s`) close the rest of `K4cBox`, so
`K4cBoxR → K4cBox` (reduction step, not a hypothesis of `main`). -/
theorem k4cBox_of_k4cBoxR (hR : K4cBoxR) : K4cBox := by
  intro s t y w₁ w₂ w₃ hs0 hs1 ht0 ht1 hV g1 g2 g3
  set b : ℂ := (s : ℂ) - (t : ℂ) * y with hb
  set d : ℂ := (s : ℂ) + (1 - (t : ℂ)) * y with hd
  set ρ := boxRho s t y with hρ
  have hN := norm_nonneg y
  -- PROD
  by_cases hP : (1 + ‖y‖) ^ 3 < 16 * (‖b‖ * ‖d‖)
  swap
  · push Not at hP
    have h4 : 0 ≤ (1 + ‖y‖) / 4 := by positivity
    rcases box_of_prod b d w₁ w₂ w₃ ((1 + ‖y‖) / 4) h4 hV (by nlinarith) with h | h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  -- DISK at `o = s`
  have n1 : ‖(1 : ℂ) - (s : ℂ)‖ ≤ ρ := by
    rw [show (1 : ℂ) - (s : ℂ) = ((1 - s : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    exact le_max_right _ _
  have nb : ‖b - (s : ℂ)‖ ≤ ρ := by
    rw [hb, show (s : ℂ) - (t : ℂ) * y - (s : ℂ) = -((t : ℂ) * y) by ring, norm_neg, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ht0]
    exact (le_max_left _ _).trans (le_max_left _ _)
  have nd : ‖d - (s : ℂ)‖ ≤ ρ := by
    rw [hd, show (s : ℂ) + (1 - (t : ℂ)) * y - (s : ℂ) = ((1 - t : ℝ) : ℂ) * y by push_cast; ring,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact (le_max_right _ _).trans (le_max_left _ _)
  have ns : ‖(s : ℂ)‖ = s := by rw [Complex.norm_real, Real.norm_of_nonneg hs0]
  have hsum : ‖(s : ℂ)‖ + ρ ≤ 1 + ‖y‖ := by
    rw [ns, hρ, boxRho]
    have : max (max (t * ‖y‖) ((1 - t) * ‖y‖)) (1 - s) ≤ 1 + ‖y‖ - s :=
      max_le (max_le (by nlinarith) (by nlinarith)) (by linarith)
    linarith
  have fin : (4 * ‖w₁‖ ≤ ‖(s : ℂ)‖ + ρ ∨ 4 * ‖w₂‖ ≤ ‖(s : ℂ)‖ + ρ ∨ 4 * ‖w₃‖ ≤ ‖(s : ℂ)‖ + ρ) →
      4 * ‖w₁‖ ≤ 1 + ‖y‖ ∨ 4 * ‖w₂‖ ≤ 1 + ‖y‖ ∨ 4 * ‖w₃‖ ≤ 1 + ‖y‖ := by
    rintro (h | h | h)
    · exact Or.inl (h.trans hsum)
    · exact Or.inr (Or.inl (h.trans hsum))
    · exact Or.inr (Or.inr (h.trans hsum))
  by_cases hM : 3 * ρ ^ 2 < 3 * ‖(1 + b + d) / 4 - (s : ℂ)‖ ^ 2 +
      ‖6 * ((1 + b + d) / 4) ^ 2 - (b + d + b * d)‖
  · exact fin (box_of_disk b d w₁ w₂ w₃ (s : ℂ) ρ hV n1 nb nd
      (not_all_in_of_moment b d w₁ w₂ w₃ (s : ℂ) ρ hV hM))
  push Not at hM
  by_cases hC : ρ < s ∧ ‖b‖ * ‖d‖ < 4 * (s - ρ) ^ 3
  · refine fin (box_of_disk b d w₁ w₂ w₃ (s : ℂ) ρ hV n1 nb nd
      (not_all_in_of_prod b d w₁ w₂ w₃ (s : ℂ) ρ hV (by rw [ns]; exact hC.1) ?_))
    rw [ns]; exact hC.2
  have hC' : ρ < s → 4 * (s - ρ) ^ 3 ≤ ‖b‖ * ‖d‖ := by
    intro h1
    by_contra h2
    exact hC ⟨h1, lt_of_not_ge h2⟩
  exact hR s t y w₁ w₂ w₃ hs0 hs1 ht0 ht1 hV g1 g2 g3 hP hM hC'

/-- With K4t proved, `K4cBoxR` alone gives `Statement` (reduction step). -/
theorem statement_of_k4cBoxR (hR : K4cBoxR) : Statement :=
  statement_of_k4cBox (k4cBox_of_k4cBoxR hR)

end BorceaDegreeFour
