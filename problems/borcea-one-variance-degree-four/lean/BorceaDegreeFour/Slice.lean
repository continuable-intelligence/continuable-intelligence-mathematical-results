import BorceaDegreeFour.Quarter

set_option autoImplicit false

/-!
# Walsh slices with a fixed pole (Lemma 16 of the note) and the split of `K4cBoxR` by `‖y‖`

For a pole `H`, the polar form of `F'` (`F = t (t - 1)(t - b)(t - d)`) on the triple `(H, k, k)`
is the quadratic `A k² + B k + C` with `A = 12H - 3e₁`, `B = 4e₂ - 6e₁H`, `C = 2e₂H - 3e₃`
(`apolarForm_slice`). If `4 ‖H‖ ≤ T`, Rouché in degree two and `(x + y)² ≤ 2x² + 2y²` give
(`box_of_slice`): `‖A‖² T⁴ + 256 ‖C‖² < 8 ‖B‖² T²` ⇒ some critical point has `4 ‖w_j‖ ≤ T`.
At the regular 4-gon every pole in the closed disk is tight (the slice returns the double zero
`k = 1/2`, the triple critical point).

`QuarterSplit` (definition) asks for this inequality with `T = 1 + ‖y‖` on the domain of
`K4cBoxR` restricted to `Im y ≥ 0`: with the pole `H = 3/16` where `‖y‖ ≤ 1/5`, and with the pole
`H = 1/4` where `‖y‖ ≥ 1/5`. The domain is made of consequences of the hypotheses of `K4cBoxR`
(the moment failure through `‖6 g² - e₂‖ ≤ 3 (‖y‖² + (1 - s)²)`), and the half `Im y < 0` is the
conjugate configuration (`slice_conj`). `k4cBoxR_of_quarterSplit : QuarterSplit → K4cBoxR` is a
reduction step, not a hypothesis of `main`; `main` uses the refinement `CornerSplit`
(`Corner.lean`).
-/

namespace BorceaDegreeFour

open ComplexConjugate

/-- Leading coefficient of the Walsh slice `(H, k, k)` in the normal form. -/
def sliceA (H b d : ℂ) : ℂ := 12 * H - 3 * (1 + b + d)

/-- Middle coefficient of the Walsh slice `(H, k, k)`. -/
def sliceB (H b d : ℂ) : ℂ := 4 * (b + d + b * d) - 6 * (1 + b + d) * H

/-- Constant coefficient of the Walsh slice `(H, k, k)`. -/
def sliceC (H b d : ℂ) : ℂ := 2 * (b + d + b * d) * H - 3 * (b * d)

/-- The polar form of `F'` on the triple `(H, k, k)`. -/
lemma apolarForm_slice (H b d k : ℂ) :
    apolarForm 1 b d H k k = sliceA H b d * k ^ 2 + sliceB H b d * k + sliceC H b d := by
  unfold apolarForm sliceA sliceB sliceC; ring

/-- Lemma 16 of the note (Rouché on the slice with pole `H`): `4 ‖H‖ ≤ T` and
`‖A‖² T⁴ + 256 ‖C‖² < 8 ‖B‖² T²` give a critical point with `4 ‖w_j‖ ≤ T`. -/
theorem box_of_slice (H b d w₁ w₂ w₃ : ℂ) (T : ℝ) (hH : 4 * ‖H‖ ≤ T)
    (hV : CritVieta b d w₁ w₂ w₃)
    (h : ‖sliceA H b d‖ ^ 2 * T ^ 4 + 256 * ‖sliceC H b d‖ ^ 2 <
      8 * ‖sliceB H b d‖ ^ 2 * T ^ 2) :
    4 * ‖w₁‖ ≤ T ∨ 4 * ‖w₂‖ ≤ T ∨ 4 * ‖w₃‖ ≤ T := by
  set R := T / 4 with hR
  have hHR : ‖H‖ ≤ R := by rw [hR]; linarith
  have hR0 : 0 ≤ R := (norm_nonneg H).trans hHR
  set α := ‖sliceA H b d‖
  set β := ‖sliceB H b d‖
  set γ := ‖sliceC H b d‖
  have hβ : 0 ≤ β := norm_nonneg _
  have hT4 : T = 4 * R := by rw [hR]; ring
  have key : α * R ^ 2 + γ < β * R := by
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ β * R := mul_nonneg hβ hR0
    have hsq : (β * R) ^ 2 ≤ (α * R ^ 2 + γ) ^ 2 := pow_le_pow_left₀ h0 hc 2
    rw [hT4] at h
    nlinarith [sq_nonneg (α * R ^ 2 - γ)]
  obtain ⟨k, hk, hkR⟩ :=
    exists_root_of_rouche_two (sliceA H b d) (sliceB H b d) (sliceC H b d) R key
  have hΦ : apolarForm 1 b d H k k = 0 := by rw [apolarForm_slice]; exact hk
  rcases box_of_apolar b d w₁ w₂ w₃ H k k R hV hΦ hHR hkR.le hkR.le with h' | h' | h'
  · exact Or.inl (by rw [hT4]; linarith)
  · exact Or.inr (Or.inl (by rw [hT4]; linarith))
  · exact Or.inr (Or.inr (by rw [hT4]; linarith))

/-- The slice coefficients of the conjugate configuration (a pole with `conj H = H`) are the
conjugates, so their norms agree. -/
lemma slice_conj (H b d : ℂ) (hH : conj H = H) :
    ‖sliceA H (conj b) (conj d)‖ = ‖sliceA H b d‖ ∧
      ‖sliceB H (conj b) (conj d)‖ = ‖sliceB H b d‖ ∧
      ‖sliceC H (conj b) (conj d)‖ = ‖sliceC H b d‖ := by
  have eA : sliceA H (conj b) (conj d) = conj (sliceA H b d) := by
    simp only [sliceA, map_sub, map_mul, map_add, map_one, hH, map_ofNat]
  have eB : sliceB H (conj b) (conj d) = conj (sliceB H b d) := by
    simp only [sliceB, map_sub, map_mul, map_add, map_one, hH, map_ofNat]
  have eC : sliceC H (conj b) (conj d) = conj (sliceC H b d) := by
    simp only [sliceC, map_sub, map_mul, map_add, hH, map_ofNat]
  exact ⟨by rw [eA, Complex.norm_conj], by rw [eB, Complex.norm_conj],
    by rw [eC, Complex.norm_conj]⟩

/-- The slice inequality with `T` at a pole, as a predicate. -/
def SliceIneq (H b d : ℂ) (T : ℝ) : Prop :=
  ‖sliceA H b d‖ ^ 2 * T ^ 4 + 256 * ‖sliceC H b d‖ ^ 2 < 8 * ‖sliceB H b d‖ ^ 2 * T ^ 2

lemma sliceIneq_of_conj (H b d : ℂ) (T : ℝ) (hH : conj H = H)
    (h : SliceIneq H (conj b) (conj d) T) : SliceIneq H b d T := by
  obtain ⟨eA, eB, eC⟩ := slice_conj H b d hH
  unfold SliceIneq at h ⊢
  rwa [eA, eB, eC] at h

/-- A remaining inequality (reduction step, not a hypothesis of `main`): on the domain
of `K4cBoxR` with `Im y ≥ 0` (relaxed to the consequences listed), the slice inequality with
`T = 1 + ‖y‖` holds with the pole `3/16` where `‖y‖ ≤ 1/5` and with the pole `1/4` where
`‖y‖ ≥ 1/5`. -/
def QuarterSplit : Prop :=
  ∀ (s t : ℝ) (y b d : ℂ), b = (s : ℂ) - (t : ℂ) * y → d = (s : ℂ) + (1 - (t : ℂ)) * y →
    0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ y.im →
    (1 + ‖y‖) ^ 2 < 8 → (1 + ‖y‖) ^ 2 < 8 * ‖b‖ ^ 2 → (1 + ‖y‖) ^ 2 < 8 * ‖d‖ ^ 2 →
    (1 + ‖y‖) ^ 3 < 16 * (‖b‖ * ‖d‖) →
    ‖6 * ((1 + b + d) / 4) ^ 2 - (b + d + b * d)‖ ≤ 3 * (‖y‖ ^ 2 + (1 - s) ^ 2) →
    (‖y‖ ≤ 1 / 5 → SliceIneq (3 / 16) b d (1 + ‖y‖)) ∧
      (1 / 5 ≤ ‖y‖ → SliceIneq (1 / 4) b d (1 + ‖y‖))

/-- The moment term of the conjugate configuration has the same norm. -/
lemma moment_conj (b d : ℂ) :
    ‖6 * ((1 + conj b + conj d) / 4) ^ 2 - (conj b + conj d + conj b * conj d)‖ =
      ‖6 * ((1 + b + d) / 4) ^ 2 - (b + d + b * d)‖ := by
  rw [← Complex.norm_conj (6 * ((1 + b + d) / 4) ^ 2 - (b + d + b * d))]
  congr 1
  simp only [map_sub, map_mul, map_add, map_one, map_pow, map_div₀, map_ofNat]

/-- Reduction: `QuarterSplit` closes all of `K4cBoxR`. -/
theorem k4cBoxR_of_quarterSplit (hQ : QuarterSplit) : K4cBoxR := by
  intro s t y w₁ w₂ w₃ hs0 hs1 ht0 ht1 hV g1 g2 g3 hP hM _
  set b : ℂ := (s : ℂ) - (t : ℂ) * y with hb
  set d : ℂ := (s : ℂ) + (1 - (t : ℂ)) * y with hd
  have hX : ‖6 * ((1 + b + d) / 4) ^ 2 - (b + d + b * d)‖ ≤ 3 * (‖y‖ ^ 2 + (1 - s) ^ 2) := by
    have hρ := boxRho_sq_le s t y hs1 ht0 ht1
    nlinarith [sq_nonneg ‖(1 + b + d) / 4 - (s : ℂ)‖]
  have hN := norm_nonneg y
  -- the slice inequality at the original configuration, through the conjugate if `Im y < 0`
  have main : (‖y‖ ≤ 1 / 5 → SliceIneq (3 / 16) b d (1 + ‖y‖)) ∧
      (1 / 5 ≤ ‖y‖ → SliceIneq (1 / 4) b d (1 + ‖y‖)) := by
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
      exact ⟨fun h5 => sliceIneq_of_conj _ b d _ c1 (h.1 h5),
        fun h5 => sliceIneq_of_conj _ b d _ c2 (h.2 h5)⟩
  rcases le_total ‖y‖ (1 / 5) with h5 | h5
  · refine box_of_slice (3 / 16) b d w₁ w₂ w₃ (1 + ‖y‖) ?_ hV (main.1 h5)
    rw [norm_div, Complex.norm_ofNat, Complex.norm_ofNat]; linarith
  · refine box_of_slice (1 / 4) b d w₁ w₂ w₃ (1 + ‖y‖) ?_ hV (main.2 h5)
    rw [norm_div, norm_one, Complex.norm_ofNat]; linarith

/-- With K4t proved, `QuarterSplit` alone gives `Statement` (reduction step). -/
theorem statement_of_quarterSplit (hQ : QuarterSplit) : Statement :=
  statement_of_k4cBoxR (k4cBoxR_of_quarterSplit hQ)

end BorceaDegreeFour
