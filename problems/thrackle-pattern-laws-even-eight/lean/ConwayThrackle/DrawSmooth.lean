import ConwayThrackle.DrawGGPack

/-!
The corner counts of `CurveIndex` (KTwoCorner*) ask the path `σ` of `B` to be `C¹` on `ℝ`. The path
`gpth r f₁ f₂ w` turns at the vertex `w`; the time change `sth` (`sth t = 1/2 - 2 (1/2 - t)²` for `t
≤ 1/2`, `1/2 + 2 (t - 1/2)²` after, inverse `sthi`) stops it at `w`, and `gpth ∘ sth` is `C¹` when
both legs are (`pglue`, `contDiff_pglue`). The crossings move to `sthi s`, the velocities are
multiplied by `sth' = 4 |t - 1/2| > 0` away from `w`, and the signed count is unchanged
(`pack_sth`).
-/

namespace ConwayThrackle.Draw

open Set CurveIndex

/-- Two curves glued at `c`. -/
noncomputable def pglue (F₁ F₂ : ℝ → ℂ) (c t : ℝ) : ℂ := if t ≤ c then F₁ t else F₂ t

theorem hasDerivAt_pglue {F₁ F₂ : ℝ → ℂ} {c t : ℝ} {D₁ D₂ : ℂ} (h₁ : HasDerivAt F₁ D₁ t)
    (h₂ : HasDerivAt F₂ D₂ t) (hc : F₁ c = F₂ c) (hD : t = c → D₁ = D₂) :
    HasDerivAt (pglue F₁ F₂ c) (if t ≤ c then D₁ else D₂) t := by
  rcases lt_trichotomy t c with h | h | h
  · rw [if_pos h.le]
    exact h₁.congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun x hx => if_pos hx.le)
  · have e := hD h
    rw [if_pos h.le]
    rw [h] at h₁ h₂ ⊢
    have hL : ∀ x ∈ Iic c, pglue F₁ F₂ c x = F₁ x := fun x hx => if_pos hx
    have hR : ∀ x ∈ Ici c, pglue F₁ F₂ c x = F₂ x := by
      intro x hx
      rcases eq_or_lt_of_le (mem_Ici.1 hx) with hx | hx
      · rw [← hx, pglue, if_pos le_rfl, hc]
      · exact if_neg (not_le.2 hx)
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici]
    refine (h₁.hasDerivWithinAt.congr hL (hL c (mem_Iic.2 le_rfl))).union ?_
    rw [e]
    exact h₂.hasDerivWithinAt.congr hR (hR c (mem_Ici.2 le_rfl))
  · rw [if_neg (not_le.2 h)]
    exact h₂.congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun x hx => if_neg (not_le.2 hx))

/-- **Two `C¹` curves that agree to first order at `c` glue to a `C¹` curve.** -/
theorem contDiff_pglue {F₁ F₂ : ℝ → ℂ} {c : ℝ} (h₁ : ContDiff ℝ 1 F₁) (h₂ : ContDiff ℝ 1 F₂)
    (hc : F₁ c = F₂ c) (hD : deriv F₁ c = deriv F₂ c) : ContDiff ℝ 1 (pglue F₁ F₂ c) := by
  have d₁ := h₁.differentiable one_ne_zero
  have d₂ := h₂.differentiable one_ne_zero
  have H : ∀ t, HasDerivAt (pglue F₁ F₂ c)
      (if t ≤ c then deriv F₁ t else deriv F₂ t) t := fun t =>
    hasDerivAt_pglue (d₁ t).hasDerivAt (d₂ t).hasDerivAt hc (fun h => h ▸ hD)
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (H t).differentiableAt, ?_⟩
  have e : deriv (pglue F₁ F₂ c) = fun t => if t ≤ c then deriv F₁ t else deriv F₂ t :=
    funext fun t => (H t).deriv
  rw [e]
  exact Continuous.if_le (h₁.continuous_deriv le_rfl) (h₂.continuous_deriv le_rfl)
    continuous_id continuous_const (fun x hx => hx ▸ hD)

/-- The time change that stops at `1/2`. -/
noncomputable def sth (t : ℝ) : ℝ := if t ≤ 1 / 2 then 1 / 2 - 2 * (1 / 2 - t) ^ 2
  else 1 / 2 + 2 * (t - 1 / 2) ^ 2

/-- Its inverse. -/
noncomputable def sthi (s : ℝ) : ℝ := if s ≤ 1 / 2 then 1 / 2 - Real.sqrt ((1 / 2 - s) / 2)
  else 1 / 2 + Real.sqrt ((s - 1 / 2) / 2)

/-- Its velocity. -/
noncomputable def sthd (t : ℝ) : ℝ := 4 * |t - 1 / 2|

theorem sth_le_iff (t : ℝ) : sth t ≤ 1 / 2 ↔ t ≤ 1 / 2 := by
  unfold sth
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => by nlinarith⟩
  · constructor
    · intro h'
      have : 0 < (t - 1 / 2) ^ 2 := by
        have : t - 1 / 2 ≠ 0 := by intro e; apply h; linarith
        positivity
      linarith
    · intro h'
      exact absurd h' h

theorem sth_sthi (s : ℝ) : sth (sthi s) = s := by
  unfold sthi
  split_ifs with h
  · have hq := Real.sqrt_nonneg ((1 / 2 - s) / 2)
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (1 / 2 - s) / 2 by linarith)
    rw [sth, if_pos (by linarith)]
    nlinarith
  · have hq := Real.sqrt_pos.2 (show (0 : ℝ) < (s - 1 / 2) / 2 by linarith)
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (s - 1 / 2) / 2 by linarith)
    rw [sth, if_neg (by linarith)]
    nlinarith

theorem sthi_sth (t : ℝ) : sthi (sth t) = t := by
  by_cases h : t ≤ 1 / 2
  · have h' := (sth_le_iff t).2 h
    rw [sthi, if_pos h', sth, if_pos h]
    have e : (1 / 2 - (1 / 2 - 2 * (1 / 2 - t) ^ 2)) / 2 = (1 / 2 - t) ^ 2 := by ring
    rw [e, Real.sqrt_sq (by linarith)]
    ring
  · have h' : ¬ sth t ≤ 1 / 2 := fun h' => h ((sth_le_iff t).1 h')
    rw [sthi, if_neg h', sth, if_neg h]
    have e : (1 / 2 + 2 * (t - 1 / 2) ^ 2 - 1 / 2) / 2 = (t - 1 / 2) ^ 2 := by ring
    rw [e, Real.sqrt_sq (by linarith)]
    ring

theorem sth_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : sth t ∈ Icc (0 : ℝ) 1 := by
  unfold sth
  split_ifs with h
  · constructor <;> nlinarith [ht.1, ht.2]
  · constructor <;> nlinarith [ht.1, ht.2]

theorem sth_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : sth t ∈ Ioo (0 : ℝ) 1 := by
  unfold sth
  split_ifs with h
  · constructor <;> nlinarith [ht.1, ht.2]
  · constructor <;> nlinarith [ht.1, ht.2]

theorem sthi_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : sthi s ∈ Ioo (0 : ℝ) 1 := by
  set t := sthi s with ht
  have e : sth t = s := sth_sthi s
  constructor
  · by_contra h
    have h := not_lt.1 h
    have : sth t ≤ 0 := by
      unfold sth
      rw [if_pos (by linarith)]
      nlinarith
    linarith [hs.1]
  · by_contra h
    have h := not_lt.1 h
    have : 1 ≤ sth t := by
      unfold sth
      rw [if_neg (by linarith)]
      nlinarith
    linarith [hs.2]

theorem sth_zero : sth 0 = 0 := by norm_num [sth]

theorem sth_one : sth 1 = 1 := by norm_num [sth]

theorem sth_half : sth (1 / 2) = 1 / 2 := by norm_num [sth]

theorem hasDerivAt_sth {t : ℝ} (ht : t ≠ 1 / 2) : HasDerivAt sth (sthd t) t := by
  rcases lt_or_gt_of_ne ht with h | h
  · have hd : HasDerivAt (fun t : ℝ => 1 / 2 - 2 * ((1 / 2 - t) * (1 / 2 - t)))
        (4 * (1 / 2 - t)) t := by
      have h0 := (hasDerivAt_id' t).const_sub (1 / 2)
      exact (((h0.mul h0).const_mul 2).const_sub (1 / 2)).congr_deriv (by ring)
    have e : sthd t = 4 * (1 / 2 - t) := by
      unfold sthd
      rw [abs_of_neg (by linarith)]
      ring
    rw [e]
    exact hd.congr_of_eventuallyEq ((eventually_lt_nhds h).mono fun x hx => by
      rw [sth, if_pos hx.le]
      ring)
  · have hd : HasDerivAt (fun t : ℝ => 1 / 2 + 2 * ((t - 1 / 2) * (t - 1 / 2)))
        (4 * (t - 1 / 2)) t := by
      have h0 := (hasDerivAt_id' t).sub_const (1 / 2)
      exact (((h0.mul h0).const_mul 2).const_add (1 / 2)).congr_deriv (by ring)
    have e : sthd t = 4 * (t - 1 / 2) := by
      unfold sthd
      rw [abs_of_pos (by linarith)]
    rw [e]
    exact hd.congr_of_eventuallyEq ((eventually_gt_nhds h).mono fun x hx => by
      rw [sth, if_neg (not_le.2 hx)]
      ring)

theorem sthd_pos {t : ℝ} (ht : t ≠ 1 / 2) : 0 < sthd t := by
  unfold sthd
  have : 0 < |t - 1 / 2| := abs_pos.2 (sub_ne_zero.2 ht)
  linarith

/-- **The crossing data of `σ₀` move to `σ₀ ∘ sth`** with the same signed count. -/
theorem pack_sth {σ₀ Â : ℝ → ℂ} {S : Finset ℝ} {τ : ℝ → ℝ} {v w : ℝ → ℂ}
    (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1) (hh : ∀ s ∈ S, s ≠ 1 / 2)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, σ₀ s = Â t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ₀ s = Â (τ s) ∧
      HasDerivAt Â (v s) (τ s) ∧ HasDerivAt σ₀ (w s) s ∧ cross (v s) (w s) ≠ 0) :
    ∃ (S' : Finset ℝ) (τ' : ℝ → ℝ) (v' w' : ℝ → ℂ), (∀ s ∈ S', s ∈ Ioo (0 : ℝ) 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (σ₀ ∘ sth) s = Â t → s ∈ S' ∧ t = τ' s) ∧
      (∀ s ∈ S', τ' s ∈ Ioo (0 : ℝ) 1 ∧ (σ₀ ∘ sth) s = Â (τ' s) ∧
        HasDerivAt Â (v' s) (τ' s) ∧ HasDerivAt (σ₀ ∘ sth) (w' s) s ∧ cross (v' s) (w' s) ≠ 0) ∧
      (∑ s ∈ S', if 0 < cross (v' s) (w' s) then (1 : ℤ) else -1) =
        ∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1 := by
  have hne : ∀ s ∈ S.image sthi, s ≠ 1 / 2 := by
    intro s hs e
    obtain ⟨s₀, h₀, rfl⟩ := Finset.mem_image.1 hs
    apply hh s₀ h₀
    rw [← sth_sthi s₀, e, sth_half]
  refine ⟨S.image sthi, fun s => τ (sth s), fun s => v (sth s),
    fun s => ((sthd s : ℝ) : ℂ) * w (sth s), ?_, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨s₀, h₀, rfl⟩ := Finset.mem_image.1 hs
    exact sthi_mem_Ioo (hS s₀ h₀)
  · intro s hs t ht h
    obtain ⟨h1, h2⟩ := hmeet (sth s) (sth_mem_Ioo hs) t ht h
    exact ⟨Finset.mem_image.2 ⟨sth s, h1, sthi_sth s⟩, h2⟩
  · intro s hs
    have hs' : sth s ∈ S := by
      obtain ⟨s₀, h₀, rfl⟩ := Finset.mem_image.1 hs
      rw [sth_sthi]
      exact h₀
    obtain ⟨c1, c2, c3, c4, c5⟩ := hcross (sth s) hs'
    refine ⟨c1, c2, c3, c4.scomp s (hasDerivAt_sth (hne s hs)) |>.congr_deriv ?_, ?_⟩
    · simp [Complex.real_smul]
    · rw [cross_real_mul_right]
      exact mul_ne_zero (sthd_pos (hne s hs)).ne' c5
  · rw [Finset.sum_image (fun a _ b _ h => by rw [← sth_sthi a, h, sth_sthi])]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hp := sthd_pos (hne _ (Finset.mem_image_of_mem sthi hs))
    simp only [sth_sthi, cross_real_mul_right, mul_pos_iff_of_pos_left hp]

end ConwayThrackle.Draw
