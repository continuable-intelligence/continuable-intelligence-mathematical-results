import CurveIndex.CornerCircle

/-!
# Circle query points at the corner `x`

The corner `x = ρ 0` of the arc is the corner `y` of the reversed arc `revArc ρ` (`revArc ρ 1 = ρ
0`), and the closed curve `Â` is the same function for both arcs (`hatCurve_revArc`). The three
theorems at `y` of `CornerCircle.lean` therefore give the index of `Â` on every small circle about
`x`; the positions of Definition 2.4 move back by half a turn (`sh2`, `cycInd_sh2`): the circle
point at the angle `φ ∈ (-2π, 0)` (clockwise from the point `ρ s_r` of the arc on the circle) sits
in the gap `(3, 4)` of `x` at the position `3 - φ / (2π)`.

* `EndPos.revArc`: the end positions transfer to the reversed arc, `p ↦ sh2 p`;
* `hat_circle_arrive_x`: `ℓ₂` arrives at `x`;
* `hat_circle_leave_x`: `ℓ₁` leaves `x`;
* `hat_circle_free_x`: no end of `A` at `x`.
-/

namespace CurveIndex

open Set Complex
open scoped Real

noncomputable section

/-- The position of a circle point at the angle `φ ∈ (-2π, 0)` about `x` lies in the gap
`(3, 4)`. -/
theorem cposx_mem {φ : ℝ} (hφ : φ ∈ Ioo (-(2 * π)) 0) : 3 - φ / (2 * π) ∈ Ioo (3 : ℝ) 4 := by
  have h := cpos_mem hφ
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Half a turn takes the position at `x` to the position at `y` of the reversed arc. -/
theorem sh2_cposx {φ : ℝ} (hφ : φ ∈ Ioo (-(2 * π)) 0) :
    sh2 (3 - φ / (2 * π)) = 1 - φ / (2 * π) := by
  rw [sh2_of_ge (by linarith [(cposx_mem hφ).1])]
  ring

/-- The corner `y` of the reversed arc is the corner `x` of the arc. -/
theorem revArc_one (ρ : ℝ → ℂ) : revArc ρ 1 = ρ 0 := by
  simp [revArc]

/-- Every end position lies in `[0, 4)`. -/
theorem EndPos.mem_Ico {ρ ℓ : ℝ → ℂ} {t₀ κ s p : ℝ} (hP : EndPos ρ ℓ t₀ κ s p) :
    p ∈ Ico (0 : ℝ) 4 := by
  rcases hP with ⟨hs, w, ε, -, hε, -, rfl⟩ | ⟨-, hp⟩ | ⟨-, hp⟩
  · exact kpos_mem hs hε
  · exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · exact gap_x_mem hp

/-- **Transfer of an end position to the reversed arc.** An interior end at `s` on the side `ε`
is the end at `1 - s` on the side `-ε` of `revArc ρ`; an end at `y` (gap `(1, 2)`) becomes an
end at the corner `x` of the reversed arc (gap `(3, 4)`) and conversely; the position moves by half
a turn. -/
theorem EndPos.revArc {ρ ℓ : ℝ → ℂ} {t₀ κ s p : ℝ} (hρ : ContDiff ℝ 1 ρ)
    (hP : EndPos ρ ℓ t₀ κ s p) : EndPos (revArc ρ) ℓ t₀ κ (1 - s) (sh2 p) := by
  rcases hP with ⟨hs, w, ε, hd, hε, hside, rfl⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · refine Or.inl ⟨one_sub_mem_Ioo hs, w, -ε, hd, by rw [abs_neg, hε], ?_,
      (kpos_revArc hs hε).symm⟩
    rw [cross_revArc hρ]
    have e : κ * -ε * -cross (deriv ρ s) w = κ * ε * cross (deriv ρ s) w := by ring
    rw [e]
    exact hside
  · refine Or.inr (Or.inr ⟨sub_self 1, ?_⟩)
    rw [sh2_of_lt hp.2]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  · exact Or.inr (Or.inl ⟨sub_zero 1, sh2_mem_gap hp⟩)

/-- Normal points of the arc read on the reversed arc, with the positions moved back by half a
turn: the side law at `revArc ρ` with positions `sh2 p₁, sh2 p₂` gives the side law at `ρ` with
positions `p₁, p₂`, with the same `W`. -/
theorem side_of_revArc_at {γ ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) {W : ℝ → ℤ} {p₁ p₂ s ε : ℝ}
    (hp₁ : p₁ ∈ Ico (0 : ℝ) 4) (hp₂ : p₂ ∈ Ico (0 : ℝ) 4) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hε : |ε| = 1)
    (H : ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
      ind γ (revArc ρ (1 - s) + ((-ε * h : ℝ) : ℂ) * I * deriv (revArc ρ) (1 - s)) =
        W h - cycInd (sh2 p₁) (sh2 p₂) (kpos (1 - s) (-ε))) :
    ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, ind γ (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
      W h - cycInd p₁ p₂ (kpos s ε) := by
  obtain ⟨h₀, hh₀, H⟩ := H
  refine ⟨h₀, hh₀, fun h hh => ?_⟩
  rw [normal_revArc hρ s ε h, H h hh, kpos_revArc hs hε, cycInd_sh2 hp₁ hp₂ (kpos_mem hs hε)]

/-- **Circle values at `x` with the leg `ℓ₂` of `A` arriving at `x`.** Hypotheses of
`hat_ind_sides_all` with `s₂ = 0`, the other end `s₁ ≠ 0` with its position `p₁`, and `ℓ₂` a `C¹`
leg regular at its end. For every small `r` the arc meets the circle of radius `r` about `x` at
`ρ s_r` and the leg at the angle `ψ ∈ (-2π, 0)`; with the corner position `3 - ψ / (2π)` there is
one `W` such that the normal points of the arc obey `hat_ind_sides_all` and every other circle
point at the angle `φ` has `ind Â = W h - [3 - φ / (2π) ∈ (p₁, 3 - ψ / (2π))]`. -/
theorem hat_circle_arrive_x {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ p₁ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContDiff ℝ 1 ℓ₂)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ 0)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ 0)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₂ : deriv ℓ₂ 1 ≠ 0) (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 0‖ = r ∧
      ∃ ψ ∈ Ioo (-(2 * π)) 0, (∃ tr ∈ Ioo (0 : ℝ) 1, ℓ₂ tr = circ (ρ 0) (ρ sr) ψ) ∧
      ∃ W : ℝ → ℤ,
        (∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₁ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
          ind (hatCurve ℓ₁ ℓ₂ ρ s₁ 0) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
            W h - cycInd p₁ (3 - ψ / (2 * π)) (kpos s ε)) ∧
        ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, ∀ φ ∈ Ioo (-(2 * π)) 0, φ ≠ ψ →
          ind (hatCurve ℓ₁ ℓ₂ ρ s₁ 0) (circ (ρ 0) (ρ sr) φ) =
            W h - cycInd p₁ (3 - ψ / (2 * π)) (3 - φ / (2 * π)) := by
  have hy := revArc_one ρ
  obtain ⟨r₀, hr₀, H⟩ := hat_circle_arrive_y hℓ₁ hℓ₂ (contDiff_revArc hρ) (injOn_revArc hinj)
    (reg_revArc hρ hreg) (fun h => hs (by linarith)) (by rw [h1, revArc_one_sub]) hz
    (by rw [h2, hy]) (meet_revArc hm₁) (meet_revArc hm₂) hreg₂ (EndPos.revArc hρ hP₁)
  have hcurve : hatCurve ℓ₁ ℓ₂ ρ s₁ 0 = hatCurve ℓ₁ ℓ₂ (revArc ρ) (1 - s₁) 1 := by
    rw [hatCurve_revArc, sub_zero]
  have hp₁ := EndPos.mem_Ico hP₁
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, ψ, hψ, ⟨tr, htr, hℓψ⟩, W, HW, h₀, hh₀, HC⟩ := H r hr
  have hq := sh2_cposx hψ
  have hqm : 3 - ψ / (2 * π) ∈ Ico (0 : ℝ) 4 := gap_x_mem (cposx_mem hψ)
  have hsr' : revArc ρ sr = ρ (1 - sr) := rfl
  rw [hy, hsr'] at hρr hℓψ
  rw [hy, hsr'] at HC
  refine ⟨1 - sr, one_sub_mem_Ioo hsr, hρr, ψ, hψ, ⟨tr, htr, hℓψ⟩, W,
    fun s hs' hsa ε hε => ?_, h₀, hh₀, fun h hh φ hφ hφψ => ?_⟩
  · rw [hcurve]
    refine side_of_revArc_at hρ hp₁ hqm hs' hε ?_
    rw [hq]
    exact HW (1 - s) (one_sub_mem_Ioo hs') (fun h => hsa (by linarith)) (-ε)
      (by rw [abs_neg, hε])
  · rw [hcurve, HC h hh φ hφ hφψ, ← hq, ← sh2_cposx hφ,
      cycInd_sh2 hp₁ hqm (gap_x_mem (cposx_mem hφ))]

/-- **Circle values at `x` with the leg `ℓ₁` of `A` leaving `x`.** Hypotheses of
`hat_ind_sides_all` with `s₁ = 0`, the other end `s₂ ≠ 0` with its position `p₂`, and `ℓ₁` a `C¹`
leg regular at its start. For every small `r` there is one `W` such that the normal points of the
arc obey `hat_ind_sides_all` with the corner position `3 - ψ / (2π)` and every other circle point
about `x` at the angle `φ` has `ind Â = W h - [3 - φ / (2π) ∈ (3 - ψ / (2π), p₂)]`. -/
theorem hat_circle_leave_x {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₂ p₂ : ℝ}
    (hℓ₁ : ContDiff ℝ 1 ℓ₁) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₂ ≠ 0)
    (h1 : ℓ₁ 0 = ρ 0) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₁ : deriv ℓ₁ 0 ≠ 0) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 0‖ = r ∧
      ∃ ψ ∈ Ioo (-(2 * π)) 0, (∃ tr ∈ Ioo (0 : ℝ) 1, ℓ₁ tr = circ (ρ 0) (ρ sr) ψ) ∧
      ∃ W : ℝ → ℤ,
        (∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₂ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
          ind (hatCurve ℓ₁ ℓ₂ ρ 0 s₂) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
            W h - cycInd (3 - ψ / (2 * π)) p₂ (kpos s ε)) ∧
        ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, ∀ φ ∈ Ioo (-(2 * π)) 0, φ ≠ ψ →
          ind (hatCurve ℓ₁ ℓ₂ ρ 0 s₂) (circ (ρ 0) (ρ sr) φ) =
            W h - cycInd (3 - ψ / (2 * π)) p₂ (3 - φ / (2 * π)) := by
  have hy := revArc_one ρ
  obtain ⟨r₀, hr₀, H⟩ := hat_circle_leave_y hℓ₁ hℓ₂ (contDiff_revArc hρ) (injOn_revArc hinj)
    (reg_revArc hρ hreg) (fun h => hs (by linarith)) (by rw [h1, hy]) hz
    (by rw [h2, revArc_one_sub]) (meet_revArc hm₁) (meet_revArc hm₂) hreg₁ (EndPos.revArc hρ hP₂)
  have hcurve : hatCurve ℓ₁ ℓ₂ ρ 0 s₂ = hatCurve ℓ₁ ℓ₂ (revArc ρ) 1 (1 - s₂) := by
    rw [hatCurve_revArc, sub_zero]
  have hp₂ := EndPos.mem_Ico hP₂
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, ψ, hψ, ⟨tr, htr, hℓψ⟩, W, HW, h₀, hh₀, HC⟩ := H r hr
  have hq := sh2_cposx hψ
  have hqm : 3 - ψ / (2 * π) ∈ Ico (0 : ℝ) 4 := gap_x_mem (cposx_mem hψ)
  have hsr' : revArc ρ sr = ρ (1 - sr) := rfl
  rw [hy, hsr'] at hρr hℓψ
  rw [hy, hsr'] at HC
  refine ⟨1 - sr, one_sub_mem_Ioo hsr, hρr, ψ, hψ, ⟨tr, htr, hℓψ⟩, W,
    fun s hs' hsb ε hε => ?_, h₀, hh₀, fun h hh φ hφ hφψ => ?_⟩
  · rw [hcurve]
    refine side_of_revArc_at hρ hqm hp₂ hs' hε ?_
    rw [hq]
    exact HW (1 - s) (one_sub_mem_Ioo hs') (fun h => hsb (by linarith)) (-ε)
      (by rw [abs_neg, hε])
  · rw [hcurve, HC h hh φ hφ hφψ, ← hq, ← sh2_cposx hφ,
      cycInd_sh2 hqm hp₂ (gap_x_mem (cposx_mem hφ))]

/-- **Circle values at `x` when `A` has no end at `x`.** Hypotheses of `hat_ind_sides_all` with
`s₁ ≠ 0` and `s₂ ≠ 0`. For every small `r` there is one `W` such that the normal points of the arc
obey `hat_ind_sides_all` and every circle point about `x` at the angle `φ ∈ (-2π, 0)` has
`ind Â = W h - [3 - φ / (2π) ∈ (p₁, p₂)]`. -/
theorem hat_circle_free_x {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ p₁ p₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ s₂) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 0‖ = r ∧
      ∃ W : ℝ → ℤ,
        (∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₁ → s ≠ s₂ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
          ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
            W h - cycInd p₁ p₂ (kpos s ε)) ∧
        ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, ∀ φ ∈ Ioo (-(2 * π)) 0,
          ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (circ (ρ 0) (ρ sr) φ) =
            W h - cycInd p₁ p₂ (3 - φ / (2 * π)) := by
  have hy := revArc_one ρ
  obtain ⟨r₀, hr₀, H⟩ := hat_circle_free_y hℓ₁ hℓ₂ (contDiff_revArc hρ) (injOn_revArc hinj)
    (reg_revArc hρ hreg) (fun h => hs (by linarith)) (fun h => hs₁ (by linarith))
    (fun h => hs₂ (by linarith)) (by rw [h1, revArc_one_sub]) hz (by rw [h2, revArc_one_sub])
    (meet_revArc hm₁) (meet_revArc hm₂) (EndPos.revArc hρ hP₁) (EndPos.revArc hρ hP₂)
  have hcurve := hatCurve_revArc ℓ₁ ℓ₂ ρ s₁ s₂
  have hp₁ := EndPos.mem_Ico hP₁
  have hp₂ := EndPos.mem_Ico hP₂
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, W, HW, h₀, hh₀, HC⟩ := H r hr
  have hsr' : revArc ρ sr = ρ (1 - sr) := rfl
  rw [hy, hsr'] at hρr
  rw [hy, hsr'] at HC
  refine ⟨1 - sr, one_sub_mem_Ioo hsr, hρr, W, fun s hs' hsa hsb ε hε => ?_, h₀, hh₀,
    fun h hh φ hφ => ?_⟩
  · rw [hcurve]
    exact side_of_revArc_at hρ hp₁ hp₂ hs' hε (HW (1 - s) (one_sub_mem_Ioo hs')
      (fun h => hsa (by linarith)) (fun h => hsb (by linarith)) (-ε) (by rw [abs_neg, hε]))
  · rw [hcurve, HC h hh φ hφ, ← sh2_cposx hφ,
      cycInd_sh2 hp₁ hp₂ (gap_x_mem (cposx_mem hφ))]

end

end CurveIndex
