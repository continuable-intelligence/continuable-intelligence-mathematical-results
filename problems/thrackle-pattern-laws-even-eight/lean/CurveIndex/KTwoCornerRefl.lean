import CurveIndex.KTwoCornerEnd

/-!
# Condition (K2) with an end of `B` at a corner: the reflected configurations

Filković (arXiv:2612.01414v1), Condition (K), (K2), equation (1): the configurations of the path `B`
with one end at a corner of the arc `r = ρ` other than "interior start, end at `y`" of
`KTwoCornerEnd.lean`, each by a reflection and no new case analysis.

* end of `B` at `x = ρ 0`: the reversed arc `revArc ρ` (`k2_corner_arrive_x`, `k2_corner_leave_x`,
  `k2_corner_free_x`);
* start of `B` at `y` or `x`: the reversed path `revArc σ`, whose crossings are `1 - s` with the
  derivative `-w (1 - s)` and opposite signs (`revPath_meet`, `EndPos.revPath`;
  `k2_corner_*_y_start`, `k2_corner_*_x_start`).
-/

namespace CurveIndex

open Set Complex
open scoped Real

noncomputable section

/-- **End positions of a reversed path.** An end of `ℓ` at the parameter `t₀` (with the
orientation `κ`) is the end of `revArc ℓ` at `1 - t₀` with the orientation `-κ`, at the same
position. -/
theorem EndPos.revPath {ρ ℓ : ℝ → ℂ} {t₀ κ s p t₁ κ' : ℝ} (hP : EndPos ρ ℓ t₀ κ s p)
    (ht : t₀ + t₁ = 1) (hκ : κ + κ' = 0) : EndPos ρ (CurveIndex.revArc ℓ) t₁ κ' s p := by
  rcases hP with ⟨hs, w, ε, hd, hε, hside, hp⟩ | h | h
  · refine Or.inl ⟨hs, -w, ε, ?_, hε, ?_, hp⟩
    · have e : t₀ = 1 - t₁ := by linarith
      subst e
      have hh : HasDerivAt (fun x : ℝ => 1 - x) (-1) t₁ := (hasDerivAt_id' t₁).const_sub 1
      exact (hd.scomp t₁ hh).congr_deriv (by simp : (-1 : ℝ) • w = -w)
    · have e : κ' = -κ := by linarith
      rw [e, cross_neg_right]
      have e2 : -κ * ε * -cross (deriv ρ s) w = κ * ε * cross (deriv ρ s) w := by ring
      rw [e2]
      exact hside
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- **Crossings of a reversed path.** The contract C5 for `σ` against `γ` with the finite set `S`
gives C5 for `revArc σ` with `S.image (1 - ·)`, the parameters `τ (1 - s)`, the derivatives
`v (1 - s)` and `-w (1 - s)`, and the signed count changes sign. -/
theorem revPath_meet {γ σ : ℝ → ℂ} {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ)
    (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, σ s = γ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = γ (τ s) ∧ HasDerivAt γ (v s) (τ s) ∧
      HasDerivAt σ (w s) s ∧ cross (v s) (w s) ≠ 0) :
    (∀ s ∈ S.image (fun s => 1 - s), s ∈ Ioo (0 : ℝ) 1) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, revArc σ s = γ t →
      s ∈ S.image (fun s => 1 - s) ∧ t = τ (1 - s)) ∧
    (∀ s ∈ S.image (fun s => 1 - s), τ (1 - s) ∈ Ioo (0 : ℝ) 1 ∧
      revArc σ s = γ (τ (1 - s)) ∧ HasDerivAt γ (v (1 - s)) (τ (1 - s)) ∧
      HasDerivAt (revArc σ) (-w (1 - s)) s ∧ cross (v (1 - s)) (-w (1 - s)) ≠ 0) ∧
    (∑ s ∈ S.image (fun s => 1 - s),
        if 0 < cross (v (1 - s)) (-w (1 - s)) then (1 : ℤ) else -1) =
      -(∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) := by
  have hmem : ∀ s, s ∈ S.image (fun s => 1 - s) ↔ 1 - s ∈ S := fun s => by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [sub_sub_cancel]
    · intro h
      exact ⟨1 - s, h, sub_sub_cancel 1 s⟩
  refine ⟨fun s hs => ?_, fun s hs t ht he => ?_, fun s hs => ?_, ?_⟩
  · have h := hS _ ((hmem s).1 hs)
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  · obtain ⟨h1, h2⟩ := hmeet (1 - s) (one_sub_mem_Ioo hs) t ht he
    exact ⟨(hmem s).2 h1, h2⟩
  · obtain ⟨a, b, c, d, e⟩ := hcross _ ((hmem s).1 hs)
    refine ⟨a, b, c, ?_, ?_⟩
    · have hh : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := (hasDerivAt_id' s).const_sub 1
      exact (d.scomp s hh).congr_deriv (by simp : (-1 : ℝ) • w (1 - s) = -w (1 - s))
    · rw [cross_neg_right]
      exact neg_ne_zero.2 e
  · rw [Finset.sum_image (fun a _ b _ h => by simpa using h), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [sub_sub_cancel, cross_neg_right]
    have e := (hcross s hs).2.2.2.2
    rcases lt_or_gt_of_ne e with h | h
    · rw [if_pos (by linarith), if_neg (not_lt.2 h.le)]
      norm_num
    · rw [if_neg (not_lt.2 (by linarith)), if_pos h]

/-- **(K2), `A` arriving at `x` (`s₂ = 0`), `B` ending at the corner `x = ρ 0`.** The theorem at `y`
for the
reversed arc `revArc ρ` (`EndPos.revArc`, `hatCurve_revArc`); the positions move back by half a turn
(`cycInd_sh2`, `sh2_cposx`), the end of `B` sits at `3 - φ / (2π)` in the gap `(3, 4)` of `x`. -/
theorem k2_corner_arrive_x {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₁ p₁ u₁ q₁ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContDiff ℝ 1 ℓ₂)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ 0)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ 0)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₂ : deriv ℓ₂ 1 ≠ 0) (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁)
    (hσ : ContDiff ℝ 1 σ) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hu₁s : u₁ ≠ s₁)
    (hσ0 : σ 0 = ρ u₁) (hσ1 : σ 1 = ρ 0) (hσreg : deriv σ 1 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₁ : EndPos ρ σ 0 1 u₁ q₁)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ 0 t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ 0 (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ 0) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 0‖ = r ∧
      ∃ ψ ∈ Ioo (-(2 * π)) 0, (∃ tr ∈ Ioo (0 : ℝ) 1, ℓ₂ tr = circ (ρ 0) (ρ sr) ψ) ∧
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 0) (ρ sr) φ) ∧ φ ≠ ψ ∧
        (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
          cycInd p₁ (3 - ψ / (2 * π)) q₁ - cycInd p₁ (3 - ψ / (2 * π)) (3 - φ / (2 * π)) := by
  have hy := revArc_one ρ
  have hcurve : hatCurve ℓ₁ ℓ₂ ρ s₁ 0 = hatCurve ℓ₁ ℓ₂ (revArc ρ) (1 - s₁) 1 := by
    rw [hatCurve_revArc, sub_zero]
  rw [hcurve] at hmeet hcross
  obtain ⟨r₀, hr₀, H⟩ := k2_corner_arrive_y hℓ₁ hℓ₂ (contDiff_revArc hρ) (injOn_revArc hinj)
    (reg_revArc hρ hreg) (fun h => hs (by linarith)) (by rw [h1, revArc_one_sub]) hz
    (by rw [h2, hy]) (meet_revArc hm₁) (meet_revArc hm₂) hreg₂ (EndPos.revArc hρ hP₁)
    hσ (one_sub_mem_Ioo hu₁) (fun h => hu₁s (by linarith)) (by rw [hσ0, revArc_one_sub])
    (by rw [hσ1, hy]) hσreg (fun t ht s hs' => hσρ t ht (1 - s) (one_sub_mem_Icc hs'))
    (EndPos.revArc hρ hQ₁) S hS hmeet hcross
  have hp₁ := EndPos.mem_Ico hP₁
  have hq₁ := EndPos.mem_Ico hQ₁
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, ψ, hψ, ⟨tr, htr, hℓψ⟩, φ, hφ, ⟨t, ht, hσφ⟩, hne, hsum⟩ := H r hr
  have hsr' : revArc ρ sr = ρ (1 - sr) := rfl
  rw [hy, hsr'] at hρr hℓψ hσφ
  refine ⟨1 - sr, one_sub_mem_Ioo hsr, hρr, ψ, hψ, ⟨tr, htr, hℓψ⟩, φ, hφ, ⟨t, ht, hσφ⟩, hne, ?_⟩
  have hqm : 3 - ψ / (2 * π) ∈ Ico (0 : ℝ) 4 := gap_x_mem (cposx_mem hψ)
  rw [hsum, ← sh2_cposx hψ, ← sh2_cposx hφ, cycInd_sh2 hp₁ hqm hq₁,
    cycInd_sh2 hp₁ hqm (gap_x_mem (cposx_mem hφ))]

/-- **(K2), `A` leaving `x` (`s₁ = 0`), `B` ending at the corner `x = ρ 0`.** The theorem at `y` for
the
reversed arc `revArc ρ` (`EndPos.revArc`, `hatCurve_revArc`); the positions move back by half a turn
(`cycInd_sh2`, `sh2_cposx`), the end of `B` sits at `3 - φ / (2π)` in the gap `(3, 4)` of `x`. -/
theorem k2_corner_leave_x {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₂ p₂ u₁ q₁ : ℝ}
    (hℓ₁ : ContDiff ℝ 1 ℓ₁) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₂ ≠ 0)
    (h1 : ℓ₁ 0 = ρ 0) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₁ : deriv ℓ₁ 0 ≠ 0) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂)
    (hσ : ContDiff ℝ 1 σ) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hu₁s : u₁ ≠ s₂)
    (hσ0 : σ 0 = ρ u₁) (hσ1 : σ 1 = ρ 0) (hσreg : deriv σ 1 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₁ : EndPos ρ σ 0 1 u₁ q₁)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ 0 s₂ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ 0 s₂ (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ 0 s₂) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 0‖ = r ∧
      ∃ ψ ∈ Ioo (-(2 * π)) 0, (∃ tr ∈ Ioo (0 : ℝ) 1, ℓ₁ tr = circ (ρ 0) (ρ sr) ψ) ∧
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 0) (ρ sr) φ) ∧ φ ≠ ψ ∧
        (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
          cycInd (3 - ψ / (2 * π)) p₂ q₁ - cycInd (3 - ψ / (2 * π)) p₂ (3 - φ / (2 * π)) := by
  have hy := revArc_one ρ
  have hcurve : hatCurve ℓ₁ ℓ₂ ρ 0 s₂ = hatCurve ℓ₁ ℓ₂ (revArc ρ) 1 (1 - s₂) := by
    rw [hatCurve_revArc, sub_zero]
  rw [hcurve] at hmeet hcross
  obtain ⟨r₀, hr₀, H⟩ := k2_corner_leave_y hℓ₁ hℓ₂ (contDiff_revArc hρ) (injOn_revArc hinj)
    (reg_revArc hρ hreg) (fun h => hs (by linarith)) (by rw [h1, hy]) hz
    (by rw [h2, revArc_one_sub]) (meet_revArc hm₁) (meet_revArc hm₂) hreg₁ (EndPos.revArc hρ hP₂)
    hσ (one_sub_mem_Ioo hu₁) (fun h => hu₁s (by linarith)) (by rw [hσ0, revArc_one_sub])
    (by rw [hσ1, hy]) hσreg (fun t ht s hs' => hσρ t ht (1 - s) (one_sub_mem_Icc hs'))
    (EndPos.revArc hρ hQ₁) S hS hmeet hcross
  have hp₂ := EndPos.mem_Ico hP₂
  have hq₁ := EndPos.mem_Ico hQ₁
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, ψ, hψ, ⟨tr, htr, hℓψ⟩, φ, hφ, ⟨t, ht, hσφ⟩, hne, hsum⟩ := H r hr
  have hsr' : revArc ρ sr = ρ (1 - sr) := rfl
  rw [hy, hsr'] at hρr hℓψ hσφ
  refine ⟨1 - sr, one_sub_mem_Ioo hsr, hρr, ψ, hψ, ⟨tr, htr, hℓψ⟩, φ, hφ, ⟨t, ht, hσφ⟩, hne, ?_⟩
  have hqm : 3 - ψ / (2 * π) ∈ Ico (0 : ℝ) 4 := gap_x_mem (cposx_mem hψ)
  rw [hsum, ← sh2_cposx hψ, ← sh2_cposx hφ, cycInd_sh2 hqm hp₂ hq₁,
    cycInd_sh2 hqm hp₂ (gap_x_mem (cposx_mem hφ))]

/-- **(K2), no end of `A` at `x`, `B` ending at the corner `x = ρ 0`.** The theorem at `y` for the
reversed arc `revArc ρ` (`EndPos.revArc`, `hatCurve_revArc`); the positions move back by half a turn
(`cycInd_sh2`, `sh2_cposx`), the end of `B` sits at `3 - φ / (2π)` in the gap `(3, 4)` of `x`. -/
theorem k2_corner_free_x {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₁ s₂ p₁ p₂ u₁ q₁ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ s₂) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂)
    (hσ : ContDiff ℝ 1 σ) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hu₁s : u₁ ≠ s₁ ∧ u₁ ≠ s₂)
    (hσ0 : σ 0 = ρ u₁) (hσ1 : σ 1 = ρ 0) (hσreg : deriv σ 1 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₁ : EndPos ρ σ 0 1 u₁ q₁)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 0‖ = r ∧
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 0) (ρ sr) φ) ∧
        (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
          cycInd p₁ p₂ q₁ - cycInd p₁ p₂ (3 - φ / (2 * π)) := by
  have hy := revArc_one ρ
  have hcurve : hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ = hatCurve ℓ₁ ℓ₂ (revArc ρ) (1 - s₁) (1 - s₂) :=
    hatCurve_revArc ℓ₁ ℓ₂ ρ s₁ s₂
  rw [hcurve] at hmeet hcross
  obtain ⟨r₀, hr₀, H⟩ := k2_corner_free_y hℓ₁ hℓ₂ (contDiff_revArc hρ) (injOn_revArc hinj)
    (reg_revArc hρ hreg) (fun h => hs (by linarith)) (fun h => hs₁ (by linarith))
    (fun h => hs₂ (by linarith)) (by rw [h1, revArc_one_sub]) hz (by rw [h2, revArc_one_sub])
    (meet_revArc hm₁) (meet_revArc hm₂) (EndPos.revArc hρ hP₁) (EndPos.revArc hρ hP₂)
    hσ (one_sub_mem_Ioo hu₁) ⟨fun h => hu₁s.1 (by linarith), fun h => hu₁s.2 (by linarith)⟩
    (by rw [hσ0, revArc_one_sub])
    (by rw [hσ1, hy]) hσreg (fun t ht s hs' => hσρ t ht (1 - s) (one_sub_mem_Icc hs'))
    (EndPos.revArc hρ hQ₁) S hS hmeet hcross
  have hp₁ := EndPos.mem_Ico hP₁
  have hp₂ := EndPos.mem_Ico hP₂
  have hq₁ := EndPos.mem_Ico hQ₁
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, φ, hφ, ⟨t, ht, hσφ⟩, hsum⟩ := H r hr
  have hsr' : revArc ρ sr = ρ (1 - sr) := rfl
  rw [hy, hsr'] at hρr hσφ
  refine ⟨1 - sr, one_sub_mem_Ioo hsr, hρr, φ, hφ, ⟨t, ht, hσφ⟩, ?_⟩
  rw [hsum, ← sh2_cposx hφ, cycInd_sh2 hp₁ hp₂ hq₁,
    cycInd_sh2 hp₁ hp₂ (gap_x_mem (cposx_mem hφ))]

/-- **(K2), `A` arriving at `y`, `B` starting at the corner `y`.** The path `σ` leaves the
corner `y = ρ 1` regularly and arrives at the interior point `ρ u₂` (position `q₂`); the theorem
with the
end of `B` at `y` for the reversed path `revArc σ` (`revPath_meet`, `EndPos.revPath`): the signed
count changes sign, so it is `[1 - φ / (2π) ∈ (P₁, P₂)] - [q₂ ∈ (P₁, P₂)]`. -/
theorem k2_corner_arrive_y_start {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₁ p₁ u₂ q₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContDiff ℝ 1 ℓ₂)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ 1)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ 1)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₂ : deriv ℓ₂ 1 ≠ 0) (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁)
    (hσ : ContDiff ℝ 1 σ) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) (hu₂s : u₂ ≠ s₁)
    (hσ0 : σ 0 = ρ 1) (hσ1 : σ 1 = ρ u₂) (hσreg : deriv σ 0 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₂ : EndPos ρ σ 1 (-1) u₂ q₂)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ 1 t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ 1 (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ 1) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 1‖ = r ∧
      ∃ ψ ∈ Ioo (-(2 * π)) 0, (∃ tr ∈ Ioo (0 : ℝ) 1, ℓ₂ tr = circ (ρ 1) (ρ sr) ψ) ∧
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 1) (ρ sr) φ) ∧ φ ≠ ψ ∧
        (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
          cycInd p₁ (1 - ψ / (2 * π)) (1 - φ / (2 * π)) - cycInd p₁ (1 - ψ / (2 * π)) q₂ := by
  obtain ⟨hS', hmeet', hcross', hsum'⟩ := revPath_meet S hS hmeet hcross
  obtain ⟨r₀, hr₀, H⟩ := k2_corner_arrive_y hℓ₁ hℓ₂ hρ hinj hreg hs h1 hz h2 hm₁ hm₂ hreg₂ hP₁
    (contDiff_revArc hσ) hu₂ hu₂s (show σ (1 - 0) = ρ u₂ by rw [sub_zero, hσ1])
    (show σ (1 - 1) = ρ 1 by rw [sub_self, hσ0])
    (by rw [deriv_revArc hσ, sub_self]; exact neg_ne_zero.2 hσreg)
    (fun t ht s hs' => hσρ (1 - t) (one_sub_mem_Ioo ht) s hs')
    (hQ₂.revPath (t₁ := 0) (κ' := 1) (by norm_num) (by norm_num)) _ hS' hmeet' hcross'
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, ψ, hψ, hℓ, φ, hφ, ⟨t, ht, hσt⟩, hne, hsum⟩ := H r hr
  have e := hsum'.symm.trans hsum
  exact ⟨sr, hsr, hρr, ψ, hψ, hℓ, φ, hφ, ⟨1 - t, one_sub_mem_Ioo ht, hσt⟩, hne, by linarith⟩

/-- **(K2), `A` leaving `y`, `B` starting at the corner `y`.** The path `σ` leaves the
corner `y = ρ 1` regularly and arrives at the interior point `ρ u₂` (position `q₂`); the theorem
with the
end of `B` at `y` for the reversed path `revArc σ` (`revPath_meet`, `EndPos.revPath`): the signed
count changes sign, so it is `[1 - φ / (2π) ∈ (P₁, P₂)] - [q₂ ∈ (P₁, P₂)]`. -/
theorem k2_corner_leave_y_start {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₂ p₂ u₂ q₂ : ℝ}
    (hℓ₁ : ContDiff ℝ 1 ℓ₁) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₂ ≠ 1)
    (h1 : ℓ₁ 0 = ρ 1) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₁ : deriv ℓ₁ 0 ≠ 0) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂)
    (hσ : ContDiff ℝ 1 σ) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) (hu₂s : u₂ ≠ s₂)
    (hσ0 : σ 0 = ρ 1) (hσ1 : σ 1 = ρ u₂) (hσreg : deriv σ 0 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₂ : EndPos ρ σ 1 (-1) u₂ q₂)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ 1 s₂ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ 1 s₂ (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ 1 s₂) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 1‖ = r ∧
      ∃ ψ ∈ Ioo (-(2 * π)) 0, (∃ tr ∈ Ioo (0 : ℝ) 1, ℓ₁ tr = circ (ρ 1) (ρ sr) ψ) ∧
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 1) (ρ sr) φ) ∧ φ ≠ ψ ∧
        (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
          cycInd (1 - ψ / (2 * π)) p₂ (1 - φ / (2 * π)) - cycInd (1 - ψ / (2 * π)) p₂ q₂ := by
  obtain ⟨hS', hmeet', hcross', hsum'⟩ := revPath_meet S hS hmeet hcross
  obtain ⟨r₀, hr₀, H⟩ := k2_corner_leave_y hℓ₁ hℓ₂ hρ hinj hreg hs h1 hz h2 hm₁ hm₂ hreg₁ hP₂
    (contDiff_revArc hσ) hu₂ hu₂s (show σ (1 - 0) = ρ u₂ by rw [sub_zero, hσ1])
    (show σ (1 - 1) = ρ 1 by rw [sub_self, hσ0])
    (by rw [deriv_revArc hσ, sub_self]; exact neg_ne_zero.2 hσreg)
    (fun t ht s hs' => hσρ (1 - t) (one_sub_mem_Ioo ht) s hs')
    (hQ₂.revPath (t₁ := 0) (κ' := 1) (by norm_num) (by norm_num)) _ hS' hmeet' hcross'
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, ψ, hψ, hℓ, φ, hφ, ⟨t, ht, hσt⟩, hne, hsum⟩ := H r hr
  have e := hsum'.symm.trans hsum
  exact ⟨sr, hsr, hρr, ψ, hψ, hℓ, φ, hφ, ⟨1 - t, one_sub_mem_Ioo ht, hσt⟩, hne, by linarith⟩

/-- **(K2), no end of `A` at `y`, `B` starting at the corner `y`.** The path `σ` leaves the
corner `y = ρ 1` regularly and arrives at the interior point `ρ u₂` (position `q₂`); the theorem
with the
end of `B` at `y` for the reversed path `revArc σ` (`revPath_meet`, `EndPos.revPath`): the signed
count changes sign, so it is `[1 - φ / (2π) ∈ (P₁, P₂)] - [q₂ ∈ (P₁, P₂)]`. -/
theorem k2_corner_free_y_start {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₁ s₂ p₁ p₂ u₂ q₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ s₂) (hs₁ : s₁ ≠ 1) (hs₂ : s₂ ≠ 1)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂)
    (hσ : ContDiff ℝ 1 σ) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) (hu₂s : u₂ ≠ s₁ ∧ u₂ ≠ s₂)
    (hσ0 : σ 0 = ρ 1) (hσ1 : σ 1 = ρ u₂) (hσreg : deriv σ 0 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₂ : EndPos ρ σ 1 (-1) u₂ q₂)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 1‖ = r ∧
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 1) (ρ sr) φ) ∧
        (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
          cycInd p₁ p₂ (1 - φ / (2 * π)) - cycInd p₁ p₂ q₂ := by
  obtain ⟨hS', hmeet', hcross', hsum'⟩ := revPath_meet S hS hmeet hcross
  obtain ⟨r₀, hr₀, H⟩ := k2_corner_free_y hℓ₁ hℓ₂ hρ hinj hreg hs hs₁ hs₂ h1 hz h2 hm₁ hm₂ hP₁ hP₂
    (contDiff_revArc hσ) hu₂ hu₂s (show σ (1 - 0) = ρ u₂ by rw [sub_zero, hσ1])
    (show σ (1 - 1) = ρ 1 by rw [sub_self, hσ0])
    (by rw [deriv_revArc hσ, sub_self]; exact neg_ne_zero.2 hσreg)
    (fun t ht s hs' => hσρ (1 - t) (one_sub_mem_Ioo ht) s hs')
    (hQ₂.revPath (t₁ := 0) (κ' := 1) (by norm_num) (by norm_num)) _ hS' hmeet' hcross'
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, φ, hφ, ⟨t, ht, hσt⟩, hsum⟩ := H r hr
  have e := hsum'.symm.trans hsum
  exact ⟨sr, hsr, hρr, φ, hφ, ⟨1 - t, one_sub_mem_Ioo ht, hσt⟩, by linarith⟩

/-- **(K2), `A` arriving at `x` (`s₂ = 0`), `B` starting at the corner `x`.** The path `σ` leaves
the
corner `x = ρ 0` regularly and arrives at the interior point `ρ u₂` (position `q₂`); the theorem
with the
end of `B` at `x` for the reversed path `revArc σ` (`revPath_meet`, `EndPos.revPath`): the signed
count changes sign, so it is `[3 - φ / (2π) ∈ (P₁, P₂)] - [q₂ ∈ (P₁, P₂)]`. -/
theorem k2_corner_arrive_x_start {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₁ p₁ u₂ q₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContDiff ℝ 1 ℓ₂)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ 0)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ 0)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₂ : deriv ℓ₂ 1 ≠ 0) (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁)
    (hσ : ContDiff ℝ 1 σ) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) (hu₂s : u₂ ≠ s₁)
    (hσ0 : σ 0 = ρ 0) (hσ1 : σ 1 = ρ u₂) (hσreg : deriv σ 0 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₂ : EndPos ρ σ 1 (-1) u₂ q₂)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ 0 t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ 0 (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ 0) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 0‖ = r ∧
      ∃ ψ ∈ Ioo (-(2 * π)) 0, (∃ tr ∈ Ioo (0 : ℝ) 1, ℓ₂ tr = circ (ρ 0) (ρ sr) ψ) ∧
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 0) (ρ sr) φ) ∧ φ ≠ ψ ∧
        (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
          cycInd p₁ (3 - ψ / (2 * π)) (3 - φ / (2 * π)) - cycInd p₁ (3 - ψ / (2 * π)) q₂ := by
  obtain ⟨hS', hmeet', hcross', hsum'⟩ := revPath_meet S hS hmeet hcross
  obtain ⟨r₀, hr₀, H⟩ := k2_corner_arrive_x hℓ₁ hℓ₂ hρ hinj hreg hs h1 hz h2 hm₁ hm₂ hreg₂ hP₁
    (contDiff_revArc hσ) hu₂ hu₂s (show σ (1 - 0) = ρ u₂ by rw [sub_zero, hσ1])
    (show σ (1 - 1) = ρ 0 by rw [sub_self, hσ0])
    (by rw [deriv_revArc hσ, sub_self]; exact neg_ne_zero.2 hσreg)
    (fun t ht s hs' => hσρ (1 - t) (one_sub_mem_Ioo ht) s hs')
    (hQ₂.revPath (t₁ := 0) (κ' := 1) (by norm_num) (by norm_num)) _ hS' hmeet' hcross'
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, ψ, hψ, hℓ, φ, hφ, ⟨t, ht, hσt⟩, hne, hsum⟩ := H r hr
  have e := hsum'.symm.trans hsum
  exact ⟨sr, hsr, hρr, ψ, hψ, hℓ, φ, hφ, ⟨1 - t, one_sub_mem_Ioo ht, hσt⟩, hne, by linarith⟩

/-- **(K2), `A` leaving `x` (`s₁ = 0`), `B` starting at the corner `x`.** The path `σ` leaves the
corner `x = ρ 0` regularly and arrives at the interior point `ρ u₂` (position `q₂`); the theorem
with the
end of `B` at `x` for the reversed path `revArc σ` (`revPath_meet`, `EndPos.revPath`): the signed
count changes sign, so it is `[3 - φ / (2π) ∈ (P₁, P₂)] - [q₂ ∈ (P₁, P₂)]`. -/
theorem k2_corner_leave_x_start {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₂ p₂ u₂ q₂ : ℝ}
    (hℓ₁ : ContDiff ℝ 1 ℓ₁) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₂ ≠ 0)
    (h1 : ℓ₁ 0 = ρ 0) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₁ : deriv ℓ₁ 0 ≠ 0) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂)
    (hσ : ContDiff ℝ 1 σ) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) (hu₂s : u₂ ≠ s₂)
    (hσ0 : σ 0 = ρ 0) (hσ1 : σ 1 = ρ u₂) (hσreg : deriv σ 0 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₂ : EndPos ρ σ 1 (-1) u₂ q₂)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ 0 s₂ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ 0 s₂ (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ 0 s₂) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 0‖ = r ∧
      ∃ ψ ∈ Ioo (-(2 * π)) 0, (∃ tr ∈ Ioo (0 : ℝ) 1, ℓ₁ tr = circ (ρ 0) (ρ sr) ψ) ∧
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 0) (ρ sr) φ) ∧ φ ≠ ψ ∧
        (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
          cycInd (3 - ψ / (2 * π)) p₂ (3 - φ / (2 * π)) - cycInd (3 - ψ / (2 * π)) p₂ q₂ := by
  obtain ⟨hS', hmeet', hcross', hsum'⟩ := revPath_meet S hS hmeet hcross
  obtain ⟨r₀, hr₀, H⟩ := k2_corner_leave_x hℓ₁ hℓ₂ hρ hinj hreg hs h1 hz h2 hm₁ hm₂ hreg₁ hP₂
    (contDiff_revArc hσ) hu₂ hu₂s (show σ (1 - 0) = ρ u₂ by rw [sub_zero, hσ1])
    (show σ (1 - 1) = ρ 0 by rw [sub_self, hσ0])
    (by rw [deriv_revArc hσ, sub_self]; exact neg_ne_zero.2 hσreg)
    (fun t ht s hs' => hσρ (1 - t) (one_sub_mem_Ioo ht) s hs')
    (hQ₂.revPath (t₁ := 0) (κ' := 1) (by norm_num) (by norm_num)) _ hS' hmeet' hcross'
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, ψ, hψ, hℓ, φ, hφ, ⟨t, ht, hσt⟩, hne, hsum⟩ := H r hr
  have e := hsum'.symm.trans hsum
  exact ⟨sr, hsr, hρr, ψ, hψ, hℓ, φ, hφ, ⟨1 - t, one_sub_mem_Ioo ht, hσt⟩, hne, by linarith⟩

/-- **(K2), no end of `A` at `x`, `B` starting at the corner `x`.** The path `σ` leaves the
corner `x = ρ 0` regularly and arrives at the interior point `ρ u₂` (position `q₂`); the theorem
with the
end of `B` at `x` for the reversed path `revArc σ` (`revPath_meet`, `EndPos.revPath`): the signed
count changes sign, so it is `[3 - φ / (2π) ∈ (P₁, P₂)] - [q₂ ∈ (P₁, P₂)]`. -/
theorem k2_corner_free_x_start {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₁ s₂ p₁ p₂ u₂ q₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ s₂) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂)
    (hσ : ContDiff ℝ 1 σ) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1) (hu₂s : u₂ ≠ s₁ ∧ u₂ ≠ s₂)
    (hσ0 : σ 0 = ρ 0) (hσ1 : σ 1 = ρ u₂) (hσreg : deriv σ 0 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₂ : EndPos ρ σ 1 (-1) u₂ q₂)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 0‖ = r ∧
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 0) (ρ sr) φ) ∧
        (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
          cycInd p₁ p₂ (3 - φ / (2 * π)) - cycInd p₁ p₂ q₂ := by
  obtain ⟨hS', hmeet', hcross', hsum'⟩ := revPath_meet S hS hmeet hcross
  obtain ⟨r₀, hr₀, H⟩ := k2_corner_free_x hℓ₁ hℓ₂ hρ hinj hreg hs hs₁ hs₂ h1 hz h2 hm₁ hm₂ hP₁ hP₂
    (contDiff_revArc hσ) hu₂ hu₂s (show σ (1 - 0) = ρ u₂ by rw [sub_zero, hσ1])
    (show σ (1 - 1) = ρ 0 by rw [sub_self, hσ0])
    (by rw [deriv_revArc hσ, sub_self]; exact neg_ne_zero.2 hσreg)
    (fun t ht s hs' => hσρ (1 - t) (one_sub_mem_Ioo ht) s hs')
    (hQ₂.revPath (t₁ := 0) (κ' := 1) (by norm_num) (by norm_num)) _ hS' hmeet' hcross'
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, φ, hφ, ⟨t, ht, hσt⟩, hsum⟩ := H r hr
  have e := hsum'.symm.trans hsum
  exact ⟨sr, hsr, hρr, φ, hφ, ⟨1 - t, one_sub_mem_Ioo ht, hσt⟩, by linarith⟩

end

end CurveIndex
