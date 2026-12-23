import CurveIndex.KTwoCorner

/-!
# Condition (K2) with an end of `B` at the corner `y`

Filković (arXiv:2612.01414v1), Condition (K), (K2), equation (1), Definition 2.4 and Lemma 2.6: the
path `B` runs from an interior point `Q₁ = ρ u₁` of the arc to the corner `y = ρ 1`. Its end at `y`
has the position `1 - φ / (2π)` in the gap `(1, 2)` of `y`, where `φ ∈ (-2π, 0)` is the angle
(clockwise from the point `ρ s_r` of the arc) of the one point of `B` on a small circle of radius
`r` about `y`. The signed count of the crossings of `B` with `Â` is `[q₁ ∈ (P₁, P₂)] - [1 - φ / (2π)
∈ (P₁, P₂)]`, with `P₂ = 1 - ψ / (2π)` when `A` ends at `y` too (`ψ` the angle of `A`'s leg on the
same circle, `φ ≠ ψ`).

* `k2_corner_core`: any closed `γ` near whose point `ρ u₁` only arc points lie; for every small `r`
  and every point `ρ s_r` of the arc on the circle of radius `r` about `y`, a value law of `γ` at
  the normal points of `ρ u₁` and at the circle points off `γ` (one `W`, one position read `c`)
  gives the signed count `c q₁ - c (1 - φ / (2π))`;
* `k2_corner_arrive_y`, `k2_corner_leave_y`, `k2_corner_free_y`: the three configurations of the
  ends of `A` at `y` (arriving leg `ℓ₂`, leaving leg `ℓ₁`, no end at `y`), from the circle theorems
  of `CornerCircle.lean`, the start value `end_value_side` and the end value `end_value_corner`.
-/

namespace CurveIndex

open Set Complex
open scoped Real

noncomputable section

/-- **(K2) with the end of `B` at the corner `y`, for a general closed curve.** `γ` closed, with
only points of the arc near `ρ u₁`; the path `σ` (`C¹`) leaves the arc at the interior point `ρ u₁`
with the position `q₁` (`EndPos`), ends at `y = ρ 1` regularly, misses the arc at interior
parameters, and meets `γ` at interior parameters only in the finite set `S`, once in parameters and
transversally (contract C5). Then for every small `r`, every point `ρ s_r` of the arc at distance
`r` from `y`, every `W` and every position read `c` such that the normal points of `ρ u₁` have the
index `W h - c (kpos u₁ ε)` and every circle point off `γ` at the angle `φ` has the index
`W h - c (1 - φ / (2π))`, the point of `σ` on the circle is at an angle `φ` off `γ` and the signed
count of the crossings is `c q₁ - c (1 - φ / (2π))`. -/
theorem k2_corner_core {γ ρ σ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) {u₁ q₁ : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    {R : ℝ} (hR : 0 < R)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - ρ u₁‖ < R → ∃ s' ∈ Icc (0 : ℝ) 1, γ t = ρ s')
    (hσ : ContDiff ℝ 1 σ) (hσ0 : σ 0 = ρ u₁) (hσ1 : σ 1 = ρ 1) (hσreg : deriv σ 1 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₁ : EndPos ρ σ 0 1 u₁ q₁)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, σ s = γ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = γ (τ s) ∧ HasDerivAt γ (v s) (τ s) ∧
      HasDerivAt σ (w s) s ∧ cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∀ sr ∈ Icc (0 : ℝ) 1, ‖ρ sr - ρ 1‖ = r →
      ∀ (c : ℝ → ℤ) (W : ℝ → ℤ),
        (∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
          ind γ (ρ u₁ + ((ε * h : ℝ) : ℂ) * I * deriv ρ u₁) = W h - c (kpos u₁ ε)) →
        (∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, ∀ φ ∈ Ioo (-(2 * π)) 0,
          (∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ circ (ρ 1) (ρ sr) φ) →
            ind γ (circ (ρ 1) (ρ sr) φ) = W h - c (1 - φ / (2 * π))) →
        ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 1) (ρ sr) φ) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ circ (ρ 1) (ρ sr) φ) ∧
          (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
            c q₁ - c (1 - φ / (2 * π)) := by
  have hσmiss : ∀ t ∈ Ico (0 : ℝ) 1, σ t ≠ ρ 1 := by
    intro t ht he
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · rw [← h0, hσ0] at he
      have := hinj (Ioo_subset_Icc_self hu₁) ⟨zero_le_one, le_rfl⟩ he
      exact absurd this (ne_of_lt hu₁.2)
    · exact hσρ t ⟨h0, ht.2⟩ 1 ⟨zero_le_one, le_rfl⟩ he
  obtain ⟨r₁, hr₁, E⟩ := end_value_corner hγ hcl hσ hσ1 hσmiss hσreg hσρ S hS
    (fun s hs t ht he => (hmeet s hs t ht he).1)
  refine ⟨r₁, hr₁, fun r hr sr hsr hρsr c W hN hC => ?_⟩
  obtain ⟨φ, hφ, hpt, hoff, η₀, hη₀, Hη⟩ := E r hr sr hsr hρsr
  obtain ⟨h₀, hh₀, HC⟩ := hC
  refine ⟨φ, hφ, hpt, hoff, ?_⟩
  refine k2_core hγ hcl hσ.continuous.continuousOn S hS hmeet hcross (W := W) ?_
    ⟨η₀, hη₀, fun η hη => ⟨h₀, hh₀, fun h hh => by rw [Hη η hη, HC h hh φ hφ hoff]⟩⟩
  rcases hQ₁ with ⟨-, w₁, ε₁, hd₁, hε₁, hside₁, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · obtain ⟨η₁, hη₁, H⟩ := end_value_side hγ hcl hρ hinj hreg (Ioo_subset_Icc_self hu₁) hR hloc
      hσ0 hd₁ hε₁ abs_one (by linarith) (hN ε₁ hε₁)
    refine ⟨η₁, hη₁, fun η hη => ?_⟩
    have e : (0 : ℝ) + 1 * η = η := by ring
    rw [← e]
    exact H η hη
  · exact absurd hu₁.2 (lt_irrefl 1)
  · exact absurd hu₁.1 (lt_irrefl 0)

/-- **(K2), `A` arriving at `y` and `B` ending at `y`.** Hypotheses of `hat_circle_arrive_y` for
`Â = hatCurve ℓ₁ ℓ₂ ρ s₁ 1`; the path `σ` (`C¹`) from the interior point `ρ u₁` (`u₁ ≠ s₁`, position
`q₁`) to `y`, regular at `y`, off the arc at interior parameters, meeting `Â` as in contract C5.
For every small `r` the arc meets the circle of radius `r` about `y` at `ρ s_r`, the leg `ℓ₂` at the
angle `ψ` and `σ` at an angle `φ ≠ ψ`, and the signed count of the crossings is
`[q₁ ∈ (p₁, 1 - ψ/(2π))] - [1 - φ/(2π) ∈ (p₁, 1 - ψ/(2π))]`. -/
theorem k2_corner_arrive_y {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₁ p₁ u₁ q₁ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContDiff ℝ 1 ℓ₂)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ 1)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ 1)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₂ : deriv ℓ₂ 1 ≠ 0) (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁)
    (hσ : ContDiff ℝ 1 σ) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hu₁s : u₁ ≠ s₁)
    (hσ0 : σ 0 = ρ u₁) (hσ1 : σ 1 = ρ 1) (hσreg : deriv σ 1 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₁ : EndPos ρ σ 0 1 u₁ q₁)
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
          cycInd p₁ (1 - ψ / (2 * π)) q₁ - cycInd p₁ (1 - ψ / (2 * π)) (1 - φ / (2 * π)) := by
  have hs₁I := EndPos.mem_Icc hP₁
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂.continuous.continuousOn hρ.continuous.continuousOn
    hs₁I h1I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := 1) h1
  obtain ⟨R, hR, hloc⟩ := hat_loc_point hℓ₁ hℓ₂.continuous.continuousOn hinj hs₁I h1I
    (Ioo_subset_Icc_self hu₁) hu₁s (ne_of_lt hu₁.2) h1 h2 hm₁ hm₂
  obtain ⟨r₀, hr₀, H⟩ := hat_circle_arrive_y hℓ₁ hℓ₂ hρ hinj hreg hs h1 hz h2 hm₁ hm₂ hreg₂ hP₁
  obtain ⟨r₁, hr₁, K⟩ := k2_corner_core hγ hcl hρ hinj hreg hu₁ hR hloc hσ hσ0 hσ1 hσreg hσρ
    hQ₁ S hS hmeet hcross
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρsr, ψ, hψ, ⟨tr, htr, hℓtr⟩, W, hN, h₀, hh₀, HC⟩ :=
    H r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hne : ∀ φ : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ s₁ 1 t ≠ circ (ρ 1) (ρ sr) φ) →
      φ ≠ ψ := by
    intro φ hoff e
    obtain ⟨t, ht, he⟩ := hatCurve_leg2_mem (ℓ₁ := ℓ₁) (ρ := ρ) (s₁ := s₁) (s₂ := 1) hz
      ⟨htr.1.le, htr.2.le⟩
    exact hoff t ht (by rw [he, hℓtr, e])
  obtain ⟨φ, hφ, hpt, hoff, hsum⟩ := K r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩ sr
    (Ioo_subset_Icc_self hsr) hρsr (cycInd p₁ (1 - ψ / (2 * π))) W
    (fun ε hε => hN u₁ hu₁ hu₁s ε hε)
    ⟨h₀, hh₀, fun h hh φ hφ hoff => HC h hh φ hφ (hne φ hoff)⟩
  exact ⟨sr, hsr, hρsr, ψ, hψ, ⟨tr, htr, hℓtr⟩, φ, hφ, hpt, hne φ hoff, hsum⟩

/-- **(K2), `A` leaving `y` and `B` ending at `y`.** Hypotheses of `hat_circle_leave_y` for
`Â = hatCurve ℓ₁ ℓ₂ ρ 1 s₂`; `σ` as in `k2_corner_arrive_y` with `u₁ ≠ s₂`. For every small `r` the
leg `ℓ₁` meets the circle at the angle `ψ`, `σ` at an angle `φ ≠ ψ`, and the signed count of the
crossings is `[q₁ ∈ (1 - ψ/(2π), p₂)] - [1 - φ/(2π) ∈ (1 - ψ/(2π), p₂)]`. -/
theorem k2_corner_leave_y {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₂ p₂ u₁ q₁ : ℝ}
    (hℓ₁ : ContDiff ℝ 1 ℓ₁) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₂ ≠ 1)
    (h1 : ℓ₁ 0 = ρ 1) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₁ : deriv ℓ₁ 0 ≠ 0) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂)
    (hσ : ContDiff ℝ 1 σ) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hu₁s : u₁ ≠ s₂)
    (hσ0 : σ 0 = ρ u₁) (hσ1 : σ 1 = ρ 1) (hσreg : deriv σ 1 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₁ : EndPos ρ σ 0 1 u₁ q₁)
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
          cycInd (1 - ψ / (2 * π)) p₂ q₁ - cycInd (1 - ψ / (2 * π)) p₂ (1 - φ / (2 * π)) := by
  have hs₂I := EndPos.mem_Icc hP₂
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγ := continuousOn_hatCurve hℓ₁.continuous.continuousOn hℓ₂ hρ.continuous.continuousOn
    h1I hs₂I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := s₂) h1
  obtain ⟨R, hR, hloc⟩ := hat_loc_point hℓ₁.continuous.continuousOn hℓ₂ hinj h1I hs₂I
    (Ioo_subset_Icc_self hu₁) (ne_of_lt hu₁.2) hu₁s h1 h2 hm₁ hm₂
  obtain ⟨r₀, hr₀, H⟩ := hat_circle_leave_y hℓ₁ hℓ₂ hρ hinj hreg hs h1 hz h2 hm₁ hm₂ hreg₁ hP₂
  obtain ⟨r₁, hr₁, K⟩ := k2_corner_core hγ hcl hρ hinj hreg hu₁ hR hloc hσ hσ0 hσ1 hσreg hσρ
    hQ₁ S hS hmeet hcross
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρsr, ψ, hψ, ⟨tr, htr, hℓtr⟩, W, hN, h₀, hh₀, HC⟩ :=
    H r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hne : ∀ φ : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ 1 s₂ t ≠ circ (ρ 1) (ρ sr) φ) →
      φ ≠ ψ := by
    intro φ hoff e
    obtain ⟨t, ht, he⟩ := hatCurve_leg1_mem (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := 1) (s₂ := s₂)
      ⟨htr.1.le, htr.2.le⟩
    exact hoff t ht (by rw [he, hℓtr, e])
  obtain ⟨φ, hφ, hpt, hoff, hsum⟩ := K r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩ sr
    (Ioo_subset_Icc_self hsr) hρsr (cycInd (1 - ψ / (2 * π)) p₂) W
    (fun ε hε => hN u₁ hu₁ hu₁s ε hε)
    ⟨h₀, hh₀, fun h hh φ hφ hoff => HC h hh φ hφ (hne φ hoff)⟩
  exact ⟨sr, hsr, hρsr, ψ, hψ, ⟨tr, htr, hℓtr⟩, φ, hφ, hpt, hne φ hoff, hsum⟩

/-- **(K2), no end of `A` at `y`, `B` ending at `y`.** Hypotheses of `hat_circle_free_y` for
`Â = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂`; `σ` as in `k2_corner_arrive_y` with `u₁ ≠ s₁, s₂`. For every small `r`
the path `σ` meets the circle at an angle `φ` and the signed count of the crossings is
`[q₁ ∈ (p₁, p₂)] - [1 - φ/(2π) ∈ (p₁, p₂)]`. -/
theorem k2_corner_free_y {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₁ s₂ p₁ p₂ u₁ q₁ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ s₂) (hs₁ : s₁ ≠ 1) (hs₂ : s₂ ≠ 1)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂)
    (hσ : ContDiff ℝ 1 σ) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hu₁s : u₁ ≠ s₁ ∧ u₁ ≠ s₂)
    (hσ0 : σ 0 = ρ u₁) (hσ1 : σ 1 = ρ 1) (hσreg : deriv σ 1 ≠ 0)
    (hσρ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, σ t ≠ ρ s)
    (hQ₁ : EndPos ρ σ 0 1 u₁ q₁)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 1‖ = r ∧
      ∃ φ ∈ Ioo (-(2 * π)) 0, (∃ t ∈ Ioo (0 : ℝ) 1, σ t = circ (ρ 1) (ρ sr) φ) ∧
        (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
          cycInd p₁ p₂ q₁ - cycInd p₁ p₂ (1 - φ / (2 * π)) := by
  have hs₁I := EndPos.mem_Icc hP₁
  have hs₂I := EndPos.mem_Icc hP₂
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂ hρ.continuous.continuousOn hs₁I hs₂I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := s₂) h1
  obtain ⟨R, hR, hloc⟩ := hat_loc_point hℓ₁ hℓ₂ hinj hs₁I hs₂I (Ioo_subset_Icc_self hu₁)
    hu₁s.1 hu₁s.2 h1 h2 hm₁ hm₂
  obtain ⟨r₀, hr₀, H⟩ := hat_circle_free_y hℓ₁ hℓ₂ hρ hinj hreg hs hs₁ hs₂ h1 hz h2 hm₁ hm₂ hP₁ hP₂
  obtain ⟨r₁, hr₁, K⟩ := k2_corner_core hγ hcl hρ hinj hreg hu₁ hR hloc hσ hσ0 hσ1 hσreg hσρ
    hQ₁ S hS hmeet hcross
  refine ⟨min r₀ r₁, lt_min hr₀ hr₁, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρsr, W, hN, h₀, hh₀, HC⟩ := H r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  obtain ⟨φ, hφ, hpt, -, hsum⟩ := K r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩ sr
    (Ioo_subset_Icc_self hsr) hρsr (cycInd p₁ p₂) W
    (fun ε hε => hN u₁ hu₁ hu₁s.1 hu₁s.2 ε hε)
    ⟨h₀, hh₀, fun h hh φ hφ _ => HC h hh φ hφ⟩
  exact ⟨sr, hsr, hρsr, φ, hφ, hpt, hsum⟩

end

end CurveIndex
