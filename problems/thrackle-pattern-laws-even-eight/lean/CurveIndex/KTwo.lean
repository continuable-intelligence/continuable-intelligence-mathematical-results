import CurveIndex.CornerCircleX
import CurveIndex.Sum

/-!
# Condition (K2) in index form for general curves

Filković (arXiv:2612.01414v1), Condition (K), (K2), equation (1) and Lemma 2.5 (b), 2.6: the signed
count of the crossings of the path `B` (from `Q₁` to `Q₂`) with the closed curve `Â` (the path `A`
from `P₁` through `z` to `P₂`, closed along the arc `r = ρ`) is `[Q₁ ∈ (P₁, P₂)] - [Q₂ ∈ (P₁, P₂)]`
in the cyclic order of leg ends of Definition 2.4.

* `k2_core`: for any closed `γ` and any path `σ` on `[0, 1]` meeting `γ` in finitely many interior
  parameters, transversally and once in parameters, the signed count is `c₁ - c₂` as soon as the
  index of `γ` near the two ends of `σ` is `W h - c₁` and `W h - c₂` (one `W`, small `h`);
* `end_value_side`: an end of `σ` at an interior point of the arc, reached transversally, has the
  value of the normal point on the side `ε` with `0 < ε τ cross ρ' σ'`;
* `k2_hat_sides`: (K2) for `Â = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂` (every configuration of the ends of `A`,
  `EndPos`) and a path `σ` with both ends at interior points of the arc.
-/

namespace CurveIndex

open Set Complex
open scoped Real

noncomputable section

/-- A finite set of interior parameters keeps a margin from `0` and `1`. -/
theorem exists_margin (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ s ∈ S, δ < s ∧ s < 1 - δ := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, le_rfl, fun s hs => absurd hs (Finset.notMem_empty s)⟩
  | insert a S ha ih =>
    obtain ⟨δ, hδ, hδh, H⟩ := ih (fun s hs => hS s (Finset.mem_insert_of_mem hs))
    have haI := hS a (Finset.mem_insert_self a S)
    refine ⟨min δ (min (a / 2) ((1 - a) / 2)), lt_min hδ (lt_min (by linarith [haI.1])
      (by linarith [haI.2])), (min_le_left _ _).trans hδh, fun s hs => ?_⟩
    have m1 := min_le_left δ (min (a / 2) ((1 - a) / 2))
    have m2 := (min_le_right δ (min (a / 2) ((1 - a) / 2))).trans (min_le_left _ _)
    have m3 := (min_le_right δ (min (a / 2) ((1 - a) / 2))).trans (min_le_right _ _)
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨by linarith [haI.1], by linarith [haI.2]⟩
    · obtain ⟨h1, h2⟩ := H s hs
      exact ⟨by linarith, by linarith⟩

/-- **Signed crossing count from end values.** `γ` closed; `σ` continuous on `[0, 1]`, meeting `γ`
at interior parameters only in the finite set `S`, once in parameters and transversally (the
hypotheses of `ind_sub_eq_sum`). If near the ends of `σ` the index of `γ` is `W h - c₁` and
`W h - c₂` for all small `h`, the signed count of the crossings is `c₁ - c₂`. -/
theorem k2_core {γ σ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    (hσ : ContinuousOn σ (Icc 0 1)) {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ)
    (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, σ s = γ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = γ (τ s) ∧ HasDerivAt γ (v s) (τ s) ∧
      HasDerivAt σ (w s) s ∧ cross (v s) (w s) ≠ 0)
    {W : ℝ → ℤ} {c₁ c₂ : ℤ}
    (h₁ : ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, ind γ (σ η) = W h - c₁)
    (h₂ : ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
      ind γ (σ (1 - η)) = W h - c₂) :
    (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) = c₁ - c₂ := by
  obtain ⟨η₁, hη₁, H₁⟩ := h₁
  obtain ⟨η₂, hη₂, H₂⟩ := h₂
  obtain ⟨δ, hδ, hδh, hδS⟩ := exists_margin S hS
  set η := min (min η₁ η₂ / 2) δ with hηdef
  have hη0 : 0 < η := lt_min (by positivity) hδ
  have hηδ : η ≤ δ := min_le_right _ _
  have hηm : η ≤ min η₁ η₂ / 2 := min_le_left _ _
  have hη1 : η < η₁ := by linarith [min_le_left η₁ η₂, lt_min hη₁ hη₂]
  have hη2 : η < η₂ := by linarith [min_le_right η₁ η₂, lt_min hη₁ hη₂]
  have hsum := ind_sub_eq_sum hγ hcl S (a := η) (b := 1 - η) (by linarith)
    (hσ.mono (Icc_subset_Icc (by linarith) (by linarith)))
    (fun s hs => ⟨by linarith [(hδS s hs).1], by linarith [(hδS s hs).2]⟩)
    (fun s hs t ht he => hmeet s ⟨by linarith [hs.1], by linarith [hs.2]⟩ t ht he) hcross
  obtain ⟨a₀, ha₀, A⟩ := H₁ η ⟨hη0, hη1⟩
  obtain ⟨b₀, hb₀, B⟩ := H₂ η ⟨hη0, hη2⟩
  have hh : min a₀ b₀ ∈ Ioc 0 a₀ := ⟨lt_min ha₀ hb₀, min_le_left _ _⟩
  have hh' : min a₀ b₀ ∈ Ioc 0 b₀ := ⟨lt_min ha₀ hb₀, min_le_right _ _⟩
  rw [← hsum, A _ hh, B _ hh']
  ring

/-- Every end parameter lies in `[0, 1]`. -/
theorem EndPos.mem_Icc {ρ ℓ : ℝ → ℂ} {t₀ κ s p : ℝ} (hP : EndPos ρ ℓ t₀ κ s p) :
    s ∈ Icc (0 : ℝ) 1 := by
  rcases hP with ⟨hs, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Ioo_subset_Icc_self hs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Near a point `ρ s_Q` of the arc other than the leg ends, `Â` has only points of the arc. -/
theorem hat_loc_point {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ sQ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hinj : InjOn ρ (Icc 0 1)) (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1)
    (hsQ : sQ ∈ Icc (0 : ℝ) 1) (hq₁ : sQ ≠ s₁) (hq₂ : sQ ≠ s₂)
    (h1 : ℓ₁ 0 = ρ s₁) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1) :
    ∃ R > 0, ∀ t ∈ Icc (0 : ℝ) 1, ‖hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t - ρ sQ‖ < R →
      ∃ s' ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ρ s' := by
  obtain ⟨R₁, hR₁, H₁⟩ := exists_sep_arcs hℓ₁
    (continuousOn_const : ContinuousOn (fun _ : ℝ => ρ sQ) (Icc 0 0))
    (fun t ht _ _ h => by
      have e := hm₁ t ht sQ hsQ h
      rw [e, h1] at h
      exact hq₁ (hinj hsQ hs₁ h.symm))
  obtain ⟨R₂, hR₂, H₂⟩ := exists_sep_arcs hℓ₂
    (continuousOn_const : ContinuousOn (fun _ : ℝ => ρ sQ) (Icc 0 0))
    (fun t ht _ _ h => by
      have e := hm₂ t ht sQ hsQ h
      rw [e, h2] at h
      exact hq₂ (hinj hsQ hs₂ h.symm))
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun t ht hlt => ?_⟩
  obtain ⟨u, hu, he | he | he⟩ :=
    hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := s₁) (s₂ := s₂) ht
  · exfalso
    have := H₁ u hu 0 ⟨le_rfl, le_rfl⟩
    rw [← he] at this
    linarith [min_le_left R₁ R₂]
  · exfalso
    have := H₂ u hu 0 ⟨le_rfl, le_rfl⟩
    rw [← he] at this
    linarith [min_le_right R₁ R₂]
  · exact ⟨_, subarc_param_mem hs₂ hs₁ hu, he⟩

/-- **End value at an interior point of the arc.** `γ` closed with only points of the arc near
`ρ s_Q`; a curve `B` reaches `ρ s_Q` at `t_Q` transversally. If the normal point on the side `ε`
has the index `W h - c` for small `h`, so has `B (t_Q + τ η)` for small `η` and `h`, where
`0 < ε τ cross ρ'(s_Q) B'(t_Q)`. -/
theorem end_value_side {γ ρ B : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) {sQ : ℝ} (hsQ : sQ ∈ Icc (0 : ℝ) 1)
    {R : ℝ} (hR : 0 < R)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - ρ sQ‖ < R → ∃ s' ∈ Icc (0 : ℝ) 1, γ t = ρ s')
    {tQ : ℝ} {w : ℂ} (hB : B tQ = ρ sQ) (hBd : HasDerivAt B w tQ)
    {ε τ : ℝ} (hε : |ε| = 1) (hτ : |τ| = 1) (hετ : 0 < ε * τ * cross (deriv ρ sQ) w)
    {W : ℝ → ℤ} {c : ℤ}
    (hW : ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
      ind γ (ρ sQ + ((ε * h : ℝ) : ℂ) * I * deriv ρ sQ) = W h - c) :
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, ind γ (B (tQ + τ * η)) = W h - c := by
  have hd : HasDerivAt ρ (deriv ρ sQ) sQ := (hρ.differentiable one_ne_zero sQ).hasDerivAt
  have htr : cross (deriv ρ sQ) w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hετ
    exact lt_irrefl 0 hετ
  obtain ⟨η₀, hη₀, H⟩ := exists_end_side hγ hcl hρ.continuous.continuousOn hinj hsQ hd
    (hreg sQ hsQ) hR hloc hB hBd htr hε hτ hετ
  obtain ⟨k₀, hk₀, K⟩ := hW
  refine ⟨η₀, hη₀, fun η hη => ?_⟩
  obtain ⟨h₀, hh₀, Hη⟩ := H η hη
  refine ⟨min h₀ k₀, lt_min hh₀ hk₀, fun h hh => ?_⟩
  rw [Hη h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩, K h ⟨hh.1, hh.2.trans (min_le_right _ _)⟩]

/-- **(K2) in index form, both ends of `B` at interior points of the arc.** `Â = hatCurve ℓ₁ ℓ₂ ρ s₁
s₂` with the hypotheses of `hat_ind_sides_all` (any configuration of the ends of `A`, positions
`p₁`, `p₂`); the path `σ` (the path `B` of (K2)) continuous on `[0, 1]`, from `Q₁ = ρ u₁` to
`Q₂ = ρ u₂`, `u₁, u₂` interior parameters different from `s₁, s₂` (contract C4), with positions
`q₁`, `q₂` (`EndPos`: leaving the arc at `0` to the side `ε₁`, arriving at `1` from the side
`ε₂`), meeting `Â` at interior parameters only in the finite set `S`, once in parameters and
transversally (contract C5). Then the signed count of the crossings of `σ` with `Â` is
`[q₁ ∈ (p₁, p₂)] - [q₂ ∈ (p₁, p₂)]`. -/
theorem k2_hat_sides {ℓ₁ ℓ₂ ρ σ : ℝ → ℂ} {s₁ s₂ p₁ p₂ u₁ u₂ q₁ q₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ s₂)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂)
    (hσ : ContinuousOn σ (Icc 0 1)) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) (hu₂ : u₂ ∈ Ioo (0 : ℝ) 1)
    (hu₁s : u₁ ≠ s₁ ∧ u₁ ≠ s₂) (hu₂s : u₂ ≠ s₁ ∧ u₂ ≠ s₂)
    (hσ0 : σ 0 = ρ u₁) (hσ1 : σ 1 = ρ u₂)
    (hQ₁ : EndPos ρ σ 0 1 u₁ q₁) (hQ₂ : EndPos ρ σ 1 (-1) u₂ q₂)
    {τ : ℝ → ℝ} {v w : ℝ → ℂ} (S : Finset ℝ) (hS : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1)
    (hmeet : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t → s ∈ S ∧ t = τ s)
    (hcross : ∀ s ∈ S, τ s ∈ Ioo (0 : ℝ) 1 ∧ σ s = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ (τ s) ∧
      HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (v s) (τ s) ∧ HasDerivAt σ (w s) s ∧
      cross (v s) (w s) ≠ 0) :
    (∑ s ∈ S, if 0 < cross (v s) (w s) then (1 : ℤ) else -1) =
      cycInd p₁ p₂ q₁ - cycInd p₁ p₂ q₂ := by
  have hs₁I := EndPos.mem_Icc hP₁
  have hs₂I := EndPos.mem_Icc hP₂
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂ hρ.continuous.continuousOn hs₁I hs₂I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := s₂) h1
  obtain ⟨W, hW⟩ := hat_ind_sides_all hℓ₁ hℓ₂ hρ hinj hreg hs h1 hz h2 hm₁ hm₂ hP₁ hP₂
  refine k2_core hγ hcl hσ S hS hmeet hcross (W := W) ?_ ?_
  · rcases hQ₁ with ⟨-, w₁, ε₁, hd₁, hε₁, hside₁, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain ⟨R, hR, hloc⟩ := hat_loc_point hℓ₁ hℓ₂ hinj hs₁I hs₂I (Ioo_subset_Icc_self hu₁)
        hu₁s.1 hu₁s.2 h1 h2 hm₁ hm₂
      obtain ⟨η₀, hη₀, H⟩ := end_value_side hγ hcl hρ hinj hreg (Ioo_subset_Icc_self hu₁) hR hloc
        hσ0 hd₁ hε₁ abs_one (by linarith) (hW u₁ hu₁ hu₁s.1 hu₁s.2 ε₁ hε₁)
      refine ⟨η₀, hη₀, fun η hη => ?_⟩
      have e : (0 : ℝ) + 1 * η = η := by ring
      rw [← e]
      exact H η hη
    · exact absurd hu₁.2 (lt_irrefl 1)
    · exact absurd hu₁.1 (lt_irrefl 0)
  · rcases hQ₂ with ⟨-, w₂, ε₂, hd₂, hε₂, hside₂, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · obtain ⟨R, hR, hloc⟩ := hat_loc_point hℓ₁ hℓ₂ hinj hs₁I hs₂I (Ioo_subset_Icc_self hu₂)
        hu₂s.1 hu₂s.2 h1 h2 hm₁ hm₂
      obtain ⟨η₀, hη₀, H⟩ := end_value_side hγ hcl hρ hinj hreg (Ioo_subset_Icc_self hu₂) hR hloc
        hσ1 hd₂ (τ := -1) hε₂ (by norm_num) (by linarith) (hW u₂ hu₂ hu₂s.1 hu₂s.2 ε₂ hε₂)
      refine ⟨η₀, hη₀, fun η hη => ?_⟩
      have e : (1 : ℝ) + -1 * η = 1 - η := by ring
      rw [← e]
      exact H η hη
    · exact absurd hu₂.2 (lt_irrefl 1)
    · exact absurd hu₂.1 (lt_irrefl 0)

end

end CurveIndex
