import CurveIndex.CornerAll

/-!
# Circle query points at the corner `y`

A leg of the path `B` that ends at the corner `y = ρ 1` of the arc meets every small circle about
`y` once (`exists_circle_once`), at the point `circ y (ρ s_r) φ` with `φ ∈ (-2π, 0)`, measured
clockwise from the point `ρ s_r` of the arc on the circle. This file gives the index of `Â` at such
points in the form of Definition 2.4: the circle point at the angle `φ` sits in the gap `(1, 2)` of
`y` at the position `1 - φ / (2π)`, and `ind Â (circ y (ρ s_r) φ) = W h - [1 - φ / (2π) ∈ (p₁, p₂)]`
with the same `W` as at the normal points of the arc (`hat_ind_sides_all`). When `A` has an end at
`y` (a leg of `A` on the edge adjacent to `r` at `y`), its position is the angle `ψ` of that leg on
the same circle, `p = 1 - ψ / (2π)`; when `A` has no end at `y`, a small disc about `y` misses `Â`.

* `hat_circle_arrive_y`: `ℓ₂` arrives at `y`;
* `hat_circle_leave_y`: `ℓ₁` leaves `y`;
* `hat_circle_free_y`: no end of `A` at `y`.
-/

namespace CurveIndex

open Set Complex
open scoped Real

noncomputable section

/-- The position of a circle point at the angle `φ ∈ (-2π, 0)` lies in the gap `(1, 2)` of `y`. -/
theorem cpos_mem {φ : ℝ} (hφ : φ ∈ Ioo (-(2 * π)) 0) : 1 - φ / (2 * π) ∈ Ioo (1 : ℝ) 2 := by
  have h2 : 0 < 2 * π := by positivity
  constructor
  · have : φ / (2 * π) < 0 := div_neg_of_neg_of_pos hφ.2 h2
    linarith
  · have : -1 < φ / (2 * π) := by rw [lt_div_iff₀ h2]; linarith [hφ.1]
    linarith

/-- A larger angle (less clockwise from the arc) has a smaller position. -/
theorem cpos_lt {φ ψ : ℝ} (h : ψ < φ) : 1 - φ / (2 * π) < 1 - ψ / (2 * π) := by
  have h2 : 0 < 2 * π := by positivity
  have := (div_lt_div_iff_of_pos_right h2).2 h
  linarith

/-- The cyclic indicator does not change while the query point moves along `[x, x']` without
passing an end. -/
theorem cycInd_eq_of_gap {p q x x' : ℝ} (hxx : x ≤ x') (hp : p < x ∨ x' < p)
    (hq : q < x ∨ x' < q) : cycInd p q x = cycInd p q x' := by
  unfold cycInd
  rcases hp with hp | hp <;> rcases hq with hq | hq <;> split_ifs <;>
    first | rfl | (exfalso; linarith)

/-- An arc injective on `[0, 1]` stays away from its corner `ρ 1` on `[0, s_o]`, `s_o < 1`. -/
theorem exists_far_corner {ρ : ℝ → ℂ} (hρ : ContinuousOn ρ (Icc 0 1)) (hinj : InjOn ρ (Icc 0 1))
    {so : ℝ} (hso : so < 1) : ∃ m > 0, ∀ s ∈ Icc (0 : ℝ) so, m ≤ ‖ρ s - ρ 1‖ := by
  obtain ⟨m, hm, H⟩ := exists_sep_arcs (hρ.mono (Icc_subset_Icc_right hso.le))
    (continuousOn_const : ContinuousOn (fun _ : ℝ => ρ 1) (Icc 0 0))
    (fun t ht _ _ h => by
      have := hinj ⟨ht.1, ht.2.trans hso.le⟩ ⟨zero_le_one, le_rfl⟩ h
      linarith [ht.2])
  exact ⟨m, hm, fun s hs => H s hs 0 ⟨le_rfl, le_rfl⟩⟩

/-- An end that is not at `y` lies in `[0, 1)`. -/
theorem EndPos.mem_lt {ρ ℓ : ℝ → ℂ} {t₀ κ s p : ℝ} (hP : EndPos ρ ℓ t₀ κ s p) (hs : s ≠ 1) :
    s ∈ Icc (0 : ℝ) 1 ∧ s < 1 := by
  rcases hP with ⟨hs', -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact ⟨Ioo_subset_Icc_self hs', hs'.2⟩
  · exact absurd rfl hs
  · exact ⟨⟨le_rfl, zero_le_one⟩, zero_lt_one⟩

/-- The position of an end not at `y` is not in `[s_r, 3 - s_r]` once `s_r` lies beyond the end. -/
theorem EndPos.far {ρ ℓ : ℝ → ℂ} {t₀ κ s p : ℝ} (hP : EndPos ρ ℓ t₀ κ s p) (hs : s ≠ 1)
    {sr : ℝ} (hsr : s < sr) : p < sr ∨ 3 - sr < p := by
  rcases hP with ⟨-, w, ε, -, hε, -, rfl⟩ | ⟨rfl, -⟩ | ⟨rfl, hp⟩
  · rcases (abs_eq zero_le_one).1 hε with rfl | rfl
    · left; rw [kpos_one]; exact hsr
    · right; rw [kpos_neg_one]; linarith
  · exact absurd rfl hs
  · right; linarith [hp.1]

/-- **Circle values at `y` with the leg `ℓ₂` of `A` arriving at `y`.** Hypotheses of
`hat_ind_sides_all` with `s₂ = 1`, the other end `s₁ ≠ 1` with its position `p₁`, and `ℓ₂` a `C¹`
leg regular at its end. For every small `r` the arc meets the circle of radius `r` about `y` at `ρ
s_r` and the leg at the angle `ψ ∈ (-2π, 0)`; with the corner position `1 - ψ / (2π)` there is one
`W` such that the normal points of the arc obey `hat_ind_sides_all` and every other circle point at
the angle `φ` has `ind Â = W h - [1 - φ / (2π) ∈ (p₁, 1 - ψ / (2π))]`. -/
theorem hat_circle_arrive_y {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ p₁ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContDiff ℝ 1 ℓ₂)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ 1)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ 1)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₂ : deriv ℓ₂ 1 ≠ 0) (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 1‖ = r ∧
      ∃ ψ ∈ Ioo (-(2 * π)) 0, (∃ tr ∈ Ioo (0 : ℝ) 1, ℓ₂ tr = circ (ρ 1) (ρ sr) ψ) ∧
      ∃ W : ℝ → ℤ,
        (∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₁ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
          ind (hatCurve ℓ₁ ℓ₂ ρ s₁ 1) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
            W h - cycInd p₁ (1 - ψ / (2 * π)) (kpos s ε)) ∧
        ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, ∀ φ ∈ Ioo (-(2 * π)) 0, φ ≠ ψ →
          ind (hatCurve ℓ₁ ℓ₂ ρ s₁ 1) (circ (ρ 1) (ρ sr) φ) =
            W h - cycInd p₁ (1 - ψ / (2 * π)) (1 - φ / (2 * π)) := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hs₁I, hs₁lt⟩ := EndPos.mem_lt hP₁ hs
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂.continuous.continuousOn hρ.continuous.continuousOn
    hs₁I h1I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := (1 : ℝ)) h1
  obtain ⟨R, hR, hRfar⟩ := exists_sep_arcs hℓ₁
    (continuousOn_const : ContinuousOn (fun _ : ℝ => ρ 1) (Icc 0 0))
    (fun t ht _ _ h => by
      have e := hm₁ t ht 1 h1I h
      rw [e, h1] at h
      exact hs (hinj hs₁I h1I h))
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ‖hatCurve ℓ₁ ℓ₂ ρ s₁ 1 t - ρ 1‖ < R →
      (∃ s ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ s₁ 1 t = ρ s) ∨
        (∃ u ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ s₁ 1 t = ℓ₂ u) := by
    intro t ht hlt
    obtain ⟨u, hu, he | he | he⟩ :=
      hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := s₁) (s₂ := (1 : ℝ)) ht
    · exfalso
      have := hRfar u hu 0 ⟨le_rfl, le_rfl⟩
      rw [← he] at this
      linarith
    · exact Or.inr ⟨u, hu, he⟩
    · exact Or.inl ⟨_, subarc_param_mem h1I hs₁I hu, he⟩
  have hαmiss : ∀ t ∈ Ico (0 : ℝ) 1, ℓ₂ t ≠ ρ 1 := fun t ht h =>
    absurd (hm₂ t ⟨ht.1, ht.2.le⟩ 1 h1I h) (ne_of_lt ht.2)
  obtain ⟨r₀, hr₀, HC⟩ := corner_circle_values hγ hcl hρ hinj hreg rfl hℓ₂ h2 hαmiss hreg₂
    (fun t ht s hs h => hm₂ t ht s hs h) hR hloc
  obtain ⟨m, hm, hmfar⟩ := exists_far_corner hρ.continuous.continuousOn hinj hs₁lt
  refine ⟨min r₀ m, lt_min hr₀ hm, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, tr, htr, -, ψ, hψ, hαψ, hc₀, hhc₀, HC'⟩ :=
    HC r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hsr₁ : s₁ < sr := by
    by_contra hc
    have := hmfar sr ⟨hsr.1.le, not_lt.1 hc⟩
    rw [hρr] at this
    linarith [hr.2.trans_le (min_le_right _ _)]
  have hp₂ := cpos_mem hψ
  obtain ⟨W, hW⟩ := hat_ind_sides_all hℓ₁ hℓ₂.continuous.continuousOn hρ hinj hreg hs h1 hz h2
    hm₁ hm₂ hP₁ (Or.inr (Or.inl ⟨rfl, hp₂⟩))
  have hfar := EndPos.far hP₁ hs hsr₁
  obtain ⟨ha, hha, Ha⟩ := hW sr hsr (ne_of_gt hsr₁) (ne_of_lt hsr.2) 1 abs_one
  obtain ⟨hb, hhb, Hb⟩ := hW sr hsr (ne_of_gt hsr₁) (ne_of_lt hsr.2) (-1) (by norm_num)
  refine ⟨sr, hsr, hρr, ψ, hψ, ⟨tr, htr, hαψ⟩, W,
    fun s hs' hsa ε hε => hW s hs' hsa (ne_of_lt hs'.2) ε hε,
    min hc₀ (min ha hb), lt_min hhc₀ (lt_min hha hhb), fun h hh φ hφ hφψ => ?_⟩
  have hhc : h ∈ Ioc 0 hc₀ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hha' : h ∈ Ioc 0 ha := ⟨hh.1, hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hhb' : h ∈ Ioc 0 hb := ⟨hh.1, hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hφm := cpos_mem hφ
  rcases lt_or_gt_of_ne hφψ with hlt | hgt
  · have E := (HC' h hhc).2 φ ⟨hφ.1, hlt⟩
    have F := Hb h hhb'
    rw [neg_one_mul] at F
    rw [E, F, kpos_neg_one, ← cycInd_eq_of_gap (x := 1 - φ / (2 * π)) (x' := 3 - sr)
      (by linarith [hφm.2, hsr.2])
      (hfar.imp_left (fun h' => by linarith [hφm.1, hsr.2])) (Or.inl (cpos_lt hlt))]
  · have E := (HC' h hhc).1 φ ⟨hgt, hφ.2⟩
    have F := Ha h hha'
    rw [one_mul] at F
    rw [E, F, kpos_one, cycInd_eq_of_gap (x := sr) (x' := 1 - φ / (2 * π))
      (by linarith [hφm.1, hsr.2])
      (hfar.imp_right (fun h' => by linarith [hφm.2, hsr.2])) (Or.inr (cpos_lt hgt))]

/-- **Circle values at `y` with the leg `ℓ₁` of `A` leaving `y`.** Hypotheses of `hat_ind_sides_all`
with `s₁ = 1`, the other end `s₂ ≠ 1` with its position `p₂`, and `ℓ₁` a `C¹` leg regular at its
start. For every small `r` the arc meets the circle of radius `r` about `y` at `ρ s_r` and the leg
at the angle `ψ ∈ (-2π, 0)`; with the corner position `1 - ψ / (2π)` there is one `W` such that the
normal points of the arc obey `hat_ind_sides_all` and every other circle point at the angle `φ` has
`ind Â = W h - [1 - φ / (2π) ∈ (1 - ψ / (2π), p₂)]`. -/
theorem hat_circle_leave_y {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₂ p₂ : ℝ}
    (hℓ₁ : ContDiff ℝ 1 ℓ₁) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₂ ≠ 1)
    (h1 : ℓ₁ 0 = ρ 1) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hreg₁ : deriv ℓ₁ 0 ≠ 0) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 1‖ = r ∧
      ∃ ψ ∈ Ioo (-(2 * π)) 0, (∃ tr ∈ Ioo (0 : ℝ) 1, ℓ₁ tr = circ (ρ 1) (ρ sr) ψ) ∧
      ∃ W : ℝ → ℤ,
        (∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₂ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
          ind (hatCurve ℓ₁ ℓ₂ ρ 1 s₂) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
            W h - cycInd (1 - ψ / (2 * π)) p₂ (kpos s ε)) ∧
        ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, ∀ φ ∈ Ioo (-(2 * π)) 0, φ ≠ ψ →
          ind (hatCurve ℓ₁ ℓ₂ ρ 1 s₂) (circ (ρ 1) (ρ sr) φ) =
            W h - cycInd (1 - ψ / (2 * π)) p₂ (1 - φ / (2 * π)) := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hs₂I, hs₂lt⟩ := EndPos.mem_lt hP₂ hs
  have hγ := continuousOn_hatCurve hℓ₁.continuous.continuousOn hℓ₂ hρ.continuous.continuousOn
    h1I hs₂I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := s₂) h1
  obtain ⟨R, hR, hRfar⟩ := exists_sep_arcs hℓ₂
    (continuousOn_const : ContinuousOn (fun _ : ℝ => ρ 1) (Icc 0 0))
    (fun t ht _ _ h => by
      have e := hm₂ t ht 1 h1I h
      rw [e, h2] at h
      exact hs (hinj hs₂I h1I h))
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ‖hatCurve ℓ₁ ℓ₂ ρ 1 s₂ t - ρ 1‖ < R →
      (∃ s ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ 1 s₂ t = ρ s) ∨
        (∃ u ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ 1 s₂ t = revArc ℓ₁ u) := by
    intro t ht hlt
    obtain ⟨u, hu, he | he | he⟩ :=
      hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := (1 : ℝ)) (s₂ := s₂) ht
    · exact Or.inr ⟨1 - u, one_sub_mem_Icc hu, by rw [he, revArc_one_sub]⟩
    · exfalso
      have := hRfar u hu 0 ⟨le_rfl, le_rfl⟩
      rw [← he] at this
      linarith
    · exact Or.inl ⟨_, subarc_param_mem hs₂I h1I hu, he⟩
  have hαy : revArc ℓ₁ 1 = ρ 1 := by rw [← h1]; simp [revArc]
  have hαmiss : ∀ t ∈ Ico (0 : ℝ) 1, revArc ℓ₁ t ≠ ρ 1 := fun t ht h => by
    have := hm₁ (1 - t) (one_sub_mem_Icc ⟨ht.1, ht.2.le⟩) 1 h1I h
    linarith [ht.2]
  have hαreg : deriv (revArc ℓ₁) 1 ≠ 0 := by
    rw [deriv_revArc hℓ₁, sub_self]
    exact neg_ne_zero.2 hreg₁
  have hαρ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, revArc ℓ₁ t = ρ s → t = 1 :=
    fun t ht s hs' h => by
      have := hm₁ (1 - t) (one_sub_mem_Icc ht) s hs' h
      linarith
  obtain ⟨r₀, hr₀, HC⟩ := corner_circle_values hγ hcl hρ hinj hreg rfl (contDiff_revArc hℓ₁) hαy
    hαmiss hαreg hαρ hR hloc
  obtain ⟨m, hm, hmfar⟩ := exists_far_corner hρ.continuous.continuousOn hinj hs₂lt
  refine ⟨min r₀ m, lt_min hr₀ hm, fun r hr => ?_⟩
  obtain ⟨sr, hsr, hρr, tr, htr, -, ψ, hψ, hαψ, hc₀, hhc₀, HC'⟩ :=
    HC r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hsr₂ : s₂ < sr := by
    by_contra hc
    have := hmfar sr ⟨hsr.1.le, not_lt.1 hc⟩
    rw [hρr] at this
    linarith [hr.2.trans_le (min_le_right _ _)]
  have hp₁ := cpos_mem hψ
  obtain ⟨W, hW⟩ := hat_ind_sides_all hℓ₁.continuous.continuousOn hℓ₂ hρ hinj hreg (Ne.symm hs)
    h1 hz h2 hm₁ hm₂ (Or.inr (Or.inl ⟨rfl, hp₁⟩)) hP₂
  have hfar := EndPos.far hP₂ hs hsr₂
  obtain ⟨ha, hha, Ha⟩ := hW sr hsr (ne_of_lt hsr.2) (ne_of_gt hsr₂) 1 abs_one
  obtain ⟨hb, hhb, Hb⟩ := hW sr hsr (ne_of_lt hsr.2) (ne_of_gt hsr₂) (-1) (by norm_num)
  refine ⟨sr, hsr, hρr, ψ, hψ, ⟨1 - tr, one_sub_mem_Ioo htr, hαψ⟩, W,
    fun s hs' hsb ε hε => hW s hs' (ne_of_lt hs'.2) hsb ε hε,
    min hc₀ (min ha hb), lt_min hhc₀ (lt_min hha hhb), fun h hh φ hφ hφψ => ?_⟩
  have hhc : h ∈ Ioc 0 hc₀ := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hha' : h ∈ Ioc 0 ha := ⟨hh.1, hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hhb' : h ∈ Ioc 0 hb := ⟨hh.1, hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hφm := cpos_mem hφ
  rcases lt_or_gt_of_ne hφψ with hlt | hgt
  · have E := (HC' h hhc).2 φ ⟨hφ.1, hlt⟩
    have F := Hb h hhb'
    rw [neg_one_mul] at F
    rw [E, F, kpos_neg_one, ← cycInd_eq_of_gap (x := 1 - φ / (2 * π)) (x' := 3 - sr)
      (by linarith [hφm.2, hsr.2]) (Or.inl (cpos_lt hlt))
      (hfar.imp_left (fun h' => by linarith [hφm.1, hsr.2]))]
  · have E := (HC' h hhc).1 φ ⟨hgt, hφ.2⟩
    have F := Ha h hha'
    rw [one_mul] at F
    rw [E, F, kpos_one, cycInd_eq_of_gap (x := sr) (x' := 1 - φ / (2 * π))
      (by linarith [hφm.1, hsr.2]) (Or.inr (cpos_lt hgt))
      (hfar.imp_right (fun h' => by linarith [hφm.2, hsr.2]))]

/-- **Circle values at `y` when `A` has no end at `y`.** Hypotheses of `hat_ind_sides_all` with `s₁
≠ 1` and `s₂ ≠ 1`. For every small `r` the arc meets the circle of radius `r` about `y` at `ρ s_r`,
and there is one `W` such that the normal points of the arc obey `hat_ind_sides_all` and every
circle point at the angle `φ ∈ (-2π, 0)` has `ind Â = W h - [1 - φ / (2π) ∈ (p₁, p₂)]` (a small disc
about `y` misses `Â`). -/
theorem hat_circle_free_y {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ p₁ p₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ s₂) (hs₁ : s₁ ≠ 1) (hs₂ : s₂ ≠ 1)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀, ∃ sr ∈ Ioo (0 : ℝ) 1, ‖ρ sr - ρ 1‖ = r ∧
      ∃ W : ℝ → ℤ,
        (∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₁ → s ≠ s₂ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
          ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
            W h - cycInd p₁ p₂ (kpos s ε)) ∧
        ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, ∀ φ ∈ Ioo (-(2 * π)) 0,
          ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (circ (ρ 1) (ρ sr) φ) =
            W h - cycInd p₁ p₂ (1 - φ / (2 * π)) := by
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hs₁I, hs₁lt⟩ := EndPos.mem_lt hP₁ hs₁
  obtain ⟨hs₂I, hs₂lt⟩ := EndPos.mem_lt hP₂ hs₂
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂ hρ.continuous.continuousOn hs₁I hs₂I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := s₂) h1
  obtain ⟨W, hW⟩ := hat_ind_sides_all hℓ₁ hℓ₂ hρ hinj hreg hs h1 hz h2 hm₁ hm₂ hP₁ hP₂
  obtain ⟨R₁, hR₁, hR₁far⟩ := exists_sep_arcs hℓ₁
    (continuousOn_const : ContinuousOn (fun _ : ℝ => ρ 1) (Icc 0 0))
    (fun t ht _ _ h => by
      have e := hm₁ t ht 1 h1I h
      rw [e, h1] at h
      exact hs₁ (hinj hs₁I h1I h))
  obtain ⟨R₂, hR₂, hR₂far⟩ := exists_sep_arcs hℓ₂
    (continuousOn_const : ContinuousOn (fun _ : ℝ => ρ 1) (Icc 0 0))
    (fun t ht _ _ h => by
      have e := hm₂ t ht 1 h1I h
      rw [e, h2] at h
      exact hs₂ (hinj hs₂I h1I h))
  obtain ⟨m, hm, hmfar⟩ := exists_far_corner hρ.continuous.continuousOn hinj
    (max_lt hs₁lt hs₂lt)
  set Rb := min (min R₁ R₂) m with hRb
  have hRb0 : 0 < Rb := lt_min (lt_min hR₁ hR₂) hm
  have hRb1 : Rb ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hRb2 : Rb ≤ R₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hRb3 : Rb ≤ m := min_le_right _ _
  have hγfar : ∀ t ∈ Icc (0 : ℝ) 1, Rb ≤ ‖hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t - ρ 1‖ := by
    intro t ht
    obtain ⟨u, hu, he | he | he⟩ :=
      hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := s₁) (s₂ := s₂) ht
    · rw [he]; exact hRb1.trans (hR₁far u hu 0 ⟨le_rfl, le_rfl⟩)
    · rw [he]; exact hRb2.trans (hR₂far u hu 0 ⟨le_rfl, le_rfl⟩)
    · rw [he]
      refine hRb3.trans (hmfar _ ⟨(subarc_param_mem hs₂I hs₁I hu).1, ?_⟩)
      nlinarith [mul_le_mul_of_nonneg_left (le_max_right s₁ s₂) (sub_nonneg.2 hu.2),
        mul_le_mul_of_nonneg_left (le_max_left s₁ s₂) hu.1]
  have hmiss : ∀ w ∈ Metric.ball (ρ 1) Rb, ∀ t ∈ Icc (0 : ℝ) 1,
      hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t ≠ w := fun w hw t ht he => by
    rw [Metric.mem_ball, dist_eq_norm, ← he] at hw
    linarith [hγfar t ht]
  have hρmiss : ∀ t ∈ Ico (0 : ℝ) 1, ρ t ≠ ρ 1 := fun t ht h =>
    absurd (hinj ⟨ht.1, ht.2.le⟩ h1I h) (ne_of_lt ht.2)
  obtain ⟨r₁, hr₁, Hρ⟩ := exists_circle_once hρ rfl hρmiss (hreg 1 h1I)
  refine ⟨min r₁ Rb, lt_min hr₁ hRb0, fun r hr => ?_⟩
  have hrR : r < Rb := hr.2.trans_le (min_le_right _ _)
  obtain ⟨sr, hsr, hρr, -, -⟩ := Hρ r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have hsrM : max s₁ s₂ < sr := by
    by_contra hc
    have := hmfar sr ⟨hsr.1.le, not_lt.1 hc⟩
    rw [hρr] at this
    linarith
  have hfar₁ := EndPos.far hP₁ hs₁ ((le_max_left s₁ s₂).trans_lt hsrM)
  have hfar₂ := EndPos.far hP₂ hs₂ ((le_max_right s₁ s₂).trans_lt hsrM)
  obtain ⟨ha, hha, Ha⟩ := hW sr hsr (ne_of_gt ((le_max_left s₁ s₂).trans_lt hsrM))
    (ne_of_gt ((le_max_right s₁ s₂).trans_lt hsrM)) 1 abs_one
  have hK : 0 < ‖deriv ρ sr‖ + 1 := by positivity
  have hn0 : 0 < (Rb - r) / (2 * (‖deriv ρ sr‖ + 1)) := div_pos (by linarith) (by positivity)
  refine ⟨sr, hsr, hρr, W, hW, min ha ((Rb - r) / (2 * (‖deriv ρ sr‖ + 1))), lt_min hha hn0,
    fun h hh φ hφ => ?_⟩
  have hha' : h ∈ Ioc 0 ha := ⟨hh.1, hh.2.trans (min_le_left _ _)⟩
  have hhn : h ≤ (Rb - r) / (2 * (‖deriv ρ sr‖ + 1)) := hh.2.trans (min_le_right _ _)
  have F := Ha h hha'
  rw [one_mul] at F
  have hcin : circ (ρ 1) (ρ sr) φ ∈ Metric.ball (ρ 1) Rb := by
    rw [Metric.mem_ball, dist_eq_norm, norm_circ_sub, hρr]
    exact hrR
  have hnin : ρ sr + (h : ℂ) * I * deriv ρ sr ∈ Metric.ball (ρ 1) Rb := by
    rw [Metric.mem_ball, dist_eq_norm]
    have e1 : ‖(h : ℂ) * I * deriv ρ sr‖ = h * ‖deriv ρ sr‖ := by
      simp [abs_of_pos hh.1]
    have e2 : (Rb - r) / (2 * (‖deriv ρ sr‖ + 1)) * (‖deriv ρ sr‖ + 1) = (Rb - r) / 2 := by
      field_simp
    have hb : h * ‖deriv ρ sr‖ ≤ (Rb - r) / 2 := by
      calc h * ‖deriv ρ sr‖ ≤ (Rb - r) / (2 * (‖deriv ρ sr‖ + 1)) * (‖deriv ρ sr‖ + 1) :=
            mul_le_mul hhn (by linarith) (norm_nonneg _) hn0.le
        _ = (Rb - r) / 2 := e2
    calc ‖ρ sr + (h : ℂ) * I * deriv ρ sr - ρ 1‖
        = ‖(ρ sr - ρ 1) + (h : ℂ) * I * deriv ρ sr‖ := by ring_nf
      _ ≤ ‖ρ sr - ρ 1‖ + ‖(h : ℂ) * I * deriv ρ sr‖ := norm_add_le _ _
      _ < Rb := by rw [hρr, e1]; linarith
  have hφm := cpos_mem hφ
  rw [ind_eq_of_isPreconnected hγ hcl (convex_ball (ρ 1) Rb).isPreconnected hmiss hcin hnin, F,
    kpos_one, cycInd_eq_of_gap (x := sr) (x' := 1 - φ / (2 * π)) (by linarith [hφm.1, hsr.2])
      (hfar₁.imp_right (fun h' => by linarith [hφm.2, hsr.2]))
      (hfar₂.imp_right (fun h' => by linarith [hφm.2, hsr.2]))]

end

end CurveIndex
