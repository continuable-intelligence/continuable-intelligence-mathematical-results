import CurveIndex.CornerValue

/-!
# All corner configurations of the assembly

The closed curve `Â = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂` of the assembly has its two leg ends at interior
points of the arc `ρ` or at its corners `x = ρ 0`, `y = ρ 1` (Filkovic, Definition 2.4: an edge
adjacent to `r` has one leg, ending at the corner). This file proves the index law `ind Â (ρ s + ε h
i ρ'(s)) = W h - [kpos s ε ∈ (p₁, p₂)]` for every configuration of the two ends, where `p₁, p₂` are
the positions of the ends in the cyclic order of Definition 2.4: `kpos s ε` for an interior end
reached from the side `ε`, any point of the gap `(1, 2)` for the corner `y` and any point of the gap
`(3, 4)` for the corner `x`.

* `hat_ind_sides_corner_arrive`: the leg `ℓ₂` arrives at `y` (the junction is at `s₁`);
* `hat_ind_sides_corners`: both ends at corners (no junction; the side index is constant along the
  whole arc);
* the corner `x` by the reflection `hatCurve_revArc` of the arc, `s ↦ ρ (1 - s)`, which moves every
  position of the cyclic order by half a turn (`kpos_revArc`, `cycInd_sh2`);
* `hat_ind_sides_all`: the law for every configuration, with the sign `j = -1` fixed by the theorem.
-/

namespace CurveIndex

open Set Complex
open scoped Real

noncomputable section

/-! ### Half a turn of the cyclic order -/

/-- Half a turn of the cyclic order of Definition 2.4 on `[0, 4)`: `x ↦ x + 2 mod 4`. -/
def sh2 (x : ℝ) : ℝ := if x < 2 then x + 2 else x - 2

theorem sh2_of_lt {x : ℝ} (h : x < 2) : sh2 x = x + 2 := if_pos h

theorem sh2_of_ge {x : ℝ} (h : 2 ≤ x) : sh2 x = x - 2 := if_neg (not_lt.2 h)

/-- The cyclic betweenness `cycInd` on `[0, 4)` is invariant under half a turn. A fixed finite
case analysis over the halves of `[0, 4)` containing `p, q, x` and their order. -/
theorem cycInd_sh2 {p q x : ℝ} (hp : p ∈ Ico (0 : ℝ) 4) (hq : q ∈ Ico (0 : ℝ) 4)
    (hx : x ∈ Ico (0 : ℝ) 4) : cycInd (sh2 p) (sh2 q) (sh2 x) = cycInd p q x := by
  obtain ⟨hp0, hp4⟩ := hp
  obtain ⟨hq0, hq4⟩ := hq
  obtain ⟨hx0, hx4⟩ := hx
  have key : ∀ a : ℝ, (a < 2 ∧ sh2 a = a + 2) ∨ (2 ≤ a ∧ sh2 a = a - 2) := fun a => by
    rcases lt_or_ge a 2 with h | h
    · exact Or.inl ⟨h, sh2_of_lt h⟩
    · exact Or.inr ⟨h, sh2_of_ge h⟩
  rcases key p with ⟨hp2, eP⟩ | ⟨hp2, eP⟩ <;> rcases key q with ⟨hq2, eQ⟩ | ⟨hq2, eQ⟩ <;>
    rcases key x with ⟨hx2, eX⟩ | ⟨hx2, eX⟩ <;> rw [eP, eQ, eX] <;> unfold cycInd <;>
    split_ifs <;> first | rfl | (exfalso; linarith)

/-! ### The reversed arc -/

/-- The arc run backwards. -/
def revArc (ρ : ℝ → ℂ) (s : ℝ) : ℂ := ρ (1 - s)

theorem revArc_one_sub (ρ : ℝ → ℂ) (s : ℝ) : revArc ρ (1 - s) = ρ s := by
  simp only [revArc, sub_sub_cancel]

theorem contDiff_revArc {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) : ContDiff ℝ 1 (revArc ρ) := by
  unfold revArc
  exact hρ.comp (contDiff_const.sub contDiff_id)

theorem hasDerivAt_revArc {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) (s : ℝ) :
    HasDerivAt (revArc ρ) (-deriv ρ (1 - s)) s := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub 1
  have h2 : HasDerivAt ρ (deriv ρ (1 - s)) (1 - s) :=
    (hρ.differentiable one_ne_zero (1 - s)).hasDerivAt
  have h3 := h2.scomp s h1
  rw [neg_one_smul] at h3
  exact h3

theorem deriv_revArc {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) (s : ℝ) :
    deriv (revArc ρ) s = -deriv ρ (1 - s) :=
  (hasDerivAt_revArc hρ s).deriv

theorem one_sub_mem_Icc {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 1 - s ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem one_sub_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 1 - s ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem injOn_revArc {ρ : ℝ → ℂ} (hinj : InjOn ρ (Icc 0 1)) : InjOn (revArc ρ) (Icc 0 1) := by
  intro a ha b hb h
  have := hinj (one_sub_mem_Icc ha) (one_sub_mem_Icc hb) h
  linarith

theorem reg_revArc {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) :
    ∀ s ∈ Icc (0 : ℝ) 1, deriv (revArc ρ) s ≠ 0 := fun s hs => by
  rw [deriv_revArc hρ]
  exact neg_ne_zero.2 (hreg _ (one_sub_mem_Icc hs))

/-- **Reflection of the assembly curve.** The piece of the arc between the leg ends is the same
function of its parameter for the arc and the reversed arc. -/
theorem hatCurve_revArc (ℓ₁ ℓ₂ ρ : ℝ → ℂ) (s₁ s₂ : ℝ) :
    hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ = hatCurve ℓ₁ ℓ₂ (revArc ρ) (1 - s₁) (1 - s₂) := by
  have e : subarc ρ s₂ s₁ = subarc (revArc ρ) (1 - s₂) (1 - s₁) := by
    funext u
    simp only [subarc, revArc]
    congr 1
    ring
  unfold hatCurve
  rw [e]

/-- A normal point of the arc is the normal point of the reversed arc on the other side. -/
theorem normal_revArc {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) (s ε h : ℝ) :
    ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s =
      revArc ρ (1 - s) + ((-ε * h : ℝ) : ℂ) * I * deriv (revArc ρ) (1 - s) := by
  rw [deriv_revArc hρ, revArc_one_sub, sub_sub_cancel]
  push_cast
  ring

/-- Reversing the arc moves every position of the cyclic order by half a turn. -/
theorem kpos_revArc {s ε : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hε : |ε| = 1) :
    kpos (1 - s) (-ε) = sh2 (kpos s ε) := by
  rcases (abs_eq zero_le_one).1 hε with rfl | rfl
  · rw [kpos_neg_one, kpos_one, sh2_of_lt (by linarith [hs.2])]
    ring
  · rw [neg_neg, kpos_one, kpos_neg_one, sh2_of_ge (by linarith [hs.2])]
    ring

theorem kpos_mem {s ε : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hε : |ε| = 1) :
    kpos s ε ∈ Ico (0 : ℝ) 4 := by
  rcases (abs_eq zero_le_one).1 hε with rfl | rfl
  · rw [kpos_one]
    exact ⟨hs.1.le, by linarith [hs.2]⟩
  · rw [kpos_neg_one]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- **The law transfers from the reversed arc.** If the side law holds for the reversed arc with
the positions moved by half a turn, it holds for the arc. -/
theorem sides_of_revArc {γ ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) {s₁ s₂ p₁ p₂ : ℝ}
    (hp₁ : p₁ ∈ Ico (0 : ℝ) 4) (hp₂ : p₂ ∈ Ico (0 : ℝ) 4)
    (H : ∃ W : ℝ → ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ 1 - s₁ → s ≠ 1 - s₂ → ∀ ε : ℝ, |ε| = 1 →
      ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀,
        ind γ (revArc ρ s + ((ε * h : ℝ) : ℂ) * I * deriv (revArc ρ) s) =
          W h - cycInd (sh2 p₁) (sh2 p₂) (kpos s ε)) :
    ∃ W : ℝ → ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₁ → s ≠ s₂ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0,
      ∀ h ∈ Ioc 0 h₀, ind γ (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
        W h - cycInd p₁ p₂ (kpos s ε) := by
  obtain ⟨W, hW⟩ := H
  refine ⟨W, fun s hs hs1 hs2 ε hε => ?_⟩
  have hε' : |-ε| = 1 := by rw [abs_neg, hε]
  obtain ⟨h₀, hh₀, H⟩ := hW (1 - s) (one_sub_mem_Ioo hs) (fun h => hs1 (by linarith))
    (fun h => hs2 (by linarith)) (-ε) hε'
  refine ⟨h₀, hh₀, fun h hh => ?_⟩
  rw [normal_revArc hρ s ε h, H h hh, kpos_revArc hs hε, cycInd_sh2 hp₁ hp₂ (kpos_mem hs hε)]

theorem meet_revArc {ℓ ρ : ℝ → ℂ} {t₀ : ℝ}
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ t = ρ s → t = t₀) :
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ t = revArc ρ s → t = t₀ :=
  fun t ht s hs h => hm t ht (1 - s) (one_sub_mem_Icc hs) h

theorem cross_revArc {ρ : ℝ → ℂ} (hρ : ContDiff ℝ 1 ρ) (s : ℝ) (w : ℂ) :
    cross (deriv (revArc ρ) (1 - s)) w = -cross (deriv ρ s) w := by
  rw [deriv_revArc hρ, sub_sub_cancel, cross_neg_left]

/-! ### The leg `ℓ₂` arriving at the corner `y` -/

/-- The effective side of `exists_side_values_one` read in the cyclic order of Definition 2.4,
with the second leg end at the corner `y` (any position `p₂ ∈ (1, 2)`). A fixed finite case
analysis over the order of `s, s₁` and the two signs. -/
theorem cycInd_corner_y_arrive {s₁ s ε ε₁ p₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hsa : s ≠ s₁) (hε : |ε| = 1) (hε₁ : |ε₁| = 1)
    (hp₂ : p₂ ∈ Ioo (1 : ℝ) 2) :
    (if 0 < (if s < s₁ then -ε₁ else ε) then (-1 : ℤ) else 0) =
      -cycInd (kpos s₁ ε₁) p₂ (kpos s ε) := by
  obtain ⟨h10, h11⟩ := hs₁
  obtain ⟨h0, h1⟩ := hs
  obtain ⟨hp0, hp1⟩ := hp₂
  have hn : ¬ (0 : ℝ) < -1 := by norm_num
  rcases (abs_eq zero_le_one).1 hε₁ with rfl | rfl <;> simp only [kpos_one, kpos_neg_one]
  · simp only [cycInd_of_lt (show s₁ < p₂ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsa with hb | hb <;>
      simp only [hb, not_lt.2 hb.le, if_true, if_false] <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      (try split_ifs) <;>
      first | (norm_num; done) | (exfalso; linarith)
  · simp only [cycInd_of_gt (show p₂ < 3 - s₁ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsa with hb | hb <;>
      simp only [hb, not_lt.2 hb.le, if_true, if_false] <;>
      (try simp only [neg_neg]) <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      (try split_ifs) <;>
      first | (norm_num; done) | (exfalso; linarith)

/-- Then for every position `p₂` in the gap `(1, 2)` of `y`, `ind Â (ρ s + ε h i ρ'(s)) = W h - [kpos s
 ε ∈ (kpos s₁ ε₁, p₂)]` at every interior `s ≠ s₁`. -/
theorem hat_ind_sides_corner_arrive {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ 1)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    {w₁ : ℂ} (hd₁ : HasDerivAt ℓ₁ w₁ 0) {ε₁ : ℝ} (hε₁ : |ε₁| = 1)
    (hside₁ : 0 < ε₁ * cross (deriv ρ s₁) w₁) {p₂ : ℝ} (hp₂ : p₂ ∈ Ioo (1 : ℝ) 2) :
    ∃ W : ℝ → ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₁ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0,
      ∀ h ∈ Ioc 0 h₀, ind (hatCurve ℓ₁ ℓ₂ ρ s₁ 1) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
        W h - cycInd (kpos s₁ ε₁) p₂ (kpos s ε) := by
  have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs₁
  have hs₂I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs : s₁ ≠ 1 := ne_of_lt hs₁.2
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂ hρ.continuous.continuousOn hs₁I hs₂I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := (1 : ℝ)) h1
  have htr₁ : cross (deriv ρ s₁) w₁ ≠ 0 := fun h => by
    rw [h, mul_zero] at hside₁; exact lt_irrefl 0 hside₁
  have hsd₁ : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 0 → 0 < ε₁ * (u - 0) * cross (deriv ρ s₁) w₁ := by
    intro u hu hne
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
    rw [sub_zero, mul_comm ε₁ u, mul_assoc]
    exact mul_pos hu0 hside₁
  have hℓ₁once : ∀ u ∈ Icc (0 : ℝ) 1, ℓ₁ u = ρ s₁ → u = 0 := fun u hu h => hm₁ u hu s₁ hs₁I h
  have hℓ₂miss : ∀ u ∈ Icc (0 : ℝ) 1, ℓ₂ u ≠ ρ s₁ := fun u hu h => by
    have e := hm₂ u hu s₁ hs₁I h
    rw [e, h2] at h
    exact hs (hinj hs₂I hs₁I h).symm
  obtain ⟨θa, hθa, Ra, hRa, hloca⟩ := exists_hloc_junction
    (γ := hatCurve ℓ₁ ℓ₂ ρ s₁ 1) (σ := 1) hℓ₁ hℓ₂ h1 hℓ₁once hℓ₂miss hd₁ htr₁ hsd₁ hε₁
    (fun t ht => by
      obtain ⟨u, hu, he | he | he⟩ :=
        hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := s₁) (s₂ := (1 : ℝ)) ht
      · exact Or.inr (Or.inl ⟨u, hu, he⟩)
      · exact Or.inr (Or.inr ⟨u, hu, he⟩)
      · refine Or.inl ⟨_, subarc_param_mem hs₂I hs₁I hu, ?_, he⟩
        have e : 1 * (1 + u * (s₁ - 1) - s₁) = (1 - u) * (1 - s₁) := by ring
        rw [e]
        exact mul_nonneg (by linarith [hu.2]) (by linarith [hs₁.2]))
  have hu₀x : ∀ x : ℝ, x = 1 + (x - 1) / (s₁ - 1) * (s₁ - 1) := fun x => by
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hs)]; ring
  obtain ⟨W, hW⟩ := exists_side_values_one hγ hcl hρ hinj hreg hs₁.1 hs₁.2
    (fun c d hc hd ha => exists_hat_stretch hℓ₁ hℓ₂ hρ.continuous.continuousOn hinj hs₁I hs₂I
      h1 h2 hm₁ hm₂ hc hd.le ha (fun h => absurd h.2 (not_le.2 hd)))
    hε₁ hθa hRa hloca
    (fun x hx h hh hn => hat_piece_jump hℓ₁ hℓ₂ hρ hinj hreg hs₁I hs₂I hs h1 hz h2 hm₁ hm₂
      ⟨div_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hs₁.2]),
        (div_lt_one_of_neg (by linarith [hs₁.2])).2 (by linarith [hx.1])⟩ (hu₀x x) hh hn)
  refine ⟨W, fun s hs' hsa ε hε => ?_⟩
  obtain ⟨h₀, hh₀, H⟩ := hW s hs' hsa ε hε
  refine ⟨h₀, hh₀, fun h hh => ?_⟩
  rw [H h hh, if_neg (not_lt.2 hs₁.2.le)]
  have := cycInd_corner_y_arrive hs₁ hs' hsa hε hε₁ hp₂
  linarith

/-! ### Both ends at corners -/

/-- **Side values with no junction.** If near every stretch `ρ[c, d]` with `0 < c ≤ d < 1` the
closed curve has only points of the arc, and the index jumps by `J` from right to left across
every point of `ρ(0, 1)` whose short normal segment meets `γ` only at its centre, then up to one
value `W h` for each normal distance the index at `ρ s + ε h i ρ'(s)` is `J` on the left and `0`
on the right, at every interior `s`. -/
theorem exists_side_values_free {γ ρ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0)
    (hstretch : ∀ c d : ℝ, 0 < c → d < 1 → ∃ R > 0,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc c d, ‖γ t - ρ s‖ < R → ∃ s' ∈ Icc (0 : ℝ) 1, γ t = ρ s')
    {J : ℤ} (hjump : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ h : ℝ, 0 < h → (∀ u ∈ Icc (-h) h, ∀ t ∈ Icc (0 : ℝ) 1,
        γ t = ρ x + (u : ℂ) * I * deriv ρ x → u = 0) →
      ind γ (ρ x + (h : ℂ) * I * deriv ρ x) - ind γ (ρ x + ((-h : ℝ) : ℂ) * I * deriv ρ x) = J) :
    ∃ W : ℝ → ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0,
      ∀ h ∈ Ioc 0 h₀, ind γ (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
        W h + if 0 < ε then J else 0 := by
  have hx : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hxI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  obtain ⟨R, hR, hloc⟩ := hstretch (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨hT, hhT, htube⟩ := exists_tube hρ hinj hreg
  have hM : 0 < ‖deriv ρ (1 / 2)‖ + 1 := by positivity
  have hc0 : 0 < R / (2 * (‖deriv ρ (1 / 2)‖ + 1)) := by positivity
  have hclean : ∀ h ∈ Ioc 0 (min hT (R / (2 * (‖deriv ρ (1 / 2)‖ + 1)))),
      ∀ u ∈ Icc (-h) h, ∀ t ∈ Icc (0 : ℝ) 1,
        γ t = ρ (1 / 2) + (u : ℂ) * I * deriv ρ (1 / 2) → u = 0 := by
    intro h hh u hu t ht he
    have hu' : |u| ≤ min hT (R / (2 * (‖deriv ρ (1 / 2)‖ + 1))) := (abs_le.2 hu).trans hh.2
    have hu1 : |u| ≤ R / (2 * (‖deriv ρ (1 / 2)‖ + 1)) := hu'.trans (min_le_right _ _)
    have hn : ‖γ t - ρ (1 / 2)‖ < R := by
      rw [he, add_sub_cancel_left]
      have e1 : ‖(u : ℂ) * I * deriv ρ (1 / 2)‖ = |u| * ‖deriv ρ (1 / 2)‖ := by
        simp
      have e2 : R / (2 * (‖deriv ρ (1 / 2)‖ + 1)) * (‖deriv ρ (1 / 2)‖ + 1) = R / 2 := by
        field_simp
      rw [e1]
      calc |u| * ‖deriv ρ (1 / 2)‖
          ≤ R / (2 * (‖deriv ρ (1 / 2)‖ + 1)) * (‖deriv ρ (1 / 2)‖ + 1) :=
            mul_le_mul hu1 (by linarith) (norm_nonneg _) hc0.le
        _ = R / 2 := e2
        _ < R := by linarith
    obtain ⟨s', hs', hγs⟩ := hloc t ht (1 / 2) ⟨le_rfl, le_rfl⟩ hn
    exact (htube (1 / 2) hxI s' hs' u (hu'.trans (min_le_left _ _))
      (by rw [← he, hγs])).1
  have hlink : ∀ x : ℝ, 0 < x → x < 1 → ∃ h₀ > 0, ∀ u : ℝ, 0 < |u| → |u| ≤ h₀ →
      sideIdx γ ρ x u = sideIdx γ ρ (1 / 2) u := by
    intro x hx0 hx1
    have h0 : 0 < min x (1 / 2) := lt_min hx0 (by norm_num)
    have h1 : max x (1 / 2) < 1 := max_lt hx1 (by norm_num)
    obtain ⟨R', hR', hloc'⟩ := hstretch _ _ h0 h1
    exact exists_side_link hγ hcl hρ hinj hreg h0.le h1.le hR' hloc'
  refine ⟨fun h => sideIdx γ ρ (1 / 2) (-h), fun s hs ε hε => ?_⟩
  obtain ⟨h₁, hh₁, hL⟩ := hlink s hs.1 hs.2
  have hc : 0 < min hT (R / (2 * (‖deriv ρ (1 / 2)‖ + 1))) := lt_min hhT hc0
  refine ⟨min h₁ (min hT (R / (2 * (‖deriv ρ (1 / 2)‖ + 1)))), lt_min hh₁ hc, fun h hh => ?_⟩
  have hhc : h ∈ Ioc 0 (min hT (R / (2 * (‖deriv ρ (1 / 2)‖ + 1)))) :=
    ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
  have habs : |ε * h| = h := by rw [abs_mul, hε, one_mul, abs_of_pos hh.1]
  change sideIdx γ ρ s (ε * h) = _
  rw [hL (ε * h) (by rw [habs]; exact hh.1) (by rw [habs]; exact hh.2.trans (min_le_left _ _))]
  rcases (abs_eq zero_le_one).1 hε with rfl | rfl
  · rw [one_mul, if_pos one_pos]
    have := hjump (1 / 2) hx h hh.1 (hclean h hhc)
    change sideIdx γ ρ (1 / 2) h - sideIdx γ ρ (1 / 2) (-h) = J at this
    linarith
  · rw [neg_one_mul, if_neg (by norm_num)]
    ring

/-- The cyclic indicator with the two ends in the two corner gaps. -/
theorem cycInd_corners {p₁ p₂ s ε : ℝ} (hp₁ : p₁ ∈ Ioo (1 : ℝ) 2) (hp₂ : p₂ ∈ Ioo (3 : ℝ) 4)
    (hs : s ∈ Ioo (0 : ℝ) 1) (hε : |ε| = 1) :
    cycInd p₁ p₂ (kpos s ε) = (if 0 < ε then 0 else 1) ∧
      cycInd p₂ p₁ (kpos s ε) = (if 0 < ε then 1 else 0) := by
  obtain ⟨h10, h11⟩ := hp₁
  obtain ⟨h20, h21⟩ := hp₂
  obtain ⟨h0, h1⟩ := hs
  rw [cycInd_of_lt (show p₁ < p₂ by linarith), cycInd_of_gt (show p₁ < p₂ by linarith)]
  rcases (abs_eq zero_le_one).1 hε with rfl | rfl
  · rw [kpos_one, if_neg (by linarith : ¬ p₁ < s), if_pos one_pos, if_pos one_pos,
      if_neg (by linarith : ¬ p₂ < s), if_pos (by linarith : s < p₁)]
    exact ⟨rfl, rfl⟩
  · rw [kpos_neg_one, if_pos (by linarith : p₁ < 3 - s), if_pos (by linarith : 3 - s < p₂),
      if_neg (by norm_num : ¬ (0 : ℝ) < -1), if_neg (by norm_num : ¬ (0 : ℝ) < -1),
      if_neg (by linarith : ¬ p₂ < 3 - s), if_neg (by linarith : ¬ 3 - s < p₁)]
    exact ⟨rfl, rfl⟩

/-- Then `ind Â (ρ s + ε h i ρ'(s)) = W h - [kpos s ε ∈ (p₁, p₂)]` at every interior `s`, with `(p₁,
 p₂) = (p_y, p_x)` when `s₁ = 1` and `(p_x, p_y)` when `s₁ = 0`. -/
theorem hat_ind_sides_corners {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ p₁ p₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0)
    (hcase : (s₁ = 1 ∧ s₂ = 0 ∧ p₁ ∈ Ioo (1 : ℝ) 2 ∧ p₂ ∈ Ioo (3 : ℝ) 4) ∨
      (s₁ = 0 ∧ s₂ = 1 ∧ p₁ ∈ Ioo (3 : ℝ) 4 ∧ p₂ ∈ Ioo (1 : ℝ) 2))
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1) :
    ∃ W : ℝ → ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0,
      ∀ h ∈ Ioc 0 h₀, ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
        W h - cycInd p₁ p₂ (kpos s ε) := by
  have hI : ∀ a : ℝ, (a = 0 ∨ a = 1) → a ∈ Icc (0 : ℝ) 1 := fun a ha => by
    rcases ha with rfl | rfl
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hs₁' : s₁ = 0 ∨ s₁ = 1 := by
    rcases hcase with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  have hs₂' : s₂ = 0 ∨ s₂ = 1 := by
    rcases hcase with ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hs : s₁ ≠ s₂ := by
    rcases hcase with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2] <;> norm_num
  have hs₁I := hI s₁ hs₁'
  have hs₂I := hI s₂ hs₂'
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂ hρ.continuous.continuousOn hs₁I hs₂I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := s₂) h1
  have hout : ∀ c d : ℝ, 0 < c → d < 1 → ∀ a : ℝ, (a = 0 ∨ a = 1) → a ∉ Icc c d :=
    fun c d hc hd a ha hm => by
      rcases ha with rfl | rfl
      · exact absurd hm.1 (not_le.2 hc)
      · exact absurd hm.2 (not_le.2 hd)
  obtain ⟨W, hW⟩ := exists_side_values_free hγ hcl hρ hinj hreg
    (fun c d hc hd => exists_hat_stretch hℓ₁ hℓ₂ hρ.continuous.continuousOn hinj hs₁I hs₂I
      h1 h2 hm₁ hm₂ hc.le hd.le (hout c d hc hd s₁ hs₁') (hout c d hc hd s₂ hs₂'))
    (fun x hx h hh hn => hat_piece_jump hℓ₁ hℓ₂ hρ hinj hreg hs₁I hs₂I hs h1 hz h2 hm₁ hm₂
      (u₀ := (x - s₂) / (s₁ - s₂))
      (by
        rcases hcase with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2] <;>
          refine ⟨by norm_num; linarith [hx.1, hx.2], by norm_num; linarith [hx.1, hx.2]⟩)
      (by rw [div_mul_cancel₀ _ (sub_ne_zero.2 hs)]; ring) hh hn)
  rcases hcase with ⟨e1, e2, hp₁, hp₂⟩ | ⟨e1, e2, hp₁, hp₂⟩
  · refine ⟨fun h => W h + 1, fun s hs' ε hε => ?_⟩
    obtain ⟨h₀, hh₀, H⟩ := hW s hs' ε hε
    refine ⟨h₀, hh₀, fun h hh => ?_⟩
    rw [H h hh, (cycInd_corners hp₁ hp₂ hs' hε).1, e1, e2, if_pos (by norm_num : (0 : ℝ) < 1)]
    split_ifs <;> ring
  · refine ⟨W, fun s hs' ε hε => ?_⟩
    obtain ⟨h₀, hh₀, H⟩ := hW s hs' ε hε
    refine ⟨h₀, hh₀, fun h hh => ?_⟩
    rw [H h hh, (cycInd_corners hp₂ hp₁ hs' hε).2, e1, e2, if_neg (by norm_num : ¬ (1 : ℝ) < 0)]
    split_ifs <;> ring

/-! ### Every configuration -/

/-- The position of the end of a leg `ℓ` of `Â` on the arc `ρ` in the cyclic order of Definition
2.4: an interior end `ρ s`, which `ℓ` reaches at the parameter `t₀` with derivative `w`
transversally from the side `ε` (`κ = 1` for a leg leaving the arc, `κ = -1` for a leg arriving),
sits at `kpos s ε`; an end at the corner `y = ρ 1` at any point of the gap `(1, 2)`; an end at the
corner `x = ρ 0` at any point of the gap `(3, 4)`. -/
def EndPos (ρ ℓ : ℝ → ℂ) (t₀ κ s p : ℝ) : Prop :=
  (s ∈ Ioo (0 : ℝ) 1 ∧ ∃ w : ℂ, ∃ ε : ℝ, HasDerivAt ℓ w t₀ ∧ |ε| = 1 ∧
      0 < κ * ε * cross (deriv ρ s) w ∧ p = kpos s ε) ∨
    (s = 1 ∧ p ∈ Ioo (1 : ℝ) 2) ∨ (s = 0 ∧ p ∈ Ioo (3 : ℝ) 4)

theorem sh2_mem_gap {p : ℝ} (hp : p ∈ Ioo (3 : ℝ) 4) : sh2 p ∈ Ioo (1 : ℝ) 2 := by
  rw [sh2_of_ge (by linarith [hp.1])]
  exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

theorem gap_x_mem {p : ℝ} (hp : p ∈ Ioo (3 : ℝ) 4) : p ∈ Ico (0 : ℝ) 4 :=
  ⟨by linarith [hp.1], hp.2⟩

/-- Each end is an interior point reached transversally or a corner, with its position `p₁`, `p₂` in
 the cyclic order of Definition 2.4 (`EndPos`). Then there is one value `W h` for each normal
 distance `h` such that at every other interior point `ρ s` and on either side `ε`, for all small
 `h`, `ind Â (ρ s + ε h i ρ'(s)) = W h - [kpos s ε ∈ (p₁, p₂)]`. The sign `j = -1` is the same in
 all configurations. -/
theorem hat_ind_sides_all {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ p₁ p₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) (hs : s₁ ≠ s₂)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    (hP₁ : EndPos ρ ℓ₁ 0 1 s₁ p₁) (hP₂ : EndPos ρ ℓ₂ 1 (-1) s₂ p₂) :
    ∃ W : ℝ → ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₁ → s ≠ s₂ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0,
      ∀ h ∈ Ioc 0 h₀, ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
        W h - cycInd p₁ p₂ (kpos s ε) := by
  have hρ' := contDiff_revArc hρ
  have hinj' := injOn_revArc hinj
  have hreg' := reg_revArc hρ hreg
  have hm₁' := meet_revArc hm₁
  have hm₂' := meet_revArc hm₂
  rcases hP₁ with ⟨hs₁, w₁, ε₁, hd₁, hε₁, hside₁, rfl⟩ | ⟨rfl, hp₁⟩ | ⟨rfl, hp₁⟩ <;>
    rcases hP₂ with ⟨hs₂, w₂, ε₂, hd₂, hε₂, hside₂, rfl⟩ | ⟨rfl, hp₂⟩ | ⟨rfl, hp₂⟩
  · -- both ends interior
    rw [one_mul] at hside₁
    exact hat_ind_sides hℓ₁ hℓ₂ hρ hinj hreg hs₁ hs₂ hs h1 hz h2 hm₁ hm₂ hd₁ hd₂ hε₁ hε₂ hside₁
      (by linarith)
  · -- `ℓ₂` arrives at `y`
    rw [one_mul] at hside₁
    obtain ⟨W, hW⟩ := hat_ind_sides_corner_arrive hℓ₁ hℓ₂ hρ hinj hreg hs₁ h1 hz h2 hm₁ hm₂ hd₁
      hε₁ hside₁ hp₂
    exact ⟨W, fun s hs' ha _ ε hε => hW s hs' ha ε hε⟩
  · -- `ℓ₂` arrives at `x`: reflection
    rw [one_mul] at hside₁
    rw [hatCurve_revArc]
    refine sides_of_revArc hρ (kpos_mem hs₁ hε₁) (gap_x_mem hp₂) ?_
    rw [← kpos_revArc hs₁ hε₁, sub_zero]
    obtain ⟨W, hW⟩ := hat_ind_sides_corner_arrive (ε₁ := -ε₁) (p₂ := sh2 p₂) hℓ₁ hℓ₂ hρ' hinj'
      hreg' (one_sub_mem_Ioo hs₁) (by rw [h1, revArc_one_sub]) hz (by rw [h2]; simp [revArc])
      hm₁' hm₂' hd₁ (by rw [abs_neg, hε₁]) (by rw [cross_revArc hρ]; linarith) (sh2_mem_gap hp₂)
    exact ⟨W, fun s hs' ha _ ε hε => hW s hs' ha ε hε⟩
  · -- `ℓ₁` leaves `y`
    obtain ⟨W, hW⟩ := hat_ind_sides_corner hℓ₁ hℓ₂ hρ hinj hreg hs₂ h1 hz h2 hm₁ hm₂ hd₂ hε₂
      (by linarith) hp₁
    exact ⟨W, fun s hs' _ hb ε hε => hW s hs' hb ε hε⟩
  · exact absurd rfl hs
  · obtain ⟨W, hW⟩ := hat_ind_sides_corners hℓ₁ hℓ₂ hρ hinj hreg (Or.inl ⟨rfl, rfl, hp₁, hp₂⟩)
      h1 hz h2 hm₁ hm₂
    exact ⟨W, fun s hs' _ _ ε hε => hW s hs' ε hε⟩
  · -- `ℓ₁` leaves `x`: reflection
    rw [hatCurve_revArc]
    refine sides_of_revArc hρ (gap_x_mem hp₁) (kpos_mem hs₂ hε₂) ?_
    rw [← kpos_revArc hs₂ hε₂, sub_zero]
    obtain ⟨W, hW⟩ := hat_ind_sides_corner (ε₂ := -ε₂) (p₁ := sh2 p₁) hℓ₁ hℓ₂ hρ' hinj' hreg'
      (one_sub_mem_Ioo hs₂) (by rw [h1]; simp [revArc]) hz (by rw [h2, revArc_one_sub]) hm₁' hm₂'
      hd₂ (by rw [abs_neg, hε₂]) (by rw [cross_revArc hρ]; linarith) (sh2_mem_gap hp₁)
    exact ⟨W, fun s hs' _ hb ε hε => hW s hs' hb ε hε⟩
  · obtain ⟨W, hW⟩ := hat_ind_sides_corners hℓ₁ hℓ₂ hρ hinj hreg (Or.inr ⟨rfl, rfl, hp₁, hp₂⟩)
      h1 hz h2 hm₁ hm₂
    exact ⟨W, fun s hs' _ _ ε hε => hW s hs' ε hε⟩
  · exact absurd rfl hs

end

end CurveIndex
