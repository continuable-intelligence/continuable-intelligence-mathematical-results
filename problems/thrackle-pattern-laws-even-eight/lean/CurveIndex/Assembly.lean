import CurveIndex.Junction
import CurveIndex.Side
import CurveIndex.Join

/-!
The closed curve of the assembly is `hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ = join (join ℓ₁ ℓ₂) (subarc ρ s₂ s₁)`:
the leg `ℓ₁` from `P₁ = ρ s₁` to `z`, the leg `ℓ₂` from `z` to `P₂ = ρ s₂`, and the piece of the arc
`ρ` from `P₂` back to `P₁`.
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real

noncomputable section

/-- Two continuous arcs on compact intervals that never meet are at a positive distance. -/
theorem exists_sep_arcs {f g : ℝ → ℂ} {a b c d : ℝ} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc c d)) (h : ∀ t ∈ Icc a b, ∀ s ∈ Icc c d, f t ≠ g s) :
    ∃ R > 0, ∀ t ∈ Icc a b, ∀ s ∈ Icc c d, R ≤ ‖f t - g s‖ := by
  rcases (Icc a b ×ˢ Icc c d).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun t ht s hs => ?_⟩
    have hmem : (t, s) ∈ Icc a b ×ˢ Icc c d := mk_mem_prod ht hs
    rw [he] at hmem
    exact absurd hmem (notMem_empty _)
  · have hK : IsCompact (Icc a b ×ˢ Icc c d) := isCompact_Icc.prod isCompact_Icc
    have hc : ContinuousOn (fun p : ℝ × ℝ => ‖f p.1 - g p.2‖) (Icc a b ×ˢ Icc c d) :=
      ((hf.comp continuousOn_fst fun p hp => hp.1).sub
        (hg.comp continuousOn_snd fun p hp => hp.2)).norm
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hc
    refine ⟨‖f p.1 - g p.2‖, norm_pos_iff.2 (sub_ne_zero.2 (h _ hp.1 _ hp.2)),
      fun t ht s hs => ?_⟩
    exact isMinOn_iff.1 hmin (t, s) (mk_mem_prod ht hs)

/-- The closed curve of the assembly: two legs and the piece of the arc between their ends. -/
def hatCurve (ℓ₁ ℓ₂ ρ : ℝ → ℂ) (s₁ s₂ : ℝ) : ℝ → ℂ := join (join ℓ₁ ℓ₂) (subarc ρ s₂ s₁)

section hat

variable {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ : ℝ}

theorem continuousOn_hatCurve (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1))
    (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1)) (hρ : ContinuousOn ρ (Icc 0 1))
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (hz : ℓ₁ 1 = ℓ₂ 0)
    (h2 : ℓ₂ 1 = ρ s₂) : ContinuousOn (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (Icc 0 1) :=
  continuousOn_join (continuousOn_join hℓ₁ hℓ₂ hz) (continuousOn_subarc hρ hs₂ hs₁)
    (by rw [join_one, subarc_zero, h2])

theorem hatCurve_closed (h1 : ℓ₁ 0 = ρ s₁) :
    hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ 0 = hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ 1 :=
  join_closed.2 (by rw [join_zero, subarc_one, h1])

theorem hatCurve_cases {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ℓ₁ u ∨ hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ℓ₂ u ∨
      hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ρ (s₂ + u * (s₁ - s₂)) := by
  rcases join_cases (f := join ℓ₁ ℓ₂) (g := subarc ρ s₂ s₁) ht with ⟨-, hm, he⟩ | ⟨-, hm, he⟩
  · rcases join_cases (f := ℓ₁) (g := ℓ₂) hm with ⟨-, hm', he'⟩ | ⟨-, hm', he'⟩
    · exact ⟨_, hm', Or.inl (he.trans he')⟩
    · exact ⟨_, hm', Or.inr (Or.inl (he.trans he'))⟩
  · exact ⟨_, hm, Or.inr (Or.inr he)⟩

end hat

/-- **Local contract at a leg end, from the leg.** Near `P = ρ s_P` a closed curve made of points of
the arc on the side `σ` of `s_P`, of a leg `α` that reaches `P` only at `t₀` with derivative `w`
there, transverse, from the side `ε`, and of an arc `β` that misses `P`, has only arc points on the
side `σ` and points of the closed cone `θ‖z - P‖ ≤ ε cross ρ'(s_P) (z - P)`: the hypothesis `hloc`
of `exists_junction`. -/
theorem exists_hloc_junction {γ ρ α β : ℝ → ℂ} {sP t₀ σ ε : ℝ} {w : ℂ}
    (hα : ContinuousOn α (Icc 0 1)) (hβ : ContinuousOn β (Icc 0 1))
    (hαP : α t₀ = ρ sP) (hαonce : ∀ u ∈ Icc (0 : ℝ) 1, α u = ρ sP → u = t₀)
    (hβP : ∀ u ∈ Icc (0 : ℝ) 1, β u ≠ ρ sP) (hd : HasDerivAt α w t₀)
    (htr : cross (deriv ρ sP) w ≠ 0)
    (hside : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ t₀ → 0 < ε * (u - t₀) * cross (deriv ρ sP) w)
    (hε : |ε| = 1)
    (hdec : ∀ t ∈ Icc (0 : ℝ) 1, (∃ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (s - sP) ∧ γ t = ρ s) ∨
      (∃ u ∈ Icc (0 : ℝ) 1, γ t = α u) ∨ (∃ u ∈ Icc (0 : ℝ) 1, γ t = β u)) :
    ∃ θ > 0, ∃ R > 0, ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - ρ sP‖ < R →
      (∃ s ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (s - sP) ∧ γ t = ρ s) ∨
        θ * ‖γ t - ρ sP‖ ≤ ε * cross (deriv ρ sP) (γ t - ρ sP) := by
  obtain ⟨θ, hθ, η, hη, harr⟩ := exists_arrival (v := deriv ρ sP) hd htr
  obtain ⟨m, hm, hfar⟩ := exists_far hα (t₀ := t₀) hη
    (fun t ht h => hαonce t ht (h.trans hαP))
  obtain ⟨mβ, hmβ, hβfar⟩ := exists_sep_arcs hβ
    (continuousOn_const : ContinuousOn (fun _ : ℝ => ρ sP) (Icc 0 0))
    (fun t ht _ _ => hβP t ht)
  refine ⟨θ, hθ, min m mβ, lt_min hm hmβ, fun t ht hR => ?_⟩
  rcases hdec t ht with hp | ⟨u, hu, hγu⟩ | ⟨u, hu, hγu⟩
  · exact Or.inl hp
  · right
    rw [hγu] at hR ⊢
    rcases eq_or_ne u t₀ with rfl | hne
    · rw [hαP, sub_self, norm_zero, mul_zero, cross_zero_right, mul_zero]
    · have hlt : |u - t₀| < η := by
        by_contra hge
        have := hfar u hu (not_lt.1 hge)
        rw [hαP] at this
        linarith [min_le_left m mβ]
      obtain ⟨hcone, hsign⟩ := harr u (abs_pos.2 (sub_ne_zero.2 hne)) hlt
      rw [hαP] at hcone hsign
      have hs := hside u hu hne
      set c := cross (deriv ρ sP) (α u - ρ sP)
      set k := (u - t₀) * cross (deriv ρ sP) w
      have hεc : 0 < ε * c := by
        have h1 : 0 < (ε * k) * (k * c) := mul_pos (by rw [← mul_assoc]; exact hs) hsign
        have h2 : (ε * k) * (k * c) = (ε * c) * (k * k) := by ring
        rw [h2] at h1
        exact pos_of_mul_pos_left h1 (mul_self_nonneg k)
      have habs : |c| = ε * c := by
        rw [← abs_of_pos hεc, abs_mul, hε, one_mul]
      rw [← habs]
      exact hcone
  · exfalso
    have := hβfar u hu 0 ⟨le_rfl, le_rfl⟩
    rw [← hγu] at this
    linarith [min_le_right m mβ]

/-- Near a stretch `ρ[c, d]` that contains neither leg end, the closed curve of the assembly has
only points of the arc (the legs meet the arc only at their ends; compactness). -/
theorem exists_hat_stretch {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρc : ContinuousOn ρ (Icc 0 1)) (hinj : InjOn ρ (Icc 0 1))
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1)
    (h1 : ℓ₁ 0 = ρ s₁) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1) (h1cd : s₁ ∉ Icc c d) (h2cd : s₂ ∉ Icc c d) :
    ∃ R > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc c d, ‖hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t - ρ s‖ < R →
      ∃ s' ∈ Icc (0 : ℝ) 1, hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ρ s' := by
  have hsub : Icc c d ⊆ Icc 0 1 := Icc_subset_Icc hc hd
  obtain ⟨R₁, hR₁, hf₁⟩ := exists_sep_arcs hℓ₁ (hρc.mono hsub) (fun t ht s hs h => by
    have ht0 := hm₁ t ht s (hsub hs) h
    rw [ht0] at h
    exact h1cd (by rw [hinj hs₁ (hsub hs) (h1.symm.trans h)]; exact hs))
  obtain ⟨R₂, hR₂, hf₂⟩ := exists_sep_arcs hℓ₂ (hρc.mono hsub) (fun t ht s hs h => by
    have ht1 := hm₂ t ht s (hsub hs) h
    rw [ht1] at h
    exact h2cd (by rw [hinj hs₂ (hsub hs) (h2.symm.trans h)]; exact hs))
  refine ⟨min R₁ R₂, lt_min hR₁ hR₂, fun t ht s hs hR => ?_⟩
  obtain ⟨u, hu, he | he | he⟩ :=
    hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := s₁) (s₂ := s₂) ht
  · exfalso; rw [he] at hR; linarith [hf₁ u hu s hs, min_le_left R₁ R₂]
  · exfalso; rw [he] at hR; linarith [hf₂ u hu s hs, min_le_right R₁ R₂]
  · exact ⟨_, subarc_param_mem hs₂ hs₁ hu, he⟩

/-- The cross product of a real multiple of `v` with `i v`. -/
theorem cross_ofReal_mul_I_mul (c : ℝ) (v : ℂ) :
    cross (2 * ((c : ℂ) * v)) (I * v) = 2 * c * ‖v‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [cross, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat]
  ring

/-- **The jump across the piece.** At an interior point `x` of the piece whose normal segment of
half-length `h` meets the closed curve only at its centre, the index on the left of the arc
minus the index on the right is `+1` if the piece runs along `ρ` backwards (`s₂ < s₁`)
and `-1` otherwise. -/
theorem hat_piece_jump {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0)
    (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Icc (0 : ℝ) 1) (hs : s₁ ≠ s₂)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    {u₀ x : ℝ} (hu₀ : u₀ ∈ Ioo (0 : ℝ) 1) (hx : x = s₂ + u₀ * (s₁ - s₂)) {h : ℝ} (hh : 0 < h)
    (hnorm : ∀ u ∈ Icc (-h) h, ∀ t ∈ Icc (0 : ℝ) 1,
      hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ρ x + (u : ℂ) * I * deriv ρ x → u = 0) :
    ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (ρ x + (h : ℂ) * I * deriv ρ x) -
        ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (ρ x + ((-h : ℝ) : ℂ) * I * deriv ρ x) =
      if s₂ < s₁ then 1 else -1 := by
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂ hρ.continuous.continuousOn hs₁ hs₂ hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := s₂) h1
  have hxI : x ∈ Icc (0 : ℝ) 1 := hx ▸ subarc_param_mem hs₂ hs₁ (Ioo_subset_Icc_self hu₀)
  have hx1 : x ≠ s₁ := by
    intro hxe
    have e : (1 - u₀) * (s₂ - s₁) = 0 := by rw [hx] at hxe; linarith
    rcases mul_eq_zero.1 e with e | e
    · linarith [hu₀.2]
    · exact hs (by linarith)
  have hx2 : x ≠ s₂ := by
    intro hxe
    have e : u₀ * (s₁ - s₂) = 0 := by rw [hx] at hxe; linarith
    rcases mul_eq_zero.1 e with e | e
    · linarith [hu₀.1]
    · exact hs (by linarith)
  set t₀ : ℝ := (u₀ + 1) / 2 with ht₀def
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
  have h2t : 2 * t₀ - 1 = u₀ := by rw [ht₀def]; ring
  have hmeet : hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t₀ = ρ x := by
    unfold hatCurve
    rw [join_of_gt (by linarith [hu₀.1] : (1 : ℝ) / 2 < t₀), h2t, subarc, hx]
  have honce : ∀ u ∈ Icc (-h) h, ∀ t ∈ Icc (0 : ℝ) 1,
      hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ρ x + (u : ℂ) * I * deriv ρ x → u = 0 ∧ t = t₀ := by
    intro u hu t ht heq
    have hu0 := hnorm u hu t ht heq
    refine ⟨hu0, ?_⟩
    rw [hu0, ofReal_zero, zero_mul, zero_mul, add_zero] at heq
    rcases join_cases (f := join ℓ₁ ℓ₂) (g := subarc ρ s₂ s₁) ht with
      ⟨-, hm, he⟩ | ⟨ht1, hm, he⟩
    · exfalso
      have heq' : join ℓ₁ ℓ₂ (2 * t) = ρ x := he.symm.trans heq
      rcases join_cases (f := ℓ₁) (g := ℓ₂) hm with ⟨-, hm', he'⟩ | ⟨-, hm', he'⟩
      · have e : ℓ₁ (2 * (2 * t)) = ρ x := he'.symm.trans heq'
        have e0 := hm₁ _ hm' x hxI e
        rw [e0] at e
        exact hx1 (hinj hs₁ hxI (h1.symm.trans e)).symm
      · have e : ℓ₂ (2 * (2 * t) - 1) = ρ x := he'.symm.trans heq'
        have e1 := hm₂ _ hm' x hxI e
        rw [e1] at e
        exact hx2 (hinj hs₂ hxI (h2.symm.trans e)).symm
    · have e : ρ (s₂ + (2 * t - 1) * (s₁ - s₂)) = ρ x := he.symm.trans heq
      have e' := hinj (subarc_param_mem hs₂ hs₁ hm) hxI e
      rw [hx] at e'
      have e'' : (2 * t - 1 - u₀) * (s₁ - s₂) = 0 := by linarith
      rcases mul_eq_zero.1 e'' with e3 | e3
      · rw [ht₀def]; linarith
      · exact absurd (by linarith : s₁ = s₂) hs
  have hderiv : HasDerivAt (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂)
      (2 * (((s₁ - s₂ : ℝ) : ℂ) * deriv ρ x)) t₀ := by
    unfold hatCurve
    refine hasDerivAt_join_right (f := join ℓ₁ ℓ₂) (by linarith [hu₀.1]) ?_
    rw [h2t]
    refine hasDerivAt_subarc ?_
    rw [← hx]
    exact (hρ.differentiable one_ne_zero x).hasDerivAt
  have hpos : 0 < ‖deriv ρ x‖ ^ 2 := by
    have := norm_pos_iff.2 (hreg x hxI); positivity
  have htr : cross (2 * (((s₁ - s₂ : ℝ) : ℂ) * deriv ρ x)) (I * deriv ρ x) ≠ 0 := by
    rw [cross_ofReal_mul_I_mul]
    have : s₁ - s₂ ≠ 0 := sub_ne_zero.2 hs
    positivity
  rw [ind_normal_jump hγ hcl hh ht₀ hmeet honce hderiv htr, cross_ofReal_mul_I_mul]
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · rw [if_neg (not_lt.2 hlt.le), if_neg]
    rw [not_lt]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  · rw [if_pos hgt, if_pos]
    have : 0 < s₁ - s₂ := by linarith
    positivity

/-- The index of `γ` at the normal point `ρ x + u i ρ'(x)` (`u > 0`: left of the arc). -/
def sideIdx (γ ρ : ℝ → ℂ) (x u : ℝ) : ℤ := ind γ (ρ x + (u : ℂ) * I * deriv ρ x)

/-- Where the two sides agree at `x`, every side sign gives the same value. -/
theorem sideIdx_sign {γ ρ : ℝ → ℂ} {x h e e' : ℝ} (he : |e| = 1) (he' : |e'| = 1)
    (hsym : sideIdx γ ρ x h = sideIdx γ ρ x (-h)) :
    sideIdx γ ρ x (e * h) = sideIdx γ ρ x (e' * h) := by
  rcases (abs_eq zero_le_one).1 he with rfl | rfl <;>
    rcases (abs_eq zero_le_one).1 he' with rfl | rfl <;>
    simp only [one_mul, neg_one_mul, hsym]

/-- `exists_side_const` for two parameters in either order. -/
theorem exists_side_link {γ ρ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0) {x y R : ℝ} (hx : 0 ≤ min x y)
    (hy : max x y ≤ 1) (hR : 0 < R)
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (min x y) (max x y), ‖γ t - ρ s‖ < R →
      ∃ s' ∈ Icc (0 : ℝ) 1, γ t = ρ s') :
    ∃ h₀ > 0, ∀ u : ℝ, 0 < |u| → |u| ≤ h₀ → sideIdx γ ρ x u = sideIdx γ ρ y u := by
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy] at hx hloc
    rw [max_eq_right hxy] at hy hloc
    exact exists_side_const hγ hcl hρ hinj hreg hx hxy hy hR hloc
  · rw [min_eq_right hxy] at hx hloc
    rw [max_eq_left hxy] at hy hloc
    obtain ⟨h₀, hh₀, H⟩ := exists_side_const hγ hcl hρ hinj hreg hx hxy hy hR hloc
    exact ⟨h₀, hh₀, fun u hu hu' => (H u hu hu').symm⟩

/-- **Side values along the arc between two leg ends (general closed curve).** Let the closed
curve `γ` have, near every stretch of the arc `ρ` free of `a < b`, only points of the arc; near
`ρ a` only arc points with `s ≥ a` and the closed cone on the side `εa` (the leg arriving at
`ρ a`); near `ρ b` only arc points with `s ≤ b` and the cone on the side `εb`; and let the index
jump by `J` from right to left across every point of `ρ(a, b)` whose short normal segment meets
`γ` only at its centre. Then, up to one value `W h` for each normal distance `h`, the index at
`ρ s + ε h i ρ'(s)` is `J` on the effective side `+1` and `0` on `-1`, the effective side being
`-εa` before `a`, `-εb` after `b` and `ε` between. -/
theorem exists_side_values {γ ρ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hcl : γ 0 = γ 1)
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hstretch : ∀ c d : ℝ, 0 ≤ c → d ≤ 1 → a ∉ Icc c d → b ∉ Icc c d → ∃ R > 0,
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc c d, ‖γ t - ρ s‖ < R → ∃ s' ∈ Icc (0 : ℝ) 1, γ t = ρ s')
    {εa εb θa θb Ra Rb : ℝ} (hεa : |εa| = 1) (hεb : |εb| = 1) (hθa : 0 < θa) (hθb : 0 < θb)
    (hRa : 0 < Ra) (hRb : 0 < Rb)
    (hloca : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - ρ a‖ < Ra →
      (∃ s ∈ Icc (0 : ℝ) 1, 0 ≤ 1 * (s - a) ∧ γ t = ρ s) ∨
        θa * ‖γ t - ρ a‖ ≤ εa * cross (deriv ρ a) (γ t - ρ a))
    (hlocb : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t - ρ b‖ < Rb →
      (∃ s ∈ Icc (0 : ℝ) 1, 0 ≤ -1 * (s - b) ∧ γ t = ρ s) ∨
        θb * ‖γ t - ρ b‖ ≤ εb * cross (deriv ρ b) (γ t - ρ b))
    {J : ℤ} (hjump : ∀ x ∈ Ioo a b, ∀ h : ℝ, 0 < h → (∀ u ∈ Icc (-h) h, ∀ t ∈ Icc (0 : ℝ) 1,
        γ t = ρ x + (u : ℂ) * I * deriv ρ x → u = 0) →
      ind γ (ρ x + (h : ℂ) * I * deriv ρ x) - ind γ (ρ x + ((-h : ℝ) : ℂ) * I * deriv ρ x) = J) :
    ∃ W : ℝ → ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ a → s ≠ b → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0,
      ∀ h ∈ Ioc 0 h₀, ind γ (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
        W h + if 0 < (if s < a then -εa else if b < s then -εb else ε) then J else 0 := by
  obtain ⟨δa, hδa, hja⟩ :=
    exists_junction hγ hcl hρ hinj hreg ⟨ha, hab.trans hb⟩ hεa abs_one hθa hRa hloca
  obtain ⟨δb, hδb, hjb⟩ :=
    exists_junction hγ hcl hρ hinj hreg ⟨ha.trans hab, hb⟩ hεb (by norm_num) hθb hRb hlocb
  set δ := min (min (δa / 2) (δb / 2)) (min (a / 2) (min ((1 - b) / 2) ((b - a) / 3)))
    with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith))
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hδ1 : δ ≤ δa / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ δb / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ4 : δ ≤ (1 - b) / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ5 : δ ≤ (b - a) / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hA₀, hhA₀, hA⟩ := hja δ ⟨hδ, by linarith⟩
  obtain ⟨hB₀, hhB₀, hB⟩ := hjb δ ⟨hδ, by linarith⟩
  obtain ⟨Rm, hRm, hlocm⟩ := hstretch (a + δ) (b - δ) (by linarith) (by linarith)
    (fun h => by linarith [h.1]) (fun h => by linarith [h.2])
  obtain ⟨hM₀, hhM₀, hM⟩ :=
    exists_side_const hγ hcl hρ hinj hreg (by linarith) (by linarith) (by linarith) hRm hlocm
  have hlink : ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 → a ∉ Icc (min x y) (max x y) →
      b ∉ Icc (min x y) (max x y) →
      ∃ h₀ > 0, ∀ u : ℝ, 0 < |u| → |u| ≤ h₀ → sideIdx γ ρ x u = sideIdx γ ρ y u := by
    intro x y hx0 hx1 hy0 hy1 hax hbx
    have h0 : 0 ≤ min x y := le_min hx0.le hy0.le
    have h1 : max x y ≤ 1 := max_le hx1.le hy1.le
    obtain ⟨R, hR, hloc⟩ := hstretch _ _ h0 h1 hax hbx
    exact exists_side_link hγ hcl hρ hinj hreg h0 h1 hR hloc
  have hJ : ∀ h ∈ Ioc 0 hA₀, sideIdx γ ρ (a + δ) h - sideIdx γ ρ (a + δ) (-h) = J := by
    intro h hh
    have h3 := (hA h hh).2.2
    rw [one_mul] at h3
    exact hjump (a + δ) ⟨by linarith, by linarith⟩ h hh.1 h3
  have hval : ∀ h ∈ Ioc 0 hA₀, ∀ e : ℝ, |e| = 1 → sideIdx γ ρ (a + δ) (e * h) =
      sideIdx γ ρ (a + δ) (-h) + if 0 < e then J else 0 := by
    intro h hh e he
    rcases (abs_eq zero_le_one).1 he with rfl | rfl
    · rw [one_mul, if_pos one_pos]; linarith [hJ h hh]
    · rw [neg_one_mul, if_neg (by norm_num)]; ring
  have hεa' : |-εa| = 1 := by rw [abs_neg, hεa]
  have hεb' : |-εb| = 1 := by rw [abs_neg, hεb]
  have habs : ∀ e h : ℝ, |e| = 1 → 0 < h → |e * h| = h := fun e h he hh => by
    rw [abs_mul, he, one_mul, abs_of_pos hh]
  refine ⟨fun h => sideIdx γ ρ (a + δ) (-h), fun s hs hsa hsb ε hε => ?_⟩
  rcases lt_or_gt_of_ne hsa with hsa' | hsa'
  · -- before `a`
    obtain ⟨h₁, hh₁, hL⟩ := hlink s (a - δ) hs.1 hs.2 (by linarith) (by linarith)
      (fun h => absurd h.2 (not_le.2 (max_lt hsa' (by linarith))))
      (fun h => absurd h.2 (not_le.2 (max_lt (hsa'.trans hab) (by linarith))))
    refine ⟨min h₁ hA₀, lt_min hh₁ hhA₀, fun h hh => ?_⟩
    have hhA : h ∈ Ioc 0 hA₀ := ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
    obtain ⟨h1A, h2A, -⟩ := hA h hhA
    rw [one_mul] at h1A
    change sideIdx γ ρ s (ε * h) = _
    rw [if_pos hsa']
    calc sideIdx γ ρ s (ε * h) = sideIdx γ ρ (a - δ) (ε * h) :=
          hL _ (by rw [habs ε h hε hh.1]; exact hh.1)
            (by rw [habs ε h hε hh.1]; exact hh.2.trans (min_le_left _ _))
      _ = sideIdx γ ρ (a - δ) (-εa * h) := sideIdx_sign (x := a - δ) (h := h) hε hεa' h1A
      _ = sideIdx γ ρ (a + δ) (-εa * h) := h2A
      _ = _ := hval h hhA (-εa) hεa'
  · rcases lt_or_gt_of_ne hsb with hsb' | hsb'
    · -- between `a` and `b`
      obtain ⟨h₁, hh₁, hL⟩ := hlink s (a + δ) hs.1 hs.2 (by linarith) (by linarith)
        (fun h => absurd h.1 (not_le.2 (lt_min hsa' (by linarith))))
        (fun h => absurd h.2 (not_le.2 (max_lt hsb' (by linarith))))
      refine ⟨min h₁ hA₀, lt_min hh₁ hhA₀, fun h hh => ?_⟩
      have hhA : h ∈ Ioc 0 hA₀ := ⟨hh.1, hh.2.trans (min_le_right _ _)⟩
      change sideIdx γ ρ s (ε * h) = _
      rw [if_neg (not_lt.2 hsa'.le), if_neg (not_lt.2 hsb'.le)]
      calc sideIdx γ ρ s (ε * h) = sideIdx γ ρ (a + δ) (ε * h) :=
            hL _ (by rw [habs ε h hε hh.1]; exact hh.1)
              (by rw [habs ε h hε hh.1]; exact hh.2.trans (min_le_left _ _))
        _ = _ := hval h hhA ε hε
    · -- after `b`
      obtain ⟨h₁, hh₁, hL⟩ := hlink s (b + δ) hs.1 hs.2 (by linarith) (by linarith)
        (fun h => absurd h.1 (not_le.2 (lt_min (hab.trans hsb') (by linarith))))
        (fun h => absurd h.1 (not_le.2 (lt_min hsb' (by linarith))))
      refine ⟨min h₁ (min hA₀ (min hB₀ hM₀)),
        lt_min hh₁ (lt_min hhA₀ (lt_min hhB₀ hhM₀)), fun h hh => ?_⟩
      have hh' : h ≤ min hA₀ (min hB₀ hM₀) := hh.2.trans (min_le_right _ _)
      have hhA : h ∈ Ioc 0 hA₀ := ⟨hh.1, hh'.trans (min_le_left _ _)⟩
      have hhB : h ∈ Ioc 0 hB₀ :=
        ⟨hh.1, hh'.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
      have hhM : h ≤ hM₀ := hh'.trans ((min_le_right _ _).trans (min_le_right _ _))
      obtain ⟨h1B, h2B, -⟩ := hB h hhB
      rw [neg_one_mul, sub_neg_eq_add] at h1B
      change sideIdx γ ρ s (ε * h) = _
      rw [if_neg (not_lt.2 (hab.trans hsb').le), if_pos hsb']
      calc sideIdx γ ρ s (ε * h) = sideIdx γ ρ (b + δ) (ε * h) :=
            hL _ (by rw [habs ε h hε hh.1]; exact hh.1)
              (by rw [habs ε h hε hh.1]; exact hh.2.trans (min_le_left _ _))
        _ = sideIdx γ ρ (b + δ) (-εb * h) := sideIdx_sign (x := b + δ) (h := h) hε hεb' h1B
        _ = sideIdx γ ρ (b - δ) (-εb * h) := h2B.symm
        _ = sideIdx γ ρ (a + δ) (-εb * h) :=
            (hM _ (by rw [habs _ h hεb' hh.1]; exact hh.1)
              (by rw [habs _ h hεb' hh.1]; exact hhM)).symm
        _ = _ := hval h hhA (-εb) hεb'

/-- Position of a normal point in the cyclic order of Definition 2.4 (Filkovic): the left side
(`ε > 0`) at `s`, the right side at `3 - s` (so, for `s ∈ (0, 1)`, the left side fills `(0, 1)`
in the order of `ρ`, the right side fills `(2, 3)` in the opposite order; the corners `y` and `x`
are the gaps `[1, 2]` and `[3, 4)`). -/
def kpos (s ε : ℝ) : ℝ := if 0 < ε then s else 3 - s

theorem kpos_one (s : ℝ) : kpos s 1 = s := if_pos one_pos

theorem kpos_neg_one (s : ℝ) : kpos s (-1) = 3 - s := if_neg (by norm_num)

/-- `[x ∈ (p, q)]` for the cyclic order of `[0, 4)` read as a circle: the open arc from `p` to `q`
in increasing direction. -/
def cycInd (p q x : ℝ) : ℤ :=
  if p < q then (if p < x then (if x < q then 1 else 0) else 0)
  else (if p < x then 1 else if x < q then 1 else 0)

theorem cycInd_of_lt {p q : ℝ} (h : p < q) (x : ℝ) :
    cycInd p q x = if p < x then (if x < q then 1 else 0) else 0 := if_pos h

theorem cycInd_of_gt {p q : ℝ} (h : q < p) (x : ℝ) :
    cycInd p q x = if p < x then 1 else if x < q then 1 else 0 := if_neg (not_lt.2 h.le)

/-- The effective side of the general side-values lemma read in the cyclic order (first case,
`s₁ < s₂`). A fixed finite case analysis over the order type of `s, s₁, s₂` and the three signs. -/
theorem cycInd_side_lt {s₁ s₂ s ε ε₁ ε₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (hs₂ : s₂ ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) (hlt : s₁ < s₂) (hsa : s ≠ s₁)
    (hsb : s ≠ s₂) (hε : |ε| = 1) (hε₁ : |ε₁| = 1) (hε₂ : |ε₂| = 1) :
    (if 0 < (if s < s₁ then -ε₁ else if s₂ < s then -ε₂ else ε) then (-1 : ℤ) else 0) =
      cycInd (kpos s₁ ε₁) (kpos s₂ ε₂) (3 - (s₁ + s₂) / 2) -
        cycInd (kpos s₁ ε₁) (kpos s₂ ε₂) (kpos s ε) := by
  obtain ⟨h10, h11⟩ := hs₁
  obtain ⟨h20, h21⟩ := hs₂
  obtain ⟨h0, h1⟩ := hs
  have hn : ¬ (0 : ℝ) < -1 := by norm_num
  rcases (abs_eq zero_le_one).1 hε₁ with rfl | rfl <;>
    rcases (abs_eq zero_le_one).1 hε₂ with rfl | rfl <;>
    simp only [kpos_one, kpos_neg_one]
  · simp only [cycInd_of_lt (show s₁ < s₂ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsa with ha | ha <;>
      rcases lt_or_gt_of_ne hsb with hb | hb <;>
      simp only [ha, hb, not_lt.2 ha.le, not_lt.2 hb.le, if_true, if_false] <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      split_ifs <;>
      first | (norm_num; done) | (exfalso; linarith)
  · simp only [cycInd_of_lt (show s₁ < 3 - s₂ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsa with ha | ha <;>
      rcases lt_or_gt_of_ne hsb with hb | hb <;>
      simp only [ha, hb, not_lt.2 ha.le, not_lt.2 hb.le, if_true, if_false] <;>
      (try simp only [neg_neg]) <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      split_ifs <;>
      first | (norm_num; done) | (exfalso; linarith)
  · simp only [cycInd_of_gt (show s₂ < 3 - s₁ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsa with ha | ha <;>
      rcases lt_or_gt_of_ne hsb with hb | hb <;>
      simp only [ha, hb, not_lt.2 ha.le, not_lt.2 hb.le, if_true, if_false] <;>
      (try simp only [neg_neg]) <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      split_ifs <;>
      first | (norm_num; done) | (exfalso; linarith)
  · simp only [cycInd_of_gt (show 3 - s₂ < 3 - s₁ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsa with ha | ha <;>
      rcases lt_or_gt_of_ne hsb with hb | hb <;>
      simp only [ha, hb, not_lt.2 ha.le, not_lt.2 hb.le, if_true, if_false] <;>
      (try simp only [neg_neg]) <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      split_ifs <;>
      first | (norm_num; done) | (exfalso; linarith)

/-- The same for `s₂ < s₁` (the piece runs along `ρ` backwards, jump `+1`). -/
theorem cycInd_side_gt {s₁ s₂ s ε ε₁ ε₂ : ℝ} (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1)
    (hs₂ : s₂ ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) (hgt : s₂ < s₁) (hsa : s ≠ s₁)
    (hsb : s ≠ s₂) (hε : |ε| = 1) (hε₁ : |ε₁| = 1) (hε₂ : |ε₂| = 1) :
    (if 0 < (if s < s₂ then -ε₂ else if s₁ < s then -ε₁ else ε) then (1 : ℤ) else 0) =
      cycInd (kpos s₁ ε₁) (kpos s₂ ε₂) (3 - (s₁ + s₂) / 2) -
        cycInd (kpos s₁ ε₁) (kpos s₂ ε₂) (kpos s ε) := by
  obtain ⟨h10, h11⟩ := hs₁
  obtain ⟨h20, h21⟩ := hs₂
  obtain ⟨h0, h1⟩ := hs
  have hn : ¬ (0 : ℝ) < -1 := by norm_num
  rcases (abs_eq zero_le_one).1 hε₁ with rfl | rfl <;>
    rcases (abs_eq zero_le_one).1 hε₂ with rfl | rfl <;>
    simp only [kpos_one, kpos_neg_one]
  · simp only [cycInd_of_gt (show s₂ < s₁ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsa with ha | ha <;>
      rcases lt_or_gt_of_ne hsb with hb | hb <;>
      simp only [ha, hb, not_lt.2 ha.le, not_lt.2 hb.le, if_true, if_false] <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      split_ifs <;>
      first | (norm_num; done) | (exfalso; linarith)
  · simp only [cycInd_of_lt (show s₁ < 3 - s₂ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsa with ha | ha <;>
      rcases lt_or_gt_of_ne hsb with hb | hb <;>
      simp only [ha, hb, not_lt.2 ha.le, not_lt.2 hb.le, if_true, if_false] <;>
      (try simp only [neg_neg]) <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      split_ifs <;>
      first | (norm_num; done) | (exfalso; linarith)
  · simp only [cycInd_of_gt (show s₂ < 3 - s₁ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsa with ha | ha <;>
      rcases lt_or_gt_of_ne hsb with hb | hb <;>
      simp only [ha, hb, not_lt.2 ha.le, not_lt.2 hb.le, if_true, if_false] <;>
      (try simp only [neg_neg]) <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      split_ifs <;>
      first | (norm_num; done) | (exfalso; linarith)
  · simp only [cycInd_of_lt (show 3 - s₁ < 3 - s₂ by linarith)]
    rcases (abs_eq zero_le_one).1 hε with rfl | rfl <;>
      simp only [kpos_one, kpos_neg_one] <;>
      rcases lt_or_gt_of_ne hsa with ha | ha <;>
      rcases lt_or_gt_of_ne hsb with hb | hb <;>
      simp only [ha, hb, not_lt.2 ha.le, not_lt.2 hb.le, if_true, if_false] <;>
      (try simp only [neg_neg]) <;>
      simp only [zero_lt_one, hn, if_true, if_false] <;>
      split_ifs <;>
      first | (norm_num; done) | (exfalso; linarith)

/-- The legs meet the arc only at their ends (C2), transversally , `ℓ₁` leaving `P₁` to the side `ε₁`
 and `ℓ₂` arriving at `P₂` from the side `ε₂`; the leg ends are interior points of the arc and
 distinct . Then there is one value `W h` for each normal distance `h` such that at every other
 interior point `ρ s` and on either side `ε`, for all small `h`, `ind Â (ρ s + ε h i ρ'(s)) = W h -
 [kpos s ε ∈ (kpos s₁ ε₁, kpos s₂ ε₂)]`, where `kpos` is the position in the cyclic order of
 Definition 2.4 (left side in the order of `ρ`, right side reversed). So the index jumps by `j = -1`
 on entering the stretch from `P₁` to `P₂`, whatever the orientation of the piece. -/
theorem hat_ind_sides {ℓ₁ ℓ₂ ρ : ℝ → ℂ} {s₁ s₂ : ℝ}
    (hℓ₁ : ContinuousOn ℓ₁ (Icc 0 1)) (hℓ₂ : ContinuousOn ℓ₂ (Icc 0 1))
    (hρ : ContDiff ℝ 1 ρ) (hinj : InjOn ρ (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, deriv ρ s ≠ 0)
    (hs₁ : s₁ ∈ Ioo (0 : ℝ) 1) (hs₂ : s₂ ∈ Ioo (0 : ℝ) 1) (hs : s₁ ≠ s₂)
    (h1 : ℓ₁ 0 = ρ s₁) (hz : ℓ₁ 1 = ℓ₂ 0) (h2 : ℓ₂ 1 = ρ s₂)
    (hm₁ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₁ t = ρ s → t = 0)
    (hm₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ℓ₂ t = ρ s → t = 1)
    {w₁ w₂ : ℂ} (hd₁ : HasDerivAt ℓ₁ w₁ 0) (hd₂ : HasDerivAt ℓ₂ w₂ 1)
    {ε₁ ε₂ : ℝ} (hε₁ : |ε₁| = 1) (hε₂ : |ε₂| = 1)
    (hside₁ : 0 < ε₁ * cross (deriv ρ s₁) w₁) (hside₂ : ε₂ * cross (deriv ρ s₂) w₂ < 0) :
    ∃ W : ℝ → ℤ, ∀ s ∈ Ioo (0 : ℝ) 1, s ≠ s₁ → s ≠ s₂ → ∀ ε : ℝ, |ε| = 1 → ∃ h₀ > 0,
      ∀ h ∈ Ioc 0 h₀, ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (ρ s + ((ε * h : ℝ) : ℂ) * I * deriv ρ s) =
        W h - cycInd (kpos s₁ ε₁) (kpos s₂ ε₂) (kpos s ε) := by
  have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs₁
  have hs₂I : s₂ ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs₂
  have hγ := continuousOn_hatCurve hℓ₁ hℓ₂ hρ.continuous.continuousOn hs₁I hs₂I hz h2
  have hcl := hatCurve_closed (ℓ₂ := ℓ₂) (s₂ := s₂) h1
  have htr₁ : cross (deriv ρ s₁) w₁ ≠ 0 := fun h => by
    rw [h, mul_zero] at hside₁; exact lt_irrefl 0 hside₁
  have htr₂ : cross (deriv ρ s₂) w₂ ≠ 0 := fun h => by
    rw [h, mul_zero] at hside₂; exact lt_irrefl 0 hside₂
  have hsd₁ : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 0 → 0 < ε₁ * (u - 0) * cross (deriv ρ s₁) w₁ := by
    intro u hu hne
    have hu0 : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
    rw [sub_zero, mul_comm ε₁ u, mul_assoc]
    exact mul_pos hu0 hside₁
  have hsd₂ : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ 1 → 0 < ε₂ * (u - 1) * cross (deriv ρ s₂) w₂ := by
    intro u hu hne
    have hu1 : u - 1 < 0 := by linarith [lt_of_le_of_ne hu.2 hne]
    rw [mul_comm ε₂ (u - 1), mul_assoc]
    exact mul_pos_of_neg_of_neg hu1 hside₂
  have hℓ₁once : ∀ u ∈ Icc (0 : ℝ) 1, ℓ₁ u = ρ s₁ → u = 0 := fun u hu h => hm₁ u hu s₁ hs₁I h
  have hℓ₂once : ∀ u ∈ Icc (0 : ℝ) 1, ℓ₂ u = ρ s₂ → u = 1 := fun u hu h => hm₂ u hu s₂ hs₂I h
  have hℓ₂miss : ∀ u ∈ Icc (0 : ℝ) 1, ℓ₂ u ≠ ρ s₁ := fun u hu h => by
    have e := hm₂ u hu s₁ hs₁I h
    rw [e, h2] at h
    exact hs (hinj hs₂I hs₁I h).symm
  have hℓ₁miss : ∀ u ∈ Icc (0 : ℝ) 1, ℓ₁ u ≠ ρ s₂ := fun u hu h => by
    have e := hm₁ u hu s₂ hs₂I h
    rw [e, h1] at h
    exact hs (hinj hs₁I hs₂I h)
  have hstr := fun (c d : ℝ) (hc : 0 ≤ c) (hd : d ≤ 1) (h1cd : s₁ ∉ Icc c d)
      (h2cd : s₂ ∉ Icc c d) =>
    exists_hat_stretch hℓ₁ hℓ₂ hρ.continuous.continuousOn hinj hs₁I hs₂I h1 h2 hm₁ hm₂ hc hd
      h1cd h2cd
  have hjump : ∀ x : ℝ, ∀ u₀ ∈ Ioo (0 : ℝ) 1, x = s₂ + u₀ * (s₁ - s₂) → ∀ h : ℝ, 0 < h →
      (∀ u ∈ Icc (-h) h, ∀ t ∈ Icc (0 : ℝ) 1,
        hatCurve ℓ₁ ℓ₂ ρ s₁ s₂ t = ρ x + (u : ℂ) * I * deriv ρ x → u = 0) →
      ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (ρ x + (h : ℂ) * I * deriv ρ x) -
        ind (hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (ρ x + ((-h : ℝ) : ℂ) * I * deriv ρ x) =
      if s₂ < s₁ then 1 else -1 := fun x u₀ hu₀ hx h hh hn =>
    hat_piece_jump hℓ₁ hℓ₂ hρ hinj hreg hs₁I hs₂I hs h1 hz h2 hm₁ hm₂ hu₀ hx hh hn
  have hu₀x : ∀ x : ℝ, x = s₂ + (x - s₂) / (s₁ - s₂) * (s₁ - s₂) := fun x => by
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 hs)]; ring
  rcases lt_or_gt_of_ne hs with hlt | hgt
  · obtain ⟨θa, hθa, Ra, hRa, hloca⟩ := exists_hloc_junction
      (γ := hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (σ := 1) hℓ₁ hℓ₂ h1 hℓ₁once hℓ₂miss hd₁ htr₁ hsd₁ hε₁
      (fun t ht => by
        obtain ⟨u, hu, he | he | he⟩ :=
          hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := s₁) (s₂ := s₂) ht
        · exact Or.inr (Or.inl ⟨u, hu, he⟩)
        · exact Or.inr (Or.inr ⟨u, hu, he⟩)
        · refine Or.inl ⟨_, subarc_param_mem hs₂I hs₁I hu, ?_, he⟩
          have e : 1 * (s₂ + u * (s₁ - s₂) - s₁) = (1 - u) * (s₂ - s₁) := by ring
          rw [e]
          exact mul_nonneg (by linarith [hu.2]) (by linarith [hlt]))
    obtain ⟨θb, hθb, Rb, hRb, hlocb⟩ := exists_hloc_junction
      (γ := hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (σ := -1) hℓ₂ hℓ₁ h2 hℓ₂once hℓ₁miss hd₂ htr₂ hsd₂ hε₂
      (fun t ht => by
        obtain ⟨u, hu, he | he | he⟩ :=
          hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := s₁) (s₂ := s₂) ht
        · exact Or.inr (Or.inr ⟨u, hu, he⟩)
        · exact Or.inr (Or.inl ⟨u, hu, he⟩)
        · refine Or.inl ⟨_, subarc_param_mem hs₂I hs₁I hu, ?_, he⟩
          have e : -1 * (s₂ + u * (s₁ - s₂) - s₂) = u * (s₂ - s₁) := by ring
          rw [e]
          exact mul_nonneg (by linarith [hu.1]) (by linarith [hlt]))
    obtain ⟨W, hW⟩ := exists_side_values hγ hcl hρ hinj hreg hs₁.1 hlt hs₂.2
      (fun c d hc hd ha hb => hstr c d hc hd ha hb) hε₁ hε₂ hθa hθb hRa hRb hloca hlocb
      (fun x hx h hh hn => hjump x ((x - s₂) / (s₁ - s₂))
        ⟨div_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith),
          (div_lt_one_of_neg (by linarith)).2 (by linarith [hx.1])⟩ (hu₀x x) h hh hn)
    refine ⟨fun h => W h + cycInd (kpos s₁ ε₁) (kpos s₂ ε₂) (3 - (s₁ + s₂) / 2),
      fun s hs' hsa hsb ε hε => ?_⟩
    obtain ⟨h₀, hh₀, H⟩ := hW s hs' hsa hsb ε hε
    refine ⟨h₀, hh₀, fun h hh => ?_⟩
    rw [H h hh, if_neg (not_lt.2 hlt.le)]
    have := cycInd_side_lt hs₁ hs₂ hs' hlt hsa hsb hε hε₁ hε₂
    linarith
  · obtain ⟨θa, hθa, Ra, hRa, hloca⟩ := exists_hloc_junction
      (γ := hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (σ := 1) hℓ₂ hℓ₁ h2 hℓ₂once hℓ₁miss hd₂ htr₂ hsd₂ hε₂
      (fun t ht => by
        obtain ⟨u, hu, he | he | he⟩ :=
          hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := s₁) (s₂ := s₂) ht
        · exact Or.inr (Or.inr ⟨u, hu, he⟩)
        · exact Or.inr (Or.inl ⟨u, hu, he⟩)
        · refine Or.inl ⟨_, subarc_param_mem hs₂I hs₁I hu, ?_, he⟩
          have e : 1 * (s₂ + u * (s₁ - s₂) - s₂) = u * (s₁ - s₂) := by ring
          rw [e]
          exact mul_nonneg (by linarith [hu.1]) (by linarith [hgt]))
    obtain ⟨θb, hθb, Rb, hRb, hlocb⟩ := exists_hloc_junction
      (γ := hatCurve ℓ₁ ℓ₂ ρ s₁ s₂) (σ := -1) hℓ₁ hℓ₂ h1 hℓ₁once hℓ₂miss hd₁ htr₁ hsd₁ hε₁
      (fun t ht => by
        obtain ⟨u, hu, he | he | he⟩ :=
          hatCurve_cases (ℓ₁ := ℓ₁) (ℓ₂ := ℓ₂) (ρ := ρ) (s₁ := s₁) (s₂ := s₂) ht
        · exact Or.inr (Or.inl ⟨u, hu, he⟩)
        · exact Or.inr (Or.inr ⟨u, hu, he⟩)
        · refine Or.inl ⟨_, subarc_param_mem hs₂I hs₁I hu, ?_, he⟩
          have e : -1 * (s₂ + u * (s₁ - s₂) - s₁) = (1 - u) * (s₁ - s₂) := by ring
          rw [e]
          exact mul_nonneg (by linarith [hu.2]) (by linarith [hgt]))
    obtain ⟨W, hW⟩ := exists_side_values hγ hcl hρ hinj hreg hs₂.1 hgt hs₁.2
      (fun c d hc hd ha hb => hstr c d hc hd hb ha) hε₂ hε₁ hθa hθb hRa hRb hloca hlocb
      (fun x hx h hh hn => hjump x ((x - s₂) / (s₁ - s₂))
        ⟨div_pos (by linarith [hx.1]) (by linarith),
          (div_lt_one (by linarith)).2 (by linarith [hx.2])⟩ (hu₀x x) h hh hn)
    refine ⟨fun h => W h + cycInd (kpos s₁ ε₁) (kpos s₂ ε₂) (3 - (s₁ + s₂) / 2),
      fun s hs' hsa hsb ε hε => ?_⟩
    obtain ⟨h₀, hh₀, H⟩ := hW s hs' hsb hsa ε hε
    refine ⟨h₀, hh₀, fun h hh => ?_⟩
    rw [H h hh, if_pos hgt]
    have := cycInd_side_gt hs₁ hs₂ hs' hgt hsa hsb hε hε₁ hε₂
    linarith

end

end CurveIndex
