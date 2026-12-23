import ConwayThrackle.O5GenEnd

set_option autoImplicit false

/-!
# The rotation of a thrackle at a vertex, read on small circles

* `o5g_circle`: each end arc meets every small circle (`CurveIndex.exists_circle_once`).
* `o5g_pts_ne`, `o5g_arg_ne`: points of two edges at `u` on one circle are distinct and have
  distinct arguments (`o5g_endArc_meet`).
* `o5g_rot_stable` (radius independence): the cyclic order of the three points is the same on all
  circles of radius `r < r₀`; from `CurveIndex.corner_order_const` (`CurveIndex/CornerOrder.lean`)
  through the bridge `o5g_cyc_iff_cang`.
* `o5g_rot_cyc`, `o5g_rot_asymm`, `o5g_rot_trans`, `o5g_rot_total`: the rotation axioms of
  `Gen.Pattern` for `o5g_rotP`; only `o5g_rot_total` uses `o5g_rot_stable`.
-/

namespace ConwayThrackle.Draw.O5Gen

open Set Complex
open scoped Real

variable {V : Type} {G : SimpleGraph V} (T : Thrackle G)

/-- **The small-circle rotation predicate** at `u`. -/
def o5g_rotP (u : V) (a b c : G.edgeSet) : Prop :=
  u ∈ (a : Sym2 V) ∧ u ∈ (b : Sym2 V) ∧ u ∈ (c : Sym2 V) ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
  ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
    ‖o5g_endArc T u a s - o5g_pt T u‖ = r → ‖o5g_endArc T u b t - o5g_pt T u‖ = r →
    ‖o5g_endArc T u c w - o5g_pt T u‖ = r →
    o5g_cyc (arg (o5g_endArc T u a s - o5g_pt T u)) (arg (o5g_endArc T u b t - o5g_pt T u))
      (arg (o5g_endArc T u c w - o5g_pt T u))

/-- Each end arc meets every small circle about `u`. -/
theorem o5g_circle {u : V} {e : G.edgeSet} (he : u ∈ (e : Sym2 V)) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ t ∈ Icc (0 : ℝ) 1, ‖o5g_endArc T u e t - o5g_pt T u‖ = r := by
  obtain ⟨r₀, hr₀, h⟩ := CurveIndex.exists_circle_once (o5g_endArc_contDiff T u e)
    (o5g_endArc_one T he) (o5g_endArc_ne T he) (o5g_endArc_deriv T u e)
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨t, ht, htr, -⟩ := h r hr
  exact ⟨t, Ioo_subset_Icc_self ht, htr⟩

/-- Points of three edges at `u` on one circle of radius below a given bound. -/
theorem o5g_pts3 {u : V} {a b c : G.edgeSet} (ha : u ∈ (a : Sym2 V)) (hb : u ∈ (b : Sym2 V))
    (hc : u ∈ (c : Sym2 V)) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Ioo 0 R, ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ w ∈ Icc (0 : ℝ) 1,
      ‖o5g_endArc T u a s - o5g_pt T u‖ = r ∧ ‖o5g_endArc T u b t - o5g_pt T u‖ = r ∧
      ‖o5g_endArc T u c w - o5g_pt T u‖ = r := by
  obtain ⟨ρa, hρa, Ha⟩ := o5g_circle T ha
  obtain ⟨ρb, hρb, Hb⟩ := o5g_circle T hb
  obtain ⟨ρc, hρc, Hc⟩ := o5g_circle T hc
  set r := min R (min ρa (min ρb ρc)) / 2 with hr
  have h0 : 0 < min R (min ρa (min ρb ρc)) := lt_min hR (lt_min hρa (lt_min hρb hρc))
  have hr0 : 0 < r := by rw [hr]; linarith
  have hlt : r < min R (min ρa (min ρb ρc)) := by rw [hr]; linarith
  have h1 : r < R := lt_of_lt_of_le hlt (min_le_left _ _)
  have h2 : r < ρa := lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : r < ρb := lt_of_lt_of_le hlt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h4 : r < ρc := lt_of_lt_of_le hlt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨s, hs, hsr⟩ := Ha r ⟨hr0, h2⟩
  obtain ⟨t, ht, htr⟩ := Hb r ⟨hr0, h3⟩
  obtain ⟨w, hw, hwr⟩ := Hc r ⟨hr0, h4⟩
  exact ⟨r, ⟨hr0, h1⟩, s, hs, t, ht, w, hw, hsr, htr, hwr⟩

/-- Points of two edges at `u` on one circle of positive radius are distinct. -/
theorem o5g_pts_ne {u : V} {e f : G.edgeSet} (hef : e ≠ f) (he : u ∈ (e : Sym2 V))
    (hf : u ∈ (f : Sym2 V)) {r : ℝ} (hr : 0 < r) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (htr : ‖o5g_endArc T u e t - o5g_pt T u‖ = r) :
    o5g_endArc T u e t ≠ o5g_endArc T u f t' := by
  intro h
  have h1 := (o5g_endArc_meet T hef he hf t ht t' ht' h).1
  rw [h1, o5g_endArc_one T he, sub_self, norm_zero] at htr
  exact hr.ne htr

theorem o5g_arg_ne {u : V} {e f : G.edgeSet} (hef : e ≠ f) (he : u ∈ (e : Sym2 V))
    (hf : u ∈ (f : Sym2 V)) {r : ℝ} (hr : 0 < r) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (htr : ‖o5g_endArc T u e t - o5g_pt T u‖ = r)
    (htr' : ‖o5g_endArc T u f t' - o5g_pt T u‖ = r) :
    arg (o5g_endArc T u e t - o5g_pt T u) ≠ arg (o5g_endArc T u f t' - o5g_pt T u) :=
  fun h => o5g_pts_ne T hef he hf hr ht ht' htr (o5g_eq_of_arg (htr.trans htr'.symm) h)

/-- **Radius independence of the cyclic order.** -/
theorem o5g_rot_stable {u : V} {a b c : G.edgeSet} (ha : u ∈ (a : Sym2 V))
    (hb : u ∈ (b : Sym2 V)) (hc : u ∈ (c : Sym2 V)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ r' ∈ Ioo 0 r₀,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      ∀ s' ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, ∀ w' ∈ Icc (0 : ℝ) 1,
      ‖o5g_endArc T u a s - o5g_pt T u‖ = r → ‖o5g_endArc T u b t - o5g_pt T u‖ = r →
      ‖o5g_endArc T u c w - o5g_pt T u‖ = r →
      ‖o5g_endArc T u a s' - o5g_pt T u‖ = r' → ‖o5g_endArc T u b t' - o5g_pt T u‖ = r' →
      ‖o5g_endArc T u c w' - o5g_pt T u‖ = r' →
      (o5g_cyc (arg (o5g_endArc T u a s - o5g_pt T u)) (arg (o5g_endArc T u b t - o5g_pt T u))
          (arg (o5g_endArc T u c w - o5g_pt T u)) ↔
        o5g_cyc (arg (o5g_endArc T u a s' - o5g_pt T u))
          (arg (o5g_endArc T u b t' - o5g_pt T u)) (arg (o5g_endArc T u c w' - o5g_pt T u))) := by
  obtain ⟨r₀, hr₀, H⟩ := CurveIndex.corner_order_const (o5g_endArc_contDiff T u a)
    (o5g_endArc_one T ha) (o5g_endArc_ne T ha) (o5g_endArc_deriv T u a)
    (o5g_endArc_contDiff T u b) (o5g_endArc_one T hb) (o5g_endArc_ne T hb)
    (o5g_endArc_deriv T u b)
    (o5g_endArc_contDiff T u c) (o5g_endArc_one T hc) (o5g_endArc_ne T hc)
    (o5g_endArc_deriv T u c)
    (o5g_endArc_meet T hbc hb hc) (o5g_endArc_meet T (Ne.symm hab) hb ha)
    (o5g_endArc_meet T (Ne.symm hac) hc ha)
  refine ⟨r₀, hr₀, ?_⟩
  intro r hr r' hr' s hs t ht w hw s' hs' t' ht' w' hw' h1 h2 h3 h1' h2' h3'
  set y := o5g_pt T u
  have hq : o5g_endArc T u a s - y ≠ 0 := fun h => by
    rw [h, norm_zero] at h1
    exact hr.1.ne h1
  have hq' : o5g_endArc T u a s' - y ≠ 0 := fun h => by
    rw [h, norm_zero] at h1'
    exact hr'.1.ne h1'
  have hn : ‖o5g_endArc T u b t - y‖ = ‖o5g_endArc T u a s - y‖ := h2.trans h1.symm
  have hn2 : ‖o5g_endArc T u c w - y‖ = ‖o5g_endArc T u a s - y‖ := h3.trans h1.symm
  have hn' : ‖o5g_endArc T u b t' - y‖ = ‖o5g_endArc T u a s' - y‖ := h2'.trans h1'.symm
  have hn2' : ‖o5g_endArc T u c w' - y‖ = ‖o5g_endArc T u a s' - y‖ := h3'.trans h1'.symm
  have d1 := o5g_pts_ne T (Ne.symm hab) hb ha hr.1 ht hs h2
  have d2 := o5g_pts_ne T (Ne.symm hac) hc ha hr.1 hw hs h3
  have d3 := o5g_pts_ne T hbc hb hc hr.1 ht hw h2
  have d1' := o5g_pts_ne T (Ne.symm hab) hb ha hr'.1 ht' hs' h2'
  have d2' := o5g_pts_ne T (Ne.symm hac) hc ha hr'.1 hw' hs' h3'
  have d3' := o5g_pts_ne T hbc hb hc hr'.1 ht' hw' h2'
  rw [o5g_cyc_iff_cang hq hn hn2 d1 d2 d3, o5g_cyc_iff_cang hq' hn' hn2' d1' d2' d3']
  exact H r hr r' hr' s hs s' hs' h1 h1' t ht w hw t' ht' w' hw' _ (o5g_cang_mem hq hn d1) _
    (o5g_cang_mem hq hn2 d2) _ (o5g_cang_mem hq' hn' d1') _ (o5g_cang_mem hq' hn2' d2')
    (CurveIndex.circ_cang hq hn).symm (CurveIndex.circ_cang hq hn2).symm
    (CurveIndex.circ_cang hq' hn').symm (CurveIndex.circ_cang hq' hn2').symm

theorem o5g_rot_cyc {u : V} {a b c : G.edgeSet} (h : o5g_rotP T u a b c) :
    o5g_rotP T u b c a := by
  obtain ⟨ha, hb, hc, hab, hbc, hac, r₀, hr₀, H⟩ := h
  exact ⟨hb, hc, ha, hbc, Ne.symm hac, Ne.symm hab, r₀, hr₀,
    fun r hr s hs t ht w hw h1 h2 h3 => o5g_cyc_rot (H r hr w hw s hs t ht h3 h1 h2)⟩

theorem o5g_rot_asymm {u : V} {a b c : G.edgeSet} (h : o5g_rotP T u a b c) :
    ¬ o5g_rotP T u c b a := by
  rintro ⟨-, -, -, -, -, -, r₂, hr₂, H₂⟩
  obtain ⟨ha, hb, hc, -, -, -, r₁, hr₁, H₁⟩ := h
  obtain ⟨r, hr, s, hs, t, ht, w, hw, h1, h2, h3⟩ := o5g_pts3 T ha hb hc (lt_min hr₁ hr₂)
  have hr1 : r ∈ Ioo 0 r₁ := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
  have hr2 : r ∈ Ioo 0 r₂ := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
  exact o5g_cyc_asymm (H₁ r hr1 s hs t ht w hw h1 h2 h3) (H₂ r hr2 w hw t ht s hs h3 h2 h1)

theorem o5g_rot_trans {u : V} {a b c d : G.edgeSet} (h₁ : o5g_rotP T u a b c)
    (h₂ : o5g_rotP T u a c d) : o5g_rotP T u a b d := by
  obtain ⟨ha, hb, hc, hab, -, -, r₁, hr₁, H₁⟩ := h₁
  obtain ⟨-, -, hd, -, -, had, r₂, hr₂, H₂⟩ := h₂
  have hbd : b ≠ d := by
    rintro rfl
    obtain ⟨r, hr, s, hs, t, ht, w, hw, h1, h2, h3⟩ := o5g_pts3 T ha hb hc (lt_min hr₁ hr₂)
    have hr1 : r ∈ Ioo 0 r₁ := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_left _ _)⟩
    have hr2 : r ∈ Ioo 0 r₂ := ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
    exact o5g_cyc_asymm (H₁ r hr1 s hs t ht w hw h1 h2 h3)
      (o5g_cyc_rot (H₂ r hr2 s hs w hw t ht h1 h3 h2))
  obtain ⟨ρc, hρc, Hc⟩ := o5g_circle T hc
  refine ⟨ha, hb, hd, hab, hbd, had, min (min r₁ r₂) ρc, lt_min (lt_min hr₁ hr₂) hρc, ?_⟩
  intro r hr s hs t ht w hw h1 h2 h3
  have hr1 : r ∈ Ioo 0 r₁ :=
    ⟨hr.1, lt_of_lt_of_le hr.2 ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hr2 : r ∈ Ioo 0 r₂ :=
    ⟨hr.1, lt_of_lt_of_le hr.2 ((min_le_left _ _).trans (min_le_right _ _))⟩
  obtain ⟨x, hx, hxr⟩ := Hc r ⟨hr.1, lt_of_lt_of_le hr.2 (min_le_right _ _)⟩
  exact o5g_cyc_trans (H₁ r hr1 s hs t ht x hx h1 h2 hxr) (H₂ r hr2 s hs x hx w hw h1 hxr h3)

theorem o5g_rot_total {u : V} {a b c : G.edgeSet} (ha : u ∈ (a : Sym2 V))
    (hb : u ∈ (b : Sym2 V)) (hc : u ∈ (c : Sym2 V)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    o5g_rotP T u a b c ∨ o5g_rotP T u c b a := by
  obtain ⟨r₀, hr₀, S⟩ := o5g_rot_stable T ha hb hc hab hbc hac
  obtain ⟨r, hr, s, hs, t, ht, w, hw, h1, h2, h3⟩ := o5g_pts3 T ha hb hc hr₀
  rcases o5g_cyc_total (o5g_arg_ne T hab ha hb hr.1 hs ht h1 h2)
      (o5g_arg_ne T hbc hb hc hr.1 ht hw h2 h3) (o5g_arg_ne T hac ha hc hr.1 hs hw h1 h3)
    with hcyc | hcyc
  · left
    exact ⟨ha, hb, hc, hab, hbc, hac, r₀, hr₀, fun r' hr' s' hs' t' ht' w' hw' h1' h2' h3' =>
      (S r hr r' hr' s hs t ht w hw s' hs' t' ht' w' hw' h1 h2 h3 h1' h2' h3').1 hcyc⟩
  · right
    refine ⟨hc, hb, ha, Ne.symm hbc, Ne.symm hab, Ne.symm hac, r₀, hr₀, ?_⟩
    intro r' hr' w' hw' t' ht' s' hs' h3' h2' h1'
    rcases o5g_cyc_total (o5g_arg_ne T hab ha hb hr'.1 hs' ht' h1' h2')
        (o5g_arg_ne T hbc hb hc hr'.1 ht' hw' h2' h3')
        (o5g_arg_ne T hac ha hc hr'.1 hs' hw' h1' h3') with h' | h'
    · exact absurd hcyc (o5g_cyc_asymm
        ((S r' hr' r hr s' hs' t' ht' w' hw' s hs t ht w hw h1' h2' h3' h1 h2 h3).1 h'))
    · exact h'

end ConwayThrackle.Draw.O5Gen
