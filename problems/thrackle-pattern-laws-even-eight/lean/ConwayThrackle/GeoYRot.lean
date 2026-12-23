import ConwayThrackle.O5GenOrient

set_option autoImplicit false

/-!
# The small-circle rotation as an order of clockwise corner angles

* `rotC_cyc_iff` (RC1): on one circle of positive radius about `u`, the cyclic order of the
  arguments of three end-arc points equals `cang y p_a p_b < cang y p_a p_c`.
* `rotC_iff` (RC2): `o5g_rotP` with the cyclic order replaced by the angle inequality.
* `rotC_at` (RC3): one small circle decides: below the radius of `o5g_rot_stable`, the bit `o5g_rotP
  T u a b c` is the angle inequality at any one radius.
* `rotC_mono`, `rotC_orient`: `o5g_rotP` depends only on the images of the arcs, so the oriented
  drawing `o5g_orient T` has the same small-circle rotation as `T`.
* `rotC_patternOfO`, `rotC_patternOfO_at`: the bit `(patternOfO T hT).rot u a b c` is `o5g_rotP T u
  a b c`, and on one small circle it is the angle inequality.
-/

namespace ConwayThrackle.Draw.GeoY

open Set Complex
open ConwayThrackle.Draw.O5Gen

variable {V : Type} {G : SimpleGraph V} (T : Thrackle G)

/-- **RC1.** On one circle of positive radius about `u`, the counterclockwise cyclic order of
the arguments of three end-arc points is the order of their clockwise angles from the first. -/
theorem rotC_cyc_iff {u : V} {a b c : G.edgeSet} (ha : u ∈ (a : Sym2 V))
    (hb : u ∈ (b : Sym2 V)) (hc : u ∈ (c : Sym2 V)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    {r : ℝ} (hr : 0 < r) {s t w : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) (h1 : ‖o5g_endArc T u a s - o5g_pt T u‖ = r)
    (h2 : ‖o5g_endArc T u b t - o5g_pt T u‖ = r) (h3 : ‖o5g_endArc T u c w - o5g_pt T u‖ = r) :
    o5g_cyc (arg (o5g_endArc T u a s - o5g_pt T u)) (arg (o5g_endArc T u b t - o5g_pt T u))
        (arg (o5g_endArc T u c w - o5g_pt T u)) ↔
      CurveIndex.cang (o5g_pt T u) (o5g_endArc T u a s) (o5g_endArc T u b t) <
        CurveIndex.cang (o5g_pt T u) (o5g_endArc T u a s) (o5g_endArc T u c w) := by
  have hq : o5g_endArc T u a s - o5g_pt T u ≠ 0 := fun h => by
    rw [h, norm_zero] at h1
    exact hr.ne h1
  exact o5g_cyc_iff_cang hq (h2.trans h1.symm) (h3.trans h1.symm)
    (o5g_pts_ne T (Ne.symm hab) hb ha hr ht hs h2) (o5g_pts_ne T (Ne.symm hac) hc ha hr hw hs h3)
    (o5g_pts_ne T hbc hb hc hr ht hw h2)

/-- **RC2.** The small-circle rotation predicate with the cyclic order of arguments replaced by the
 order of clockwise corner angles. -/
theorem rotC_iff (u : V) (a b c : G.edgeSet) :
    o5g_rotP T u a b c ↔
      u ∈ (a : Sym2 V) ∧ u ∈ (b : Sym2 V) ∧ u ∈ (c : Sym2 V) ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
        ‖o5g_endArc T u a s - o5g_pt T u‖ = r → ‖o5g_endArc T u b t - o5g_pt T u‖ = r →
        ‖o5g_endArc T u c w - o5g_pt T u‖ = r →
        CurveIndex.cang (o5g_pt T u) (o5g_endArc T u a s) (o5g_endArc T u b t) <
          CurveIndex.cang (o5g_pt T u) (o5g_endArc T u a s) (o5g_endArc T u c w) := by
  constructor
  · rintro ⟨ha, hb, hc, hab, hbc, hac, r₀, hr₀, H⟩
    exact ⟨ha, hb, hc, hab, hbc, hac, r₀, hr₀, fun r hr s hs t ht w hw h1 h2 h3 =>
      (rotC_cyc_iff T ha hb hc hab hbc hac hr.1 hs ht hw h1 h2 h3).1
        (H r hr s hs t ht w hw h1 h2 h3)⟩
  · rintro ⟨ha, hb, hc, hab, hbc, hac, r₀, hr₀, H⟩
    exact ⟨ha, hb, hc, hab, hbc, hac, r₀, hr₀, fun r hr s hs t ht w hw h1 h2 h3 =>
      (rotC_cyc_iff T ha hb hc hab hbc hac hr.1 hs ht hw h1 h2 h3).2
        (H r hr s hs t ht w hw h1 h2 h3)⟩

/-- **RC3 (one small circle decides).** Below the radius of `o5g_rot_stable`, the bit
`o5g_rotP T u a b c` is the inequality of clockwise corner angles on any one circle. -/
theorem rotC_at {u : V} {a b c : G.edgeSet} (ha : u ∈ (a : Sym2 V)) (hb : u ∈ (b : Sym2 V))
    (hc : u ∈ (c : Sym2 V)) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      ‖o5g_endArc T u a s - o5g_pt T u‖ = r → ‖o5g_endArc T u b t - o5g_pt T u‖ = r →
      ‖o5g_endArc T u c w - o5g_pt T u‖ = r →
      (o5g_rotP T u a b c ↔
        CurveIndex.cang (o5g_pt T u) (o5g_endArc T u a s) (o5g_endArc T u b t) <
          CurveIndex.cang (o5g_pt T u) (o5g_endArc T u a s) (o5g_endArc T u c w)) := by
  obtain ⟨r₀, hr₀, S⟩ := o5g_rot_stable T ha hb hc hab hbc hac
  refine ⟨r₀, hr₀, fun r hr s hs t ht w hw h1 h2 h3 => ?_⟩
  rw [← rotC_cyc_iff T ha hb hc hab hbc hac hr.1 hs ht hw h1 h2 h3]
  constructor
  · rintro ⟨-, -, -, -, -, -, r₁, hr₁, H⟩
    obtain ⟨r', hr', s', hs', t', ht', w', hw', h1', h2', h3'⟩ :=
      o5g_pts3 T ha hb hc (lt_min hr₀ hr₁)
    have hr'0 : r' ∈ Ioo 0 r₀ := ⟨hr'.1, lt_of_lt_of_le hr'.2 (min_le_left _ _)⟩
    have hr'1 : r' ∈ Ioo 0 r₁ := ⟨hr'.1, lt_of_lt_of_le hr'.2 (min_le_right _ _)⟩
    exact (S r' hr'0 r hr s' hs' t' ht' w' hw' s hs t ht w hw h1' h2' h3' h1 h2 h3).1
      (H r' hr'1 s' hs' t' ht' w' hw' h1' h2' h3')
  · intro hcyc
    exact ⟨ha, hb, hc, hab, hbc, hac, r₀, hr₀, fun r' hr' s' hs' t' ht' w' hw' h1' h2' h3' =>
      (S r hr r' hr' s hs t ht w hw s' hs' t' ht' w' hw' h1 h2 h3 h1' h2' h3').1 hcyc⟩

/-- `o5g_par` is an involution. -/
theorem rotC_par_invol (u : V) (e : G.edgeSet) (t : ℝ) :
    o5g_par T u e (o5g_par T u e t) = t := by
  unfold o5g_par
  split_ifs <;> ring

/-- **Image law.** `o5g_rotP` passes from `T` to `T'` when both put `u` at the same point and
every end-arc point of `T'` is an end-arc point of `T`. -/
theorem rotC_mono (T' : Thrackle G) {u : V} (hpt : o5g_pt T' u = o5g_pt T u)
    (hsub : ∀ (e : G.edgeSet), ∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
      o5g_endArc T' u e s = o5g_endArc T u e s') {a b c : G.edgeSet}
    (h : o5g_rotP T u a b c) : o5g_rotP T' u a b c := by
  obtain ⟨ha, hb, hc, hab, hbc, hac, r₀, hr₀, H⟩ := h
  refine ⟨ha, hb, hc, hab, hbc, hac, r₀, hr₀, fun r hr s hs t ht w hw h1 h2 h3 => ?_⟩
  obtain ⟨s', hs', e1⟩ := hsub a s hs
  obtain ⟨t', ht', e2⟩ := hsub b t ht
  obtain ⟨w', hw', e3⟩ := hsub c w hw
  rw [hpt, e1] at h1 ⊢
  rw [hpt, e2] at h2
  rw [hpt, e3] at h3
  rw [e2, e3]
  exact H r hr s' hs' t' ht' w' hw' h1 h2 h3

/-- End-arc points of the oriented drawing are end-arc points of `T`, and conversely. -/
theorem rotC_orient_pts (u : V) (e : G.edgeSet) :
    (∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
      o5g_endArc (o5g_orient T) u e s = o5g_endArc T u e s') ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∃ s' ∈ Icc (0 : ℝ) 1,
      o5g_endArc T u e s = o5g_endArc (o5g_orient T) u e s') := by
  constructor
  · intro s hs
    refine ⟨o5g_par T u e (o5g_opar T e (o5g_par (o5g_orient T) u e s)),
      o5g_par_mem T u e (o5g_opar_Icc T e (o5g_par_mem (o5g_orient T) u e hs)), ?_⟩
    have harc : ∀ x, (o5g_orient T).arc e x = T.arc e (o5g_opar T e x) := fun _ => rfl
    simp only [o5g_endArc, rotC_par_invol, harc]
  · intro s hs
    refine ⟨o5g_par (o5g_orient T) u e (o5g_opar T e (o5g_par T u e s)),
      o5g_par_mem (o5g_orient T) u e (o5g_opar_Icc T e (o5g_par_mem T u e hs)), ?_⟩
    have harc : ∀ x, (o5g_orient T).arc e x = T.arc e (o5g_opar T e x) := fun _ => rfl
    simp only [o5g_endArc, rotC_par_invol, harc, o5g_opar_invol]

/-- **The oriented drawing has the small-circle rotation of `T`.** -/
theorem rotC_orient (u : V) (a b c : G.edgeSet) :
    o5g_rotP (o5g_orient T) u a b c ↔ o5g_rotP T u a b c := by
  have hpt : o5g_pt (o5g_orient T) u = o5g_pt T u := rfl
  exact ⟨rotC_mono (o5g_orient T) T hpt.symm (fun e => (rotC_orient_pts T u e).2),
    rotC_mono T (o5g_orient T) hpt (fun e => (rotC_orient_pts T u e).1)⟩

open scoped Classical in
/-- **The rotation bit of the oriented pattern** is the small-circle rotation of `T`. -/
theorem rotC_patternOfO (hT : NoTriple T) (u : V) (a b c : G.edgeSet) :
    (patternOfO T hT).rot u a b c = true ↔ o5g_rotP T u a b c := by
  rw [← rotC_orient T u a b c]
  change decide (o5g_rotP (o5g_orient T) u a b c) = true ↔ _
  exact decide_eq_true_iff

/-- **ROT-CANG for the oriented pattern.** Below a radius `r₀`, the bit
`(patternOfO T hT).rot u a b c` is the order of clockwise corner angles on any one small circle. -/
theorem rotC_patternOfO_at (hT : NoTriple T) {u : V} {a b c : G.edgeSet}
    (ha : u ∈ (a : Sym2 V)) (hb : u ∈ (b : Sym2 V)) (hc : u ∈ (c : Sym2 V)) (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ Icc (0 : ℝ) 1,
      ‖o5g_endArc T u a s - o5g_pt T u‖ = r → ‖o5g_endArc T u b t - o5g_pt T u‖ = r →
      ‖o5g_endArc T u c w - o5g_pt T u‖ = r →
      ((patternOfO T hT).rot u a b c = true ↔
        CurveIndex.cang (o5g_pt T u) (o5g_endArc T u a s) (o5g_endArc T u b t) <
          CurveIndex.cang (o5g_pt T u) (o5g_endArc T u a s) (o5g_endArc T u c w)) := by
  obtain ⟨r₀, hr₀, H⟩ := rotC_at T ha hb hc hab hbc hac
  exact ⟨r₀, hr₀, fun r hr s hs t ht w hw h1 h2 h3 =>
    (rotC_patternOfO T hT u a b c).trans (H r hr s hs t ht w hw h1 h2 h3)⟩

end ConwayThrackle.Draw.GeoY
