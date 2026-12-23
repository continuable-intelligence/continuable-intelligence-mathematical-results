import ConwayThrackle.DrawCross
import ConwayThrackle.O5GenCyc
import CurveIndex.Plane

set_option autoImplicit false

/-!
# End arcs of a thrackle at a vertex

* `o5g_par`, `o5g_endArc`, `o5g_pt`: the reparametrisation (`t` or `1 - t`), the end arc of `e` at
  `u` in `ℂ`, the point of `u` in `ℂ`.
* For `u` an end of `e`: `o5g_endArc_contDiff` (C¹), `o5g_endArc_one` (ends at `u`), `o5g_endArc_ne`
  (off `u` before `1`), `o5g_endArc_deriv` (regular at `1`), `o5g_endArc_meet` (two edges at `u`
  meet only at `u`, from `meet_once`).
-/

namespace ConwayThrackle.Draw.O5Gen

open Set Complex
open scoped Real

variable {V : Type} {G : SimpleGraph V} (T : Thrackle G)

open scoped Classical in
/-- The parameter of the arc of `e` read so that the arc ends at `u` at `1`. -/
noncomputable def o5g_par (u : V) (e : G.edgeSet) (t : ℝ) : ℝ :=
  if T.pos u = T.arc e 1 then t else 1 - t

/-- **The end arc of `e` at `u`**, in `ℂ`. -/
noncomputable def o5g_endArc (u : V) (e : G.edgeSet) (t : ℝ) : ℂ :=
  CurveIndex.toC (T.arc e (o5g_par T u e t))

/-- The point of the vertex `u` in `ℂ`. -/
noncomputable def o5g_pt (u : V) : ℂ := CurveIndex.toC (T.pos u)

theorem o5g_par_mem (u : V) (e : G.edgeSet) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    o5g_par T u e t ∈ Icc (0 : ℝ) 1 := by
  unfold o5g_par
  split_ifs
  · exact ht
  · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- If `u` is an end of `e` and not the point `arc e 1`, it is `arc e 0`. -/
theorem o5g_pos_eq_zero {u : V} {e : G.edgeSet} (hu : u ∈ (e : Sym2 V))
    (h : T.pos u ≠ T.arc e 1) : T.pos u = T.arc e 0 :=
  ((T.arc_ends e u).1 hu).resolve_right h

theorem o5g_endArc_contDiff (u : V) (e : G.edgeSet) : ContDiff ℝ 1 (o5g_endArc T u e) := by
  have ha : ContDiff ℝ 1 (T.arc e) := (T.arc_smooth e).of_le (by simp)
  have hC : ContDiff ℝ 1 (fun p => CurveIndex.toC p) := CurveIndex.toC.contDiff
  by_cases h : T.pos u = T.arc e 1
  · have hf : o5g_endArc T u e = fun t => CurveIndex.toC (T.arc e t) := by
      funext t; simp [o5g_endArc, o5g_par, h]
    rw [hf]
    exact hC.comp ha
  · have hf : o5g_endArc T u e = fun t => CurveIndex.toC (T.arc e (1 - t)) := by
      funext t; simp [o5g_endArc, o5g_par, h]
    rw [hf]
    exact hC.comp (ha.comp (contDiff_const.sub contDiff_id))

theorem o5g_endArc_one {u : V} {e : G.edgeSet} (hu : u ∈ (e : Sym2 V)) :
    o5g_endArc T u e 1 = o5g_pt T u := by
  unfold o5g_endArc o5g_pt o5g_par
  split_ifs with h
  · rw [h]
  · rw [sub_self, ← o5g_pos_eq_zero T hu h]

/-- A parameter of `[0, 1]` at which the end arc is at `u` is `1`. -/
theorem o5g_endArc_eq_pt {u : V} {e : G.edgeSet} (hu : u ∈ (e : Sym2 V)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (h : o5g_endArc T u e t = o5g_pt T u) : t = 1 := by
  unfold o5g_endArc o5g_pt at h
  have h' := CurveIndex.toC.injective h
  unfold o5g_par at h'
  split_ifs at h' with hc
  · exact T.arc_injOn e ht (right_mem_Icc.2 zero_le_one) (h'.trans hc)
  · have hm : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have := T.arc_injOn e hm (left_mem_Icc.2 zero_le_one)
      (h'.trans (o5g_pos_eq_zero T hu hc))
    linarith

theorem o5g_endArc_ne {u : V} {e : G.edgeSet} (hu : u ∈ (e : Sym2 V)) :
    ∀ t ∈ Ico (0 : ℝ) 1, o5g_endArc T u e t ≠ o5g_pt T u := fun _ ht h =>
  (ne_of_lt ht.2) (o5g_endArc_eq_pt T hu (Ico_subset_Icc_self ht) h)

theorem o5g_endArc_deriv (u : V) (e : G.edgeSet) :
    deriv (o5g_endArc T u e) 1 ≠ 0 := by
  have hd : Differentiable ℝ (T.arc e) := (T.arc_smooth e).differentiable (by simp)
  by_cases h : T.pos u = T.arc e 1
  · have hf : o5g_endArc T u e = fun t => CurveIndex.toC (T.arc e t) := by
      funext t; simp [o5g_endArc, o5g_par, h]
    rw [hf, (CurveIndex.hasDerivAt_toC (hd 1).hasDerivAt).deriv]
    intro h0
    exact T.arc_regular e 1 (right_mem_Icc.2 zero_le_one)
      (CurveIndex.toC.map_eq_zero_iff.1 h0)
  · have hf : o5g_endArc T u e = fun t => CurveIndex.toC (T.arc e (1 - t)) := by
      funext t; simp [o5g_endArc, o5g_par, h]
    have hD : HasDerivAt (fun t => T.arc e (1 - t)) (-deriv (T.arc e) (1 - 1)) 1 :=
      HasDerivAt.comp_const_sub 1 1 (hd (1 - 1)).hasDerivAt
    rw [hf, (CurveIndex.hasDerivAt_toC hD).deriv, sub_self]
    intro h0
    apply T.arc_regular e 0 (left_mem_Icc.2 zero_le_one)
    exact neg_eq_zero.1 (CurveIndex.toC.map_eq_zero_iff.1 h0)

/-- **Two edges at `u` meet only at `u`.** -/
theorem o5g_endArc_meet {u : V} {e f : G.edgeSet} (hef : e ≠ f) (he : u ∈ (e : Sym2 V))
    (hf : u ∈ (f : Sym2 V)) : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      o5g_endArc T u e t = o5g_endArc T u f t' → t = 1 ∧ t' = 1 := by
  intro t ht t' ht' h
  obtain ⟨p, hp, -⟩ := T.meet_once e f hef
  have hue : T.pos u ∈ T.arc e '' Icc 0 1 := by
    rcases (T.arc_ends e u).1 he with h0 | h0
    · exact ⟨0, left_mem_Icc.2 zero_le_one, h0.symm⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, h0.symm⟩
  have huf : T.pos u ∈ T.arc f '' Icc 0 1 := by
    rcases (T.arc_ends f u).1 hf with h0 | h0
    · exact ⟨0, left_mem_Icc.2 zero_le_one, h0.symm⟩
    · exact ⟨1, right_mem_Icc.2 zero_le_one, h0.symm⟩
  have hpu : T.pos u = p := by
    have : T.pos u ∈ T.arc e '' Icc 0 1 ∩ T.arc f '' Icc 0 1 := ⟨hue, huf⟩
    rw [hp] at this
    exact this
  have h' : T.arc e (o5g_par T u e t) = T.arc f (o5g_par T u f t') :=
    CurveIndex.toC.injective h
  have hP : T.arc e (o5g_par T u e t) = p := by
    have : T.arc e (o5g_par T u e t) ∈ T.arc e '' Icc 0 1 ∩ T.arc f '' Icc 0 1 :=
      ⟨mem_image_of_mem _ (o5g_par_mem T u e ht), h' ▸ mem_image_of_mem _ (o5g_par_mem T u f ht')⟩
    rw [hp] at this
    exact this
  refine ⟨o5g_endArc_eq_pt T he ht ?_, o5g_endArc_eq_pt T hf ht' ?_⟩
  · unfold o5g_endArc o5g_pt
    rw [hP, hpu]
  · unfold o5g_endArc o5g_pt
    rw [← h', hP, hpu]

end ConwayThrackle.Draw.O5Gen
