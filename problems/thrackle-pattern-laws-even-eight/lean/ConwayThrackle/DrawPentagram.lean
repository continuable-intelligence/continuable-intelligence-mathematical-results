import ConwayThrackle.DrawO6
import ConwayThrackle.DrawNoTriple
import ConwayThrackle.Sanity

/-!
# The witness on `C₅`: a straight pentagram thrackle

The cycle `C₅` drawn with straight segments as a pentagram: the vertex `k` at the point `q_{2k}` of
the convex pentagon `q₀ = (0, 4)`, `q₁ = (4, 1)`, `q₂ = (2, -3)`, `q₃ = (-2, -3)`, `q₄ = (-4, 1)`,
the edge `s(k, k + 1)` the segment from the vertex `k` to the vertex `k + 1`. Two segments with a
common end meet only there; the five pairs of independent segments cross once, at interior
parameters, with independent velocities (each meeting point solved exactly). `pentaThrackle` is this
thrackle; `NoTriple` holds on five vertices (`noTriple_of_card_le_five`), so `O6cyc` gives (K) for
its pattern and `rankParity_drawing` applies (`pentagram_witness`).
-/

namespace ConwayThrackle.Draw

open Set

/-- The adjacent pairs of `C₅`. -/
theorem cyc5_sym2 (a b : Fin 5) (h : (SimpleGraph.cycleGraph 5).Adj a b) :
    s(a, b) = s(0, 1) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨ s(a, b) = s(3, 4) ∨
      s(a, b) = s(4, 0) := by
  rw [SimpleGraph.cycleGraph_adj] at h
  revert h
  fin_cases a <;> fin_cases b <;> decide

/-- The edges of `C₅`. -/
theorem cyc5_edge (e : (SimpleGraph.cycleGraph 5).edgeSet) :
    (e : Sym2 (Fin 5)) = s(0, 1) ∨ (e : Sym2 (Fin 5)) = s(1, 2) ∨ (e : Sym2 (Fin 5)) = s(2, 3) ∨
      (e : Sym2 (Fin 5)) = s(3, 4) ∨ (e : Sym2 (Fin 5)) = s(4, 0) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b => exact cyc5_sym2 a b ((SimpleGraph.mem_edgeSet _).1 he)

/-- The points of the vertices. -/
noncomputable def penPos : Fin 5 → Plane := ![pt 0 4, pt 2 (-3), pt (-4) 1, pt 4 1, pt (-2) (-3)]

/-- The arcs: the segment from the vertex `k` to the vertex `k + 1`. -/
noncomputable def penArc (e : (SimpleGraph.cycleGraph 5).edgeSet) : ℝ → Plane :=
  if (e : Sym2 (Fin 5)) = s(0, 1) then seg (pt 0 4) (pt 2 (-3))
  else if (e : Sym2 (Fin 5)) = s(1, 2) then seg (pt 2 (-3)) (pt (-4) 1)
  else if (e : Sym2 (Fin 5)) = s(2, 3) then seg (pt (-4) 1) (pt 4 1)
  else if (e : Sym2 (Fin 5)) = s(3, 4) then seg (pt 4 1) (pt (-2) (-3))
  else seg (pt (-2) (-3)) (pt 0 4)

theorem penArc_0 {e : (SimpleGraph.cycleGraph 5).edgeSet} (h : (e : Sym2 (Fin 5)) = s(0, 1)) :
    penArc e = seg (pt 0 4) (pt 2 (-3)) := by
  simp [penArc, h]

theorem penArc_1 {e : (SimpleGraph.cycleGraph 5).edgeSet} (h : (e : Sym2 (Fin 5)) = s(1, 2)) :
    penArc e = seg (pt 2 (-3)) (pt (-4) 1) := by
  simp [penArc, h]

theorem penArc_2 {e : (SimpleGraph.cycleGraph 5).edgeSet} (h : (e : Sym2 (Fin 5)) = s(2, 3)) :
    penArc e = seg (pt (-4) 1) (pt 4 1) := by
  simp [penArc, h]

theorem penArc_3 {e : (SimpleGraph.cycleGraph 5).edgeSet} (h : (e : Sym2 (Fin 5)) = s(3, 4)) :
    penArc e = seg (pt 4 1) (pt (-2) (-3)) := by
  simp [penArc, h]

theorem penArc_4 {e : (SimpleGraph.cycleGraph 5).edgeSet} (h : (e : Sym2 (Fin 5)) = s(4, 0)) :
    penArc e = seg (pt (-2) (-3)) (pt 0 4) := by
  simp [penArc, h]

theorem penArc_seg (e : (SimpleGraph.cycleGraph 5).edgeSet) :
    ∃ a b : Plane, a ≠ b ∧ penArc e = seg a b := by
  rcases cyc5_edge e with h | h | h | h | h
  · exact ⟨_, _, by rw [Ne, pt_eq_iff]; norm_num, penArc_0 h⟩
  · exact ⟨_, _, by rw [Ne, pt_eq_iff]; norm_num, penArc_1 h⟩
  · exact ⟨_, _, by rw [Ne, pt_eq_iff]; norm_num, penArc_2 h⟩
  · exact ⟨_, _, by rw [Ne, pt_eq_iff]; norm_num, penArc_3 h⟩
  · exact ⟨_, _, by rw [Ne, pt_eq_iff]; norm_num, penArc_4 h⟩

/-- Two vectors with a nonzero cross product are linearly independent. -/
theorem pt_pair_indep {a b c d : ℝ} (h : a * d - b * c ≠ 0) :
    LinearIndependent ℝ ![pt a b, pt c d] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 : s * a + t * c = 0 := by
    have := congrArg (fun p : Plane => p 0) hst
    simpa [pt] using this
  have h1 : s * b + t * d = 0 := by
    have := congrArg (fun p : Plane => p 1) hst
    simpa [pt] using this
  have e1 : s * (a * d - b * c) = 0 := by linear_combination d * h0 - c * h1
  have e2 : t * (a * d - b * c) = 0 := by linear_combination a * h1 - b * h0
  exact ⟨(mul_eq_zero.1 e1).resolve_right h, (mul_eq_zero.1 e2).resolve_right h⟩

theorem pen_inter_01 :
    seg (pt 0 4) (pt 2 (-3)) '' Icc 0 1 ∩ seg (pt 2 (-3)) (pt (-4) 1) '' Icc 0 1 =
      {pt 2 (-3)} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> linarith
  · rintro rfl
    refine ⟨⟨1, by norm_num, ?_⟩, ⟨0, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

theorem pen_inter_02 :
    seg (pt 0 4) (pt 2 (-3)) '' Icc 0 1 ∩ seg (pt (-4) 1) (pt 4 1) '' Icc 0 1 =
      {pt (6 / 7) 1} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> linarith
  · rintro rfl
    refine ⟨⟨3 / 7, by norm_num, ?_⟩, ⟨17 / 28, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

theorem pen_inter_03 :
    seg (pt 0 4) (pt 2 (-3)) '' Icc 0 1 ∩ seg (pt 4 1) (pt (-2) (-3)) '' Icc 0 1 =
      {pt (34 / 25) (-19 / 25)} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> linarith
  · rintro rfl
    refine ⟨⟨17 / 25, by norm_num, ?_⟩, ⟨11 / 25, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

theorem pen_inter_04 :
    seg (pt 0 4) (pt 2 (-3)) '' Icc 0 1 ∩ seg (pt (-2) (-3)) (pt 0 4) '' Icc 0 1 =
      {pt 0 4} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> linarith
  · rintro rfl
    refine ⟨⟨0, by norm_num, ?_⟩, ⟨1, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

theorem pen_inter_12 :
    seg (pt 2 (-3)) (pt (-4) 1) '' Icc 0 1 ∩ seg (pt (-4) 1) (pt 4 1) '' Icc 0 1 =
      {pt (-4) 1} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> linarith
  · rintro rfl
    refine ⟨⟨1, by norm_num, ?_⟩, ⟨0, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

theorem pen_inter_13 :
    seg (pt 2 (-3)) (pt (-4) 1) '' Icc 0 1 ∩ seg (pt 4 1) (pt (-2) (-3)) '' Icc 0 1 =
      {pt 0 (-5 / 3)} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> linarith
  · rintro rfl
    refine ⟨⟨1 / 3, by norm_num, ?_⟩, ⟨2 / 3, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

theorem pen_inter_14 :
    seg (pt 2 (-3)) (pt (-4) 1) '' Icc 0 1 ∩ seg (pt (-2) (-3)) (pt 0 4) '' Icc 0 1 =
      {pt (-34 / 25) (-19 / 25)} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> linarith
  · rintro rfl
    refine ⟨⟨14 / 25, by norm_num, ?_⟩, ⟨8 / 25, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

theorem pen_inter_23 :
    seg (pt (-4) 1) (pt 4 1) '' Icc 0 1 ∩ seg (pt 4 1) (pt (-2) (-3)) '' Icc 0 1 =
      {pt 4 1} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> linarith
  · rintro rfl
    refine ⟨⟨1, by norm_num, ?_⟩, ⟨0, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

theorem pen_inter_24 :
    seg (pt (-4) 1) (pt 4 1) '' Icc 0 1 ∩ seg (pt (-2) (-3)) (pt 0 4) '' Icc 0 1 =
      {pt (-6 / 7) 1} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> linarith
  · rintro rfl
    refine ⟨⟨11 / 28, by norm_num, ?_⟩, ⟨4 / 7, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

theorem pen_inter_34 :
    seg (pt 4 1) (pt (-2) (-3)) '' Icc 0 1 ∩ seg (pt (-2) (-3)) (pt 0 4) '' Icc 0 1 =
      {pt (-2) (-3)} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> linarith
  · rintro rfl
    refine ⟨⟨1, by norm_num, ?_⟩, ⟨0, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

theorem penArc_ends (e : (SimpleGraph.cycleGraph 5).edgeSet) (x : Fin 5) :
    x ∈ (e : Sym2 (Fin 5)) ↔ (penPos x = penArc e 0 ∨ penPos x = penArc e 1) := by
  rcases cyc5_edge e with h | h | h | h | h <;>
  · rw [h]
    first | rw [penArc_0 h] | rw [penArc_1 h] | rw [penArc_2 h] | rw [penArc_3 h] | rw [penArc_4 h]
    fin_cases x <;> simp [penPos, seg_pt, pt_eq_iff] <;> norm_num

theorem penArc_avoids (e : (SimpleGraph.cycleGraph 5).edgeSet) (x : Fin 5) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hx : penArc e t = penPos x) : x ∈ (e : Sym2 (Fin 5)) := by
  obtain ⟨h0, h1⟩ := ht
  rcases cyc5_edge e with h | h | h | h | h <;>
  · rw [h]
    first | rw [penArc_0 h] at hx | rw [penArc_1 h] at hx | rw [penArc_2 h] at hx |
      rw [penArc_3 h] at hx | rw [penArc_4 h] at hx
    fin_cases x <;>
      first
      | (simp; done)
      | (exfalso; norm_num [penPos, seg_pt, pt_eq_iff] at hx; done)
      | (exfalso; norm_num [penPos, seg_pt, pt_eq_iff] at hx; linarith [hx.1, hx.2])

/-- **The straight pentagram drawing of `C₅`**: a thrackle. -/
noncomputable def pentaThrackle : Thrackle (SimpleGraph.cycleGraph 5) where
  pos := penPos
  arc := penArc
  pos_injective := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [penPos, pt_eq_iff] at h
  arc_smooth e := by
    obtain ⟨a, b, -, h⟩ := penArc_seg e
    rw [h]
    exact seg_contDiff a b
  arc_injOn e := by
    obtain ⟨a, b, hab, h⟩ := penArc_seg e
    rw [h]
    exact seg_injOn hab
  arc_regular e t _ := by
    obtain ⟨a, b, hab, h⟩ := penArc_seg e
    rw [h, deriv_seg]
    exact sub_ne_zero.mpr hab.symm
  arc_ends := penArc_ends
  arc_avoids e x t ht hx := penArc_avoids e x t ht hx
  meet_once e f hef := by
    have key : ∀ e f : (SimpleGraph.cycleGraph 5).edgeSet,
        (e : Sym2 (Fin 5)) = (f : Sym2 (Fin 5)) → e = f := fun e f h => Subtype.ext h
    rcases cyc5_edge e with he | he | he | he | he <;>
      rcases cyc5_edge f with hf | hf | hf | hf | hf
    · exact absurd (key e f (he.trans hf.symm)) hef
    · refine ⟨pt 2 (-3), by rw [penArc_0 he, penArc_1 hf, pen_inter_01],
        Or.inl ⟨1, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · refine ⟨pt (6 / 7) 1, by rw [penArc_0 he, penArc_2 hf, pen_inter_02],
        Or.inr
        ⟨3 / 7, by norm_num, 17 / 28, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [penArc_0 he, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_2 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_0 he, penArc_2 hf, deriv_seg, deriv_seg, sub_pt, sub_pt]
        exact pt_pair_indep (by norm_num)
    · refine ⟨pt (34 / 25) (-19 / 25), by rw [penArc_0 he, penArc_3 hf, pen_inter_03],
        Or.inr
        ⟨17 / 25, by norm_num, 11 / 25, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [penArc_0 he, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_3 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_0 he, penArc_3 hf, deriv_seg, deriv_seg, sub_pt, sub_pt]
        exact pt_pair_indep (by norm_num)
    · refine ⟨pt 0 4, by rw [penArc_0 he, penArc_4 hf, pen_inter_04],
        Or.inl ⟨0, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · refine ⟨pt 2 (-3), by rw [penArc_1 he, penArc_0 hf, inter_comm, pen_inter_01],
        Or.inl ⟨1, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · exact absurd (key e f (he.trans hf.symm)) hef
    · refine ⟨pt (-4) 1, by rw [penArc_1 he, penArc_2 hf, pen_inter_12],
        Or.inl ⟨2, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · refine ⟨pt 0 (-5 / 3), by rw [penArc_1 he, penArc_3 hf, pen_inter_13],
        Or.inr
        ⟨1 / 3, by norm_num, 2 / 3, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [penArc_1 he, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_3 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_1 he, penArc_3 hf, deriv_seg, deriv_seg, sub_pt, sub_pt]
        exact pt_pair_indep (by norm_num)
    · refine ⟨pt (-34 / 25) (-19 / 25), by rw [penArc_1 he, penArc_4 hf, pen_inter_14],
        Or.inr
        ⟨14 / 25, by norm_num, 8 / 25, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [penArc_1 he, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_4 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_1 he, penArc_4 hf, deriv_seg, deriv_seg, sub_pt, sub_pt]
        exact pt_pair_indep (by norm_num)
    · refine ⟨pt (6 / 7) 1, by rw [penArc_2 he, penArc_0 hf, inter_comm, pen_inter_02],
        Or.inr
        ⟨17 / 28, by norm_num, 3 / 7, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [penArc_2 he, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_0 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_2 he, penArc_0 hf, deriv_seg, deriv_seg, sub_pt, sub_pt]
        exact pt_pair_indep (by norm_num)
    · refine ⟨pt (-4) 1, by rw [penArc_2 he, penArc_1 hf, inter_comm, pen_inter_12],
        Or.inl ⟨2, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · exact absurd (key e f (he.trans hf.symm)) hef
    · refine ⟨pt 4 1, by rw [penArc_2 he, penArc_3 hf, pen_inter_23],
        Or.inl ⟨3, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · refine ⟨pt (-6 / 7) 1, by rw [penArc_2 he, penArc_4 hf, pen_inter_24],
        Or.inr
        ⟨11 / 28, by norm_num, 4 / 7, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [penArc_2 he, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_4 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_2 he, penArc_4 hf, deriv_seg, deriv_seg, sub_pt, sub_pt]
        exact pt_pair_indep (by norm_num)
    · refine ⟨pt (34 / 25) (-19 / 25), by rw [penArc_3 he, penArc_0 hf, inter_comm, pen_inter_03],
        Or.inr
        ⟨11 / 25, by norm_num, 17 / 25, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [penArc_3 he, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_0 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_3 he, penArc_0 hf, deriv_seg, deriv_seg, sub_pt, sub_pt]
        exact pt_pair_indep (by norm_num)
    · refine ⟨pt 0 (-5 / 3), by rw [penArc_3 he, penArc_1 hf, inter_comm, pen_inter_13],
        Or.inr
        ⟨2 / 3, by norm_num, 1 / 3, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [penArc_3 he, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_1 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_3 he, penArc_1 hf, deriv_seg, deriv_seg, sub_pt, sub_pt]
        exact pt_pair_indep (by norm_num)
    · refine ⟨pt 4 1, by rw [penArc_3 he, penArc_2 hf, inter_comm, pen_inter_23],
        Or.inl ⟨3, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · exact absurd (key e f (he.trans hf.symm)) hef
    · refine ⟨pt (-2) (-3), by rw [penArc_3 he, penArc_4 hf, pen_inter_34],
        Or.inl ⟨4, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · refine ⟨pt 0 4, by rw [penArc_4 he, penArc_0 hf, inter_comm, pen_inter_04],
        Or.inl ⟨0, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · refine ⟨pt (-34 / 25) (-19 / 25), by rw [penArc_4 he, penArc_1 hf, inter_comm, pen_inter_14],
        Or.inr
        ⟨8 / 25, by norm_num, 14 / 25, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [penArc_4 he, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_1 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_4 he, penArc_1 hf, deriv_seg, deriv_seg, sub_pt, sub_pt]
        exact pt_pair_indep (by norm_num)
    · refine ⟨pt (-6 / 7) 1, by rw [penArc_4 he, penArc_2 hf, inter_comm, pen_inter_24],
        Or.inr
        ⟨4 / 7, by norm_num, 11 / 28, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [penArc_4 he, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_2 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [penArc_4 he, penArc_2 hf, deriv_seg, deriv_seg, sub_pt, sub_pt]
        exact pt_pair_indep (by norm_num)
    · refine ⟨pt (-2) (-3), by rw [penArc_4 he, penArc_3 hf, inter_comm, pen_inter_34],
        Or.inl ⟨4, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · exact absurd (key e f (he.trans hf.symm)) hef

/-- **The witness on `C₅`**: a smooth thrackle of `C₅` without triple points, whose pattern
satisfies (K) by `O6cyc`; the hypotheses of `rankParity_drawing` are satisfiable. -/
theorem pentagram_witness :
    ∃ (T : Thrackle (SimpleGraph.cycleGraph 5)) (hT : NoTriple T),
      RankParity.CondK (cyclePattern T (by norm_num) hT) :=
  ⟨pentaThrackle, noTriple_of_card_le_five pentaThrackle (by simp),
    O6cyc 5 le_rfl pentaThrackle _⟩

end ConwayThrackle.Draw
