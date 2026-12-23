import ConwayThrackle.DrawCross

set_option autoImplicit false

/-!
# A thrackle with a triple point

Every two edges meet exactly once, at the origin, transversally (`triple : Thrackle tg`). The
crossings of the edge `0` with the edges `1` and `2` have the same parameter `1/2` (`triple_tie`),
so the order of Filković's Definition 2.1 read off the drawing by crossing parameters is not linear
here, and `NoTriple triple` fails (`not_noTriple`).

Proofs by cases on the fixed object of constant size: `dcross_ne` (the cross products `dⱼ × dₖ`, `j
≠ k`, are nonzero; `fin_cases` over `Fin 3 × Fin 3`) and `dir_ne_zero` (`fin_cases` over `Fin 3`).
-/

namespace ConwayThrackle.Draw.Triple

open Set

/-- Vertices of `3K₂`: `(k, false)` and `(k, true)` are the ends of the edge `k`. -/
abbrev TV : Type := Fin 3 × Bool

/-- The graph `3K₂`. -/
def tg : SimpleGraph TV where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun p q (h : p.1 = q.1 ∧ p.2 ≠ q.2) =>
    (⟨h.1.symm, h.2.symm⟩ : q.1 = p.1 ∧ q.2 ≠ p.2)⟩
  loopless := ⟨fun p (h : p.1 = p.1 ∧ p.2 ≠ p.2) => h.2 rfl⟩

theorem tg_adj {p q : TV} : tg.Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl

/-- First coordinates of the directions. -/
def cx : Fin 3 → ℝ := ![1, 0, 1]

/-- Second coordinates of the directions. -/
def cy : Fin 3 → ℝ := ![0, 1, 1]

/-- The direction of the edge `k`. -/
noncomputable def dir (k : Fin 3) : Plane := !₂[cx k, cy k]

theorem dir_zero (k : Fin 3) : dir k 0 = cx k := rfl

theorem dir_one (k : Fin 3) : dir k 1 = cy k := rfl

theorem dcross_ne {j k : Fin 3} (h : j ≠ k) : cx j * cy k - cy j * cx k ≠ 0 := by
  fin_cases j <;> fin_cases k <;> simp_all [cx, cy]

theorem dir_ne_zero (k : Fin 3) : dir k ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [dir_zero, dir_one, PiLp.zero_apply] at h0 h1
  fin_cases k <;> simp_all [cx, cy]

/-- Different directions are linearly independent. -/
theorem dlin {j k : Fin 3} (h : j ≠ k) {a b : ℝ} (hab : a • dir j = b • dir k) : a = 0 ∧ b = 0 := by
  have h0 := congrArg (fun v : Plane => v 0) hab
  have h1 := congrArg (fun v : Plane => v 1) hab
  simp only [PiLp.smul_apply, smul_eq_mul, dir_zero, dir_one] at h0 h1
  have hD := dcross_ne h
  constructor
  · have : a * (cx j * cy k - cy j * cx k) = 0 := by linear_combination cy k * h0 - cx k * h1
    exact (mul_eq_zero.1 this).resolve_right hD
  · have : b * (cx j * cy k - cy j * cx k) = 0 := by linear_combination cy j * h0 - cx j * h1
    exact (mul_eq_zero.1 this).resolve_right hD

/-- `+1` for `true`, `-1` for `false`. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

theorem sg_ne_zero (b : Bool) : sg b ≠ 0 := by cases b <;> simp [sg]

/-- The point of a vertex. -/
noncomputable def pos (p : TV) : Plane := sg p.2 • dir p.1

/-- The index of an edge (the common first component of its ends). -/
def idx : Sym2 TV → Fin 3 :=
  Sym2.lift ⟨fun p q => if p.1 = q.1 then p.1 else 0, fun p q => by
    change (if p.1 = q.1 then p.1 else 0) = (if q.1 = p.1 then q.1 else 0)
    by_cases h : p.1 = q.1
    · rw [if_pos h, if_pos h.symm, h]
    · rw [if_neg h, if_neg (Ne.symm h)]⟩

theorem edge_eq (e : tg.edgeSet) : (e : Sym2 TV) = s((idx e, false), (idx e, true)) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h p q =>
    rw [SimpleGraph.mem_edgeSet, tg_adj] at he
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    obtain ⟨h1, h2⟩ := he
    simp only at h1 h2
    subst h1
    have hi : idx s((p1, p2), (p1, q2)) = p1 := by simp [idx]
    change s((p1, p2), (p1, q2)) =
      s((idx s((p1, p2), (p1, q2)), false), (idx s((p1, p2), (p1, q2)), true))
    rw [hi]
    cases p2 <;> cases q2 <;> simp_all [Sym2.eq_swap]

theorem mem_edge (e : tg.edgeSet) (x : TV) : x ∈ (e : Sym2 TV) ↔ x.1 = idx e := by
  obtain ⟨x1, x2⟩ := x
  have h := edge_eq e
  constructor
  · intro hx
    rw [h, Sym2.mem_iff] at hx
    rcases hx with hx | hx <;> simp only [Prod.mk.injEq] at hx <;> exact hx.1
  · intro hx
    simp only at hx
    rw [h, Sym2.mem_iff]
    cases x2 <;> simp [hx]

theorem idx_inj {e f : tg.edgeSet} (h : idx e = idx f) : e = f := by
  apply Subtype.ext
  rw [edge_eq e, edge_eq f, h]

/-- The arc of an edge: the segment from `-d` to `d`. -/
noncomputable def arc (e : tg.edgeSet) (t : ℝ) : Plane := (2 * t - 1) • dir (idx e)

theorem hasDerivAt_arc (e : tg.edgeSet) (t : ℝ) :
    HasDerivAt (arc e) ((2 : ℝ) • dir (idx e)) t := by
  have h := (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1).smul_const (dir (idx e))
  have hf : arc e = fun y => (2 * id y - 1) • dir (idx e) := rfl
  rw [hf, show (2 : ℝ) • dir (idx e) = (2 * 1 : ℝ) • dir (idx e) by norm_num]
  exact h

theorem pos_eq_arc_iff {k j : Fin 3} {b : Bool} {c : ℝ} :
    sg b • dir j = c • dir k → j = k := by
  intro h
  by_contra hjk
  exact sg_ne_zero b (dlin hjk h).1

/-- **The drawing.** -/
noncomputable def triple : Thrackle tg where
  pos := pos
  arc := arc
  pos_injective := by
    rintro ⟨j, a⟩ ⟨k, b⟩ h
    simp only [pos] at h
    have hjk : j = k := pos_eq_arc_iff h
    subst hjk
    have := smul_left_injective ℝ (dir_ne_zero j) h
    cases a <;> cases b <;> simp_all [sg] <;> norm_num at this
  arc_smooth e := by
    unfold arc
    fun_prop
  arc_injOn e := by
    intro s _ t _ h
    have := smul_left_injective ℝ (dir_ne_zero (idx e)) h
    linarith
  arc_regular e t _ := by
    rw [(hasDerivAt_arc e t).deriv]
    exact smul_ne_zero two_ne_zero (dir_ne_zero _)
  arc_ends e x := by
    rw [mem_edge]
    obtain ⟨j, b⟩ := x
    simp only [pos, arc]
    constructor
    · rintro rfl
      cases b
      · left; norm_num [sg]
      · right; norm_num [sg]
    · rintro (h | h)
      · exact pos_eq_arc_iff h
      · exact pos_eq_arc_iff h
  arc_avoids e x t _ h := by
    rw [mem_edge]
    obtain ⟨j, b⟩ := x
    simp only [pos, arc] at h ⊢
    by_contra hjk
    exact sg_ne_zero b (dlin hjk h.symm).1
  meet_once e f hne := by
    have hidx : idx e ≠ idx f := fun h => hne (idx_inj h)
    refine ⟨0, ?_, Or.inr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
      by simp [arc], by simp [arc], ?_⟩⟩
    · ext z
      simp only [mem_inter_iff, mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨⟨s, -, rfl⟩, ⟨t, -, ht⟩⟩
        have := (dlin hidx (by simpa [arc] using ht.symm)).1
        simp [arc, this]
      · rintro rfl
        exact ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [arc]⟩,
          ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [arc]⟩⟩
    · rw [(hasDerivAt_arc e _).deriv, (hasDerivAt_arc f _).deriv, LinearIndependent.pair_iff]
      intro a b hab
      have h' : (a * 2) • dir (idx e) = (-(b * 2)) • dir (idx f) := by
        rw [neg_smul, eq_neg_iff_add_eq_zero, ← smul_smul, ← smul_smul]
        exact hab
      have := dlin hidx h'
      constructor <;> linarith [this.1, this.2]

/-- The edge `k`. -/
def E (k : Fin 3) : tg.edgeSet := ⟨s((k, false), (k, true)), by
  rw [SimpleGraph.mem_edgeSet, tg_adj]; exact ⟨rfl, by simp⟩⟩

theorem idx_E (k : Fin 3) : idx (E k) = k := by simp [E, idx]

theorem indep_E {j k : Fin 3} (h : j ≠ k) : (dgraphOf tg).Indep (E j) (E k) := by
  rw [indep_iff]
  refine ⟨fun he => h (by rw [← idx_E j, ← idx_E k, he]), fun x hx hy => ?_⟩
  rw [mem_edge, idx_E] at hx hy
  exact h (hx.symm.trans hy)

/-- **The tie.** On the edge `0` the crossings with the edges `1` and `2` have the same parameter
`1/2`. -/
theorem triple_tie :
    crossParam triple (E 0) (E 1) = 1 / 2 ∧ crossParam triple (E 0) (E 2) = 1 / 2 := by
  have hmem : ∀ k : Fin 3, triple.arc (E 0) (1 / 2) ∈ triple.arc (E k) '' Icc 0 1 := fun k =>
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [triple, arc]⟩
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨((crossAt_iff triple (indep_E (by decide)) h12).1 (hmem 1)).symm,
    ((crossAt_iff triple (indep_E (by decide)) h12).1 (hmem 2)).symm⟩

/-- **The drawing has a triple point**: the origin lies on the three arcs and is the point of no
vertex. -/
theorem not_noTriple : ¬ NoTriple triple := by
  intro hT
  have hmem : ∀ k : Fin 3, (0 : Plane) ∈ triple.arc (E k) '' Icc 0 1 := fun k =>
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by simp [triple, arc]⟩
  obtain ⟨x, hx⟩ := hT (E 0) (E 1) (E 2) (indep_E (by decide)).1 (indep_E (by decide)).1
    (indep_E (by decide)).1 ⟨⟨hmem 0, hmem 1⟩, hmem 2⟩
  exact smul_ne_zero (sg_ne_zero x.2) (dir_ne_zero x.1) hx

end ConwayThrackle.Draw.Triple
