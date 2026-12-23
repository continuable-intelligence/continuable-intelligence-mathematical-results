import ConwayThrackle.Statement
import ConwayThrackle.RankParity

set_option autoImplicit false

/-!
# Sanity checks for the statements

* `witness_main`: the hypothesis of `Statement` has a model with edges and a proper crossing: the
  path `0 - 1 - 2 - 3` drawn with straight segments as a `Z`, the first and the last segment
  crossing at `(1, 1)`.
* `pentagram_condK`: the hypothesis (K) of `RankParity.RankParityStatement` has a model, the
  crossing pattern of the pentagram drawing of `C₅` (a fixed certificate, checked by `decide`).
* `pentagram_rank_two`, `pentagram_rank_three`: the identity at `n = 5` for `d = 2` and `d = n - 2`
  on this pattern (checks).
* `flipped_not_identity`, `flipped_not_condK`: reversing the order along one edge of the pentagram
  pattern gives a pattern on `C₅` (with the same signs) for which the identity fails, and (K) fails
  too; so (K) carries the identity, it is not vacuous for it.
* `indep_iff`: on `Cₙ`, `n ≥ 3`, edges `aᵢ, aⱼ` with `i < j` are independent iff `2 ≤ j - i ≤ n -
  2`.
-/

namespace ConwayThrackle

open Set
open scoped ContDiff

/-! ## The path on four vertices drawn as a `Z` -/

/-- The point `(x, y)` of `ℝ²`. -/
noncomputable def pt (x y : ℝ) : Plane := !₂[x, y]

lemma pt_eq_iff {a b c d : ℝ} : pt a b = pt c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h0 : a = c := by simpa [pt] using congrArg (fun p : Plane => p 0) h
    have h1 : b = d := by simpa [pt] using congrArg (fun p : Plane => p 1) h
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The straight segment from `a` to `b`, parametrised by `[0, 1]`. -/
noncomputable def seg (a b : Plane) (t : ℝ) : Plane := a + t • (b - a)

lemma seg_hasDerivAt (a b : Plane) (t : ℝ) : HasDerivAt (seg a b) (b - a) t := by
  have h := ((hasDerivAt_id t).smul_const (b - a)).const_add a
  rw [one_smul] at h
  exact h

lemma deriv_seg (a b : Plane) (t : ℝ) : deriv (seg a b) t = b - a :=
  (seg_hasDerivAt a b t).deriv

lemma seg_contDiff (a b : Plane) : ContDiff ℝ ∞ (seg a b) := by
  unfold seg
  fun_prop

lemma seg_injOn {a b : Plane} (h : a ≠ b) : InjOn (seg a b) (Icc 0 1) := by
  intro s _ t _ hst
  have : s • (b - a) = t • (b - a) := by simpa [seg] using hst
  exact smul_left_injective ℝ (sub_ne_zero.mpr h.symm) this

lemma seg_pt (a b c d t : ℝ) :
    seg (pt a b) (pt c d) t = pt (a + t * (c - a)) (b + t * (d - b)) := by
  ext i
  fin_cases i <;> simp [seg, pt]

lemma sub_pt (a b c d : ℝ) : pt c d - pt a b = pt (c - a) (d - b) := by
  ext i
  fin_cases i <;> simp [pt]

/-- The path `0 - 1 - 2 - 3`. -/
def zGraph : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}

lemma zGraph_edge (e : zGraph.edgeSet) :
    (e : Sym2 (Fin 4)) = s(0, 1) ∨ (e : Sym2 (Fin 4)) = s(1, 2) ∨ (e : Sym2 (Fin 4)) = s(2, 3) := by
  obtain ⟨e, he⟩ := e
  simp only [zGraph, SimpleGraph.edgeSet_fromEdgeSet, mem_sdiff, mem_insert_iff,
    mem_singleton_iff] at he
  exact he.1

/-- The points of the vertices: `(0, 0)`, `(2, 2)`, `(2, 0)`, `(0, 2)`. -/
noncomputable def zPos : Fin 4 → Plane := ![pt 0 0, pt 2 2, pt 2 0, pt 0 2]

/-- The arcs: the segments `(0,0)–(2,2)`, `(2,2)–(2,0)`, `(2,0)–(0,2)`. -/
noncomputable def zArc (e : zGraph.edgeSet) : ℝ → Plane :=
  if (e : Sym2 (Fin 4)) = s(0, 1) then seg (pt 0 0) (pt 2 2)
  else if (e : Sym2 (Fin 4)) = s(1, 2) then seg (pt 2 2) (pt 2 0)
  else seg (pt 2 0) (pt 0 2)

lemma zArc_01 {e : zGraph.edgeSet} (h : (e : Sym2 (Fin 4)) = s(0, 1)) :
    zArc e = seg (pt 0 0) (pt 2 2) := by
  simp [zArc, h]

lemma zArc_12 {e : zGraph.edgeSet} (h : (e : Sym2 (Fin 4)) = s(1, 2)) :
    zArc e = seg (pt 2 2) (pt 2 0) := by
  simp [zArc, h]

lemma zArc_23 {e : zGraph.edgeSet} (h : (e : Sym2 (Fin 4)) = s(2, 3)) :
    zArc e = seg (pt 2 0) (pt 0 2) := by
  simp [zArc, h]

/-- Every arc of the `Z` is a segment between two distinct points. -/
lemma zArc_seg (e : zGraph.edgeSet) : ∃ a b : Plane, a ≠ b ∧ zArc e = seg a b := by
  rcases zGraph_edge e with h | h | h
  · exact ⟨_, _, by rw [Ne, pt_eq_iff]; norm_num, zArc_01 h⟩
  · exact ⟨_, _, by rw [Ne, pt_eq_iff]; norm_num, zArc_12 h⟩
  · exact ⟨_, _, by rw [Ne, pt_eq_iff]; norm_num, zArc_23 h⟩

lemma inter_01_12 :
    seg (pt 0 0) (pt 2 2) '' Icc 0 1 ∩ seg (pt 2 2) (pt 2 0) '' Icc 0 1 = {pt 2 2} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
  · rintro rfl
    refine ⟨⟨1, by norm_num, ?_⟩, ⟨0, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

lemma inter_12_23 :
    seg (pt 2 2) (pt 2 0) '' Icc 0 1 ∩ seg (pt 2 0) (pt 0 2) '' Icc 0 1 = {pt 2 0} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
  · rintro rfl
    refine ⟨⟨1, by norm_num, ?_⟩, ⟨0, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

lemma inter_01_23 :
    seg (pt 0 0) (pt 2 2) '' Icc 0 1 ∩ seg (pt 2 0) (pt 0 2) '' Icc 0 1 = {pt 1 1} := by
  ext q
  simp only [mem_inter_iff, mem_image, mem_singleton_iff]
  constructor
  · rintro ⟨⟨s, hs, rfl⟩, ⟨t, ht, h⟩⟩
    rw [seg_pt, seg_pt, pt_eq_iff] at h
    rw [seg_pt, pt_eq_iff]
    obtain ⟨h1, h2⟩ := h
    constructor <;> nlinarith [ht.1, ht.2, hs.1, hs.2]
  · rintro rfl
    refine ⟨⟨1 / 2, by norm_num, ?_⟩, ⟨1 / 2, by norm_num, ?_⟩⟩ <;>
      · rw [seg_pt, pt_eq_iff]; norm_num

/-- The two crossing segments have linearly independent velocities `(2, 2)` and `(-2, 2)`. -/
lemma crossing_independent :
    LinearIndependent ℝ ![pt 2 2 - pt 0 0, pt 0 2 - pt 2 0] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rw [sub_pt, sub_pt] at hst
  have h0 := congrArg (fun p : Plane => p 0) hst
  have h1 := congrArg (fun p : Plane => p 1) hst
  simp [pt] at h0 h1
  constructor <;> linarith

lemma zArc_ends (e : zGraph.edgeSet) (x : Fin 4) :
    x ∈ (e : Sym2 (Fin 4)) ↔ (zPos x = zArc e 0 ∨ zPos x = zArc e 1) := by
  rcases zGraph_edge e with h | h | h <;>
  · rw [h]
    first | rw [zArc_01 h] | rw [zArc_12 h] | rw [zArc_23 h]
    fin_cases x <;> simp [zPos, seg_pt, pt_eq_iff]

lemma zArc_avoids (e : zGraph.edgeSet) (x : Fin 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : zArc e t = zPos x) : x ∈ (e : Sym2 (Fin 4)) := by
  obtain ⟨h0, h1⟩ := ht
  rcases zGraph_edge e with h | h | h <;>
  · rw [h]
    first | rw [zArc_01 h] at hx | rw [zArc_12 h] at hx | rw [zArc_23 h] at hx
    fin_cases x <;> simp [zPos, seg_pt, pt_eq_iff] at hx ⊢ <;> linarith [hx.1, hx.2]

/-- The `Z` drawing of the path `0 - 1 - 2 - 3`: a thrackle with a proper transverse crossing. -/
noncomputable def zThrackle : Thrackle zGraph where
  pos := zPos
  arc := zArc
  pos_injective := by
    intro a b h
    fin_cases a <;> fin_cases b <;> first | rfl | norm_num [zPos, pt_eq_iff] at h
  arc_smooth e := by
    obtain ⟨a, b, -, h⟩ := zArc_seg e
    rw [h]
    exact seg_contDiff a b
  arc_injOn e := by
    obtain ⟨a, b, hab, h⟩ := zArc_seg e
    rw [h]
    exact seg_injOn hab
  arc_regular e t _ := by
    obtain ⟨a, b, hab, h⟩ := zArc_seg e
    rw [h, deriv_seg]
    exact sub_ne_zero.mpr hab.symm
  arc_ends := zArc_ends
  arc_avoids e x t ht hx := zArc_avoids e x t ht hx
  meet_once e f hef := by
    have key : ∀ e f : zGraph.edgeSet, (e : Sym2 (Fin 4)) = (f : Sym2 (Fin 4)) → e = f :=
      fun e f h => Subtype.ext h
    rcases zGraph_edge e with he | he | he <;> rcases zGraph_edge f with hf | hf | hf
    · exact absurd (key e f (he.trans hf.symm)) hef
    · refine ⟨pt 2 2, by rw [zArc_01 he, zArc_12 hf, inter_01_12], Or.inl ⟨1, ?_, ?_, rfl⟩⟩ <;>
        simp [he, hf]
    · refine ⟨pt 1 1, by rw [zArc_01 he, zArc_23 hf, inter_01_23], Or.inr
        ⟨1 / 2, by norm_num, 1 / 2, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [zArc_01 he, seg_pt, pt_eq_iff]; norm_num
      · rw [zArc_23 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [zArc_01 he, zArc_23 hf, deriv_seg, deriv_seg]
        exact crossing_independent
    · refine ⟨pt 2 2, by rw [zArc_12 he, zArc_01 hf, inter_comm, inter_01_12],
        Or.inl ⟨1, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · exact absurd (key e f (he.trans hf.symm)) hef
    · refine ⟨pt 2 0, by rw [zArc_12 he, zArc_23 hf, inter_12_23], Or.inl ⟨2, ?_, ?_, rfl⟩⟩ <;>
        simp [he, hf]
    · refine ⟨pt 1 1, by rw [zArc_23 he, zArc_01 hf, inter_comm, inter_01_23], Or.inr
        ⟨1 / 2, by norm_num, 1 / 2, by norm_num, ?_, ?_, ?_⟩⟩
      · rw [zArc_23 he, seg_pt, pt_eq_iff]; norm_num
      · rw [zArc_01 hf, seg_pt, pt_eq_iff]; norm_num
      · rw [zArc_23 he, zArc_01 hf, deriv_seg, deriv_seg, LinearIndependent.pair_symm_iff]
        exact crossing_independent
    · refine ⟨pt 2 0, by rw [zArc_23 he, zArc_12 hf, inter_comm, inter_12_23],
        Or.inl ⟨2, ?_, ?_, rfl⟩⟩ <;> simp [he, hf]
    · exact absurd (key e f (he.trans hf.symm)) hef

/-- Satisfiability of the hypotheses of `Statement`: a thrackle with three edges, one of them
crossing another. -/
theorem witness_main :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (_ : Thrackle G), True :=
  ⟨Fin 4, inferInstance, zGraph, zThrackle, trivial⟩

namespace RankParity

/-- The cyclic successor in values: `v_{k+1}` is `k + 1`, or `0` after `n - 1`. -/
lemma nxt_val {n : ℕ} (k : Fin n) : (nxt k).val = if k.val + 1 = n then 0 else k.val + 1 := by
  unfold nxt
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

/-- On `Cₙ`, `n ≥ 3`, edges `aᵢ, aⱼ` with `i < j` are independent iff their cyclic distance
`d = j - i` satisfies `2 ≤ d ≤ n - 2`. -/
lemma indep_iff {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) (hij : i < j) :
    Indep i j ↔ 2 ≤ j.val - i.val ∧ j.val - i.val ≤ n - 2 := by
  have hi := i.isLt
  have hj := j.isLt
  have hlt : i.val < j.val := hij
  unfold Indep tl hd
  simp only [ne_eq, Fin.ext_iff, nxt_val]
  split_ifs <;>
    (try simp only [not_false_eq_true, and_true, not_true_eq_false, and_false]) <;> omega

/-- The crossing pattern of the pentagram drawing of `C₅` (vertex `vₖ` at the vertex `2k mod 5` of
a regular pentagon): `sgn(aₖ, a_{k+2}) = -1`, `sgn(aₖ, a_{k+3}) = +1`, and `a_{k+2} <_{aₖ} a_{k+3}`.
Read off the straight-line drawing (crossing parameters and sides); a fixed certificate. -/
def pentagram : Pattern 5 where
  sgn e f := if f = e + 2 then -1 else if f = e + 3 then 1 else 0
  lt e f g := decide (f = e + 2 ∧ g = e + 3)
  sgn_unit := by decide
  sgn_anti := by decide
  lt_dom := by decide
  lt_irrefl := by decide
  lt_trans := by decide
  lt_total := by decide

/-- The pentagram pattern satisfies (K): `decide` checks the fixed certificate `pentagram` (one
pattern on `C₅`), not a family. -/
theorem pentagram_condK : CondK pentagram := by
  unfold CondK
  decide

/-- Satisfiability of the hypotheses of `RankParityStatement` (at `n = 5`, `i = 0`, `j = 2`). -/
theorem witness_rankParity :
    ∃ n : ℕ, 5 ≤ n ∧ ∃ P : Pattern n, CondK P ∧ ∃ i j : Fin n, i < j ∧ Indep i j :=
  ⟨5, le_rfl, pentagram, pentagram_condK, 0, 2, by decide, by decide⟩

/-- Check, `n = 5`, `d = 2`: `0 + 1 = (2 - 1)(5 - 2 - 1) + 5` in `ZMod 2`. -/
theorem pentagram_rank_two :
    rank pentagram 0 2 = 0 ∧ rank pentagram 2 0 = 1 ∧
      ((rank pentagram 0 2 + rank pentagram 2 0 : ℕ) : ZMod 2) =
        (((2 - 0 - 1) * (5 - (2 - 0) - 1) + 5 : ℕ) : ZMod 2) := by
  decide

/-- Check, `n = 5`, `d = 3 = n - 2`: `1 + 0 = (3 - 1)(5 - 3 - 1) + 5` in `ZMod 2`. -/
theorem pentagram_rank_three :
    rank pentagram 0 3 = 1 ∧ rank pentagram 3 0 = 0 ∧
      ((rank pentagram 0 3 + rank pentagram 3 0 : ℕ) : ZMod 2) =
        (((3 - 0 - 1) * (5 - (3 - 0) - 1) + 5 : ℕ) : ZMod 2) := by
  decide

/-- The pentagram pattern with the order along `a₀` reversed (`a₃ <_{a₀} a₂`), signs unchanged. -/
def flipped : Pattern 5 where
  sgn := pentagram.sgn
  lt e f g := if e = 0 then decide (f = 3 ∧ g = 2) else decide (f = e + 2 ∧ g = e + 3)
  sgn_unit := pentagram.sgn_unit
  sgn_anti := pentagram.sgn_anti
  lt_dom := by decide
  lt_irrefl := by decide
  lt_trans := by decide
  lt_total := by decide

/-- On `flipped` the identity fails at `(a₀, a₂)`: `1 + 1 ≠ (2 - 1)(5 - 2 - 1) + 5` in `ZMod 2`
(a fixed pattern, checked by `decide`). -/
theorem flipped_not_identity :
    ((rank flipped 0 2 + rank flipped 2 0 : ℕ) : ZMod 2) ≠
      (((2 - 0 - 1) * (5 - (2 - 0) - 1) + 5 : ℕ) : ZMod 2) := by
  decide

theorem flipped_not_condK : ¬ CondK flipped := by
  unfold CondK
  decide

end RankParity

end ConwayThrackle
