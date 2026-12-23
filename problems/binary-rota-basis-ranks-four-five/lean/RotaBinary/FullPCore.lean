import RotaBinary.FullPTransfer
import RotaBinary.PivotN

/-!
# The full-flat law, the column facts and the fixed placement

A frame of
four bases of `𝔽₂⁵`, normalized so that every row has its vectors `2, 3, 4` in a flat `P` of
dimension three, is good under the one fixed placement `fullP_sigma` as soon as the X-entries,
the derived planes of the Y-columns and the classes of the vectors off `P` satisfy the conditions
of `fullP_core`.

* `fullP_off`: two vectors off `P` with their sum off `P` are independent modulo `P`.
* `fullP_row_off`: in a basis whose vectors `2, 3, 4` span `P`, the vectors `0`, `1` and their
  sum lie off `P`.
* `fullP_xcol`, `fullP_meet`: an X-column (one vector off `P`, a basis of `P`) is independent;
  two X-columns with different vectors off `P` meet in `P`.
* `fullP_ycol`, `fullP_ycol_perm`: a Y-column (a basis pair `e, q` of a plane in `P` and two
  vectors `y, y'` off `P` with `y + y'` off `P`) is independent and meets `P` in `span {e, q}`.
* `fullP_sigma`: row 0 in place; row `j + 1` puts its vector `2` in column 0, `3` in column 1,
  `4` in column `j + 2` and its vectors `0`, `1` in the columns `j + 3`, `j + 4` (cyclic on
  `2, 3, 4`).
* **`fullP_core`**: the column normals of `fullP_sigma` are independent
  (`linearIndependent_columnNormal_iff`).

## decide sites

None. `fin_cases` only on one index of `Fin 5`, `Fin 4` or `Fin 3` (a family of constant size),
for the fixed permutations `fullP_sigma`, `fullP_pi3`, `fullP_pi4` and the entries of a column.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

section General

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- Over `𝔽₂` every vector is its own negative. -/
theorem fullP_add_self (v : V) : v + v = 0 := by
  rw [← two_smul (ZMod 2) v, show (2 : ZMod 2) = 0 from rfl, zero_smul]

/-- Two vectors off `P` whose sum is off `P`: no nontrivial combination lies in `P`. -/
theorem fullP_off {P : Submodule (ZMod 2) V} {y y' : V} (hy : y ∉ P) (hy' : y' ∉ P)
    (hyy : y + y' ∉ P) {c d : ZMod 2} (h : c • y + d • y' ∈ P) : c = 0 ∧ d = 0 := by
  rcases zmod_two_zero_or_one c with rfl | rfl <;> rcases zmod_two_zero_or_one d with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · rw [zero_smul, one_smul, zero_add] at h
    exact absurd h hy'
  · rw [one_smul, zero_smul, add_zero] at h
    exact absurd h hy
  · rw [one_smul, one_smul] at h
    exact absurd h hyy

/-- In a basis whose vectors `2, 3, 4` span a space containing `P`, no nontrivial combination of
the vectors `0`, `1` lies in `P`. -/
theorem fullP_row_off {P : Submodule (ZMod 2) V} (v : Fin 5 → V)
    (hv : LinearIndependent (ZMod 2) v) (hP : P ≤ span (ZMod 2) (Set.range ![v 2, v 3, v 4]))
    {s t : ZMod 2} (h : s • v 0 + t • v 1 ∈ P) : s = 0 ∧ t = 0 := by
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).1 (hP h)
  have hsum : ∑ i, ![s, t, -c 0, -c 1, -c 2] i • v i = 0 := by
    simp only [Fin.sum_univ_five, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons, neg_smul] at hc ⊢
    rw [← hc]
    abel
  have h0 := Fintype.linearIndependent_iff.1 hv _ hsum
  exact ⟨h0 0, h0 1⟩

/-- An X-column: one vector off `P` and three independent vectors of `P`. It is independent, and
every vector of its span is congruent modulo `P` to a multiple of the vector off `P`. -/
theorem fullP_xcol {P : Submodule (ZMod 2) V} (f : Fin 4 → V) (hx : f 0 ∉ P)
    (hp : ∀ k : Fin 3, f k.succ ∈ P) (hli : LinearIndependent (ZMod 2) fun k : Fin 3 => f k.succ) :
    LinearIndependent (ZMod 2) f ∧
      ∀ z ∈ span (ZMod 2) (Set.range f), ∃ a : ZMod 2, z - a • f 0 ∈ P := by
  have hs : ∀ g : Fin 4 → ZMod 2, ∑ k : Fin 3, g k.succ • f k.succ ∈ P :=
    fun g => P.sum_mem fun k _ => P.smul_mem _ (hp k)
  refine ⟨?_, fun z hz => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_succ] at hg
    have h0 : g 0 = 0 := by
      have hm : g 0 • f 0 ∈ P := by
        rw [eq_neg_of_add_eq_zero_left hg]
        exact P.neg_mem (hs g)
      rcases zmod_two_zero_or_one (g 0) with h | h
      · exact h
      · rw [h, one_smul] at hm
        exact absurd hm hx
    rw [h0, zero_smul, zero_add] at hg
    have h1 := Fintype.linearIndependent_iff.1 hli (fun k => g k.succ) hg
    intro i
    exact Fin.cases h0 h1 i
  · obtain ⟨g, hg⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).1 hz
    rw [Fin.sum_univ_succ] at hg
    refine ⟨g 0, ?_⟩
    rw [← hg, add_sub_cancel_left]
    exact hs g

/-- Two X-columns with vectors `x`, `x'` off `P` and `x + x'` off `P` meet in `P`. -/
theorem fullP_meet {P : Submodule (ZMod 2) V} {x x' z : V} (hx : x ∉ P) (hx' : x' ∉ P)
    (hxx : x + x' ∉ P) {a b : ZMod 2} (ha : z - a • x ∈ P) (hb : z - b • x' ∈ P) : z ∈ P := by
  have h : a • x + b • x' ∈ P := by
    have e : a • x + b • x' = (z - b • x') - (z - a • x) + (b • x' + b • x') := by abel
    rw [e, fullP_add_self, add_zero]
    exact P.sub_mem hb ha
  have h0 := (fullP_off hx hx' hxx h).1
  rw [h0, zero_smul, sub_zero] at ha
  exact ha

/-- A Y-column `(e, q, y, y')`: `e, q` an independent pair in `P`, `y, y', y + y'` off `P`. It
is independent and its span meets `P` in `span {e, q}`. -/
theorem fullP_ycol {P : Submodule (ZMod 2) V} {e q y y' : V} (he : e ∈ P) (hq : q ∈ P)
    (heq : LinearIndependent (ZMod 2) ![e, q]) (hy : y ∉ P) (hy' : y' ∉ P) (hyy : y + y' ∉ P) :
    LinearIndependent (ZMod 2) ![e, q, y, y'] ∧
      ∀ z ∈ span (ZMod 2) (Set.range ![e, q, y, y']), z ∈ P → z ∈ span (ZMod 2) {e, q} := by
  have key : ∀ a b c d : ZMod 2, a • e + b • q + c • y + d • y' ∈ P → c = 0 ∧ d = 0 := by
    intro a b c d h
    refine fullP_off hy hy' hyy ?_
    have h2 : c • y + d • y' = (a • e + b • q + c • y + d • y') - (a • e + b • q) := by abel
    rw [h2]
    exact P.sub_mem h (P.add_mem (P.smul_mem a he) (P.smul_mem b hq))
  refine ⟨?_, fun z hz hzP => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg
    obtain ⟨h2, h3⟩ := key (g 0) (g 1) (g 2) (g 3) (by rw [hg]; exact P.zero_mem)
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hg
    obtain ⟨h0, h1⟩ := LinearIndependent.pair_iff.1 heq (g 0) (g 1) hg
    intro i
    fin_cases i
    exacts [h0, h1, h2, h3]
  · obtain ⟨g, hg⟩ := (mem_span_range_iff_exists_fun (ZMod 2)).1 hz
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hg
    obtain ⟨h2, h3⟩ := key (g 0) (g 1) (g 2) (g 3) (by rw [hg]; exact hzP)
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero] at hg
    exact mem_span_pair.2 ⟨g 0, g 1, hg⟩

/-- `fullP_ycol` for a column whose entries are `e, q, y, y'` in another order. -/
theorem fullP_ycol_perm {P : Submodule (ZMod 2) V} {e q y y' : V} (f : Fin 4 → V)
    (π : Equiv.Perm (Fin 4)) (hf : f ∘ π = ![e, q, y, y']) (he : e ∈ P) (hq : q ∈ P)
    (heq : LinearIndependent (ZMod 2) ![e, q]) (hy : y ∉ P) (hy' : y' ∉ P) (hyy : y + y' ∉ P) :
    LinearIndependent (ZMod 2) f ∧
      ∀ z ∈ span (ZMod 2) (Set.range f), z ∈ P → z ∈ span (ZMod 2) {e, q} := by
  obtain ⟨h1, h2⟩ := fullP_ycol he hq heq hy hy' hyy
  have hr : Set.range f = Set.range ![e, q, y, y'] := by rw [← hf, EquivLike.range_comp]
  refine ⟨(linearIndependent_equiv' π hf).1 h1, fun z hz => ?_⟩
  rw [hr] at hz
  exact h2 z hz

end General

/-- A permutation of `Fin n` given by a fixed map and its fixed inverse. -/
def fullP_perm {n : ℕ} (f g : Fin n → Fin n) (h1 : Function.LeftInverse g f)
    (h2 : Function.RightInverse g f) : Equiv.Perm (Fin n) :=
  ⟨f, g, h1, h2⟩

/-- **The fixed placement of the full-flat law.** Row 0 in place; row `j + 1` (`j = 0, 1, 2`) puts
its vectors `2, 3` in the X-columns `0, 1`, its vector `4` in column `j + 2` and its vectors `0, 1`
in the columns `j + 3`, `j + 4` (cyclic on `2, 3, 4`). -/
def fullP_sigma : Fin 4 → Equiv.Perm (Fin 5) :=
  ![1,
    fullP_perm ![2, 3, 4, 0, 1] ![3, 4, 0, 1, 2] (fun k => by fin_cases k <;> rfl)
      (fun k => by fin_cases k <;> rfl),
    fullP_perm ![2, 3, 1, 4, 0] ![4, 2, 0, 1, 3] (fun k => by fin_cases k <;> rfl)
      (fun k => by fin_cases k <;> rfl),
    fullP_perm ![2, 3, 0, 1, 4] ![2, 3, 0, 1, 4] (fun k => by fin_cases k <;> rfl)
      (fun k => by fin_cases k <;> rfl)]

/-- The reordering of column 3 of `fullP_sigma` into `(e, q, y, y')`. -/
def fullP_pi3 : Equiv.Perm (Fin 4) :=
  fullP_perm ![0, 2, 1, 3] ![0, 2, 1, 3] (fun k => by fin_cases k <;> rfl)
    (fun k => by fin_cases k <;> rfl)

/-- The reordering of column 4 of `fullP_sigma` into `(e, q, y, y')`. -/
def fullP_pi4 : Equiv.Perm (Fin 4) :=
  fullP_perm ![0, 3, 1, 2] ![0, 2, 3, 1] (fun k => by fin_cases k <;> rfl)
    (fun k => by fin_cases k <;> rfl)

/-- **The full-flat law on the normalized frame.** Every row has its vectors `2, 3, 4` in `P`
(finrank 3); the vectors `2` and the vectors `3` of rows 1-3 are bases of `P`; the pairs
`(A 0 (j + 2), A (j + 1) 4)` are independent and their spans meet in `0`; the two vectors off `P`
in each Y-column have their sum off `P`. Then the placement `fullP_sigma` has independent column
normals. -/
theorem fullP_core (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hdim : finrank (ZMod 2) P = 3) (hA : ∀ i, LinearIndependent (ZMod 2) (A i))
    (hP : ∀ i (k : Fin 3), A i (Fin.natAdd 2 k) ∈ P)
    (hx : LinearIndependent (ZMod 2) ![A 1 2, A 2 2, A 3 2])
    (hw : LinearIndependent (ZMod 2) ![A 1 3, A 2 3, A 3 3])
    (hy2 : LinearIndependent (ZMod 2) ![A 0 2, A 1 4])
    (hy3 : LinearIndependent (ZMod 2) ![A 0 3, A 2 4])
    (hy4 : LinearIndependent (ZMod 2) ![A 0 4, A 3 4])
    (hmeet : ∀ z, z ∈ span (ZMod 2) {A 0 2, A 1 4} → z ∈ span (ZMod 2) {A 0 3, A 2 4} →
      z ∈ span (ZMod 2) {A 0 4, A 3 4} → z = 0)
    (hc2 : A 2 1 + A 3 0 ∉ P) (hc3 : A 1 0 + A 3 1 ∉ P) (hc4 : A 1 1 + A 2 0 ∉ P) :
    LinearIndependent (ZMod 2) (columnNormal A fullP_sigma) := by
  have hP2 : ∀ i, A i 2 ∈ P := fun i => hP i 0
  have hP3 : ∀ i, A i 3 ∈ P := fun i => hP i 1
  have hP4 : ∀ i, A i 4 ∈ P := fun i => hP i 2
  have hspan : ∀ i, P ≤ span (ZMod 2) (Set.range ![A i 2, A i 3, A i 4]) := by
    intro i
    have hli : LinearIndependent (ZMod 2) ![A i 2, A i 3, A i 4] := by
      have h := (hA i).comp (Fin.natAdd 2 : Fin 3 → Fin 5) (fun a b h => Fin.ext (by
        have h' := congrArg Fin.val h
        simp only [Fin.val_natAdd] at h'
        omega))
      have e : (A i ∘ (Fin.natAdd 2 : Fin 3 → Fin 5)) = ![A i 2, A i 3, A i 4] := by
        funext k
        fin_cases k <;> rfl
      rwa [e] at h
    have hle : span (ZMod 2) (Set.range ![A i 2, A i 3, A i 4]) ≤ P := by
      rw [span_le, Set.range_subset_iff]
      intro k
      fin_cases k
      exacts [hP2 i, hP3 i, hP4 i]
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).ge
    rw [finrank_span_eq_card hli, Fintype.card_fin, hdim]
  have off : ∀ i, A i 0 ∉ P ∧ A i 1 ∉ P ∧ A i 0 + A i 1 ∉ P := by
    intro i
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h1 := (fullP_row_off (A i) (hA i) (hspan i) (s := 1) (t := 0)
        (by rwa [one_smul, zero_smul, add_zero])).1
      exact one_ne_zero h1
    · have h1 := (fullP_row_off (A i) (hA i) (hspan i) (s := 0) (t := 1)
        (by rwa [one_smul, zero_smul, zero_add])).2
      exact one_ne_zero h1
    · have h1 := (fullP_row_off (A i) (hA i) (hspan i) (s := 1) (t := 1)
        (by rwa [one_smul, one_smul])).1
      exact one_ne_zero h1
  obtain ⟨li0, sp0⟩ := fullP_xcol (P := P) (fun i => A i (fullP_sigma i 0)) (off 0).1
    (fun k => by fin_cases k; exacts [hP2 1, hP2 2, hP2 3])
    (by
      have e : (fun k : Fin 3 => A k.succ (fullP_sigma k.succ 0)) = ![A 1 2, A 2 2, A 3 2] := by
        funext k
        fin_cases k <;> rfl
      rw [e]
      exact hx)
  obtain ⟨li1, sp1⟩ := fullP_xcol (P := P) (fun i => A i (fullP_sigma i 1)) (off 0).2.1
    (fun k => by fin_cases k; exacts [hP3 1, hP3 2, hP3 3])
    (by
      have e : (fun k : Fin 3 => A k.succ (fullP_sigma k.succ 1)) = ![A 1 3, A 2 3, A 3 3] := by
        funext k
        fin_cases k <;> rfl
      rw [e]
      exact hw)
  obtain ⟨li2, sp2⟩ := fullP_ycol_perm (fun i => A i (fullP_sigma i 2)) 1
    (by funext k; fin_cases k <;> rfl) (hP2 0) (hP4 1) hy2 (off 2).2.1 (off 3).1 hc2
  obtain ⟨li3, sp3⟩ := fullP_ycol_perm (fun i => A i (fullP_sigma i 3)) fullP_pi3
    (by funext k; fin_cases k <;> rfl) (hP3 0) (hP4 2) hy3 (off 1).1 (off 3).2.1 hc3
  obtain ⟨li4, sp4⟩ := fullP_ycol_perm (fun i => A i (fullP_sigma i 4)) fullP_pi4
    (by funext k; fin_cases k <;> rfl) (hP4 0) (hP4 3) hy4 (off 1).2.1 (off 2).1 hc4
  rw [linearIndependent_columnNormal_iff]
  refine ⟨fun c => ?_, fun z hz => ?_⟩
  · fin_cases c
    exacts [li0, li1, li2, li3, li4]
  · obtain ⟨a, ha⟩ := sp0 z (hz 0)
    obtain ⟨b, hb⟩ := sp1 z (hz 1)
    have hzP : z ∈ P := fullP_meet (off 0).1 (off 0).2.1 (off 0).2.2 ha hb
    exact hmeet z (sp2 z (hz 2) hzP) (sp3 z (hz 3) hzP) (sp4 z (hz 4) hzP)

end RotaBinary
