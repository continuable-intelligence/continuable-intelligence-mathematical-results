import RotaBinary.FullPXQCh

/-!
# The full-flat law with a short row, the choice law: branch B and the
choice law

On the normalized frame `N` (`fullPXq_NormN`) with the negation of (branch A) (`fullPXq_CHA`), the
classes `c k = [A 3 k]` of the off-`P` vectors of row 3 in the plane `Q = V ⧸ P` are either pairwise
distinct (then `c 4 = c 0 + c 1`) or two of them equal (case `(c, c, d)`); all three equal is
impossible (four independent vectors in `P`).

* Distinct case (`fullPXq_coreD`): by (U) and the class law, every off-`P` vector `x` of rows 1, 2
  of the class of `A 3 k` has `x + A 3 k ∈ span (p, p')`; with `A 1 0` of the class of `A 3 1` and
  `A 2 0` of the class of `A 3 0` the vector `z = A 1 0 + A 2 0 + A 3 4` lies in `P` and has the
  coordinates `(1, 1, 1)` at the slots 0, 1, 4, so `p, p', z` are independent.
* Case `(c, c, d)` with `A 3 0 + A 3 1 ∈ P` (`fullPXq_coreC`): the class `c` is absent from rows
  1, 2 (`fullPXq_excl`), row 1 carries `y1` of class `d` with
  `A 3 4 + y1 ≡ μ (A 3 0 + A 3 1)` modulo `span (p, p')`, row 2 carries `y2` of class `c + d`;
  `μ = 1`: `z = y1 + A 3 4`; `μ = 0`: `z = y1 + y2 + A 3 b'` with row 3 read through
  `swap 1 4` or `(swap 1 4).trans (swap 0 1)` by the coordinate `b` of `y2`.
* The normalizations (the slot of the class in rows 1, 2, the order of row 3) are permutations
  of slots kept by `fullPXq_inv` and removed by `fullPXq_reindex`.
* **`fullPXq_chB`**: frame `N` and not (branch A) give a good placement; **`fullPXq_chN`**: frame
  `N` gives a good placement (the choice law).

## decide sites

Only evaluations of the fixed permutations `swap 1 4`, `(swap 1 4).trans (swap 0 1)` and
`swap 0 j` (`j ∈ {0, 1}`) of `Fin 5` at numerals, and inequalities of numerals of `Fin 4` and
`Fin 5` (constant size). `fin_cases` on one element of `Fin 3`.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- Membership in `P` is the vanishing of the class. -/
theorem fullPXq_mem_iff {P : Submodule (ZMod 2) (Fin 5 → ZMod 2)} (x : Fin 5 → ZMod 2) :
    x ∈ P ↔ P.mkQ x = 0 := by
  rw [mkQ_apply, Submodule.Quotient.mk_eq_zero]

/-- Over `𝔽₂`, `x + y ∈ P` is the equality of the classes. -/
theorem fullPXq_add_mem_iff {P : Submodule (ZMod 2) (Fin 5 → ZMod 2)} (x y : Fin 5 → ZMod 2) :
    x + y ∈ P ↔ P.mkQ x = P.mkQ y := by
  rw [mkQ_apply, mkQ_apply, Submodule.Quotient.eq, sub_eq_add_neg, ZModModule.neg_eq_self]

/-- The class of a combination of a row whose slots 2, 3 lie in `P`. -/
theorem fullPXq_mkQ_sum {P : Submodule (ZMod 2) (Fin 5 → ZMod 2)} (v : Fin 5 → Fin 5 → ZMod 2)
    (h2 : v 2 ∈ P) (h3 : v 3 ∈ P) (g : Fin 5 → ZMod 2) :
    P.mkQ (∑ j, g j • v j) = g 0 • P.mkQ (v 0) + g 1 • P.mkQ (v 1) + g 4 • P.mkQ (v 4) := by
  rw [map_sum, Fin.sum_univ_five]
  simp only [map_smul, (fullPXq_mem_iff _).1 h2, (fullPXq_mem_iff _).1 h3, smul_zero, add_zero]

section Char2

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- Over `𝔽₂`, a doubled vector vanishes. -/
theorem fullPXq_c2eq {X Y w : W} (h : X = Y + (w + w)) : X = Y := by
  rw [h, ZModModule.add_self, add_zero]

/-- Over `𝔽₂`, two doubled vectors vanish. -/
theorem fullPXq_c2eq2 {X Y u w : W} (h : X = Y + (u + u) + (w + w)) : X = Y := by
  rw [h, ZModModule.add_self, ZModModule.add_self, add_zero, add_zero]

/-- `c ≠ c + d` for `d ≠ 0`. -/
theorem fullPXq_ne_add {c d : W} (hd : d ≠ 0) : c ≠ c + d := fun h => hd (by
  calc d = (c + c) + d := by rw [ZModModule.add_self, zero_add]
    _ = c + (c + d) := by abel
    _ = c + c := by rw [← h]
    _ = 0 := ZModModule.add_self _)

/-- `c + (c + d) = d` over `𝔽₂`. -/
theorem fullPXq_cancel (c d : W) : c + (c + d) = d := by
  rw [← add_assoc, ZModModule.add_self, zero_add]

end Char2

/-- All three classes of the off-`P` vectors of row 3 are never equal: four independent vectors
would lie in `P`. -/
theorem fullPXq_not_all_eq (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hN : fullPXq_NormN A P)
    (h01 : P.mkQ (A 3 0) = P.mkQ (A 3 1)) (h04 : P.mkQ (A 3 0) = P.mkQ (A 3 4)) : False := by
  obtain ⟨hA, hdim, -, h32, h33, -, -, -⟩ := hN
  have m1 : A 3 0 + A 3 1 ∈ P := (fullPXq_add_mem_iff _ _).2 h01
  have m2 : A 3 0 + A 3 4 ∈ P := (fullPXq_add_mem_iff _ _).2 h04
  have hw : LinearIndependent (ZMod 2) ![A 3 2, A 3 3, A 3 0 + A 3 1, A 3 0 + A 3 4] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • A 3 2 + g 1 • A 3 3 + g 2 • (A 3 0 + A 3 1) +
        g 3 • (A 3 0 + A 3 4) = 0 := by
      simpa [Fin.sum_univ_four] using hg
    have key : (g 2 + g 3) • A 3 0 + g 2 • A 3 1 + g 0 • A 3 2 + g 1 • A 3 3 +
        g 3 • A 3 4 = 0 := by
      rw [← hg']
      module
    have h := Fintype.linearIndependent_iff.1 (hA 3) ![g 2 + g 3, g 2, g 0, g 1, g 3]
      (by simpa [Fin.sum_univ_five] using key)
    have e1 : g 2 = 0 := h 1
    have e2 : g 0 = 0 := h 2
    have e3 : g 1 = 0 := h 3
    have e4 : g 3 = 0 := h 4
    fin_cases i
    exacts [e2, e3, e1, e4]
  have hle : span (ZMod 2) (Set.range ![A 3 2, A 3 3, A 3 0 + A 3 1, A 3 0 + A 3 4]) ≤ P := by
    rw [span_le, Set.range_subset_iff]
    intro k
    fin_cases k
    exacts [h32, h33, m1, m2]
  have h1 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hw, Fintype.card_fin, hdim] at h1
  omega

/-- (EXCL) In the case `(c, c, d)` with `[A 3 0] = [A 3 1] = c`, no off-`P` vector of rows 0-2 has
the class `c` under the negation of (branch A): else `A 3 0 + A 3 1 ∈ span (p, p')`. -/
theorem fullPXq_excl (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hN : fullPXq_NormN A P) (hC : ¬ fullPXq_CHA A P)
    (hcc : P.mkQ (A 3 0) = P.mkQ (A 3 1)) (hcd : P.mkQ (A 3 0) ≠ P.mkQ (A 3 4)) (r : Fin 3)
    (m : Fin 2) : P.mkQ (A r.castSucc (Fin.castAdd 3 m)) ≠ P.mkQ (A 3 0) := by
  obtain ⟨hA, -, -, h32, h33, h30, -, h34⟩ := hN
  intro hxc
  have n0 : P.mkQ (A 3 0) ≠ 0 := fun h => h30 ((fullPXq_mem_iff _).2 h)
  have n4 : P.mkQ (A 3 4) ≠ 0 := fun h => h34 ((fullPXq_mem_iff _).2 h)
  have kap : ∀ g : Fin 5 → ZMod 2, ∑ j, g j • A 3 j ∈ P → g 0 = g 1 ∧ g 4 = 0 := by
    intro g hg
    rw [fullPXq_mem_iff, fullPXq_mkQ_sum _ h32 h33, ← hcc] at hg
    have : (g 0 + g 1) • P.mkQ (A 3 0) + g 4 • P.mkQ (A 3 4) = 0 := by
      rw [← hg]
      module
    obtain ⟨a, b⟩ := fullPXq_indep2 n0 n4 hcd this
    exact ⟨fullPXq_eq_of_add a, b⟩
  have in0 : A 3 0 + A r.castSucc (Fin.castAdd 3 m) ∈ P := (fullPXq_add_mem_iff _ _).2 hxc.symm
  have in1 : A 3 1 + A r.castSucc (Fin.castAdd 3 m) ∈ P :=
    (fullPXq_add_mem_iff _ _).2 (by rw [← hcc, hxc])
  obtain ⟨g, hg0, hgeq⟩ := fullPXq_hN (hA 3) hC r m (k := 0) (Or.inl rfl) in0
  obtain ⟨h, hh1, hheq⟩ := fullPXq_hN (hA 3) hC r m (k := 1) (Or.inr (Or.inl rfl)) in1
  obtain ⟨kg01, kg4⟩ := kap g (by rw [← hgeq]; exact in0)
  obtain ⟨kh01, kh4⟩ := kap h (by rw [← hheq]; exact in1)
  have e0 : A 3 0 + A r.castSucc (Fin.castAdd 3 m) = g 2 • A 3 2 + g 3 • A 3 3 := by
    rw [hgeq, Fin.sum_univ_five, ← kg01, hg0, kg4]
    simp
  have e1 : A 3 1 + A r.castSucc (Fin.castAdd 3 m) = h 2 • A 3 2 + h 3 • A 3 3 := by
    rw [hheq, Fin.sum_univ_five, kh01, hh1, kh4]
    simp
  have hs : A 3 0 + A 3 1 = (g 2 + h 2) • A 3 2 + (g 3 + h 3) • A 3 3 := by
    have hx : A 3 0 + A 3 1 = (A 3 0 + A r.castSucc (Fin.castAdd 3 m)) +
        (A 3 1 + A r.castSucc (Fin.castAdd 3 m)) := by
      refine (fullPXq_c2eq (w := A r.castSucc (Fin.castAdd 3 m)) ?_).symm
      abel
    rw [hx, e0, e1]
    module
  have hli := fullPXq_zli (hA 3) (z := A 3 0 + A 3 1) (γ0 := 1) (γ1 := 1) (γ4 := 0) (α := 0)
    (β := 0) (by module) (Or.inl one_ne_zero)
  have key : (g 2 + h 2) • A 3 2 + (g 3 + h 3) • A 3 3 + (1 : ZMod 2) • (A 3 0 + A 3 1) = 0 := by
    rw [one_smul, hs]
    exact ZModModule.add_self _
  have hz := Fintype.linearIndependent_iff.1 hli ![g 2 + h 2, g 3 + h 3, 1]
    (by simpa [Fin.sum_univ_three] using key)
  exact one_ne_zero (hz 2)

/-- (CORE-D) The distinct case on the normalized frame with `[A 1 0] = [A 3 1]` and
`[A 2 0] = [A 3 0]`. -/
theorem fullPXq_coreD (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hN : fullPXq_NormN A P) (hC : ¬ fullPXq_CHA A P)
    (h01 : P.mkQ (A 3 0) ≠ P.mkQ (A 3 1)) (h04 : P.mkQ (A 3 0) ≠ P.mkQ (A 3 4))
    (h14 : P.mkQ (A 3 1) ≠ P.mkQ (A 3 4)) (hy1 : P.mkQ (A 1 0) = P.mkQ (A 3 1))
    (hy2 : P.mkQ (A 2 0) = P.mkQ (A 3 0)) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨hA, hdim, hP, h32, h33, h30, h31, h34⟩ := hN
  have hQ := fullPXq_finrankQ hdim
  have n0 : P.mkQ (A 3 0) ≠ 0 := fun h => h30 ((fullPXq_mem_iff _).2 h)
  have n1 : P.mkQ (A 3 1) ≠ 0 := fun h => h31 ((fullPXq_mem_iff _).2 h)
  have n4 : P.mkQ (A 3 4) ≠ 0 := fun h => h34 ((fullPXq_mem_iff _).2 h)
  have h4 : P.mkQ (A 3 4) = P.mkQ (A 3 0) + P.mkQ (A 3 1) :=
    fullPX_third_eq hQ n0 n1 h01 n4 (Ne.symm h04) (Ne.symm h14)
  have kap : ∀ g : Fin 5 → ZMod 2, ∑ j, g j • A 3 j ∈ P → g 0 = g 4 ∧ g 1 = g 4 := by
    intro g hg
    rw [fullPXq_mem_iff, fullPXq_mkQ_sum _ h32 h33, h4] at hg
    have : (g 0 + g 4) • P.mkQ (A 3 0) + (g 1 + g 4) • P.mkQ (A 3 1) = 0 := by
      rw [← hg]
      module
    obtain ⟨a, b⟩ := fullPXq_indep2 n0 n1 h01 this
    exact ⟨fullPXq_eq_of_add a, fullPXq_eq_of_add b⟩
  obtain ⟨r1a, -, r1c⟩ := fullP_row_classes P hdim (A 1) (hA 1) (fun k => hP 1 k)
  obtain ⟨r2a, -, r2c⟩ := fullP_row_classes P hdim (A 2) (hA 2) (fun k => hP 2 k)
  have in1 : A 3 1 + A 1 0 ∈ P := (fullPXq_add_mem_iff _ _).2 hy1.symm
  have in2 : A 3 0 + A 2 0 ∈ P := (fullPXq_add_mem_iff _ _).2 hy2.symm
  obtain ⟨g, hg1, hgeq⟩ : ∃ g : Fin 5 → ZMod 2, g 1 = 0 ∧ A 3 1 + A 1 0 = ∑ j, g j • A 3 j :=
    fullPXq_hN (hA 3) hC 1 0 (Or.inr (Or.inl rfl)) in1
  obtain ⟨h, hh0, hheq⟩ : ∃ h : Fin 5 → ZMod 2, h 0 = 0 ∧ A 3 0 + A 2 0 = ∑ j, h j • A 3 j :=
    fullPXq_hN (hA 3) hC 2 0 (Or.inl rfl) in2
  obtain ⟨kg0, kg1⟩ := kap g (by rw [← hgeq]; exact in1)
  obtain ⟨kh0, kh1⟩ := kap h (by rw [← hheq]; exact in2)
  have g4 : g 4 = 0 := kg1.symm.trans hg1
  have g0 : g 0 = 0 := kg0.trans g4
  have h4' : h 4 = 0 := kh0.symm.trans hh0
  have h1' : h 1 = 0 := kh1.trans h4'
  have e1 : A 1 0 = A 3 1 + (g 2 • A 3 2 + g 3 • A 3 3) := by
    rw [fullPXq_solve hgeq, Fin.sum_univ_five, g0, hg1, g4]
    simp
  have e2 : A 2 0 = A 3 0 + (h 2 • A 3 2 + h 3 • A 3 3) := by
    rw [fullPXq_solve hheq, Fin.sum_univ_five, hh0, h1', h4']
    simp
  have hz : A 1 0 + A 2 0 + A 3 4 ∈ P := by
    rw [fullPXq_mem_iff, map_add, map_add, hy1, hy2, h4]
    refine fullPXq_c2eq2 (u := P.mkQ (A 3 0)) (w := P.mkQ (A 3 1)) ?_
    abel
  have hrel : A 3 ((1 : Equiv.Perm (Fin 5)) 4) =
      A 1 0 + A 2 0 + A 3 4 + (1 : ZMod 2) • A 1 0 + (1 : ZMod 2) • A 2 0 := by
    refine (fullPXq_c2eq2 (u := A 1 0) (w := A 2 0) ?_).symm
    change _ = A 3 4 + _ + _
    module
  have hzL : LinearIndependent (ZMod 2) ![A 3 2, A 3 3, A 1 0 + A 2 0 + A 3 4] :=
    fullPXq_zli (hA 3) (γ0 := 1) (γ1 := 1) (γ4 := 1) (α := g 2 + h 2) (β := g 3 + h 3)
      (by rw [e1, e2]; module) (Or.inl one_ne_zero)
  have hyy : A 1 0 + A 2 0 ∉ P := fun hm =>
    h01 (hy2.symm.trans (((fullPXq_add_mem_iff _ _).1 hm).symm.trans hy1))
  have hc3 : A 2 1 + A 3 0 ∉ P := fun hm => r2c (by
    rw [hy2, (fullPXq_add_mem_iff _ _).1 hm]
    exact ZModModule.add_self _)
  have hc4 : A 1 1 + A 3 1 ∉ P := fun hm => r1c (by
    rw [hy1, (fullPXq_add_mem_iff _ _).1 hm]
    exact ZModModule.add_self _)
  exact fullPXq_leaf A P hdim hA hP 1 rfl rfl h32 h33 h30 h31 _ hz hzL 1 1 hrel
    (fun hm => r1a ((fullPXq_mem_iff _).1 hm)) (fun hm => r2a ((fullPXq_mem_iff _).1 hm))
    hyy hc3 hc4

end RotaBinary
