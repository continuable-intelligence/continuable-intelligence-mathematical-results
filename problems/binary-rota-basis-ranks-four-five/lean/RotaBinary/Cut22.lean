import RotaBinary.Cut22Types

/-!
# The (2,2) law: `esGood_cut22`

**`esGood_cut22`**: the sparse-edge Y-lemma holds for every sparse-edge frame whose row 2 has
the class shape (2,2) (`cls (C 0) = cls (C 1)`, `cls (C 2) = cls (C 3)`, `cls (C 0) /= cls (C 2)`),
for every row 1 and all classes. The four row-1 types of `Cut22Types` are placed by reorderings of
row 1 (`B 0` fixed) and of row 2 (`esHyp_comp`, `esGood_comp`); the branch is taken on the class
relations of `B 1, B 2, B 3` to the cut only (equal to sigma, to tau, or to neither).

## decide sites

Inequalities of fixed indices of Fin 4; no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- Four pairwise distinct indices. -/
abbrev D4 (a b c d : Fin 4) : Prop := a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- Reordering of rows 1 and 2 by four distinct indices each. -/
theorem good_of_perm (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (i1 i2 i3 l0 l1 l2 l3 : Fin 4)
    (hB : D4 0 i1 i2 i3) (hC : D4 l0 l1 l2 l3)
    (H : ∀ B' C' : Fin 4 → Fin 4 → ZMod 2, ESHyp B' C' → B' 1 = B i1 → B' 2 = B i2 →
      B' 3 = B i3 → C' 0 = C l0 → C' 1 = C l1 → C' 2 = C l2 → C' 3 = C l3 → ESGood B' C') :
    ESGood B C := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC
  obtain ⟨β, b0, b1, b2, b3⟩ := perm4_exists 0 i1 i2 i3 a1 a2 a3 a4 a5 a6
  obtain ⟨γ, g0, g1, g2, g3⟩ := perm4_exists l0 l1 l2 l3 c1 c2 c3 c4 c5 c6
  exact esGood_comp B C β γ b0 (H _ _ (esHyp_comp B C β γ b0 h)
    (by simp [b1]) (by simp [b2]) (by simp [b3]) (by simp [g0]) (by simp [g1]) (by simp [g2])
    (by simp [g3]))

/-- Two common vectors at distinct places of row 1 are impossible. -/
theorem common_ne (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (i i' l l' : Fin 4)
    (hii : i ≠ i') (hl : B i = C l) : B i' ≠ C l' :=
  fun hl' => es_common_unique B C h i i' l l' hii hl hl'

/-- Distinct indices of row 2 give distinct vectors. -/
theorem c_ne (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (l l' : Fin 4) (hll : l ≠ l') :
    C l ≠ C l' :=
  fun e => hll (h.2.1.injective e)

/-- Type (sigma sigma tau) at given places. -/
theorem cut22_T2_at (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (i1 i2 i3 l0 l1 l2 l3 : Fin 4) (hB : D4 0 i1 i2 i3) (hC : D4 l0 l1 l2 l3)
    (hσ : cls (C l0) = cls (C l1)) (hτ : cls (C l2) = cls (C l3)) (hστ : cls (C l0) ≠ cls (C l2))
    (b1 : cls (B i1) = cls (C l0)) (b2 : cls (B i2) = cls (C l0))
    (b3 : cls (B i3) = cls (C l2)) : ESGood B C :=
  good_of_perm B C h i1 i2 i3 l0 l1 l2 l3 hB hC fun B' C' h' e1 e2 e3 f0 f1 f2 f3 =>
    cut22_T2 B' C' h' (by rw [f0, f1]; exact hσ) (by rw [f2, f3]; exact hτ)
      (by rw [f0, f2]; exact hστ) (by rw [e1, f0]; exact b1) (by rw [e2, f0]; exact b2)
      (by rw [e3, f2]; exact b3)

/-- Type (rho rho sigma) at given places. -/
theorem cut22_T4_at (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (i1 i2 i3 l0 l1 l2 l3 : Fin 4) (hB : D4 0 i1 i2 i3) (hC : D4 l0 l1 l2 l3)
    (hσ : cls (C l0) = cls (C l1)) (hτ : cls (C l2) = cls (C l3)) (hστ : cls (C l0) ≠ cls (C l2))
    (b12 : cls (B i1) = cls (B i2)) (b1a : cls (B i1) ≠ cls (C l0))
    (b1b : cls (B i1) ≠ cls (C l2)) (b3 : cls (B i3) = cls (C l0)) : ESGood B C := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC
  by_cases e : B i3 = C l1
  · refine good_of_perm B C h i1 i2 i3 l1 l0 l2 l3 hB ⟨c1.symm, c4, c5, c2, c3, c6⟩
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut22_T4 B' C' h' (by rw [f0, f1]; exact hσ.symm)
        (by rw [f2, f3]; exact hτ) (by rw [f0, f2, ← hσ]; exact hστ) (by rw [e1, e2]; exact b12)
        (by rw [e1, f0, ← hσ]; exact b1a) (by rw [e1, f2]; exact b1b)
        (by rw [e3, f0, ← hσ]; exact b3) ?_
    rw [e3, f1, e]
    exact c_ne B C h l1 l0 c1.symm
  · exact good_of_perm B C h i1 i2 i3 l0 l1 l2 l3 hB ⟨c1, c2, c3, c4, c5, c6⟩
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut22_T4 B' C' h' (by rw [f0, f1]; exact hσ)
        (by rw [f2, f3]; exact hτ) (by rw [f0, f2]; exact hστ) (by rw [e1, e2]; exact b12)
        (by rw [e1, f0]; exact b1a) (by rw [e1, f2]; exact b1b) (by rw [e3, f0]; exact b3)
        (by rw [e3, f1]; exact e)

/-- Type (sigma sigma rho) at given places. -/
theorem cut22_T3_at (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (i1 i2 i3 l0 l1 l2 l3 : Fin 4) (hB : D4 0 i1 i2 i3) (hC : D4 l0 l1 l2 l3)
    (hσ : cls (C l0) = cls (C l1)) (hτ : cls (C l2) = cls (C l3)) (hστ : cls (C l0) ≠ cls (C l2))
    (b1 : cls (B i1) = cls (C l0)) (b2 : cls (B i2) = cls (C l0))
    (b3a : cls (B i3) ≠ cls (C l0)) (b3b : cls (B i3) ≠ cls (C l2)) : ESGood B C := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC
  have hB21 : D4 0 i2 i1 i3 := ⟨a2, a1, a3, a4.symm, a6, a5⟩
  have hC10 : D4 l1 l0 l2 l3 := ⟨c1.symm, c4, c5, c2, c3, c6⟩
  by_cases e10 : B i1 = C l0
  · exact good_of_perm B C h i2 i1 i3 l0 l1 l2 l3 hB21 ⟨c1, c2, c3, c4, c5, c6⟩
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut22_T3 B' C' h' (by rw [f0, f1]; exact hσ)
        (by rw [f2, f3]; exact hτ) (by rw [f0, f2]; exact hστ) (by rw [e1, f0]; exact b2)
        (by rw [e2, f0]; exact b1) (by rw [e3, f0]; exact b3a) (by rw [e3, f2]; exact b3b)
        (by rw [e1, f0]; exact common_ne B C h i1 i2 l0 l0 a4 e10)
        (by rw [e1, f1]; exact common_ne B C h i1 i2 l0 l1 a4 e10)
        (by rw [e2, f1, e10]; exact c_ne B C h l0 l1 c1)
  by_cases e11 : B i1 = C l1
  · exact good_of_perm B C h i2 i1 i3 l1 l0 l2 l3 hB21 hC10
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut22_T3 B' C' h' (by rw [f0, f1]; exact hσ.symm)
        (by rw [f2, f3]; exact hτ) (by rw [f0, f2, ← hσ]; exact hστ)
        (by rw [e1, f0, ← hσ]; exact b2) (by rw [e2, f0, ← hσ]; exact b1)
        (by rw [e3, f0, ← hσ]; exact b3a) (by rw [e3, f2]; exact b3b)
        (by rw [e1, f0]; exact common_ne B C h i1 i2 l1 l1 a4 e11)
        (by rw [e1, f1]; exact common_ne B C h i1 i2 l1 l0 a4 e11)
        (by rw [e2, f1, e11]; exact c_ne B C h l1 l0 c1.symm)
  by_cases e21 : B i2 = C l1
  · exact good_of_perm B C h i1 i2 i3 l1 l0 l2 l3 ⟨a1, a2, a3, a4, a5, a6⟩ hC10
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut22_T3 B' C' h' (by rw [f0, f1]; exact hσ.symm)
        (by rw [f2, f3]; exact hτ) (by rw [f0, f2, ← hσ]; exact hστ)
        (by rw [e1, f0, ← hσ]; exact b1) (by rw [e2, f0, ← hσ]; exact b2)
        (by rw [e3, f0, ← hσ]; exact b3a) (by rw [e3, f2]; exact b3b)
        (by rw [e1, f0]; exact e11) (by rw [e1, f1]; exact e10)
        (by rw [e2, f1, e21]; exact c_ne B C h l1 l0 c1.symm)
  exact good_of_perm B C h i1 i2 i3 l0 l1 l2 l3 ⟨a1, a2, a3, a4, a5, a6⟩ ⟨c1, c2, c3, c4, c5, c6⟩
    fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut22_T3 B' C' h' (by rw [f0, f1]; exact hσ)
      (by rw [f2, f3]; exact hτ) (by rw [f0, f2]; exact hστ) (by rw [e1, f0]; exact b1)
      (by rw [e2, f0]; exact b2) (by rw [e3, f0]; exact b3a) (by rw [e3, f2]; exact b3b)
      (by rw [e1, f0]; exact e10) (by rw [e1, f1]; exact e11) (by rw [e2, f1]; exact e21)

/-- Type ABG at given places (`i1` of class sigma, `i2` of class tau). -/
theorem cut22_T1_at (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (i1 i2 i3 l0 l1 l2 l3 : Fin 4) (hB : D4 0 i1 i2 i3) (hC : D4 l0 l1 l2 l3)
    (hσ : cls (C l0) = cls (C l1)) (hτ : cls (C l2) = cls (C l3)) (hστ : cls (C l0) ≠ cls (C l2))
    (b1 : cls (B i1) = cls (C l0)) (b2 : cls (B i2) = cls (C l2))
    (b3a : cls (B i3) ≠ cls (C l0)) (b3b : cls (B i3) ≠ cls (C l2)) : ESGood B C := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hB
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC
  have hB21 : D4 0 i2 i1 i3 := ⟨a2, a1, a3, a4.symm, a6, a5⟩
  by_cases e22 : B i2 = C l2
  · exact good_of_perm B C h i2 i1 i3 l2 l3 l0 l1 hB21
      ⟨c6, c2.symm, c4.symm, c3.symm, c5.symm, c1⟩
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut22_T1 B' C' h' (by rw [f0, f1]; exact hτ)
        (by rw [f2, f3]; exact hσ) (by rw [f0, f2]; exact fun e => hστ e.symm)
        (by rw [e1, f0]; exact b2) (by rw [e2, f2]; exact b1) (by rw [e3, f0]; exact b3b)
        (by rw [e3, f2]; exact b3a) (by rw [e1, f1, e22]; exact c_ne B C h l2 l3 c6)
        (by rw [e2, f2]; exact common_ne B C h i2 i1 l2 l0 a4.symm e22)
        (by rw [e2, f3]; exact common_ne B C h i2 i1 l2 l1 a4.symm e22)
  by_cases e23 : B i2 = C l3
  · exact good_of_perm B C h i2 i1 i3 l3 l2 l0 l1 hB21
      ⟨c6.symm, c3.symm, c5.symm, c2.symm, c4.symm, c1⟩
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut22_T1 B' C' h' (by rw [f0, f1]; exact hτ.symm)
        (by rw [f2, f3]; exact hσ) (by rw [f0, f2, ← hτ]; exact fun e => hστ e.symm)
        (by rw [e1, f0]; exact b2.trans hτ) (by rw [e2, f2]; exact b1)
        (by rw [e3, f0, ← hτ]; exact b3b) (by rw [e3, f2]; exact b3a)
        (by rw [e1, f1, e23]; exact c_ne B C h l3 l2 c6.symm)
        (by rw [e2, f2]; exact common_ne B C h i2 i1 l3 l0 a4.symm e23)
        (by rw [e2, f3]; exact common_ne B C h i2 i1 l3 l1 a4.symm e23)
  by_cases e11 : B i1 = C l1
  · exact good_of_perm B C h i1 i2 i3 l1 l0 l2 l3 ⟨a1, a2, a3, a4, a5, a6⟩
      ⟨c1.symm, c4, c5, c2, c3, c6⟩
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut22_T1 B' C' h' (by rw [f0, f1]; exact hσ.symm)
        (by rw [f2, f3]; exact hτ) (by rw [f0, f2, ← hσ]; exact hστ)
        (by rw [e1, f0]; exact b1.trans hσ) (by rw [e2, f2]; exact b2)
        (by rw [e3, f0, ← hσ]; exact b3a) (by rw [e3, f2]; exact b3b)
        (by rw [e1, f1, e11]; exact c_ne B C h l1 l0 c1.symm) (by rw [e2, f2]; exact e22)
        (by rw [e2, f3]; exact e23)
  exact good_of_perm B C h i1 i2 i3 l0 l1 l2 l3 ⟨a1, a2, a3, a4, a5, a6⟩ ⟨c1, c2, c3, c4, c5, c6⟩
    fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut22_T1 B' C' h' (by rw [f0, f1]; exact hσ)
      (by rw [f2, f3]; exact hτ) (by rw [f0, f2]; exact hστ) (by rw [e1, f0]; exact b1)
      (by rw [e2, f2]; exact b2) (by rw [e3, f0]; exact b3a) (by rw [e3, f2]; exact b3b)
      (by rw [e1, f1]; exact e11) (by rw [e2, f2]; exact e22) (by rw [e2, f3]; exact e23)

/-- Two vectors whose classes avoid sigma and tau have one class (rho = sigma + tau). -/
theorem third_cls (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) (hστ : cls (C 0) ≠ cls (C 2))
    (u v : Fin 4 → ZMod 2) (ou : ¬ (u 2 = 0 ∧ u 3 = 0)) (ov : ¬ (v 2 = 0 ∧ v 3 = 0))
    (u0 : cls u ≠ cls (C 0)) (u2 : cls u ≠ cls (C 2)) (v0 : cls v ≠ cls (C 0))
    (v2 : cls v ≠ cls (C 2)) : cls u = cls v := by
  have oC := h.2.2.2.2.2.1
  have a := cls_three_sum (C 0) (C 2) u (oC 0) (oC 2) ou hστ (fun e => u0 e.symm)
    (fun e => u2 e.symm)
  have b := cls_three_sum (C 0) (C 2) v (oC 0) (oC 2) ov hστ (fun e => v0 e.symm)
    (fun e => v2 e.symm)
  simp only [Pi.add_apply] at a b
  exact Prod.ext (show u 2 = v 2 by linear_combination a.1 - b.1)
    (show u 3 = v 3 by linear_combination a.2 - b.2)

/-- The classes of `B 1, B 2, B 3` are not all equal. -/
theorem not_all_eq (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (e12 : cls (B 1) = cls (B 2)) (e23 : cls (B 2) = cls (B 3)) : False :=
  classes_not_all_equal B h.1 h.2.2.1 h.2.2.2.1
    ⟨congrArg Prod.fst e12, congrArg Prod.snd e12, congrArg Prod.fst e23, congrArg Prod.snd e23⟩

/-- **The (2,2) law of.** the sparse-edge Y-lemma holds for every sparse-edge frame whose row 2 has
the class shape (2,2), for every row 1 and all classes. -/
theorem esGood_cut22 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (hσ : cls (C 0) = cls (C 1)) (hτ : cls (C 2) = cls (C 3)) (hστ : cls (C 0) ≠ cls (C 2)) :
    ESGood B C := by
  have oB := es_offB B C h
  have tri : ∀ k : Fin 4, cls (B k) = cls (C 0) ∨ cls (B k) = cls (C 2) ∨
      (cls (B k) ≠ cls (C 0) ∧ cls (B k) ≠ cls (C 2)) := by
    intro k
    by_cases a : cls (B k) = cls (C 0)
    · exact Or.inl a
    by_cases b : cls (B k) = cls (C 2)
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr ⟨a, b⟩)
  have th : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → (cls (B i) ≠ cls (C 0) ∧ cls (B i) ≠ cls (C 2)) →
      (cls (B j) ≠ cls (C 0) ∧ cls (B j) ≠ cls (C 2)) → cls (B i) = cls (B j) :=
    fun i j hi hj a b => third_cls B C h hστ _ _ (oB i hi) (oB j hj) a.1 a.2 b.1 b.2
  have hτσ : cls (C 2) ≠ cls (C 0) := fun e => hστ e.symm
  rcases tri 1 with a1 | a1 | a1 <;> rcases tri 2 with a2 | a2 | a2 <;>
    rcases tri 3 with a3 | a3 | a3
  · exact (not_all_eq B C h (a1.trans a2.symm) (a2.trans a3.symm)).elim
  · exact cut22_T2_at B C h 1 2 3 0 1 2 3 (by decide) (by decide) hσ hτ hστ a1 a2 a3
  · exact cut22_T3_at B C h 1 2 3 0 1 2 3 (by decide) (by decide) hσ hτ hστ a1 a2 a3.1 a3.2
  · exact cut22_T2_at B C h 1 3 2 0 1 2 3 (by decide) (by decide) hσ hτ hστ a1 a3 a2
  · exact cut22_T2_at B C h 2 3 1 2 3 0 1 (by decide) (by decide) hτ hσ hτσ a2 a3 a1
  · exact cut22_T1_at B C h 1 2 3 0 1 2 3 (by decide) (by decide) hσ hτ hστ a1 a2 a3.1 a3.2
  · exact cut22_T3_at B C h 1 3 2 0 1 2 3 (by decide) (by decide) hσ hτ hστ a1 a3 a2.1 a2.2
  · exact cut22_T1_at B C h 1 3 2 0 1 2 3 (by decide) (by decide) hσ hτ hστ a1 a3 a2.1 a2.2
  · exact cut22_T4_at B C h 2 3 1 0 1 2 3 (by decide) (by decide) hσ hτ hστ
      (th 2 3 (by decide) (by decide) a2 a3) a2.1 a2.2 a1
  · exact cut22_T2_at B C h 2 3 1 0 1 2 3 (by decide) (by decide) hσ hτ hστ a2 a3 a1
  · exact cut22_T2_at B C h 1 3 2 2 3 0 1 (by decide) (by decide) hτ hσ hτσ a1 a3 a2
  · exact cut22_T1_at B C h 2 1 3 0 1 2 3 (by decide) (by decide) hσ hτ hστ a2 a1 a3.1 a3.2
  · exact cut22_T2_at B C h 1 2 3 2 3 0 1 (by decide) (by decide) hτ hσ hτσ a1 a2 a3
  · exact (not_all_eq B C h (a1.trans a2.symm) (a2.trans a3.symm)).elim
  · exact cut22_T3_at B C h 1 2 3 2 3 0 1 (by decide) (by decide) hτ hσ hτσ a1 a2 a3.2 a3.1
  · exact cut22_T1_at B C h 3 1 2 0 1 2 3 (by decide) (by decide) hσ hτ hστ a3 a1 a2.1 a2.2
  · exact cut22_T3_at B C h 1 3 2 2 3 0 1 (by decide) (by decide) hτ hσ hτσ a1 a3 a2.2 a2.1
  · exact cut22_T4_at B C h 2 3 1 2 3 0 1 (by decide) (by decide) hτ hσ hτσ
      (th 2 3 (by decide) (by decide) a2 a3) a2.2 a2.1 a1
  · exact cut22_T3_at B C h 2 3 1 0 1 2 3 (by decide) (by decide) hσ hτ hστ a2 a3 a1.1 a1.2
  · exact cut22_T1_at B C h 2 3 1 0 1 2 3 (by decide) (by decide) hσ hτ hστ a2 a3 a1.1 a1.2
  · exact cut22_T4_at B C h 1 3 2 0 1 2 3 (by decide) (by decide) hσ hτ hστ
      (th 1 3 (by decide) (by decide) a1 a3) a1.1 a1.2 a2
  · exact cut22_T1_at B C h 3 2 1 0 1 2 3 (by decide) (by decide) hσ hτ hστ a3 a2 a1.1 a1.2
  · exact cut22_T3_at B C h 2 3 1 2 3 0 1 (by decide) (by decide) hτ hσ hτσ a2 a3 a1.2 a1.1
  · exact cut22_T4_at B C h 1 3 2 2 3 0 1 (by decide) (by decide) hτ hσ hτσ
      (th 1 3 (by decide) (by decide) a1 a3) a1.2 a1.1 a2
  · exact cut22_T4_at B C h 1 2 3 0 1 2 3 (by decide) (by decide) hσ hτ hστ
      (th 1 2 (by decide) (by decide) a1 a2) a1.1 a1.2 a3
  · exact cut22_T4_at B C h 1 2 3 2 3 0 1 (by decide) (by decide) hτ hσ hτσ
      (th 1 2 (by decide) (by decide) a1 a2) a1.2 a1.1 a3
  · exact (not_all_eq B C h (th 1 2 (by decide) (by decide) a1 a2)
      (th 2 3 (by decide) (by decide) a2 a3)).elim

end RotaBinary
