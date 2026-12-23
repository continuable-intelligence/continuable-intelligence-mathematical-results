import RotaBinary.Cut211T4

/-!
# The (2,1,1) law and the sparse-edge Y-lemma for every sparse-edge frame

Row 2 of shape (2,1,1): `C 0, C 1` of class sigma, `C 2` of class tau, `C 3` of class
rho. Every class of row 1 is one of the three; the type lemmas `cut211_T1` to `cut211_T4` with
the reorderings of the rows (`good_of_perm`) and the mirror tau <-> rho close every row 1.

* `third211`: an off-plane class other than sigma and tau is rho.
* `type_sst`, `type_tts`: the types (sigma, sigma, tau) and (tau, tau, sigma) at positions 1, 2, 3,
  every position of the common vector.
* `place211`: a type at positions `i1, i2, i3` of row 1 with row 2 in the order `0, 1, l2, l3`.
* **`esGood_cut211`**: the sparse-edge Y-lemma for the shape (2,1,1), every row 1.
* **`esGood_es`**: the sparse-edge Y-lemma for every sparse-edge frame
  (`esGood_of_cut211 esGood_cut211`).

## decide sites

Inequalities of fixed indices of Fin 4 and the two fixed placements `(l2, l3)` in
`{(2, 3), (3, 2)}`; no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- An off-plane class other than sigma and tau is rho (shape (2,1,1)). -/
theorem third211 (C : Fin 4 → Fin 4 → ZMod 2) (oC : ∀ k, ¬ (C k 2 = 0 ∧ C k 3 = 0))
    (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3)) (h23 : cls (C 2) ≠ cls (C 3))
    (x : Fin 4 → ZMod 2) (ox : ¬ (x 2 = 0 ∧ x 3 = 0)) (x0 : cls x ≠ cls (C 0))
    (x2 : cls x ≠ cls (C 2)) : cls x = cls (C 3) := by
  have a := cls_three_sum (C 0) (C 2) x (oC 0) (oC 2) ox h02 (fun e => x0 e.symm)
    (fun e => x2 e.symm)
  have b := cls_three_sum (C 0) (C 2) (C 3) (oC 0) (oC 2) (oC 3) h02 h03 h23
  simp only [Pi.add_apply] at a b
  exact Prod.ext (show x 2 = C 3 2 by linear_combination a.1 - b.1)
    (show x 3 = C 3 3 by linear_combination a.2 - b.2)

/-- **Type (sigma, sigma, tau)** at positions 1, 2, 3, every position of the common vector. -/
theorem type_sst (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3))
    (h23 : cls (C 2) ≠ cls (C 3)) (b1 : cls (B 1) = cls (C 0)) (b2 : cls (B 2) = cls (C 0))
    (b3 : cls (B 3) = cls (C 2)) : ESGood B C := by
  have h12 : cls (C 1) ≠ cls (C 2) := by rw [← h01]; exact h02
  have h13 : cls (C 1) ≠ cls (C 3) := by rw [← h01]; exact h03
  by_cases e10 : B 1 = C 0
  · exact cut211_T2c B C h h01 h02 h03 h23 b1 b2 b3 e10
  by_cases e11 : B 1 = C 1
  · exact good_of_perm B C h 1 2 3 1 0 2 3 (by decide) (by decide)
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut211_T2c B' C' h' (by rw [f0, f1]; exact h01.symm)
        (by rw [f0, f2]; exact h12) (by rw [f0, f3]; exact h13) (by rw [f2, f3]; exact h23)
        (by rw [e1, f0]; exact b1.trans h01) (by rw [e2, f0]; exact b2.trans h01)
        (by rw [e3, f2]; exact b3) (by rw [e1, f0]; exact e11)
  by_cases e20 : B 2 = C 0
  · exact good_of_perm B C h 2 1 3 0 1 2 3 (by decide) (by decide)
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut211_T2c B' C' h' (by rw [f0, f1]; exact h01)
        (by rw [f0, f2]; exact h02) (by rw [f0, f3]; exact h03) (by rw [f2, f3]; exact h23)
        (by rw [e1, f0]; exact b2) (by rw [e2, f0]; exact b1) (by rw [e3, f2]; exact b3)
        (by rw [e1, f0]; exact e20)
  by_cases e21 : B 2 = C 1
  · exact good_of_perm B C h 2 1 3 1 0 2 3 (by decide) (by decide)
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut211_T2c B' C' h' (by rw [f0, f1]; exact h01.symm)
        (by rw [f0, f2]; exact h12) (by rw [f0, f3]; exact h13) (by rw [f2, f3]; exact h23)
        (by rw [e1, f0]; exact b2.trans h01) (by rw [e2, f0]; exact b1.trans h01)
        (by rw [e3, f2]; exact b3) (by rw [e1, f0]; exact e21)
  exact cut211_T2 B C h h01 h02 h03 h23 b1 b2 b3 e10 e11 e20 e21

/-- **Type (tau, tau, sigma)** at positions 1, 2, 3, every position of the common vector. -/
theorem type_tts (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3))
    (h23 : cls (C 2) ≠ cls (C 3)) (b1 : cls (B 1) = cls (C 2)) (b2 : cls (B 2) = cls (C 2))
    (b3 : cls (B 3) = cls (C 0)) : ESGood B C := by
  have h12 : cls (C 1) ≠ cls (C 2) := by rw [← h01]; exact h02
  have h13 : cls (C 1) ≠ cls (C 3) := by rw [← h01]; exact h03
  by_cases e30 : B 3 = C 0
  · exact cut211_T3c B C h h01 h02 h03 h23 b1 b2 b3 e30
  by_cases e31 : B 3 = C 1
  · exact good_of_perm B C h 1 2 3 1 0 2 3 (by decide) (by decide)
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => cut211_T3c B' C' h' (by rw [f0, f1]; exact h01.symm)
        (by rw [f0, f2]; exact h12) (by rw [f0, f3]; exact h13) (by rw [f2, f3]; exact h23)
        (by rw [e1, f2]; exact b1) (by rw [e2, f2]; exact b2)
        (by rw [e3, f0]; exact b3.trans h01) (by rw [e3, f0]; exact e31)
  exact cut211_T3 B C h h01 h02 h03 h23 b1 b2 b3 e30 e31

/-- **Placement.** A type at positions `i1, i2, i3` of row 1, with row 2 read in the order
`0, 1, l2, l3` (`(l2, l3)` is `(2, 3)` or the mirror `(3, 2)`). -/
theorem place211 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3))
    (h23 : cls (C 2) ≠ cls (C 3)) (i1 i2 i3 l2 l3 : Fin 4) (hB : D4 0 i1 i2 i3)
    (hl : (l2 = 2 ∧ l3 = 3) ∨ (l2 = 3 ∧ l3 = 2))
    (K : ∀ B' C' : Fin 4 → Fin 4 → ZMod 2, ESHyp B' C' → cls (C' 0) = cls (C' 1) →
      cls (C' 0) ≠ cls (C' 2) → cls (C' 0) ≠ cls (C' 3) → cls (C' 2) ≠ cls (C' 3) →
      B' 1 = B i1 → B' 2 = B i2 → B' 3 = B i3 → C' 0 = C 0 → C' 2 = C l2 → C' 3 = C l3 →
      ESGood B' C') : ESGood B C := by
  rcases hl with ⟨r2, r3⟩ | ⟨r2, r3⟩
  · subst r2 r3
    exact good_of_perm B C h i1 i2 i3 0 1 2 3 hB (by decide)
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => K B' C' h' (by rw [f0, f1]; exact h01)
        (by rw [f0, f2]; exact h02) (by rw [f0, f3]; exact h03) (by rw [f2, f3]; exact h23)
        e1 e2 e3 f0 f2 f3
  · subst r2 r3
    exact good_of_perm B C h i1 i2 i3 0 1 3 2 hB (by decide)
      fun B' C' h' e1 e2 e3 f0 f1 f2 f3 => K B' C' h' (by rw [f0, f1]; exact h01)
        (by rw [f0, f2]; exact h03) (by rw [f0, f3]; exact h02)
        (by rw [f2, f3]; exact fun q => h23 q.symm) e1 e2 e3 f0 f2 f3

/-- **The (2,1,1) law of.** the sparse-edge Y-lemma holds for every sparse-edge frame whose row 2
has the class shape (2,1,1), for every row 1. The branch is taken on the class relations of
`B 1, B 2, B 3` to sigma, tau, rho only (27 branches, 3 empty). -/
theorem esGood_cut211 (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C)
    (h01 : cls (C 0) = cls (C 1)) (h02 : cls (C 0) ≠ cls (C 2)) (h03 : cls (C 0) ≠ cls (C 3))
    (h23 : cls (C 2) ≠ cls (C 3)) : ESGood B C := by
  have oC := h.2.2.2.2.2.1
  have oB := es_offB B C h
  have tri : ∀ k : Fin 4, k ≠ 0 → cls (B k) = cls (C 0) ∨ cls (B k) = cls (C 2) ∨
      cls (B k) = cls (C 3) := by
    intro k hk
    by_cases a : cls (B k) = cls (C 0)
    · exact Or.inl a
    by_cases b : cls (B k) = cls (C 2)
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (third211 C oC h02 h03 h23 _ (oB k hk) a b))
  have sst : ∀ i1 i2 i3 l2 l3 : Fin 4, D4 0 i1 i2 i3 → ((l2 = 2 ∧ l3 = 3) ∨ (l2 = 3 ∧ l3 = 2)) →
      cls (B i1) = cls (C 0) → cls (B i2) = cls (C 0) → cls (B i3) = cls (C l2) → ESGood B C :=
    fun i1 i2 i3 l2 l3 hB hl a1 a2 a3 => place211 B C h h01 h02 h03 h23 i1 i2 i3 l2 l3 hB hl
      fun B' C' h' s01 s02 s03 s23 e1 e2 e3 f0 f2 _ => type_sst B' C' h' s01 s02 s03 s23
        (by rw [e1, f0]; exact a1) (by rw [e2, f0]; exact a2) (by rw [e3, f2]; exact a3)
  have tts : ∀ i1 i2 i3 l2 l3 : Fin 4, D4 0 i1 i2 i3 → ((l2 = 2 ∧ l3 = 3) ∨ (l2 = 3 ∧ l3 = 2)) →
      cls (B i1) = cls (C l2) → cls (B i2) = cls (C l2) → cls (B i3) = cls (C 0) → ESGood B C :=
    fun i1 i2 i3 l2 l3 hB hl a1 a2 a3 => place211 B C h h01 h02 h03 h23 i1 i2 i3 l2 l3 hB hl
      fun B' C' h' s01 s02 s03 s23 e1 e2 e3 f0 f2 _ => type_tts B' C' h' s01 s02 s03 s23
        (by rw [e1, f2]; exact a1) (by rw [e2, f2]; exact a2) (by rw [e3, f0]; exact a3)
  have ttr : ∀ i1 i2 i3 l2 l3 : Fin 4, D4 0 i1 i2 i3 → ((l2 = 2 ∧ l3 = 3) ∨ (l2 = 3 ∧ l3 = 2)) →
      cls (B i1) = cls (C l2) → cls (B i2) = cls (C l2) → cls (B i3) = cls (C l3) → ESGood B C :=
    fun i1 i2 i3 l2 l3 hB hl a1 a2 a3 => place211 B C h h01 h02 h03 h23 i1 i2 i3 l2 l3 hB hl
      fun B' C' h' s01 s02 s03 s23 e1 e2 e3 _ f2 f3 => cut211_T4 B' C' h' s01 s02 s03 s23
        (by rw [e1, f2]; exact a1) (by rw [e2, f2]; exact a2) (by rw [e3, f3]; exact a3)
  have abg : ∀ i1 i2 i3 : Fin 4, D4 0 i1 i2 i3 → cls (B i1) = cls (C 0) →
      cls (B i2) = cls (C 2) → cls (B i3) = cls (C 3) → ESGood B C :=
    fun i1 i2 i3 hB a1 a2 a3 => place211 B C h h01 h02 h03 h23 i1 i2 i3 2 3 hB (by decide)
      fun B' C' h' s01 s02 s03 s23 e1 e2 e3 f0 f2 f3 => cut211_T1 B' C' h' s01 s02 s03 s23
        (by rw [e1, f0]; exact a1) (by rw [e2, f2]; exact a2) (by rw [e3, f3]; exact a3)
  rcases tri 1 (by decide) with a1 | a1 | a1 <;> rcases tri 2 (by decide) with a2 | a2 | a2 <;>
    rcases tri 3 (by decide) with a3 | a3 | a3
  · exact (not_all_eq B C h (a1.trans a2.symm) (a2.trans a3.symm)).elim
  · exact sst 1 2 3 2 3 (by decide) (by decide) a1 a2 a3
  · exact sst 1 2 3 3 2 (by decide) (by decide) a1 a2 a3
  · exact sst 1 3 2 2 3 (by decide) (by decide) a1 a3 a2
  · exact tts 2 3 1 2 3 (by decide) (by decide) a2 a3 a1
  · exact abg 1 2 3 (by decide) a1 a2 a3
  · exact sst 1 3 2 3 2 (by decide) (by decide) a1 a3 a2
  · exact abg 1 3 2 (by decide) a1 a3 a2
  · exact tts 2 3 1 3 2 (by decide) (by decide) a2 a3 a1
  · exact sst 2 3 1 2 3 (by decide) (by decide) a2 a3 a1
  · exact tts 1 3 2 2 3 (by decide) (by decide) a1 a3 a2
  · exact abg 2 1 3 (by decide) a2 a1 a3
  · exact tts 1 2 3 2 3 (by decide) (by decide) a1 a2 a3
  · exact (not_all_eq B C h (a1.trans a2.symm) (a2.trans a3.symm)).elim
  · exact ttr 1 2 3 2 3 (by decide) (by decide) a1 a2 a3
  · exact abg 3 1 2 (by decide) a3 a1 a2
  · exact ttr 1 3 2 2 3 (by decide) (by decide) a1 a3 a2
  · exact ttr 2 3 1 3 2 (by decide) (by decide) a2 a3 a1
  · exact sst 2 3 1 3 2 (by decide) (by decide) a2 a3 a1
  · exact abg 2 3 1 (by decide) a2 a3 a1
  · exact tts 1 3 2 3 2 (by decide) (by decide) a1 a3 a2
  · exact abg 3 2 1 (by decide) a3 a2 a1
  · exact ttr 2 3 1 2 3 (by decide) (by decide) a2 a3 a1
  · exact ttr 1 3 2 3 2 (by decide) (by decide) a1 a3 a2
  · exact tts 1 2 3 3 2 (by decide) (by decide) a1 a2 a3
  · exact ttr 1 2 3 3 2 (by decide) (by decide) a1 a2 a3
  · exact (not_all_eq B C h (a1.trans a2.symm) (a2.trans a3.symm)).elim

/-- **The sparse-edge Y-lemma for every sparse-edge frame**: the reduction `esGood_of_cut211`
applied to the (2,1,1) law. -/
theorem esGood_es (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) : ESGood B C :=
  esGood_of_cut211 esGood_cut211 B C h

end RotaBinary
