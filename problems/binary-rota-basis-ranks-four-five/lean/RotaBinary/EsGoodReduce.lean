import RotaBinary.Cut31

/-!
# The sparse-edge Y-lemma by the class shape of row 2

The four classes of row 2 are not all equal (`classes4_not_all_equal`), so after a
reordering of row 2 its class shape is (3,1), (2,2) or (2,1,1) (three nonzero classes only:
`cls_three_sum`). `esGood_of_cut211` reduces the sparse-edge Y-lemma for every sparse-edge frame to
the shape (2,1,1), through `esGood_cut31` and `esGood_cut22`; the branch is taken on the class
relations of row 2 only.

## decide sites

Inequalities of fixed indices of Fin 4; no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- Four pairwise distinct classes of off-plane vectors do not exist. -/
theorem cls_four_ne (C : Fin 4 → Fin 4 → ZMod 2) (oC : ∀ k, ¬ (C k 2 = 0 ∧ C k 3 = 0))
    (d01 : cls (C 0) ≠ cls (C 1)) (d02 : cls (C 0) ≠ cls (C 2)) (d12 : cls (C 1) ≠ cls (C 2))
    (d13 : cls (C 1) ≠ cls (C 3)) (d23 : cls (C 2) ≠ cls (C 3)) : cls (C 0) = cls (C 3) := by
  have a := cls_three_sum (C 0) (C 1) (C 2) (oC 0) (oC 1) (oC 2) d01 d02 d12
  have b := cls_three_sum (C 1) (C 2) (C 3) (oC 1) (oC 2) (oC 3) d12 d13 d23
  simp only [Pi.add_apply] at a b
  exact Prod.ext (show C 0 2 = C 3 2 by linear_combination a.1 - b.1)
    (show C 0 3 = C 3 3 by linear_combination a.2 - b.2)

/-- **The sparse-edge Y-lemma from the shape (2,1,1).** The sparse-edge Y-lemma holds for every
sparse-edge frame as soon as it holds for the row-2 shape (2,1,1): the shapes (3,1) and (2,2) are
`esGood_cut31` and `esGood_cut22`, every shape is reached by a reordering of row 2. -/
theorem esGood_of_cut211
    (H : ∀ B C : Fin 4 → Fin 4 → ZMod 2, ESHyp B C → cls (C 0) = cls (C 1) →
      cls (C 0) ≠ cls (C 2) → cls (C 0) ≠ cls (C 3) → cls (C 2) ≠ cls (C 3) → ESGood B C)
    (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) : ESGood B C := by
  have oC := h.2.2.2.2.2.1
  have P31 : ∀ l0 l1 l2 l3 : Fin 4, D4 l0 l1 l2 l3 → cls (C l0) = cls (C l1) →
      cls (C l0) = cls (C l2) → cls (C l0) ≠ cls (C l3) → ESGood B C :=
    fun l0 l1 l2 l3 hC x y z => good_of_perm B C h 1 2 3 l0 l1 l2 l3 (by decide) hC
      fun B' C' h' _ _ _ f0 f1 f2 f3 => esGood_cut31 B' C' h' (by rw [f0, f1]; exact x)
        (by rw [f0, f2]; exact y) (by rw [f0, f3]; exact z)
  have P22 : ∀ l0 l1 l2 l3 : Fin 4, D4 l0 l1 l2 l3 → cls (C l0) = cls (C l1) →
      cls (C l2) = cls (C l3) → cls (C l0) ≠ cls (C l2) → ESGood B C :=
    fun l0 l1 l2 l3 hC x y z => good_of_perm B C h 1 2 3 l0 l1 l2 l3 (by decide) hC
      fun B' C' h' _ _ _ f0 f1 f2 f3 => esGood_cut22 B' C' h' (by rw [f0, f1]; exact x)
        (by rw [f2, f3]; exact y) (by rw [f0, f2]; exact z)
  have P211 : ∀ l0 l1 l2 l3 : Fin 4, D4 l0 l1 l2 l3 → cls (C l0) = cls (C l1) →
      cls (C l0) ≠ cls (C l2) → cls (C l0) ≠ cls (C l3) → cls (C l2) ≠ cls (C l3) →
      ESGood B C :=
    fun l0 l1 l2 l3 hC x y z w => good_of_perm B C h 1 2 3 l0 l1 l2 l3 (by decide) hC
      fun B' C' h' _ _ _ f0 f1 f2 f3 => H B' C' h' (by rw [f0, f1]; exact x)
        (by rw [f0, f2]; exact y) (by rw [f0, f3]; exact z) (by rw [f2, f3]; exact w)
  by_cases a : cls (C 0) = cls (C 1)
  · by_cases b : cls (C 0) = cls (C 2)
    · by_cases c : cls (C 0) = cls (C 3)
      · exact (classes4_not_all_equal C h.2.1 ⟨congrArg Prod.fst a, congrArg Prod.snd a,
          congrArg Prod.fst (a.symm.trans b), congrArg Prod.snd (a.symm.trans b),
          congrArg Prod.fst (b.symm.trans c), congrArg Prod.snd (b.symm.trans c)⟩).elim
      · exact P31 0 1 2 3 (by decide) a b c
    · by_cases c : cls (C 0) = cls (C 3)
      · exact P31 0 1 3 2 (by decide) a c b
      · by_cases d : cls (C 2) = cls (C 3)
        · exact P22 0 1 2 3 (by decide) a d b
        · exact P211 0 1 2 3 (by decide) a b c d
  · by_cases b : cls (C 0) = cls (C 2)
    · by_cases c : cls (C 0) = cls (C 3)
      · exact P31 0 2 3 1 (by decide) b c a
      · by_cases d : cls (C 1) = cls (C 3)
        · exact P22 0 2 1 3 (by decide) b d a
        · exact P211 0 2 1 3 (by decide) b a c d
    · by_cases c : cls (C 0) = cls (C 3)
      · by_cases d : cls (C 1) = cls (C 2)
        · exact P22 0 3 1 2 (by decide) c d a
        · exact P211 0 3 1 2 (by decide) c a b d
      · by_cases d : cls (C 1) = cls (C 2)
        · by_cases e : cls (C 1) = cls (C 3)
          · exact P31 1 2 3 0 (by decide) d e (fun q => a q.symm)
          · exact P211 1 2 0 3 (by decide) d (fun q => a q.symm) e c
        · by_cases e : cls (C 1) = cls (C 3)
          · exact P211 1 3 0 2 (by decide) e (fun q => a q.symm) d b
          · by_cases f : cls (C 2) = cls (C 3)
            · exact P211 2 3 0 1 (by decide) f (fun q => b q.symm) (fun q => d q.symm) a
            · exact (c (cls_four_ne C oC a b d e f)).elim

end RotaBinary
