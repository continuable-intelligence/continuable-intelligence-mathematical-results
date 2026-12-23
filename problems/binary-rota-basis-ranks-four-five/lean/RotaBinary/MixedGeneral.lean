import RotaBinary.MixedPatternCases
import RotaBinary.Occupation
import RotaBinary.TwoEqualFour

/-!
# The Y-lemma of the mixed-plane case in general (the mixed-plane Y-lemma)

* Pat a b c x: the classes (coordinates 2, 3) of x 0, x 1, x 2 are a, b, c.

* yGood_of_pat: the 49 patterns, by the theorems yGood_PB_PC of MixedPatternCases.
* classes_not_all_equal: a basis with one vector in P has off-plane classes not all equal
  (Laplace expansion along the column pairs {0, 1} and {2, 3}).
* **yMX_general** (the mixed-plane Y-lemma general): rows 1, 2 in the coordinates of the pivot row,
  B 0 and C 0 in P, the other vectors off P, both rows bases, no two vectors of one row with P-part
  zero (two vectors on the edge span (e 2, e 3) of row 0), no two vectors of one row on an edge of
  the other: some placement with B 0 in column 0 and C 0 in column 1 has X /= 0 and Y /= 0.

## decide sites

All are closed facts about fixed finite objects of constant size: (a) bijectivity of the fixed
tables of Fin 3 inside perm3 (row_pattern); (b) inequalities of fixed indices of Fin 3 and Fin 4
(yGood_of_pat, yMX_general, the values of swap 0 1 at 2, 3).
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- The classes of x 0, x 1, x 2 are a, b, c. -/
def Pat (a b c : ZMod 2 × ZMod 2) (x : Fin 3 → Fin 4 → ZMod 2) : Prop :=
  x 0 2 = a.1 ∧ x 0 3 = a.2 ∧ x 1 2 = b.1 ∧ x 1 3 = b.2 ∧ x 2 2 = c.1 ∧ x 2 3 = c.2

/-- The three nonzero classes. -/
theorem cls3 (v : Fin 4 → ZMod 2) (h : ¬ (v 2 = 0 ∧ v 3 = 0)) :
    (v 2 = 1 ∧ v 3 = 0) ∨ (v 2 = 0 ∧ v 3 = 1) ∨ (v 2 = 1 ∧ v 3 = 1) := by
  rcases zmod_two_cases (v 2) with h2 | h2 <;> rcases zmod_two_cases (v 3) with h3 | h3
  · exact (h ⟨h2, h3⟩).elim
  · exact Or.inr (Or.inl ⟨h2, h3⟩)
  · exact Or.inl ⟨h2, h3⟩
  · exact Or.inr (Or.inr ⟨h2, h3⟩)

/-- **The class law of a basis row.** Three off-plane vectors whose classes are not all equal
are, after a reordering, of one of the seven patterns. -/
theorem row_pattern (x : Fin 3 → Fin 4 → ZMod 2) (hoff : ∀ i, ¬ (x i 2 = 0 ∧ x i 3 = 0))
    (hne : ¬ (x 0 2 = x 1 2 ∧ x 0 3 = x 1 3 ∧ x 1 2 = x 2 2 ∧ x 1 3 = x 2 3)) :
    ∃ π : Equiv.Perm (Fin 3), Pat (1, 0) (0, 1) (1, 1) (x ∘ π) ∨
      Pat (1, 0) (1, 0) (0, 1) (x ∘ π) ∨
      Pat (1, 0) (1, 0) (1, 1) (x ∘ π) ∨
      Pat (0, 1) (0, 1) (1, 0) (x ∘ π) ∨
      Pat (0, 1) (0, 1) (1, 1) (x ∘ π) ∨
      Pat (1, 1) (1, 1) (1, 0) (x ∘ π) ∨
      Pat (1, 1) (1, 1) (0, 1) (x ∘ π) := by
  rcases cls3 (x 0) (hoff 0) with h0 | h0 | h0 <;> rcases cls3 (x 1) (hoff 1) with h1 | h1 | h1 <;>
    rcases cls3 (x 2) (hoff 2) with h2 | h2 | h2
  · exact (hne ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2], by rw [h1.1, h2.1],
      by rw [h1.2, h2.2]⟩).elim
  · refine ⟨perm3 ![0, 1, 2] (by decide), ?_⟩
    iterate 1 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm3 ![0, 1, 2] (by decide), ?_⟩
    iterate 2 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm3 ![0, 2, 1] (by decide), ?_⟩
    iterate 1 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2⟩
  · refine ⟨perm3 ![1, 2, 0] (by decide), ?_⟩
    iterate 3 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2⟩
  · refine ⟨perm3 ![0, 1, 2] (by decide), ?_⟩
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm3 ![0, 2, 1] (by decide), ?_⟩
    iterate 2 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2⟩
  · refine ⟨perm3 ![0, 2, 1] (by decide), ?_⟩
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2⟩
  · refine ⟨perm3 ![1, 2, 0] (by decide), ?_⟩
    iterate 5 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2⟩
  · refine ⟨perm3 ![1, 2, 0] (by decide), ?_⟩
    iterate 1 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2⟩
  · refine ⟨perm3 ![0, 2, 1] (by decide), ?_⟩
    iterate 3 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2⟩
  · refine ⟨perm3 ![1, 0, 2] (by decide), ?_⟩
    left
    exact ⟨h1.1, h1.2, h0.1, h0.2, h2.1, h2.2⟩
  · refine ⟨perm3 ![0, 1, 2] (by decide), ?_⟩
    iterate 3 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  · exact (hne ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2], by rw [h1.1, h2.1],
      by rw [h1.2, h2.2]⟩).elim
  · refine ⟨perm3 ![0, 1, 2] (by decide), ?_⟩
    iterate 4 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm3 ![2, 0, 1] (by decide), ?_⟩
    left
    exact ⟨h2.1, h2.2, h0.1, h0.2, h1.1, h1.2⟩
  · refine ⟨perm3 ![0, 2, 1] (by decide), ?_⟩
    iterate 4 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2⟩
  · refine ⟨perm3 ![1, 2, 0] (by decide), ?_⟩
    iterate 6 right
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2⟩
  · refine ⟨perm3 ![1, 2, 0] (by decide), ?_⟩
    iterate 2 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2⟩
  · refine ⟨perm3 ![1, 2, 0] (by decide), ?_⟩
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2⟩
  · refine ⟨perm3 ![0, 2, 1] (by decide), ?_⟩
    iterate 5 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2⟩
  · refine ⟨perm3 ![2, 1, 0] (by decide), ?_⟩
    left
    exact ⟨h2.1, h2.2, h1.1, h1.2, h0.1, h0.2⟩
  · refine ⟨perm3 ![1, 2, 0] (by decide), ?_⟩
    iterate 4 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2⟩
  · refine ⟨perm3 ![0, 2, 1] (by decide), ?_⟩
    iterate 6 right
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2⟩
  · refine ⟨perm3 ![0, 1, 2] (by decide), ?_⟩
    iterate 5 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm3 ![0, 1, 2] (by decide), ?_⟩
    iterate 6 right
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩
  · exact (hne ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2], by rw [h1.1, h2.1],
      by rw [h1.2, h2.2]⟩).elim

/-- The 49 patterns: dispatch to yGood_PB_PC. -/
theorem yGood_of_pat (x y : Fin 3 → Fin 4 → ZMod 2)
    (hx : Pat (1, 0) (0, 1) (1, 1) x ∨
      Pat (1, 0) (1, 0) (0, 1) x ∨
      Pat (1, 0) (1, 0) (1, 1) x ∨
      Pat (0, 1) (0, 1) (1, 0) x ∨
      Pat (0, 1) (0, 1) (1, 1) x ∨
      Pat (1, 1) (1, 1) (1, 0) x ∨
      Pat (1, 1) (1, 1) (0, 1) x)
    (hy : Pat (1, 0) (0, 1) (1, 1) y ∨
      Pat (1, 0) (1, 0) (0, 1) y ∨
      Pat (1, 0) (1, 0) (1, 1) y ∨
      Pat (0, 1) (0, 1) (1, 0) y ∨
      Pat (0, 1) (0, 1) (1, 1) y ∨
      Pat (1, 1) (1, 1) (1, 0) y ∨
      Pat (1, 1) (1, 1) (0, 1) y)
    (dx : x 0 ≠ x 1) (sx : x 0 + x 1 + x 2 ≠ 0) (dy : y 0 ≠ y 1) (sy : y 0 + y 1 + y 2 ≠ 0)
    (zx : ∀ i j : Fin 3, i ≠ j → ¬ (PZ (x i) ∧ PZ (x j)))
    (zy : ∀ i j : Fin 3, i ≠ j → ¬ (PZ (y i) ∧ PZ (y j)))
    (hxy : NoTwo x y) (hyx : NoTwo y x) : YGood x y := by
  rcases hx with ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ |
    ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ | ⟨a0, a1, a2, a3, a4, a5⟩ |
    ⟨a0, a1, a2, a3, a4, a5⟩ <;>
  rcases hy with ⟨b0, b1, b2, b3, b4, b5⟩ | ⟨b0, b1, b2, b3, b4, b5⟩ | ⟨b0, b1, b2, b3, b4, b5⟩ |
    ⟨b0, b1, b2, b3, b4, b5⟩ | ⟨b0, b1, b2, b3, b4, b5⟩ | ⟨b0, b1, b2, b3, b4, b5⟩ |
    ⟨b0, b1, b2, b3, b4, b5⟩
  · exact yGood_ABG_ABG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 sx sy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_ABG_AAB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 sx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_ABG_AAG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 sx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_ABG_BBA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 sx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_ABG_BBG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 sx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_ABG_GGA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 sx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_ABG_GGB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 sx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAB_ABG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx sy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAB_AAB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAB_AAG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAB_BBA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAB_BBG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAB_GGA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAB_GGB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAG_ABG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx sy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAG_AAB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAG_AAG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAG_BBA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAG_BBG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAG_GGA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_AAG_GGB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBA_ABG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx sy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBA_AAB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBA_AAG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBA_BBA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBA_BBG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBA_GGA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBA_GGB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBG_ABG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx sy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBG_AAB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBG_AAG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBG_BBA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBG_BBG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBG_GGA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_BBG_GGB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGA_ABG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx sy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGA_AAB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGA_AAG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGA_BBA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGA_BBG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGA_GGA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGA_GGB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGB_ABG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx sy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGB_AAB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGB_AAG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGB_BBA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGB_BBG x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGB_GGA x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx
  · exact yGood_GGB_GGB x y a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 dx dy
      (zx 0 1 (by decide)) (zx 0 2 (by decide)) (zx 1 2 (by decide))
      (zy 0 1 (by decide)) (zy 0 2 (by decide)) (zy 1 2 (by decide)) hxy hyx

/-- Reordering the triples keeps YGood. -/
theorem yGood_comp (x y : Fin 3 → Fin 4 → ZMod 2) (π ρ : Equiv.Perm (Fin 3))
    (h : YGood (x ∘ π) (y ∘ ρ)) : YGood x y := by
  obtain ⟨σ, τ, h1, h2⟩ := h
  exact ⟨π * σ, ρ * τ, h1, h2⟩

/-- Reordering the triples keeps NoTwo. -/
theorem noTwo_comp (x y : Fin 3 → Fin 4 → ZMod 2) (π ρ : Equiv.Perm (Fin 3)) (h : NoTwo x y) :
    NoTwo (x ∘ π) (y ∘ ρ) := by
  intro i j k l hij hkl hm
  exact h (π i) (π j) (ρ k) (ρ l) (π.injective.ne hij) (ρ.injective.ne hkl) hm

/-- The sum of a triple does not depend on the order. -/
theorem sum_perm3 (x : Fin 3 → Fin 4 → ZMod 2) (π : Equiv.Perm (Fin 3)) :
    x (π 0) + x (π 1) + x (π 2) = x 0 + x 1 + x 2 := by
  have h := Equiv.sum_comp π x
  simpa [Fin.sum_univ_three] using h

/-- A basis with one vector in P has off-plane classes not all equal. -/
theorem classes_not_all_equal (B : Fin 4 → Fin 4 → ZMod 2) (hB : LinearIndependent (ZMod 2) B)
    (h02 : B 0 2 = 0) (h03 : B 0 3 = 0) :
    ¬ (B 1 2 = B 2 2 ∧ B 1 3 = B 2 3 ∧ B 2 2 = B 3 2 ∧ B 2 3 = B 3 3) := by
  rintro ⟨e1, e2, e3, e4⟩
  apply (linearIndependent_iff_det_ne_zero (Matrix.of B)).1 hB
  rw [det_laplace_four]
  simp only [d01, d23, h02, h03]
  rw [← e3, ← e4, ← e1, ← e2]
  ring

/-- The three last vectors of a basis have a nonzero sum. -/
theorem sum_three_ne (B : Fin 4 → Fin 4 → ZMod 2) (hB : LinearIndependent (ZMod 2) B) :
    B 1 + B 2 + B 3 ≠ 0 := by
  intro h
  have h1 := Fintype.linearIndependent_iff.1 hB ![0, 1, 1, 1] (by simp [Fin.sum_univ_four, h]) 1
  simp at h1

theorem dfin_zero (σ : Equiv.Perm (Fin 3)) : Equiv.Perm.decomposeFin.symm (0, σ) 0 = 0 :=
  Equiv.Perm.decomposeFin_symm_apply_zero _ _

theorem dfin_succ (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    Equiv.Perm.decomposeFin.symm (0, σ) k.succ = (σ k).succ := by
  rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]

/-- From the triples to the placement of the pivot coordinates. -/
theorem yMX_of_yGood (B C : Fin 4 → Fin 4 → ZMod 2)
    (h : YGood (fun i => B i.succ) (fun i => C i.succ)) :
    ∃ β γ : Equiv.Perm (Fin 4), β 0 = 0 ∧ γ 1 = 0 ∧ minor2 2 3 (B (β 1)) (C (γ 0)) ≠ 0 ∧
      flatY (B (β 2)) (C (γ 2)) (B (β 3)) (C (γ 3)) ≠ 0 := by
  obtain ⟨σ, τ, h1, h2⟩ := h
  set β : Equiv.Perm (Fin 4) := Equiv.Perm.decomposeFin.symm (0, σ) with hβ
  set δ : Equiv.Perm (Fin 4) := Equiv.Perm.decomposeFin.symm (0, τ) with hδ
  set γ : Equiv.Perm (Fin 4) := δ * Equiv.swap 0 1 with hγ
  have b1 : β 1 = (σ 0).succ := dfin_succ σ 0
  have b2 : β 2 = (σ 1).succ := dfin_succ σ 1
  have b3 : β 3 = (σ 2).succ := dfin_succ σ 2
  have g0 : γ 0 = (τ 0).succ := by
    rw [hγ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact dfin_succ τ 0
  have g1 : γ 1 = 0 := by
    rw [hγ, Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact dfin_zero τ
  have g2 : γ 2 = (τ 1).succ := by
    rw [hγ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    exact dfin_succ τ 1
  have g3 : γ 3 = (τ 2).succ := by
    rw [hγ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    exact dfin_succ τ 2
  refine ⟨β, γ, dfin_zero σ, g1, ?_, ?_⟩
  · rw [b1, g0]
    exact h1
  · rw [b2, b3, g2, g3]
    exact h2

/-- **The mixed-plane Y-lemma in general.** Rows 1, 2 in the coordinates of the pivot row (row 0 the
coordinate basis, P = span (e 0, e 1)), B 0 and C 0 in P, the other vectors off P, both rows bases,
no two vectors of one row with P-part zero, and no two vectors of one row on an edge of the other:
some placement with B 0 in column 0 and C 0 in column 1 has X /= 0 (minor2 2 3 of the column-1
vector of row 1 and the column-0 vector of row 2) and Y /= 0. -/
theorem yMX_general (B C : Fin 4 → Fin 4 → ZMod 2) (hB : LinearIndependent (ZMod 2) B)
    (hC : LinearIndependent (ZMod 2) C) (hB02 : B 0 2 = 0) (hB03 : B 0 3 = 0) (hC02 : C 0 2 = 0)
    (hC03 : C 0 3 = 0) (hBoff : ∀ i : Fin 3, ¬ (B i.succ 2 = 0 ∧ B i.succ 3 = 0))
    (hCoff : ∀ i : Fin 3, ¬ (C i.succ 2 = 0 ∧ C i.succ 3 = 0))
    (hBz : ∀ i j : Fin 3, i ≠ j → ¬ (PZ (B i.succ) ∧ PZ (B j.succ)))
    (hCz : ∀ i j : Fin 3, i ≠ j → ¬ (PZ (C i.succ) ∧ PZ (C j.succ)))
    (hBC : NoTwo (fun i => B i.succ) (fun i => C i.succ))
    (hCB : NoTwo (fun i => C i.succ) (fun i => B i.succ)) :
    ∃ β γ : Equiv.Perm (Fin 4), β 0 = 0 ∧ γ 1 = 0 ∧ minor2 2 3 (B (β 1)) (C (γ 0)) ≠ 0 ∧
      flatY (B (β 2)) (C (γ 2)) (B (β 3)) (C (γ 3)) ≠ 0 := by
  apply yMX_of_yGood
  obtain ⟨π, hπ⟩ := row_pattern (fun i => B i.succ) hBoff (classes_not_all_equal B hB hB02 hB03)
  obtain ⟨ρ, hρ⟩ := row_pattern (fun i => C i.succ) hCoff (classes_not_all_equal C hC hC02 hC03)
  apply yGood_comp _ _ π ρ
  refine yGood_of_pat _ _ hπ hρ ?_ ?_ ?_ ?_ ?_ ?_ (noTwo_comp _ _ π ρ hBC) (noTwo_comp _ _ ρ π hCB)
  · intro h
    exact absurd (π.injective (Fin.succ_injective _ (hB.injective h))) (by decide)
  · change B (π 0).succ + B (π 1).succ + B (π 2).succ ≠ 0
    rw [sum_perm3 (fun i => B i.succ) π]
    exact sum_three_ne B hB
  · intro h
    exact absurd (ρ.injective (Fin.succ_injective _ (hC.injective h))) (by decide)
  · change C (ρ 0).succ + C (ρ 1).succ + C (ρ 2).succ ≠ 0
    rw [sum_perm3 (fun i => C i.succ) ρ]
    exact sum_three_ne C hC
  · exact fun i j h => hBz (π i) (π j) (π.injective.ne h)
  · exact fun i j h => hCz (ρ i) (ρ j) (ρ.injective.ne h)

end RotaBinary
