import RotaBinary.MixedGeneral

/-!
# The class law of a four-vector row

* Pat4 a b c d y: the classes (coordinates 2, 3) of y 0, y 1, y 2, y 3 are a, b, c, d.
* Pat7 x: the seven patterns of row_pattern (ABG, AAB, AAG, BBA, BBG, GGA, GGB).
* Pat12 y: the twelve patterns of four classes not all equal: {2,1,1} AABG, BBAG, GGAB; {2,2}
  AABB, AAGG, BBGG; {3,1} AAAB, AAAG, BBBA, BBBG, GGGA, GGGB (A = (1, 0), B = (0, 1), G = (1, 1)).
* quad_pattern: four off-plane vectors whose classes are not all equal are, after a reordering,
  of one of the twelve patterns.

## decide sites

Bijectivity of the fixed tables of Fin 4 inside perm4 (78 tables of constant size); no other.
-/

set_option autoImplicit false

namespace RotaBinary

/-- The classes of y 0, y 1, y 2, y 3 are a, b, c, d. -/
def Pat4 (a b c d : ZMod 2 × ZMod 2) (y : Fin 4 → Fin 4 → ZMod 2) : Prop :=
  y 0 2 = a.1 ∧ y 0 3 = a.2 ∧ y 1 2 = b.1 ∧ y 1 3 = b.2 ∧ y 2 2 = c.1 ∧ y 2 3 = c.2 ∧
    y 3 2 = d.1 ∧ y 3 3 = d.2

/-- The seven patterns of three off-plane vectors (row_pattern). -/
def Pat7 (x : Fin 3 → Fin 4 → ZMod 2) : Prop :=
  Pat (1, 0) (0, 1) (1, 1) x ∨
    Pat (1, 0) (1, 0) (0, 1) x ∨
    Pat (1, 0) (1, 0) (1, 1) x ∨
    Pat (0, 1) (0, 1) (1, 0) x ∨
    Pat (0, 1) (0, 1) (1, 1) x ∨
    Pat (1, 1) (1, 1) (1, 0) x ∨
    Pat (1, 1) (1, 1) (0, 1) x

/-- The twelve patterns of four off-plane vectors whose classes are not all equal. -/
def Pat12 (y : Fin 4 → Fin 4 → ZMod 2) : Prop :=
  Pat4 (1, 0) (1, 0) (0, 1) (1, 1) y ∨
    Pat4 (0, 1) (0, 1) (1, 0) (1, 1) y ∨
    Pat4 (1, 1) (1, 1) (1, 0) (0, 1) y ∨
    Pat4 (1, 0) (1, 0) (0, 1) (0, 1) y ∨
    Pat4 (1, 0) (1, 0) (1, 1) (1, 1) y ∨
    Pat4 (0, 1) (0, 1) (1, 1) (1, 1) y ∨
    Pat4 (1, 0) (1, 0) (1, 0) (0, 1) y ∨
    Pat4 (1, 0) (1, 0) (1, 0) (1, 1) y ∨
    Pat4 (0, 1) (0, 1) (0, 1) (1, 0) y ∨
    Pat4 (0, 1) (0, 1) (0, 1) (1, 1) y ∨
    Pat4 (1, 1) (1, 1) (1, 1) (1, 0) y ∨
    Pat4 (1, 1) (1, 1) (1, 1) (0, 1) y

/-- **The class law of a four-vector row.** Four off-plane vectors whose classes are not all
equal are, after a reordering, of one of the twelve patterns. -/
theorem quad_pattern (y : Fin 4 → Fin 4 → ZMod 2) (hoff : ∀ i, ¬ (y i 2 = 0 ∧ y i 3 = 0))
    (hne : ¬ (y 0 2 = y 1 2 ∧ y 0 3 = y 1 3 ∧ y 1 2 = y 2 2 ∧ y 1 3 = y 2 3 ∧ y 2 2 = y 3 2 ∧
      y 2 3 = y 3 3)) :
    ∃ ρ : Equiv.Perm (Fin 4), Pat12 (y ∘ ρ) := by
  rcases cls3 (y 0) (hoff 0) with h0 | h0 | h0 <;> rcases cls3 (y 1) (hoff 1) with h1 | h1 | h1 <;>
    rcases cls3 (y 2) (hoff 2) with h2 | h2 | h2 <;> rcases cls3 (y 3) (hoff 3) with h3 | h3 | h3
  · exact (hne ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2], by rw [h1.1, h2.1],
      by rw [h1.2, h2.2], by rw [h2.1, h3.1], by rw [h2.2, h3.2]⟩).elim
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 6 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 7 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 1, 3, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 6 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 3 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 1, 3, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 7 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 1, 3, 2] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 4 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 2, 3, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 6 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 2, 1, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 3 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 2, 1, 3] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 3, 1, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 3 right
    left
    exact ⟨h0.1, h0.2, h3.1, h3.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![1, 2, 3, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 8 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![1, 2, 0, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 3, 1, 2] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h0.1, h0.2, h3.1, h3.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![1, 3, 0, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h1.1, h1.2, h3.1, h3.2, h0.1, h0.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![2, 3, 0, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h2.1, h2.2, h3.1, h3.2, h0.1, h0.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 2, 3, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 7 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 2, 3, 1] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 2, 1, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 4 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 3, 2, 1] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h0.1, h0.2, h3.1, h3.2, h2.1, h2.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![2, 3, 0, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h2.1, h2.2, h3.1, h3.2, h0.1, h0.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![1, 3, 0, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h1.1, h1.2, h3.1, h3.2, h0.1, h0.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 3, 1, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 4 right
    left
    exact ⟨h0.1, h0.2, h3.1, h3.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![1, 2, 0, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![1, 2, 3, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 10 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![1, 2, 3, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 6 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![1, 2, 0, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 3 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![1, 2, 0, 3] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![1, 3, 0, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 3 right
    left
    exact ⟨h1.1, h1.2, h3.1, h3.2, h0.1, h0.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 2, 3, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 8 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 2, 1, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![1, 3, 0, 2] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h1.1, h1.2, h3.1, h3.2, h0.1, h0.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 3, 1, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h0.1, h0.2, h3.1, h3.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![2, 3, 1, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h2.1, h2.2, h3.1, h3.2, h1.1, h1.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![2, 3, 0, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 3 right
    left
    exact ⟨h2.1, h2.2, h3.1, h3.2, h0.1, h0.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 1, 3, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 8 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 8 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · exact (hne ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2], by rw [h1.1, h2.1],
      by rw [h1.2, h2.2], by rw [h2.1, h3.1], by rw [h2.2, h3.2]⟩).elim
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 9 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 1, 3, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 1, 3, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 9 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 5 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![2, 3, 0, 1] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h2.1, h2.2, h3.1, h3.2, h0.1, h0.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 3, 2, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h0.1, h0.2, h3.1, h3.2, h2.1, h2.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![1, 3, 2, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h1.1, h1.2, h3.1, h3.2, h2.1, h2.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![0, 2, 3, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 2, 3, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 9 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 2, 1, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 5 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![1, 2, 3, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![0, 3, 1, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 5 right
    left
    exact ⟨h0.1, h0.2, h3.1, h3.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![1, 2, 3, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 11 right
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![1, 2, 3, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 7 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![1, 2, 3, 0] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![1, 2, 0, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 4 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![1, 3, 2, 0] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h1.1, h1.2, h3.1, h3.2, h2.1, h2.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![2, 3, 1, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h2.1, h2.2, h3.1, h3.2, h1.1, h1.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![0, 3, 1, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h0.1, h0.2, h3.1, h3.2, h1.1, h1.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![1, 3, 0, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 4 right
    left
    exact ⟨h1.1, h1.2, h3.1, h3.2, h0.1, h0.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 2, 1, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h1.1, h1.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 2, 3, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 10 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![2, 3, 1, 0] (by decide), ?_⟩
    unfold Pat12
    left
    exact ⟨h2.1, h2.2, h3.1, h3.2, h1.1, h1.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![1, 3, 2, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h1.1, h1.2, h3.1, h3.2, h2.1, h2.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![0, 3, 2, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h0.1, h0.2, h3.1, h3.2, h2.1, h2.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![1, 2, 3, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 1 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![1, 2, 3, 0] (by decide), ?_⟩
    unfold Pat12
    iterate 9 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h0.1, h0.2⟩
  · refine ⟨perm4 ![1, 2, 0, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 5 right
    left
    exact ⟨h1.1, h1.2, h2.1, h2.2, h0.1, h0.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 2, 3, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![1, 3, 0, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 5 right
    left
    exact ⟨h1.1, h1.2, h3.1, h3.2, h0.1, h0.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 2, 3, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 11 right
    exact ⟨h0.1, h0.2, h2.1, h2.2, h3.1, h3.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![2, 3, 0, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 4 right
    left
    exact ⟨h2.1, h2.2, h3.1, h3.2, h0.1, h0.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 1, 3, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 10 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 1, 3, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 2 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![2, 3, 0, 1] (by decide), ?_⟩
    unfold Pat12
    iterate 5 right
    left
    exact ⟨h2.1, h2.2, h3.1, h3.2, h0.1, h0.2, h1.1, h1.2⟩
  · refine ⟨perm4 ![0, 1, 3, 2] (by decide), ?_⟩
    unfold Pat12
    iterate 11 right
    exact ⟨h0.1, h0.2, h1.1, h1.2, h3.1, h3.2, h2.1, h2.2⟩
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 10 right
    left
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · refine ⟨perm4 ![0, 1, 2, 3] (by decide), ?_⟩
    unfold Pat12
    iterate 11 right
    exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
  · exact (hne ⟨by rw [h0.1, h1.1], by rw [h0.2, h1.2], by rw [h1.1, h2.1],
      by rw [h1.2, h2.2], by rw [h2.1, h3.1], by rw [h2.2, h3.2]⟩).elim

end RotaBinary
