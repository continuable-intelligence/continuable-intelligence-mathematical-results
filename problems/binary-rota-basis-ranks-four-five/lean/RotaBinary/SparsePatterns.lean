import RotaBinary.SparseQuadPattern
import RotaBinary.HalfChoice
import RotaBinary.OffPlane

/-!
# The sparse-edge case: the Y-lemma reduced to class patterns

Coordinates
of the pivot row: row 0 is the coordinate basis (coordRow), P = span (e 0, e 1), the class of a
vector is its image (v 2, v 3) in V / P (cls). Row 1 is B with B 0 in P (the occupant of the
pivot edge), row 2 is C.

* ESGood B C: the conclusion of the sparse-edge Y-lemma, the half choice of the one-occupant pivot
  completed by the block Y: an ordering beta of B with beta 0 = 0 and an ordering gamma of C such
  that b1 = B (beta 1) and w1 = C (gamma 1) have one class and are distinct, the class of
  w0 = C (gamma 0) differs from it (the form omega is nonzero), and flatY of the remaining pairs
  is nonzero.
* ESHyp B C: the hypotheses of the sparse-edge Y-lemma: both rows bases, B 0 in P, the other seven
  vectors off P, and sparse edges of the frame ![coordRow, B, C].
* classes4_not_all_equal: the four vectors of a basis do not all have one class (Laplace
  expansion along the column pairs {0, 1} and {2, 3}).
* edgeSparse_comp, esHyp_comp, esGood_comp: reorderings inside the rows keep the hypotheses and
  the conclusion.
* **esGood_of_pat**: the sparse-edge Y-lemma follows from its
  instances on the 7 x 12 = 84 pattern pairs (Pat7 of B 1, B 2, B 3 and Pat12 of C), through
  classes_not_all_equal -> row_pattern (row B) and classes4_not_all_equal -> quad_pattern (row C),
  then esHyp_comp and esGood_comp.
* mixedPairing_cross: the mixed pairing of the remaining pairs is the sum over the four cross
  pairs (b, w) of minor2 0 1 (b, w) * minor2 2 3 of the complementary pair (characteristic 2):
  the P-dependence of one cross pair times the class distinction of the other.
* esGood_of_mu: a nonzero mixed pairing gives an ordering of columns 2, 3 with Y /= 0.

## decide sites

Inequalities of fixed indices of Fin 4 (the values of swap 2 3 at 0, 1); no other.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- Row 0 in its own coordinates: the coordinate basis. -/
def coordRow : Fin 4 → Fin 4 → ZMod 2 := fun k => Pi.single k 1

/-- The conclusion of the sparse-edge Y-lemma. -/
def ESGood (B C : Fin 4 → Fin 4 → ZMod 2) : Prop :=
  ∃ β γ : Equiv.Perm (Fin 4), β 0 = 0 ∧ cls (C (γ 1)) = cls (B (β 1)) ∧ B (β 1) ≠ C (γ 1) ∧
    C (γ 0) 3 * B (β 1) 2 + C (γ 0) 2 * B (β 1) 3 ≠ 0 ∧
    flatY (B (β 2)) (C (γ 2)) (B (β 3)) (C (γ 3)) ≠ 0

/-- The hypotheses of the sparse-edge Y-lemma. -/
def ESHyp (B C : Fin 4 → Fin 4 → ZMod 2) : Prop :=
  LinearIndependent (ZMod 2) B ∧ LinearIndependent (ZMod 2) C ∧ B 0 2 = 0 ∧ B 0 3 = 0 ∧
    (∀ k : Fin 3, ¬ (B k.succ 2 = 0 ∧ B k.succ 3 = 0)) ∧ (∀ k, ¬ (C k 2 = 0 ∧ C k 3 = 0)) ∧
    EdgeSparse ![coordRow, B, C]

/-- The four vectors of a basis do not all have one class. -/
theorem classes4_not_all_equal (C : Fin 4 → Fin 4 → ZMod 2) (hC : LinearIndependent (ZMod 2) C) :
    ¬ (C 0 2 = C 1 2 ∧ C 0 3 = C 1 3 ∧ C 1 2 = C 2 2 ∧ C 1 3 = C 2 3 ∧ C 2 2 = C 3 2 ∧
      C 2 3 = C 3 3) := by
  rintro ⟨e1, e2, e3, e4, e5, e6⟩
  apply (linearIndependent_iff_det_ne_zero (Matrix.of C)).1 hC
  rw [det_laplace_four]
  simp only [d01, d23]
  rw [← e5, ← e6, ← e3, ← e4, ← e1, ← e2]
  ring

/-- Reorderings inside the rows keep sparse edges. -/
theorem edgeSparse_comp (A : Fin 3 → Fin 4 → Fin 4 → ZMod 2) (π : Fin 3 → Equiv.Perm (Fin 4))
    (h : EdgeSparse A) : EdgeSparse (fun i k => A i (π i k)) := by
  intro i k l hkl j m j' m' hji hj'i hor hmem
  refine h i (π i k) (π i l) ((π i).injective.ne hkl) j (π j m) j' (π j' m') hji hj'i ?_ hmem
  by_cases hjj : j = j'
  · subst hjj
    exact Or.inr ((π j).injective.ne (hor.resolve_left (not_not.2 rfl)))
  · exact Or.inl hjj

/-- Reorderings inside the rows (B 0 kept in place) keep the hypotheses. -/
theorem esHyp_comp (B C : Fin 4 → Fin 4 → ZMod 2) (β γ : Equiv.Perm (Fin 4)) (hβ : β 0 = 0)
    (h : ESHyp B C) : ESHyp (B ∘ β) (C ∘ γ) := by
  obtain ⟨hB, hC, h02, h03, hoB, hoC, hE⟩ := h
  refine ⟨hB.comp β β.injective, hC.comp γ γ.injective, ?_, ?_, ?_, fun k => hoC (γ k), ?_⟩
  · change B (β 0) 2 = 0
    rw [hβ]
    exact h02
  · change B (β 0) 3 = 0
    rw [hβ]
    exact h03
  · intro k
    have hk : β k.succ ≠ 0 := by
      rw [← hβ]
      exact β.injective.ne (Fin.succ_ne_zero k)
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 hk
    change ¬ (B (β k.succ) 2 = 0 ∧ B (β k.succ) 3 = 0)
    rw [← hj]
    exact hoB j
  · have e : (![coordRow, B ∘ β, C ∘ γ] : Fin 3 → Fin 4 → Fin 4 → ZMod 2) =
        fun i k => (![coordRow, B, C] : Fin 3 → Fin 4 → Fin 4 → ZMod 2) i
          ((![Equiv.refl (Fin 4), β, γ] : Fin 3 → Equiv.Perm (Fin 4)) i k) := by
      funext i k
      fin_cases i <;> rfl
    rw [e]
    exact edgeSparse_comp _ _ hE

/-- Reorderings inside the rows (B 0 kept in place) keep the conclusion. -/
theorem esGood_comp (B C : Fin 4 → Fin 4 → ZMod 2) (β' γ' : Equiv.Perm (Fin 4)) (h0 : β' 0 = 0)
    (h : ESGood (B ∘ β') (C ∘ γ')) : ESGood B C := by
  obtain ⟨β, γ, hb0, h1, h2, h3, h4⟩ := h
  refine ⟨β.trans β', γ.trans γ', ?_, h1, h2, h3, h4⟩
  rw [Equiv.trans_apply, hb0, h0]

/-- **The reduction of the sparse-edge Y-lemma to class patterns**. The sparse-edge Y-lemma
follows from its instances on the 84 pattern pairs. -/
theorem esGood_of_pat
    (hpat : ∀ B C : Fin 4 → Fin 4 → ZMod 2, ESHyp B C → Pat7 (fun i : Fin 3 => B i.succ) →
      Pat12 C → ESGood B C)
    (B C : Fin 4 → Fin 4 → ZMod 2) (h : ESHyp B C) : ESGood B C := by
  obtain ⟨hB, hC, h02, h03, hoB, hoC, -⟩ := id h
  obtain ⟨π, hπ⟩ := row_pattern (fun i : Fin 3 => B i.succ) hoB
    (classes_not_all_equal B hB h02 h03)
  obtain ⟨ρ, hρ⟩ := quad_pattern C hoC (classes4_not_all_equal C hC)
  have hβ0 : Equiv.Perm.decomposeFin.symm (0, π) 0 = 0 := dfin_zero π
  refine esGood_comp B C _ ρ hβ0
    (hpat _ _ (esHyp_comp B C _ ρ hβ0 h) ?_ hρ)
  have e : (fun i : Fin 3 => (B ∘ Equiv.Perm.decomposeFin.symm (0, π)) i.succ) =
      (fun i : Fin 3 => B i.succ) ∘ π := by
    funext i
    simp only [Function.comp_apply]
    rw [dfin_succ]
  rw [e]
  exact hπ

/-- **The mixed pairing by cross pairs** (characteristic 2). -/
theorem mixedPairing_cross (b b' w w' : Fin 4 → ZMod 2) :
    mixedPairing b b' w w' =
      minor2 0 1 b w * minor2 2 3 b' w' + minor2 0 1 b' w' * minor2 2 3 b w +
        minor2 0 1 b w' * minor2 2 3 b' w + minor2 0 1 b' w * minor2 2 3 b w' := by
  unfold mixedPairing minor2
  ring_nf
  reduce_mod_char

/-- A nonzero mixed pairing of the remaining pairs completes the half choice. -/
theorem esGood_of_mu (B C : Fin 4 → Fin 4 → ZMod 2) (β γ : Equiv.Perm (Fin 4)) (hb0 : β 0 = 0)
    (h1 : cls (C (γ 1)) = cls (B (β 1))) (h2 : B (β 1) ≠ C (γ 1))
    (h3 : C (γ 0) 3 * B (β 1) 2 + C (γ 0) 2 * B (β 1) 3 ≠ 0)
    (hμ : mixedPairing (B (β 2)) (B (β 3)) (C (γ 2)) (C (γ 3)) ≠ 0) : ESGood B C := by
  have s0 : Equiv.swap (2 : Fin 4) 3 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have s1 : Equiv.swap (2 : Fin 4) 3 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have s2 : Equiv.swap (2 : Fin 4) 3 2 = 3 := Equiv.swap_apply_left _ _
  have s3 : Equiv.swap (2 : Fin 4) 3 3 = 2 := Equiv.swap_apply_right _ _
  rcases exists_flatY_ne _ _ _ _ hμ with h | h | h | h
  · exact ⟨β, γ, hb0, h1, h2, h3, h⟩
  · refine ⟨β * Equiv.swap 2 3, γ, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Equiv.Perm.mul_apply, s0, s1, s2, s3]) <;> assumption
  · refine ⟨β, γ * Equiv.swap 2 3, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Equiv.Perm.mul_apply, s0, s1, s2, s3]) <;> assumption
  · refine ⟨β * Equiv.swap 2 3, γ * Equiv.swap 2 3, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try simp only [Equiv.Perm.mul_apply, s0, s1, s2, s3]) <;> assumption

end RotaBinary
