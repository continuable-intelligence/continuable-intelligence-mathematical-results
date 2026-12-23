import Mathlib

set_option autoImplicit false

/-!
# Prescribed images with columns in a subspace

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the proof of Lemma lem:frame-images (c), minus part (Section 4): after
splitting off an independent uniform `S^⊥`-part of each minus column, prescribed images of a tuple
of rank `t` have probability at most `|S^⊥| ^ (-t)`. Definitions and proofs are ours, from mathlib
alone; the Lean code of the claim is not used.

* `card_fiber_of_section`: for an additive map with an additive section, every fibre times the
  target is the source (explicit bijections).
* `colComb`: the action of a coefficient matrix on tuples of columns in a module `W`.
* `card_colComb_fiber`: when `A` has a left inverse, for every prescribed image `b` and every
  offset `c₀` (the remaining parts), the tuples `c` of `W`-columns with `A (c₀ + c) = b` number
  `|W| ^ k / |W| ^ t`.
* The hypothesis `A' * A = 1` is the one of `card_image_fiber`; its fixed instance is
  `image_fiber_witness` (`FrameImage.lean`).
-/

namespace HadwigerAndPlane

section FrameMinus

/-- An additive map with an additive section: every fibre, times the target, is the source. -/
theorem card_fiber_of_section {G H : Type*} [AddCommGroup G] [AddCommGroup H] [Fintype G]
    [Fintype H] [DecidableEq H] (φ : G →+ H) (ψ : H →+ G) (hψ : ∀ b, φ (ψ b) = b) (b : H) :
    Fintype.card {g : G // φ g = b} * Fintype.card H = Fintype.card G := by
  let e₁ : {g : G // φ g = b} ≃ {g : G // φ g = 0} :=
    { toFun := fun g => ⟨g.1 - ψ b, by rw [map_sub, g.2, hψ, sub_self]⟩
      invFun := fun g => ⟨g.1 + ψ b, by rw [map_add, g.2, hψ, zero_add]⟩
      left_inv := fun g => by ext1; simp
      right_inv := fun g => by ext1; simp }
  let e₂ : G ≃ {g : G // φ g = 0} × H :=
    { toFun := fun g => (⟨g - ψ (φ g), by rw [map_sub, hψ, sub_self]⟩, φ g)
      invFun := fun p => p.1.1 + ψ p.2
      left_inv := fun g => by simp
      right_inv := fun p => by
        obtain ⟨⟨g, hg⟩, h⟩ := p
        have hh : φ (g + ψ h) = h := by rw [map_add, hg, hψ, zero_add]
        ext1
        · ext1
          simp only [hh]
          abel
        · exact hh }
  rw [Fintype.card_congr e₁, Fintype.card_congr e₂, Fintype.card_prod]

variable {F W : Type*} [CommRing F] [AddCommGroup W] [Module F W] {k t : Type*} [Fintype k]

/-- The action of a coefficient matrix `A` (`k × t`) on a tuple of columns in `W`:
`(colComb A c) j = ∑ i, A i j • c i`. -/
def colComb (A : Matrix k t F) : (k → W) →+ (t → W) :=
  AddMonoidHom.mk' (fun c j => ∑ i, A i j • c i) fun a b => by
    ext j
    simp [smul_add, Finset.sum_add_distrib]

theorem colComb_apply (A : Matrix k t F) (c : k → W) (j : t) :
    colComb A c j = ∑ i, A i j • c i := rfl

/-- A left inverse `A'` of `A` gives a section of `colComb A`. -/
theorem colComb_section [Fintype t] [DecidableEq t] (A : Matrix k t F) (A' : Matrix t k F)
    (hA : A' * A = 1) (b : t → W) : colComb A (colComb A' b) = b := by
  ext j
  simp only [colComb_apply]
  calc ∑ i, A i j • ∑ j', A' j' i • b j' = ∑ j', (∑ i, A' j' i * A i j) • b j' := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm]
    _ = ∑ j', (A' * A) j' j • b j' := by simp [Matrix.mul_apply]
    _ = b j := by simp [hA, Matrix.one_apply]

/-- Lemma lem:frame-images (c), minus part, counting core (Section 4): when `A` has a left inverse,
for every prescribed image `b` and every offset `c₀`, the tuples `c` of `W`-columns with
`colComb A (c₀ + c) = b`, times `|W| ^ t`, number `|W| ^ k`. -/
theorem card_colComb_fiber [Fintype t] [DecidableEq t] [DecidableEq k] [Fintype W] [DecidableEq W]
    (A : Matrix k t F) (A' : Matrix t k F) (hA : A' * A = 1) (c₀ : k → W) (b : t → W) :
    Fintype.card {c : k → W // colComb A (c₀ + c) = b} * Fintype.card W ^ Fintype.card t =
      Fintype.card W ^ Fintype.card k := by
  have e : {c : k → W // colComb A (c₀ + c) = b} ≃ {c : k → W // colComb A c = b - colComb A c₀} :=
    Equiv.subtypeEquivRight fun c => by
      rw [map_add, eq_sub_iff_add_eq, add_comm]
  rw [Fintype.card_congr e, ← Fintype.card_fun, ← Fintype.card_fun]
  exact card_fiber_of_section (G := k → W) (H := t → W) (colComb A) (colComb A')
    (colComb_section A A' hA) _

end FrameMinus

end HadwigerAndPlane
