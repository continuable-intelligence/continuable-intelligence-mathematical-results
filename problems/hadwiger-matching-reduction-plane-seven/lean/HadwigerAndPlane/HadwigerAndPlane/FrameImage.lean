import Mathlib

set_option autoImplicit false

/-!
# Prescribed images of a nominal basis are exactly uniform

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: Lemma lem:frame-images (c) and its proof (Section 4): the image of a tuple
of nominal directions of rank `t` under independent uniform columns is exactly uniform on `t`
independent ambient vectors. Definitions and proofs are ours, from mathlib alone; the Lean code of
the claim is not used.

* `card_image_fiber`: for a coefficient matrix `A` with a left inverse (a basis of the nominal
  span) and every prescribed image `B`, the frames `M` with `M * A = B` times the images number
  the frames, by an explicit bijection with the kernel times the images.
* `image_prob_eq`: over `ZMod 2` with `N` ambient coordinates, the prescribed images have
  probability exactly `2 ^ (-(t N))` under uniform columns.
* Fixed instance (regression guard, not evidence): `image_fiber_witness` (a column with a left
  inverse).
-/

namespace HadwigerAndPlane

section FrameImage

variable {F : Type*} [Ring F] {m k t : Type*} [Fintype m] [Fintype k] [Fintype t]
  [DecidableEq m] [DecidableEq k] [DecidableEq t]

/-- The frames with `M * A = B` are in bijection with the kernel `{K | K * A = 0}` when `A` has a
left inverse `A'`. -/
def imageFiberEquiv (A : Matrix k t F) (A' : Matrix t k F) (hA : A' * A = 1)
    (B : Matrix m t F) : {M : Matrix m k F // M * A = B} ≃ {K : Matrix m k F // K * A = 0} where
  toFun M := ⟨M.1 - B * A', by rw [Matrix.sub_mul, M.2, Matrix.mul_assoc, hA, Matrix.mul_one,
    sub_self]⟩
  invFun K := ⟨K.1 + B * A', by rw [Matrix.add_mul, K.2, Matrix.mul_assoc, hA, Matrix.mul_one,
    zero_add]⟩
  left_inv M := by ext1; simp
  right_inv K := by ext1; simp

/-- The frames split as the kernel times the images when `A` has a left inverse `A'`. -/
def imageSplitEquiv (A : Matrix k t F) (A' : Matrix t k F) (hA : A' * A = 1) :
    Matrix m k F ≃ {K : Matrix m k F // K * A = 0} × Matrix m t F where
  toFun M := (⟨M - M * A * A', by rw [Matrix.sub_mul, Matrix.mul_assoc (M * A), hA,
    Matrix.mul_one, sub_self]⟩, M * A)
  invFun p := p.1.1 + p.2 * A'
  left_inv M := by simp
  right_inv p := by
    obtain ⟨⟨K, hK⟩, C⟩ := p
    have h : (K + C * A') * A = C := by
      rw [Matrix.add_mul, hK, Matrix.mul_assoc, hA, Matrix.mul_one, zero_add]
    ext1
    · ext1
      simp only [h]
      abel
    · exact h

variable [Fintype F] [DecidableEq F]

/-- Lemma lem:frame-images (c), plus part (Section 4): when the coefficient matrix `A` has a left
inverse, for every prescribed image `B` the number of frames `M` with `M * A = B`, times the number
of images, is the number of frames. -/
theorem card_image_fiber (A : Matrix k t F) (A' : Matrix t k F) (hA : A' * A = 1)
    (B : Matrix m t F) :
    Fintype.card {M : Matrix m k F // M * A = B} * Fintype.card (Matrix m t F) =
      Fintype.card (Matrix m k F) := by
  rw [Fintype.card_congr (imageFiberEquiv A A' hA B),
    Fintype.card_congr (imageSplitEquiv (m := m) A A' hA), Fintype.card_prod]

/-- Lemma lem:frame-images (c), plus part, as a probability (Section 4): over `ZMod 2` with `N`
ambient coordinates, uniform columns give prescribed images of a nominal basis of size `t`
probability exactly `2 ^ (-(t N))`. -/
theorem image_prob_eq {N : ℕ} (A : Matrix k t (ZMod 2)) (A' : Matrix t k (ZMod 2))
    (hA : A' * A = 1) (B : Matrix (Fin N) t (ZMod 2)) :
    (Fintype.card {M : Matrix (Fin N) k (ZMod 2) // M * A = B} : ℝ) /
        Fintype.card (Matrix (Fin N) k (ZMod 2)) =
      ((2 : ℝ) ^ (Fintype.card t * N))⁻¹ := by
  have h := card_image_fiber A A' hA B
  have ht : Fintype.card (Matrix (Fin N) t (ZMod 2)) = 2 ^ (Fintype.card t * N) := by
    rw [show Fintype.card (Matrix (Fin N) t (ZMod 2)) = Fintype.card (Fin N → t → ZMod 2) from rfl,
      Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
  rw [ht] at h
  have hf : 0 < Fintype.card {M : Matrix (Fin N) k (ZMod 2) // M * A = B} :=
    Fintype.card_pos_iff.2 ⟨⟨B * A', by rw [Matrix.mul_assoc, hA, Matrix.mul_one]⟩⟩
  have hf' : (Fintype.card {M : Matrix (Fin N) k (ZMod 2) // M * A = B} : ℝ) ≠ 0 := by
    exact_mod_cast hf.ne'
  rw [← h]
  push_cast
  field_simp

/-- Fixed instance (regression guard, not evidence): the column `(1, 0)` over `ZMod 2` has the left
inverse `(1, 0)`, so the hypothesis of `card_image_fiber` and `image_prob_eq` is met with `k = 2`,
`t = 1`. -/
theorem image_fiber_witness :
    (Matrix.of ![![1, 0]] : Matrix (Fin 1) (Fin 2) (ZMod 2)) *
        (Matrix.of ![![1], ![0]] : Matrix (Fin 2) (Fin 1) (ZMod 2)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Subsingleton.elim i j]

end FrameImage

end HadwigerAndPlane
