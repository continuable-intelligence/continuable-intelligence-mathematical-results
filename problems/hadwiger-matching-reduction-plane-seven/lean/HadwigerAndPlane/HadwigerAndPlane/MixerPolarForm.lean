import Mathlib
import HadwigerAndPlane.MixerPolar

set_option autoImplicit false

/-!
# The polar form of the formal quadratic on the free bits

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: on the remaining `Z` bits every forward and reverse form of a tag-`l` atom
is affine, and the quadratic `T(x, 𝔞_l(s, z))` is a sum of bilinear products of these forms with
middle matrices `H_e`, `H_f` (Section 5). Definitions and proofs are ours, from mathlib alone; the
Lean code of the claim is not used.

* `blockDiagonal'_mulVec_apply`: `(blockDiagonal' M *ᵥ y) ⟨k, i⟩ = (M k *ᵥ y_k) i`.
* `dotProduct_formalPolar`: the pairing `y ⬝ᵥ (formalPolar G *ᵥ y')` block by block.
* `stackRead α₁ β₁`: the linear parts of the forms stacked on the formal variables.
* `formalQuad`: `ζ ↦ ∑ k, (α₀ k + α₁ k ζ) ⬝ᵥ G k (β₀ k + β₁ k ζ)`.
* `polar_formal_eq`: `q (ζ + ζ') - q ζ - q ζ' + q 0 = ζ ⬝ᵥ (Φᵀ P Φ) ζ'` with `Φ = stackRead α₁ β₁`
  and `P = formalPolar G`: the polar form of the quadratic is the read polar matrix.
-/

namespace HadwigerAndPlane

open Matrix

section MixerPolarForm

variable {F : Type*} [Field F]

theorem blockDiagonal'_mulVec_apply {κ : Type*} [Fintype κ] [DecidableEq κ] {m' n' : κ → Type*}
    [∀ k, Fintype (n' k)] (M : (k : κ) → Matrix (m' k) (n' k) F) (y : (Σ k, n' k) → F)
    (k : κ) (i : m' k) :
    (blockDiagonal' M *ᵥ y) ⟨k, i⟩ = (M k *ᵥ fun j => y ⟨k, j⟩) i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single k]
  · simp only [blockDiagonal'_apply_eq]
  · intro k' _ hk'
    exact Finset.sum_eq_zero fun j _ => by
      rw [blockDiagonal'_apply_ne M i j (Ne.symm hk'), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The pairing with the polar matrix of the formal quadratic, block by block. -/
theorem dotProduct_formalPolar {κ : Type*} [Fintype κ] [DecidableEq κ] {a b : κ → ℕ}
    (G : (k : κ) → Matrix (Fin (a k)) (Fin (b k)) F)
    (y y' : (Σ k, Fin (a k) ⊕ Fin (b k)) → F) :
    y ⬝ᵥ (formalPolar G *ᵥ y') =
      ∑ k, ((fun i => y ⟨k, Sum.inl i⟩) ⬝ᵥ (G k *ᵥ fun i => y' ⟨k, Sum.inr i⟩) +
        (fun i => y ⟨k, Sum.inr i⟩) ⬝ᵥ ((G k)ᵀ *ᵥ fun i => y' ⟨k, Sum.inl i⟩)) := by
  rw [dotProduct, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sum_type]
  simp only [formalPolar, blockDiagonal'_mulVec_apply, fromBlocks_mulVec, Sum.elim_inl,
    Sum.elim_inr, Matrix.zero_mulVec, zero_add, add_zero, dotProduct]
  rfl

/-- The linear parts of the forms, stacked on the formal variables `Σ k, Fin (a k) ⊕ Fin (b k)`. -/
def stackRead {κ : Type*} {a b : κ → ℕ} {n : ℕ} (α₁ : (k : κ) → Matrix (Fin (a k)) (Fin n) F)
    (β₁ : (k : κ) → Matrix (Fin (b k)) (Fin n) F) :
    Matrix (Σ k, Fin (a k) ⊕ Fin (b k)) (Fin n) F :=
  Matrix.of fun c => Sum.elim (α₁ c.1) (β₁ c.1) c.2

/-- The quadratic `ζ ↦ ∑ k, (α₀ k + α₁ k ζ) ⬝ᵥ G k (β₀ k + β₁ k ζ)` of products of affine forms. -/
def formalQuad {κ : Type*} [Fintype κ] {a b : κ → ℕ} {n : ℕ}
    (G : (k : κ) → Matrix (Fin (a k)) (Fin (b k)) F) (α₀ : (k : κ) → Fin (a k) → F)
    (α₁ : (k : κ) → Matrix (Fin (a k)) (Fin n) F) (β₀ : (k : κ) → Fin (b k) → F)
    (β₁ : (k : κ) → Matrix (Fin (b k)) (Fin n) F) (ζ : Fin n → F) : F :=
  ∑ k, (α₀ k + α₁ k *ᵥ ζ) ⬝ᵥ (G k *ᵥ (β₀ k + β₁ k *ᵥ ζ))

theorem polar_formal_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {a b : κ → ℕ} {n : ℕ}
    (G : (k : κ) → Matrix (Fin (a k)) (Fin (b k)) F) (α₀ : (k : κ) → Fin (a k) → F)
    (α₁ : (k : κ) → Matrix (Fin (a k)) (Fin n) F) (β₀ : (k : κ) → Fin (b k) → F)
    (β₁ : (k : κ) → Matrix (Fin (b k)) (Fin n) F) (ζ ζ' : Fin n → F) :
    formalQuad G α₀ α₁ β₀ β₁ (ζ + ζ') - formalQuad G α₀ α₁ β₀ β₁ ζ -
        formalQuad G α₀ α₁ β₀ β₁ ζ' + formalQuad G α₀ α₁ β₀ β₁ 0 =
      ζ ⬝ᵥ (((stackRead α₁ β₁)ᵀ * formalPolar G * stackRead α₁ β₁) *ᵥ ζ') := by
  have hR : ζ ⬝ᵥ (((stackRead α₁ β₁)ᵀ * formalPolar G * stackRead α₁ β₁) *ᵥ ζ') =
      (stackRead α₁ β₁ *ᵥ ζ) ⬝ᵥ (formalPolar G *ᵥ (stackRead α₁ β₁ *ᵥ ζ')) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  rw [hR, dotProduct_formalPolar]
  simp only [formalQuad, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hl : ∀ v : Fin n → F, (fun i => (stackRead α₁ β₁ *ᵥ v) ⟨k, Sum.inl i⟩) = α₁ k *ᵥ v :=
    fun _ => rfl
  have hr : ∀ v : Fin n → F, (fun i => (stackRead α₁ β₁ *ᵥ v) ⟨k, Sum.inr i⟩) = β₁ k *ᵥ v :=
    fun _ => rfl
  rw [hl, hl, hr, hr]
  have hT : (β₁ k *ᵥ ζ) ⬝ᵥ ((G k)ᵀ *ᵥ (α₁ k *ᵥ ζ')) =
      (α₁ k *ᵥ ζ') ⬝ᵥ (G k *ᵥ (β₁ k *ᵥ ζ)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [hT]
  simp only [Matrix.mulVec_add, Matrix.mulVec_zero, add_zero, dotProduct_add, add_dotProduct]
  ring

end MixerPolarForm

end HadwigerAndPlane
