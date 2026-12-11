import PointwiseNoise.Statement

set_option autoImplicit false

/-!
# The linear matrix inequality as a quadratic form
-/

namespace PointwiseNoise

open Matrix

variable {m T : ℕ}

/-- The vector `(a, b, c)`. -/
def triple (a b : ℝ) (c : Fin m → ℝ) : Fin 1 ⊕ Fin 1 ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => a) (Sum.elim (fun _ => b) c)

theorem exists_triple (z : Fin 1 ⊕ Fin 1 ⊕ Fin m → ℝ) : ∃ a b c, z = triple a b c :=
  ⟨z (Sum.inl 0), z (Sum.inr (Sum.inl 0)), fun j => z (Sum.inr (Sum.inr j)), by
    funext i
    rcases i with i | i | i
    · rw [Subsingleton.elim i 0]; rfl
    · rw [Subsingleton.elim i 0]; rfl
    · rfl⟩

/-- The residual `x(t+1) a - x(t) b - u(t) c` of the sample `t`. -/
def residual (D : Data m T) (t : Fin T) (a b : ℝ) (c : Fin m → ℝ) : ℝ :=
  D.x t.succ * a - D.x t.castSucc * b - D.u t ⬝ᵥ c

theorem form_stab (P : ℝ) (K : Fin m → ℝ) (a b : ℝ) (c : Fin m → ℝ) :
    triple a b c ⬝ᵥ stabMatrix P K *ᵥ triple a b c = P * a ^ 2 - P * (b + K ⬝ᵥ c) ^ 2 := by
  have h1 : ∑ j, -(P * K j) * c j = -P * (K ⬝ᵥ c) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, c i * (-(K i * P) * b + ∑ j, -(K i * P * K j) * c j) =
      -P * (K ⬝ᵥ c) * (b + K ⬝ᵥ c) := by
    have : ∀ i, c i * (-(K i * P) * b + ∑ j, -(K i * P * K j) * c j) =
        -P * (b + K ⬝ᵥ c) * (K i * c i) := by
      intro i
      have : ∑ j, -(K i * P * K j) * c j = -(K i * P) * (K ⬝ᵥ c) := by
        rw [dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]; ring
    rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum]
    rw [← dotProduct]; ring
  simp only [triple, stabMatrix, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
    Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, zero_add]
  rw [h1, h2]
  simp only [dotProduct]
  ring

theorem form_corner (p a b : ℝ) (c : Fin m → ℝ) :
    triple a b c ⬝ᵥ (fromBlocks (of fun _ _ => p) 0 0 0 :
      Matrix (Fin 1 ⊕ Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin 1 ⊕ Fin m) ℝ) *ᵥ triple a b c = p * a ^ 2 := by
  simp only [triple, dotProduct, mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
    Sum.elim_inl, Sum.elim_inr, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, mul_zero]
  ring

theorem sampleColumn_dotProduct (D : Data m T) (t : Fin T) (a b : ℝ) (c : Fin m → ℝ) :
    sampleColumn D t ⬝ᵥ triple a b c = residual D t a b c := by
  have : ∑ j, -D.u t j * c j = -(D.u t ⬝ᵥ c) := by
    rw [dotProduct, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [triple, sampleColumn, residual, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
    Sum.elim_inl, Sum.elim_inr]
  rw [this, dotProduct]
  ring

theorem form_sample (D : Data m T) (ε : ℝ) (t : Fin T) (a b : ℝ) (c : Fin m → ℝ) :
    triple a b c ⬝ᵥ sampleMatrix D ε t *ᵥ triple a b c = ε * a ^ 2 - residual D t a b c ^ 2 := by
  rw [sampleMatrix, sub_mulVec, dotProduct_sub, form_corner, vecMulVec_mulVec,
    sampleColumn_dotProduct]
  congr 1
  rw [dotProduct_comm, ← sampleColumn_dotProduct]
  simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, sq,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem isHermitian_lmi (D : Data m T) (ε P : ℝ) (K : Fin m → ℝ) (α : Fin T → ℝ) (β : ℝ) :
    (stabMatrix P K - ∑ t, α t • sampleMatrix D ε t -
      fromBlocks (of fun _ _ => β) 0 0 0).IsHermitian := by
  have h0 : ∀ p : ℝ, (fromBlocks (of fun _ _ => p) 0 0 0 :
      Matrix (Fin 1 ⊕ Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin 1 ⊕ Fin m) ℝ).IsHermitian := by
    intro p
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  have h1 : (stabMatrix P K).IsHermitian := by
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;>
      simp [stabMatrix, mul_comm, mul_left_comm]
  have h2 : ∀ t, (sampleMatrix D ε t).IsHermitian := by
    intro t
    refine (h0 ε).sub ?_
    ext i j
    simp [vecMulVec_apply, mul_comm]
  refine (h1.sub ?_).sub (h0 β)
  unfold IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [conjTranspose_smul, (h2 t).eq]; simp

/-- The linear matrix inequality is a quadratic inequality in three variables. -/
theorem hasMultipliers_iff (D : Data m T) (ε : ℝ) :
    HasMultipliers D ε ↔ ∃ (P : ℝ) (K : Fin m → ℝ) (α : Fin T → ℝ) (β : ℝ), 0 < P ∧
      (∀ t, 0 ≤ α t) ∧ 0 < β ∧ ∀ (a b : ℝ) (c : Fin m → ℝ),
        β * a ^ 2 + ∑ t, α t * (ε * a ^ 2 - residual D t a b c ^ 2) ≤
          P * a ^ 2 - P * (b + K ⬝ᵥ c) ^ 2 := by
  have key : ∀ (P : ℝ) (K : Fin m → ℝ) (α : Fin T → ℝ) (β a b : ℝ) (c : Fin m → ℝ),
      star (triple a b c) ⬝ᵥ (stabMatrix P K - ∑ t, α t • sampleMatrix D ε t -
        fromBlocks (of fun _ _ => β) 0 0 0) *ᵥ triple a b c =
      P * a ^ 2 - P * (b + K ⬝ᵥ c) ^ 2 -
        ∑ t, α t * (ε * a ^ 2 - residual D t a b c ^ 2) - β * a ^ 2 := by
    intro P K α β a b c
    rw [star_trivial, sub_mulVec, sub_mulVec, dotProduct_sub, dotProduct_sub, form_stab,
      form_corner, sum_mulVec, dotProduct_sum]
    congr 2
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_mulVec, dotProduct_smul, form_sample, smul_eq_mul]
  constructor
  · rintro ⟨P, K, α, β, hP, hα, hβ, h⟩
    refine ⟨P, K, α, β, hP, hα, hβ, fun a b c => ?_⟩
    have := h.dotProduct_mulVec_nonneg (triple a b c)
    rw [key] at this
    linarith
  · rintro ⟨P, K, α, β, hP, hα, hβ, h⟩
    refine ⟨P, K, α, β, hP, hα, hβ, ?_⟩
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_lmi D ε P K α β) fun z => ?_
    obtain ⟨a, b, c, rfl⟩ := exists_triple z
    rw [key]
    linarith [h a b c]

end PointwiseNoise
