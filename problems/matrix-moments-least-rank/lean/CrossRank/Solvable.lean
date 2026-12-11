import CrossRank.Main

/-! # The data with a representing measure -/

set_option autoImplicit false

namespace CrossRank

open Matrix
open scoped ComplexOrder

variable {q k : ℕ}

theorem necessity {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {N : ℕ}
    (h : HasTotalRank k S₀ a b N) :
    (momentMatrix k S₀ a b).PosSemidef ∧ RecursiveX k S₀ a b ∧ RecursiveY k S₀ a b := by
  obtain ⟨n, m, t, A, r, B, hA, hB, h0, hm, -⟩ := h
  have hdec := moment_decomposition h0 hm
  have hPA : ∀ l, ((evalMat k q (t l) 0)ᴴ * A l * evalMat k q (t l) 0).PosSemidef := fun l =>
    (hA l).conjTranspose_mul_mul_same _
  have hPB : ∀ l, ((evalMat k q 0 (r l))ᴴ * B l * evalMat k q 0 (r l)).PosSemidef := fun l =>
    (hB l).conjTranspose_mul_mul_same _
  have hSA : (∑ l, (evalMat k q (t l) 0)ᴴ * A l * evalMat k q (t l) 0).PosSemidef :=
    Matrix.posSemidef_sum _ fun l _ => hPA l
  have hSB : (∑ l, (evalMat k q 0 (r l))ᴴ * B l * evalMat k q 0 (r l)).PosSemidef :=
    Matrix.posSemidef_sum _ fun l _ => hPB l
  have hkill : ∀ f : Mon k × Fin q → ℂ, momentMatrix k S₀ a b *ᵥ f = 0 →
      (∀ l, A l *ᵥ (evalMat k q (t l) 0 *ᵥ f) = 0) ∧
        ∀ l, B l *ᵥ (evalMat k q 0 (r l) *ᵥ f) = 0 := by
    intro f hf
    have h1 : star f ⬝ᵥ (momentMatrix k S₀ a b *ᵥ f) = 0 := by rw [hf, dotProduct_zero]
    rw [hdec, Matrix.add_mulVec, dotProduct_add] at h1
    have h2 := (add_eq_zero_iff_of_nonneg (hSA.dotProduct_mulVec_nonneg f)
      (hSB.dotProduct_mulVec_nonneg f)).1 h1
    have hform : ∀ (Ev : Matrix (Fin q) (Mon k × Fin q) ℂ) (C : Matrix (Fin q) (Fin q) ℂ),
        C.PosSemidef → (Evᴴ * C * Ev) *ᵥ f = 0 → C *ᵥ (Ev *ᵥ f) = 0 := by
      intro Ev C hC h3
      refine (hC.dotProduct_mulVec_zero_iff _).1 ?_
      have h4 : star f ⬝ᵥ ((Evᴴ * C * Ev) *ᵥ f) = 0 := by rw [h3, dotProduct_zero]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.star_mulVec] at h4
      exact h4
    refine ⟨fun l => hform _ _ (hA l) ?_, fun l => hform _ _ (hB l) ?_⟩
    · exact sum_mulVec_eq_zero Finset.univ _ (fun l _ => hPA l) f h2.1 l (Finset.mem_univ l)
    · exact sum_mulVec_eq_zero Finset.univ _ (fun l _ => hPB l) f h2.2 l (Finset.mem_univ l)
  refine ⟨by rw [hdec]; exact hSA.add hSB, fun f hf htop => ?_, fun f hf htop => ?_⟩
  · by_cases hk : 0 < k
    · obtain ⟨h1, -⟩ := hkill f hf
      rw [hdec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
        Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro l _
        rw [← Matrix.mulVec_mulVec, eval_mulX_zero, Matrix.mulVec_zero]
      · intro l _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, eval_mulX hk _ f htop,
          Matrix.mulVec_smul, h1, smul_zero, Matrix.mulVec_zero]
    · have : mulX f = 0 := by
        funext s
        obtain ⟨s, p⟩ := s
        rcases s with _ | i | i
        · rfl
        · exact absurd i.2 (by omega)
        · rfl
      rw [this, Matrix.mulVec_zero]
  · by_cases hk : 0 < k
    · obtain ⟨-, h1⟩ := hkill f hf
      rw [hdec, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec,
        Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro l _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, eval_mulY hk _ f htop,
          Matrix.mulVec_smul, h1, smul_zero, Matrix.mulVec_zero]
      · intro l _
        rw [← Matrix.mulVec_mulVec, eval_mulY_zero, Matrix.mulVec_zero]
    · have : mulY f = 0 := by
        funext s
        obtain ⟨s, p⟩ := s
        rcases s with _ | i | i
        · rfl
        · rfl
        · exact absurd i.2 (by omega)
      rw [this, Matrix.mulVec_zero]

/-- The hypotheses of the rank theorem hold exactly for the data with a representing measure. -/
theorem represented_iff (S₀ : Matrix (Fin q) (Fin q) ℂ) (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) :
    (∃ N, HasTotalRank k S₀ a b N) ↔
      (momentMatrix k S₀ a b).PosSemidef ∧ RecursiveX k S₀ a b ∧ RecursiveY k S₀ a b :=
  ⟨fun ⟨_, h⟩ => necessity h, fun h =>
    let ⟨N, hN, _⟩ := exists_small_rank h.1 h.2.1 h.2.2
    ⟨N, hN⟩⟩

end CrossRank
