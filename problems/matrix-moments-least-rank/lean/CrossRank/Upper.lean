import CrossRank.Flags

/-! # A representation of small total rank -/

set_option autoImplicit false

namespace CrossRank

open Matrix Module
open scoped ComplexOrder

variable {q k : ℕ} {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {col : Mon k × Fin q → E}
  (hcol : ∀ s s', inner ℂ (col s) (col s') = momentMatrix k S₀ a b s s')
include hcol

theorem high_of_flagX (hr : RecursiveX k S₀ a b) {f : Fin k × Fin q → ℂ}
    (hf : shifted k a *ᵥ f = 0) (h : headMap (restVec col) f ∈ flagL col a) :
    high (colX col) f = 0 := by
  obtain ⟨f', hf', e⟩ := h
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf'
  have h3 : high (colX col) f' = 0 :=
    (core_mulVec_eq_zero (a := a) (fun _ _ _ _ => hcol _ _) f').1 h2
  have h4 : shifted k a *ᵥ (f - f') = 0 := (kerShifted k a).sub_mem hf h1
  have h5 := high_of_recursiveX hcol hr ((lineSum_mem_iff (axisY_rest hcol) (rest_split col)
    (fun _ _ _ => hcol _ _) (fun _ _ _ _ => hcol _ _) h4).2 (by rw [map_sub, e, sub_self]))
  rwa [map_sub, h3, sub_zero] at h5

theorem high_of_flagY (hr : RecursiveY k S₀ a b) {f : Fin k × Fin q → ℂ}
    (hf : shifted k b *ᵥ f = 0) (h : headMap (restVec col) f ∈ flagL col b) :
    high (colY col) f = 0 := by
  obtain ⟨f', hf', e⟩ := h
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hf'
  have h3 : high (colY col) f' = 0 :=
    (core_mulVec_eq_zero (a := b) (fun _ _ _ _ => hcol _ _) f').1 h2
  have h4 : shifted k b *ᵥ (f - f') = 0 := (kerShifted k b).sub_mem hf h1
  have h5 := high_of_recursiveY hcol hr ((lineSum_mem_iff (axisX_rest hcol) (rest_split' col)
    (fun _ _ _ => hcol _ _) (fun _ _ _ _ => hcol _ _) h4).2 (by rw [map_sub, e, sub_self]))
  rwa [map_sub, h3, sub_zero] at h5

end

/-- The upper bound. -/
theorem exists_small_rank (hM : (momentMatrix k S₀ a b).PosSemidef) (hX : RecursiveX k S₀ a b)
    (hY : RecursiveY k S₀ a b) : ∃ N, HasTotalRank k S₀ a b N ∧
      N ≤ (momentMatrix k S₀ a b).rank + excess k S₀ a b := by
  obtain ⟨col, hcol⟩ := exists_gram hM
  obtain ⟨S, T, hST, hS, hT, hrk⟩ := exists_split (flagL_le col a) (flagL_le col b)
  obtain ⟨n, t, A, hA, hAr, hA0, hAm⟩ := exists_axis_rank (colOne col) (colX col) (restSpace col)
    (axisX_rest hcol) (restVec col) a (fun _ _ _ => hcol _ _) (fun _ _ _ => hcol _ _)
    (fun _ _ _ _ => hcol _ _) S (fun f hf h => high_of_flagX hcol hX hf (hS _ ⟨f, hf, rfl⟩ h))
  obtain ⟨m, r, B, hB, hBr, hB0, hBm⟩ := exists_axis_rank (colOne col) (colY col) (restSpace col)
    (axisY_rest hcol) (restVec col) b (fun _ _ _ => hcol _ _) (fun _ _ _ => hcol _ _)
    (fun _ _ _ _ => hcol _ _) T (fun f hf h => high_of_flagY hcol hY hf (hT _ ⟨f, hf, rfl⟩ h))
  refine ⟨_, ⟨n, m, t, A, r, B, hA, hB, ?_, fun j h1 h2 => ⟨hAm j h1 h2, hBm j h1 h2⟩, rfl⟩, ?_⟩
  · ext p p'
    rw [Matrix.add_apply, hA0, hB0]
    have hS₀ : S₀ p p' = inner ℂ (colOne col p) (colOne col p') :=
      (hcol (Sum.inl (), p) (Sum.inl (), p')).symm
    have e0 : inner ℂ (colOne col p) (colOne col p') =
        inner ℂ (along (colOne col) (colX col) p + (along (colOne col) (colY col) p +
          restVec col p)) (along (colOne col) (colX col) p' + (along (colOne col) (colY col) p' +
            restVec col p') : EuclideanSpace ℂ (Mon k × Fin q)) := by
      rw [← rest_split, ← rest_split]
    have e1 : ∀ p p', inner ℂ (along (colOne col) (colX col) p)
        (along (colOne col) (colY col) p') = 0 := fun p p' =>
      axis_orthogonal (colX_colY hcol) (along_mem _ _ p) (along_mem _ _ p')
    have e2 : ∀ p p', inner ℂ (along (colOne col) (colY col) p)
        (along (colOne col) (colX col) p') = 0 := fun p p' =>
      axis_orthogonal (colY_colX hcol) (along_mem _ _ p) (along_mem _ _ p')
    have e3 : ∀ p p', inner ℂ (along (colOne col) (colX col) p)
        (restVec col p' : EuclideanSpace ℂ (Mon k × Fin q)) = 0 :=
      fun p p' => axisX_rest hcol _ (along_mem _ _ p) _ (restVec col p').2
    have e4 : ∀ p p', inner ℂ (along (colOne col) (colY col) p)
        (restVec col p' : EuclideanSpace ℂ (Mon k × Fin q)) = 0 :=
      fun p p' => axisY_rest hcol _ (along_mem _ _ p) _ (restVec col p').2
    have e5 : ∀ p p', inner ℂ (restVec col p : EuclideanSpace ℂ (Mon k × Fin q))
        (along (colOne col) (colX col) p') = 0 :=
      fun p p' => by rw [← inner_conj_symm, e3, map_zero]
    have e6 : ∀ p p', inner ℂ (restVec col p : EuclideanSpace ℂ (Mon k × Fin q))
        (along (colOne col) (colY col) p') = 0 :=
      fun p p' => by rw [← inner_conj_symm, e4, map_zero]
    rw [hS₀, e0]
    simp only [inner_add_left, inner_add_right, e1, e2, e3, e4, e5, e6, ← Submodule.coe_inner]
    linear_combination hST (restVec col p) (restVec col p')
  · rw [excess_eq hcol, rank_moment hcol]
    omega

end CrossRank
