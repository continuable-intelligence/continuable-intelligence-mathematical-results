import NuclearBiasDimension.FlowMat

set_option autoImplicit false

/-!
# A counterexample of size `n` gives a counterexample of size `n + 1`

The matrices get a zero block; on the new coordinate the flow from `α X_init` stays equal to `α`.
-/

namespace NuclearBiasDimension

open Filter Topology Matrix

variable {n m : ℕ}

/-- `X` with an additional diagonal entry `c`. -/
def emb (c : ℝ) (X : Mat n) : Mat (n + 1) :=
  (fromBlocks X 0 0 (c • (1 : Mat 1))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

theorem emb_mul (c d : ℝ) (X Z : Mat n) : emb c X * emb d Z = emb (c * d) (X * Z) := by
  rw [emb, emb, submatrix_mul_equiv, fromBlocks_multiply, emb]
  simp [smul_smul, mul_comm d c]

theorem emb_add (c d : ℝ) (X Z : Mat n) : emb c X + emb d Z = emb (c + d) (X + Z) := by
  ext i j
  simp only [emb, Matrix.add_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    simp [add_mul]

theorem emb_smul (r c : ℝ) (X : Mat n) : r • emb c X = emb (r * c) (r • X) := by
  ext i j
  simp only [emb, Matrix.smul_apply, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;>
    simp [mul_assoc]

theorem emb_zero : emb 0 (0 : Mat n) = 0 := by
  rw [emb, zero_smul, fromBlocks_zero, submatrix_zero]
  rfl

theorem emb_trace (c : ℝ) (X : Mat n) : (emb c X).trace = X.trace + c := by
  rw [Matrix.trace, ← Equiv.sum_comp finSumFinEquiv]
  simp [emb, Fintype.sum_sum_type, Matrix.trace]

theorem emb_transpose (c : ℝ) (X : Mat n) : (emb c X)ᵀ = emb c Xᵀ := by
  rw [emb, transpose_submatrix, fromBlocks_transpose, emb]
  simp

theorem emb_one : emb 1 (1 : Mat n) = 1 := by
  rw [emb, one_smul, fromBlocks_one, submatrix_one_equiv]

theorem emb_posSemidef {c : ℝ} (hc : 0 ≤ c) {X : Mat n} (hX : X.PosSemidef) :
    (emb c X).PosSemidef := by
  obtain ⟨U, rfl⟩ := exists_root hX
  have h : emb c (U * Uᵀ) = emb √c U * (emb √c U)ᵀ := by
    rw [emb_transpose, emb_mul, Real.mul_self_sqrt hc]
  rw [h]
  exact gram_posSemidef _

theorem posSemidef_of_emb {c : ℝ} {X : Mat n} (h : (emb c X).PosSemidef) : X.PosSemidef := by
  have h1 := h.submatrix (fun i => finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin 1))
  have h2 : (emb c X).submatrix (fun i => finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin 1))
      (fun i => finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin 1)) = X := by
    ext i j
    simp [emb]
  rwa [h2] at h1

theorem observe_emb (A : Fin m → Mat n) (c : ℝ) (X : Mat n) :
    observe (fun i => emb 0 (A i)) (emb c X) = observe A X := by
  ext i
  simp only [observe, emb_mul, emb_trace, zero_mul, add_zero]

theorem force_emb (A : Fin m → Mat n) (y : Fin m → ℝ) (c : ℝ) (X : Mat n) :
    force (fun i => emb 0 (A i)) y (emb c X) = emb 0 (force A y X) := by
  simp only [force, observe_emb]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp [emb_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, emb_smul, emb_add]
    simp

theorem continuous_emb : Continuous fun p : ℝ × Mat n => emb p.1 p.2 := by
  unfold emb
  refine Continuous.matrix_submatrix ?_ _ _
  exact continuous_snd.matrix_fromBlocks continuous_const continuous_const
    (continuous_fst.smul continuous_const)

theorem emb_deriv {X : ℝ → Mat n} {X' : Mat n} {c : ℝ} {s : Set ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivWithinAt (fun r => X r i j) (X' i j) s t) (i j : Fin (n + 1)) :
    HasDerivWithinAt (fun r => emb c (X r) i j) (emb 0 X' i j) s t := by
  simp only [emb, submatrix_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b
  · simpa using h a b
  · simpa using hasDerivWithinAt_const t s (0 : ℝ)
  · simpa using hasDerivWithinAt_const t s (0 : ℝ)
  · simpa using hasDerivWithinAt_const t s (c * (1 : Mat 1) a b)

/-- The conjecture for size `n + 1` implies the conjecture for size `n`. -/
theorem conjecture_of_succ (h : NuclearConjecture (n + 1)) : NuclearConjecture n := by
  intro m A y hA Xinit hX0 X Xinf Xhat hX hXinf hXhat hy
  have hpos0 : (emb 1 Xinit).PosDef := by
    rw [(emb_posSemidef zero_le_one hX0.posSemidef).posDef_iff_det_ne_zero, emb,
      det_submatrix_equiv_self, det_fromBlocks_zero₂₁]
    simpa using hX0.det_pos.ne'
  have key := h m (fun i => emb 0 (A i)) y (fun i => by
      rw [IsSymm, emb_transpose, (hA i).eq]) (emb 1 Xinit) hpos0
    (fun α t => emb α (X α t)) (fun α => emb α (Xinf α)) (emb 0 Xhat) ?_ ?_ ?_ ?_
  · obtain ⟨h1, h2⟩ := key
    have hp := posSemidef_of_emb h1
    refine ⟨hp, fun Z hZ hZy => ?_⟩
    have h3 := h2 (emb 0 Z) (emb_posSemidef le_rfl hZ) (by rw [observe_emb, hZy])
    rw [nuclearNorm_eq_trace h1, nuclearNorm_eq_trace (emb_posSemidef le_rfl hZ), emb_trace,
      emb_trace] at h3
    rw [nuclearNorm_eq_trace hp, nuclearNorm_eq_trace hZ]
    linarith
  · intro α hα
    refine ⟨?_, fun t ht i j => ?_⟩
    · beta_reduce
      rw [(hX α hα).1, emb_smul, mul_one]
    · rw [force_emb, emb_mul, emb_mul, emb_add, zero_mul, mul_zero, add_zero]
      exact emb_deriv (c := α) ((hX α hα).2 t ht) i j
  · filter_upwards [hXinf] with α hα
    exact ((continuous_emb (n := n)).comp (Continuous.prodMk_right α)).continuousAt.tendsto.comp hα
  · have h1 : Tendsto (fun α : ℝ => ((α, Xinf α) : ℝ × Mat n)) (𝓝[>] 0) (𝓝 (0, Xhat)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hXhat
    exact ((continuous_emb (n := n)).tendsto _).comp h1
  · rw [observe_emb, hy]

end NuclearBiasDimension
