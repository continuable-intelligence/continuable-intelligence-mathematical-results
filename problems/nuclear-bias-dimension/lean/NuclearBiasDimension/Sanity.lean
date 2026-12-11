import NuclearBiasDimension.Statement

set_option autoImplicit false

/-!
# The statement read back
-/

namespace NuclearBiasDimension

open Matrix Filter Topology

variable {n m : ℕ}

open scoped MatrixOrder in
/-- For positive semidefinite matrices the nuclear norm is the trace. -/
theorem nuclearNorm_eq_trace {Z : Mat n} (hZ : Z.PosSemidef) : nuclearNorm Z = Z.trace := by
  have h : CFC.sqrt (Z.conjTranspose * Z) = Z := by
    rw [hZ.isHermitian.eq]
    exact CFC.sqrt_mul_self Z hZ.nonneg
  rw [nuclearNorm, h]

open scoped MatrixOrder in
/-- The nuclear norm is the sum of the square roots of the eigenvalues of `Zᵀ Z`, that is, the sum
of the singular values. -/
theorem nuclearNorm_eq_sum (Z : Mat n) :
    nuclearNorm Z = ∑ i, √((posSemidef_conjTranspose_mul_self Z).isHermitian.eigenvalues i) := by
  have h := posSemidef_conjTranspose_mul_self Z
  rw [nuclearNorm, CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ _ h.nonneg, h.1.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_comm, ← mul_assoc]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ =>
    congrArg Real.sqrt (max_eq_left (h.eigenvalues_nonneg i)))
  simp [Matrix.trace]

/-- The hypotheses of the conjecture have a model in every dimension (no measurements, constant
flows); the counterexample in dimension three is a model with three measurements. -/
theorem conjecture_model (n : ℕ) : ∃ (m : ℕ) (A : Fin m → Mat n) (y : Fin m → ℝ)
    (Xinit : Mat n) (X : ℝ → ℝ → Mat n) (Xinf : ℝ → Mat n) (Xhat : Mat n),
    (∀ i, (A i).IsSymm) ∧ Xinit.PosDef ∧ (∀ α : ℝ, 0 < α → IsFlow A y (α • Xinit) (X α)) ∧
    (∀ᶠ α in 𝓝[>] (0 : ℝ), Tendsto (X α) atTop (𝓝 (Xinf α))) ∧
    Tendsto Xinf (𝓝[>] (0 : ℝ)) (𝓝 Xhat) ∧ observe A Xhat = y := by
  refine ⟨0, Fin.elim0, Fin.elim0, 1, fun α _ => α • 1, fun α => α • 1, 0, fun i => i.elim0,
    PosDef.one, fun α _ => ⟨rfl, fun t _ i j => ?_⟩, Eventually.of_forall fun α =>
      tendsto_const_nhds,
    ?_, funext fun i => i.elim0⟩
  · simpa [force] using hasDerivWithinAt_const t (Set.Ici 0) ((α • (1 : Mat n)) i j)
  · have h : Continuous fun α : ℝ => α • (1 : Mat n) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The conjecture is true for the empty matrix. -/
theorem conjecture_zero : NuclearConjecture 0 := by
  intro m A y _ Xinit _ X Xinf Xhat _ _ _ _
  refine ⟨?_, fun Z _ _ => ?_⟩
  · rw [Subsingleton.elim Xhat 0]
    exact PosSemidef.zero
  · rw [Subsingleton.elim Xhat Z]

/-- The trace of the product of symmetric matrices is their entrywise inner product. -/
theorem observe_eq_sum {A : Fin m → Mat n} (hA : ∀ i, (A i).IsSymm) (X : Mat n) (i : Fin m) :
    observe A X i = ∑ j, ∑ k, A i j k * X j k := by
  simp only [observe, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [(hA i).apply j k]

/-- The statement says in particular that the least size with a counterexample is three. -/
theorem isLeast_of_statement (h : Statement) : IsLeast {n : ℕ | ¬ NuclearConjecture n} 3 := by
  refine ⟨fun h3 => absurd ((h 3).1 h3) (by norm_num), fun n hn => ?_⟩
  by_contra hlt
  exact hn ((h n).2 (by omega))

/-- The outer telescope of `Statement` has no hypotheses; the hypotheses of `NuclearConjecture` have
the model `conjecture_model`. -/
theorem statement_witness : ∃ _ : ℕ, True := ⟨2, trivial⟩

end NuclearBiasDimension
