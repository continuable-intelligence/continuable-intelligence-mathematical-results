import TetrablockParrott.Statement

/-!
# Checks of the statement

* The set `tetrablock` is the domain of `[MR]` (0.1): it contains the origin, the embedded bidisc
  `(λu, λv, uvλ²)` and the disc `(0, 0, λ)` used in `[MR]`, Proposition 2.1, and it lies in the
  open unit polydisc in the first two coordinates; `(1, 0, 0)` is not in it.
* The Parrott triple has the shape of `[MR]`, Theorem 0.1: all products of two of its members
  vanish (`parrottTriple_mul`), so it commutes for every `A` (`parrottTriple_commute`).
* The spectral clause is satisfiable inside the shape: for `A = 0` the closed tetrablock is a
  spectral set (`isRationalSpectralSet_parrottTriple_zero`).
* The complete spectral clause is not vacuous inside the shape: for `A = 0` the closed tetrablock is
  a complete spectral set (`isCompleteRationalSpectralSet_parrottTriple_zero`); in each coordinate
  of `ℂ² ⊕ ℂ²` the block operator `[c_ij I]` acts as the scalar matrix `[c_ij]`
  (`norm_blockOp_scalar_le`).
* The dilation clauses are not vacuous inside the shape: for `A = 0` the triple dilates (to itself)
  to a commuting normal triple with joint spectrum `⊆ {0} ⊆ Ē` (`hasDilationIn_parrottTriple_zero`),
  so `A = 0` is no witness of `Statement`.
* A normal dilation is a dilation to the restriction of a normal tuple
  (`HasNormalDilation.hasDilationIn`).
-/

set_option autoImplicit false

open Set
open scoped InnerProductSpace

namespace TetrablockParrott

universe u v w

/-! ## The domain -/

theorem zero_mem_tetrablock : (0 : Fin 3 → ℂ) ∈ tetrablock := by
  intro z w _ _
  simp

/-- The embedded bidisc of `[MR]`, Proposition 2.1:
`1 - uλz - vλw + uvλ²zw = (1 - uλz)(1 - vλw)`. -/
theorem bidisc_mem_tetrablock {l u v : ℂ} (hl : ‖l‖ < 1) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ![u * l, v * l, u * v * l ^ 2] ∈ tetrablock := by
  intro z w hz hw
  have hfac : 1 - ![u * l, v * l, u * v * l ^ 2] 0 * z - ![u * l, v * l, u * v * l ^ 2] 1 * w +
      ![u * l, v * l, u * v * l ^ 2] 2 * z * w = (1 - u * l * z) * (1 - v * l * w) := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    ring
  rw [hfac]
  have h1 : ∀ a b c : ℂ, ‖a‖ ≤ 1 → ‖b‖ < 1 → ‖c‖ ≤ 1 → 1 - a * b * c ≠ 0 := by
    intro a b c ha hb hc h
    have : a * b * c = 1 := by linear_combination -h
    have hn : ‖a * b * c‖ < 1 := by
      rw [norm_mul, norm_mul]
      calc ‖a‖ * ‖b‖ * ‖c‖ ≤ 1 * ‖b‖ * 1 := by gcongr
        _ < 1 := by simpa using hb
    rw [this, norm_one] at hn
    exact lt_irrefl _ hn
  exact mul_ne_zero (h1 u l z hu hl hz) (h1 v l w hv hl hw)

/-- The disc `(0, 0, λ)` of `[MR]`, Proposition 2.1. -/
theorem third_axis_mem_tetrablock {l : ℂ} (hl : ‖l‖ < 1) : ![0, 0, l] ∈ tetrablock := by
  intro z w hz hw h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, sub_zero] at h
  have : l * z * w = -1 := by linear_combination h
  have hn : ‖l * z * w‖ < 1 := by
    rw [norm_mul, norm_mul]
    calc ‖l‖ * ‖z‖ * ‖w‖ ≤ ‖l‖ * 1 * 1 := by gcongr
      _ < 1 := by simpa using hl
  rw [this, norm_neg, norm_one] at hn
  exact lt_irrefl _ hn

/-- The first coordinate of a point of the tetrablock has modulus `< 1` (take `z = 1 / x₁`,
`w = 0`). -/
theorem norm_fst_lt_one {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) : ‖x 0‖ < 1 := by
  by_contra h
  push Not at h
  have h0 : x 0 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos h)
  apply hx (x 0)⁻¹ 0 (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h) (by simp)
  field_simp
  ring

/-- The second coordinate of a point of the tetrablock has modulus `< 1`. -/
theorem norm_snd_lt_one {x : Fin 3 → ℂ} (hx : x ∈ tetrablock) : ‖x 1‖ < 1 := by
  by_contra h
  push Not at h
  have h0 : x 1 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le one_pos h)
  apply hx 0 (x 1)⁻¹ (by simp) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ h)
  field_simp
  ring

/-- `(1, 0, 0)` is not in the tetrablock. -/
theorem not_mem_tetrablock_one_zero_zero : (![1, 0, 0] : Fin 3 → ℂ) ∉ tetrablock := by
  intro h
  have h1 := norm_fst_lt_one h
  simp at h1

/-! ## The shape of the Parrott triple -/

/-- All products of two members of the Parrott triple vanish. -/
theorem parrottTriple_mul (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 3) :
    parrottTriple A i * parrottTriple A j = 0 := by
  simp only [parrottTriple, ← map_mul, Matrix.fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, Matrix.fromBlocks_zero, map_zero]

/-- The Parrott triple commutes, for every `A`. -/
theorem parrottTriple_commute (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 3) :
    Commute (parrottTriple A i) (parrottTriple A j) := by
  rw [Commute, SemiconjBy, parrottTriple_mul, parrottTriple_mul]

theorem parrottTriple_zero : parrottTriple 0 = 0 := by
  funext j
  simp [parrottTriple, Matrix.fromBlocks_zero]

/-! ## The polynomial calculus of the zero tuple -/

section ZeroTuple

variable {d : ℕ} {A : Type u} [Ring A] [Algebra ℂ A]

omit [Algebra ℂ A] in
theorem monomialAt_zero_tuple (α : Fin d → ℕ) :
    monomialAt (0 : Fin d → A) α = if α = 0 then 1 else 0 := by
  unfold monomialAt
  split_ifs with h
  · subst h
    exact List.prod_eq_one (by simp)
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by simp [zero_pow hi]⟩)

/-- `p(0, …, 0) = p(0) · 1`. -/
theorem polyEval_zero_tuple (p : MvPolynomial (Fin d) ℂ) :
    polyEval (0 : Fin d → A) p = algebraMap ℂ A (MvPolynomial.eval 0 p) := by
  unfold polyEval
  simp only [monomialAt_zero_tuple, smul_ite, smul_zero]
  have hcoe : ∀ α : Fin d →₀ ℕ, ((α : Fin d → ℕ) = 0) ↔ α = 0 := fun α => by
    rw [← Finsupp.coe_zero, DFunLike.coe_fn_eq]
  simp only [hcoe]
  rw [Finset.sum_ite_eq' p.support (0 : Fin d →₀ ℕ) (fun α => p.coeff α • (1 : A))]
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, Algebra.algebraMap_eq_smul_one]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, zero_smul]

end ZeroTuple

/-! ## The clauses are satisfiable, resp. not vacuous, inside the shape -/

/-- The spectral clause holds for `A = 0`: the closed tetrablock is a spectral set for the zero
triple on `ℂ² ⊕ ℂ²`. -/
theorem isRationalSpectralSet_parrottTriple_zero :
    IsRationalSpectralSet (closure tetrablock) (parrottTriple 0) := by
  rw [parrottTriple_zero]
  intro p q hq
  have h0 : (0 : Fin 3 → ℂ) ∈ closure tetrablock := subset_closure zero_mem_tetrablock
  have hq0 : MvPolynomial.eval 0 q ≠ 0 := hq 0 h0
  set E := EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)
  have hu : IsUnit (algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)) :=
    (isUnit_iff_ne_zero.mpr hq0).map (algebraMap ℂ (E →L[ℂ] E))
  have hinv : Ring.inverse (algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)) =
      algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)⁻¹ := by
    calc Ring.inverse (algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q))
        = Ring.inverse (algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)) *
            (algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q) *
              algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ hq0, map_one, mul_one]
      _ = algebraMap ℂ (E →L[ℂ] E) (MvPolynomial.eval 0 q)⁻¹ := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  refine ⟨by rw [polyEval_zero_tuple]; exact hu, fun C hC => ?_⟩
  rw [polyEval_zero_tuple, polyEval_zero_tuple, hinv, ← map_mul, norm_algebraMap', ← div_eq_mul_inv]
  exact hC 0 h0

section Zero

variable {d : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The joint spectrum of the zero tuple lies in `{0}`. -/
theorem jointSpectrum_zero_subset : jointSpectrum (0 : Fin d → (H →L[ℂ] H)) ⊆ {0} := by
  intro l hl
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (funext hc)
  apply hl (Pi.single i (-(l i)⁻¹ • (1 : H →L[ℂ] H)))
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
    (fun h => absurd (Finset.mem_univ i) h)]
  simp only [Pi.zero_apply, zero_sub, Pi.single_eq_same]
  rw [neg_mul, smul_mul_smul_comm, mul_one, mul_neg, mul_inv_cancel₀ hi, neg_smul, one_smul,
    neg_neg]

/-- A normal dilation is a dilation to the restriction of a normal tuple (the restriction to the
whole space). -/
theorem HasNormalDilation.hasDilationIn {X : Set (Fin d → ℂ)} {T : Fin d → (H →L[ℂ] H)}
    (h : HasNormalDilation.{u, v} X T) : HasDilationIn.{u, v, v} X T := by
  obtain ⟨K, i1, i2, i3, j, N, hN, hd⟩ := h
  exact ⟨K, i1, i2, i3, j, N, ⟨K, i1, i2, i3, LinearIsometry.id, N, hN, fun i x => rfl⟩, hd⟩

end Zero

/-- For `A = 0` the Parrott triple is the zero triple, which dilates to itself, a commuting normal
triple with joint spectrum `⊆ {0} ⊆ Ē`: `A = 0` is no witness of `Statement`, and the last clause
of `Statement` has content inside the shape. -/
theorem hasDilationIn_parrottTriple_zero :
    HasDilationIn.{0, 0, 0} (closure tetrablock) (parrottTriple 0) := by
  rw [parrottTriple_zero]
  set E := EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)
  have hN : IsNormalTupleIn (closure tetrablock) (0 : Fin 3 → (E →L[ℂ] E)) :=
    ⟨fun i j => Commute.zero_left _, fun i => by
      simp only [Pi.zero_apply]; exact IsStarNormal.zero,
      jointSpectrum_zero_subset.trans (singleton_subset_iff.mpr
        (subset_closure zero_mem_tetrablock))⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, LinearIsometry.id, 0,
    ⟨E, inferInstance, inferInstance, inferInstance, LinearIsometry.id, 0, hN, fun i x => rfl⟩,
    fun α => ?_⟩
  rw [LinearIsometry.id_toContinuousLinearMap, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]

/-! ## The complete spectral clause for `A = 0` -/

/-- `‖[c_ij I]‖ ≤ ‖[c_ij]‖` on `Hᵏ` for `H = ℂ^ι`: in each coordinate of `ℂ^ι` the block operator
acts as the scalar matrix. -/
theorem norm_blockOp_scalar_le {ι : Type} [Fintype ι] {k : ℕ} (c : Matrix (Fin k) (Fin k) ℂ)
    {C : ℝ} (hC0 : 0 ≤ C) (hc : ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) c‖ ≤ C) :
    ‖blockOp (H := EuclideanSpace ℂ ι)
      (fun i j => algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (c i j))‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun v => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
  set B := blockOp (H := EuclideanSpace ℂ ι)
      (fun i j => algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (c i j))
  have happ : ∀ i s, ((B v).ofLp i).ofLp s = ∑ j, c i j * (v.ofLp j).ofLp s := by
    intro i s
    simp [B, blockOp, Algebra.algebraMap_eq_smul_one]
  set w : ι → EuclideanSpace ℂ (Fin k) := fun s => WithLp.toLp 2 fun j => (v.ofLp j).ofLp s
  have hw : ∀ s, ∑ i, ‖∑ j, c i j * (v.ofLp j).ofLp s‖ ^ 2 ≤
      C ^ 2 * ∑ j, ‖(v.ofLp j).ofLp s‖ ^ 2 := by
    intro s
    have h1 := (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℂ) c).le_opNorm (w s)
    have h2 := h1.trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
    simpa [w, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct] using h3
  calc ‖B v‖ ^ 2 = ∑ i, ∑ s, ‖∑ j, c i j * (v.ofLp j).ofLp s‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [EuclideanSpace.norm_sq_eq]
        simp only [happ]
    _ = ∑ s, ∑ i, ‖∑ j, c i j * (v.ofLp j).ofLp s‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ s, C ^ 2 * ∑ j, ‖(v.ofLp j).ofLp s‖ ^ 2 := Finset.sum_le_sum fun s _ => hw s
    _ = C ^ 2 * ‖v‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm, PiLp.norm_sq_eq_of_L2]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [EuclideanSpace.norm_sq_eq]

/-- At the zero triple a quotient `p(0) q(0)⁻¹` is the scalar `p(0) / q(0)`. -/
theorem polyEval_zero_mul_inverse {d : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (p q : MvPolynomial (Fin d) ℂ)
    (hq0 : MvPolynomial.eval 0 q ≠ 0) :
    polyEval (0 : Fin d → (H →L[ℂ] H)) p * Ring.inverse (polyEval 0 q) =
      algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 p / MvPolynomial.eval 0 q) := by
  rw [polyEval_zero_tuple, polyEval_zero_tuple]
  have hu : IsUnit (algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)) :=
    (isUnit_iff_ne_zero.mpr hq0).map (algebraMap ℂ (H →L[ℂ] H))
  have hinv : Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)) =
      algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)⁻¹ := by
    calc Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q))
        = Ring.inverse (algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)) *
            (algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q) *
              algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ hq0, map_one, mul_one]
      _ = algebraMap ℂ (H →L[ℂ] H) (MvPolynomial.eval 0 q)⁻¹ := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  rw [hinv, ← map_mul, ← div_eq_mul_inv]

/-- The complete spectral clause holds for `A = 0`: the closed tetrablock is a complete spectral set
for the zero triple on `ℂ² ⊕ ℂ²`. So `A = 0` is no witness of `Statement`, and the third clause has
content inside the shape. -/
theorem isCompleteRationalSpectralSet_parrottTriple_zero :
    IsCompleteRationalSpectralSet (closure tetrablock) (parrottTriple 0) := by
  rw [parrottTriple_zero]
  intro k p q hq
  have h0 : (0 : Fin 3 → ℂ) ∈ closure tetrablock := subset_closure zero_mem_tetrablock
  set E := EuclideanSpace ℂ (Fin 2 ⊕ Fin 2)
  refine ⟨fun i j => ?_, fun C hC => ?_⟩
  · rw [polyEval_zero_tuple]
    exact (isUnit_iff_ne_zero.mpr (hq i j 0 h0)).map (algebraMap ℂ (E →L[ℂ] E))
  · have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
    have hblk : (fun i j => polyEval (0 : Fin 3 → (E →L[ℂ] E)) (p i j) *
        Ring.inverse (polyEval (0 : Fin 3 → (E →L[ℂ] E)) (q i j))) =
        fun i j => algebraMap ℂ (E →L[ℂ] E)
          (MvPolynomial.eval 0 (p i j) / MvPolynomial.eval 0 (q i j)) := by
      funext i j
      exact polyEval_zero_mul_inverse (p i j) (q i j) (hq i j 0 h0)
    rw [hblk]
    exact norm_blockOp_scalar_le
      (Matrix.of fun i j => MvPolynomial.eval 0 (p i j) / MvPolynomial.eval 0 (q i j)) hC0
      (hC 0 h0)

end TetrablockParrott
