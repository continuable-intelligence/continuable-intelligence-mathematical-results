import TetrablockParrott.YesComplete
import TetrablockParrott.YesBlock

/-!
# `main`: rational dilation fails on the tetrablock with a Parrott triple of `4 × 4` matrices

* No dilation in `Ē`: a dilation along `j` to the restriction of a commuting normal triple `N`
  (along `e`) makes `N` a dilation of `T` along `e ∘ j` (`dilates_of_extension`, copied from the
  package `pentablock-rational-dilation`); compression does not increase norms, so the block bound
  for `N`
  (`block_bound`, with `sup_Ē ‖P‖ ≤ 1 + ρ⁸`) bounds `P(T)` on the test vector by `1 + ρ⁸`,
  while `P(T)` multiplies it by `9/8`.
* No normal `bE`-dilation: `Ē` is a compact closed boundary, so `bE ⊆ Ē`.
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate InnerProductSpace

namespace TetrablockParrott

universe u v w

/-- If `V` extends to `N` along an isometric embedding `e` and `V` dilates `T` along `j`, then `N`
dilates `T` along `e ∘ j`. -/
theorem dilates_of_extension {d : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {T : Fin d → (H →L[ℂ] H)} {V : Fin d → (K →L[ℂ] K)} {N : Fin d → (L →L[ℂ] L)} (j : H →ₗᵢ[ℂ] K)
    (e : K →ₗᵢ[ℂ] L) (hV : ∀ i x, N i (e x) = e (V i x)) (hd : Dilates j T V) :
    Dilates (e.comp j) T N := by
  intro α
  have hpow : ∀ i (n : ℕ) x, (N i ^ n) (e x) = e ((V i ^ n) x) := fun i n => by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [pow_succ, pow_succ]; simp [hV, ih]
  have hmon : ∀ x, monomialAt N α (e x) = e (monomialAt V α x) := by
    have : ∀ (l : List (Fin d)) x, (l.map fun i => N i ^ α i).prod (e x) =
        e ((l.map fun i => V i ^ α i).prod x) := fun l => by
      induction l with
      | nil => intro x; simp
      | cons a l ih => intro x; simp [ih, hpow]
    intro x
    have h := this (List.finRange d) x
    rwa [← List.ofFn_eq_map, ← List.ofFn_eq_map] at h
  rw [hd α]
  ext1 x
  refine ext_inner_left ℂ fun y => ?_
  simp [ContinuousLinearMap.adjoint_inner_right, hmon]

/-- Under a dilation along `W`, `p(T) x = W* p(N) W x`. -/
theorem polyEval_of_dilates {d : ℕ} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {L : Type w} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {T : Fin d → (H →L[ℂ] H)} {N : Fin d → (L →L[ℂ] L)} (W : H →ₗᵢ[ℂ] L) (hd : Dilates W T N)
    (p : MvPolynomial (Fin d) ℂ) (x : H) :
    polyEval T p x = ContinuousLinearMap.adjoint W.toContinuousLinearMap (polyEval N p (W x)) := by
  simp only [polyEval, sum_apply, smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hd α]
  rfl

/-- `P(T)` on the test vector: `P₍ᵢ₀₎(T) e₁ + P₍ᵢ₁₎(T) e₂ = (9/8) eᵢ`. -/
theorem blkOp_pair (i : Fin 2) :
    blkOp 0 (mblk i 0) (EuclideanSpace.single (Sum.inr 0) (1 : ℂ)) +
        blkOp 0 (mblk i 1) (EuclideanSpace.single (Sum.inr 1) (1 : ℂ)) =
      (9 / 8 : ℂ) • EuclideanSpace.single (Sum.inl i) (1 : ℂ) := by
  ext s
  fin_cases i <;> rcases s with a | a <;> fin_cases a <;>
    simp [blkOp, blk, mblk, witnessA, rho, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      PiLp.single_apply] <;> norm_num

theorem polyEval_pPoly' (i j : Fin 2) :
    polyEval (parrottTriple witnessA) (pPoly i j) = blkOp 0 (mblk i j) := by
  have h := polyEval_pPoly i j
  rwa [polyEval_one, Ring.inverse_one, mul_one] at h

/-- The scalar form of `sup_Ē ‖P‖ ≤ 1 + ρ⁸`. -/
theorem pPoly_form {z : Fin 3 → ℂ} (hz : z ∈ closure tetrablock) (v : Fin 2 → ℂ) :
    ‖MvPolynomial.eval z (pPoly 0 0) * v 0 + MvPolynomial.eval z (pPoly 0 1) * v 1‖ ^ 2 +
      ‖MvPolynomial.eval z (pPoly 1 0) * v 0 + MvPolynomial.eval z (pPoly 1 1) * v 1‖ ^ 2 ≤
        boundP ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => MvPolynomial.eval z (pPoly i j) /
    MvPolynomial.eval z (1 : MvPolynomial (Fin 3) ℂ)
  have h1 := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) M).le_opNorm (WithLp.toLp 2 v)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right (norm_pPoly_le hz) (norm_nonneg _))
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two] at h3
  simpa [M, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h3

/-- **No dilation to the restriction of a commuting normal triple with joint spectrum in `Ē`.** -/
theorem not_hasDilationIn_witness :
    ¬ HasDilationIn.{0, v, w} (closure tetrablock) (parrottTriple witnessA) := by
  rintro ⟨K, i1, i2, i3, j, V, ⟨L, l1, l2, l3, e, N, hN, hV⟩, hd⟩
  have hd' := dilates_of_extension j e hV hd
  set W : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →ₗᵢ[ℂ] L := e.comp j
  set x0 : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (Sum.inr 0) (1 : ℂ)
  set x1 : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (Sum.inr 1) (1 : ℂ)
  have hbb := block_bound hN pPoly (C := boundP) (fun z hz v => pPoly_form hz v) (W x0) (W x1)
  have hW : ∀ u : L, ‖ContinuousLinearMap.adjoint W.toContinuousLinearMap u‖ ≤ ‖u‖ := fun u => by
    refine ((ContinuousLinearMap.adjoint W.toContinuousLinearMap).le_opNorm u).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) W.norm_toContinuousLinearMap_le
  have hrow : ∀ i : Fin 2,
      9 / 8 ≤ ‖polyEval N (pPoly i 0) (W x0) + polyEval N (pPoly i 1) (W x1)‖ := fun i => by
      have e1 : ContinuousLinearMap.adjoint W.toContinuousLinearMap
          (polyEval N (pPoly i 0) (W x0) + polyEval N (pPoly i 1) (W x1)) =
          (9 / 8 : ℂ) • EuclideanSpace.single (Sum.inl i) (1 : ℂ) := by
        rw [map_add, ← polyEval_of_dilates W hd', ← polyEval_of_dilates W hd', polyEval_pPoly',
          polyEval_pPoly', blkOp_pair]
      have h := hW (polyEval N (pPoly i 0) (W x0) + polyEval N (pPoly i 1) (W x1))
      rw [e1, norm_smul, PiLp.norm_single, norm_one, mul_one] at h
      norm_num at h
      linarith
  have hx0 : ‖W x0‖ = 1 := by rw [W.norm_map]; simp [x0]
  have hx1 : ‖W x1‖ = 1 := by rw [W.norm_map]; simp [x1]
  rw [hx0, hx1] at hbb
  have r0 := pow_le_pow_left₀ (by norm_num) (hrow 0) 2
  have r1 := pow_le_pow_left₀ (by norm_num) (hrow 1) 2
  unfold boundP at hbb
  norm_num at hbb r0 r1
  linarith

/-- The closed tetrablock is compact. -/
theorem isCompact_closure_tetrablock : IsCompact (closure tetrablock) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_closure ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin 3 → ℂ)) (r := 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  obtain ⟨-, h0, h1, h2, -⟩ := closure_bounds hx
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The closed tetrablock is a closed boundary of the tetrablock. -/
theorem isClosedBoundary_closure_tetrablock : IsClosedBoundary tetrablock (closure tetrablock) := by
  refine ⟨isClosed_closure, subset_rfl, fun f hf => ?_⟩
  obtain ⟨z, hz, hmax⟩ := isCompact_closure_tetrablock.exists_isMaxOn
    ⟨0, subset_closure zero_mem_tetrablock⟩ hf.continuousOn.norm
  exact ⟨z, hz, fun x hx => hmax hx⟩

theorem distinguishedBoundary_subset_closure :
    distinguishedBoundary tetrablock ⊆ closure tetrablock :=
  sInter_subset_of_mem isClosedBoundary_closure_tetrablock

/-- **No normal `bE`-dilation.** -/
theorem not_hasNormalDilation_witness :
    ¬ HasNormalDilation.{0, v} (distinguishedBoundary tetrablock) (parrottTriple witnessA) := by
  intro h
  obtain ⟨K, i1, i2, i3, j, V, ⟨L, l1, l2, l3, e, N, ⟨hc, hn, hs⟩, hV⟩, hd⟩ := h.hasDilationIn
  exact not_hasDilationIn_witness.{v, v}
    ⟨K, i1, i2, i3, j, V, ⟨L, l1, l2, l3, e, N,
      ⟨hc, hn, hs.trans distinguishedBoundary_subset_closure⟩, hV⟩, hd⟩

/-- **Rational dilation fails on the tetrablock with a Parrott triple of `4 × 4` matrices.** -/
theorem main : Statement.{v, w} :=
  ⟨witnessA, parrottTriple_commute witnessA, isRationalSpectralSet_witness,
    not_isCompleteRationalSpectralSet_witness, not_hasNormalDilation_witness,
    not_hasDilationIn_witness⟩

end TetrablockParrott

namespace TetrablockParrott

/-- The satisfiability telescope of `main`: `Statement` is an existential, so the hypotheses inside
its definitions (denominators without zeros on `Ē`, upper bounds `C`) are definitional clauses, and
the telescope is `True`. -/
theorem main_telescope : True := trivial

end TetrablockParrott
