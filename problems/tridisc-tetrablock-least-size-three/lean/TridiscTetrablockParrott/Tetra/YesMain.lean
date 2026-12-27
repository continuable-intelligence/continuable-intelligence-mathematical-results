import TridiscTetrablockParrott.Tetra.YesComplete
import TridiscTetrablockParrott.Tetra.YesBlock

/-!
# `main`: rational dilation fails on the tetrablock with a row Parrott triple of `3 × 3` matrices

* No dilation in `Ē`: a dilation along `j` to the restriction of a commuting normal triple `N`
  (along `e`) makes `N` a dilation of `T` along `e ∘ j` (`dilates_of_extension`, copied from
  `pentablock-rational-dilation` via `tetrablock-parrott-four-by-four`); compression does
  not increase norms, so the block bound for `N` (`block_bound`, with `sup_Ē ‖P_n‖ ≤ 1 + tⁿ`) bounds
  the first row of `P_n(T)` on the test vector `(16 e₃, 21 e₂)` by `(1 + tⁿ) √697`, while that row
  is `(697/25) e₁`.
* No normal `bE`-dilation: `Ē` is a compact closed boundary, so `bE ⊆ Ē`.
-/

set_option autoImplicit false

open Set
open scoped ComplexConjugate InnerProductSpace

namespace TridiscTetrablockParrott.Tetra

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

/-- The scalar form of `sup_Ē ‖P_n‖ ≤ 1 + tⁿ`, as `block_bound` reads it. -/
theorem pRow_form' (n : ℕ) {z : Fin 3 → ℂ} (hz : z ∈ closure tetrablock) (v : Fin 2 → ℂ) :
    ‖MvPolynomial.eval z (pRow n 0 0) * v 0 + MvPolynomial.eval z (pRow n 0 1) * v 1‖ ^ 2 +
      ‖MvPolynomial.eval z (pRow n 1 0) * v 0 + MvPolynomial.eval z (pRow n 1 1) * v 1‖ ^ 2 ≤
        boundRow n ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) :=
  pRow_form n hz v

/-- **No dilation to the restriction of a commuting normal triple with joint spectrum in `Ē`.** -/
theorem not_hasDilationIn_witness :
    ¬ HasDilationIn.{0, v, w} (closure tetrablock) (rowParrottTriple witnessRow) := by
  rintro ⟨K, i1, i2, i3, j, V, ⟨L, l1, l2, l3, e, N, hN, hV⟩, hd⟩
  have hd' := dilates_of_extension j e hV hd
  obtain ⟨n, hn0, hlt⟩ := exists_order
  set W : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) →ₗᵢ[ℂ] L := e.comp j
  set x0 : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) :=
    (16 : ℂ) • EuclideanSpace.single (Sum.inr 1) (1 : ℂ)
  set x1 : EuclideanSpace ℂ (Fin 1 ⊕ Fin 2) :=
    (21 : ℂ) • EuclideanSpace.single (Sum.inr 0) (1 : ℂ)
  have hbb := block_bound hN (pRow n) (C := boundRow n) (fun z hz v => pRow_form' n hz v)
    (W x0) (W x1)
  have hW : ∀ u : L, ‖ContinuousLinearMap.adjoint W.toContinuousLinearMap u‖ ≤ ‖u‖ := fun u => by
    refine ((ContinuousLinearMap.adjoint W.toContinuousLinearMap).le_opNorm u).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) W.norm_toContinuousLinearMap_le
  have hrow : 697 / 25 ≤
      ‖polyEval N (pRow n 0 0) (W x0) + polyEval N (pRow n 0 1) (W x1)‖ := by
    have e1 : ContinuousLinearMap.adjoint W.toContinuousLinearMap
        (polyEval N (pRow n 0 0) (W x0) + polyEval N (pRow n 0 1) (W x1)) =
        (697 / 25 : ℂ) • EuclideanSpace.single (Sum.inl 0) (1 : ℂ) := by
      rw [map_add, ← polyEval_of_dilates W hd', ← polyEval_of_dilates W hd', polyEval_pRow hn0,
        polyEval_pRow hn0, blkOp_pair_zero]
    have h := hW (polyEval N (pRow n 0 0) (W x0) + polyEval N (pRow n 0 1) (W x1))
    rw [e1, norm_smul, PiLp.norm_single, norm_one, mul_one] at h
    norm_num at h
    linarith
  have hx0 : ‖W x0‖ = 16 := by
    rw [W.norm_map, norm_smul, PiLp.norm_single, norm_one, mul_one]; norm_num
  have hx1 : ‖W x1‖ = 21 := by
    rw [W.norm_map, norm_smul, PiLp.norm_single, norm_one, mul_one]; norm_num
  rw [hx0, hx1] at hbb
  have r0 := pow_le_pow_left₀ (by norm_num) hrow 2
  have hB0 : 0 ≤ boundRow n := by unfold boundRow; positivity
  have hsq := sq_nonneg ‖polyEval N (pRow n 1 0) (W x0) + polyEval N (pRow n 1 1) (W x1)‖
  exact not_test_le hB0 hlt (by nlinarith)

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
    ¬ HasNormalDilation.{0, v} (distinguishedBoundary tetrablock)
      (rowParrottTriple witnessRow) := by
  intro h
  obtain ⟨K, i1, i2, i3, j, V, ⟨L, l1, l2, l3, e, N, ⟨hc, hn, hs⟩, hV⟩, hd⟩ := h.hasDilationIn
  exact not_hasDilationIn_witness.{v, v}
    ⟨K, i1, i2, i3, j, V, ⟨L, l1, l2, l3, e, N,
      ⟨hc, hn, hs.trans distinguishedBoundary_subset_closure⟩, hV⟩, hd⟩

end TridiscTetrablockParrott.Tetra
