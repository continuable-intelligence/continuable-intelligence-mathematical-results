import TridiscParrott.YesComplete
import TridiscParrott.YesBlock

/-!
# `main`: rational dilation fails on `Γ₃` with a Parrott triple of `4 × 4` matrices

* No dilation in `Γ₃`: a dilation along `j` to the restriction of a commuting normal triple `N`
  (along `e`) makes `N` a dilation of `T` along `e ∘ j` (`dilates_of_extension`, copied from the
  package `tetrablock-parrott-four-by-four`, which copied it from `pentablock-rational-dilation`);
  `Dilates` is asked on polynomials only, and `Φ` (`phiMat`) is a polynomial, so compression and the
  block bound for `N` (`block_bound`, copied, with `sup_{Γ₃} ‖Φ‖ ≤ √6 r₁ (1 + r₁^L) / r` from
  `phiMat_form`) bound `Φ(T)` on the test vector, while `Φ(T)` multiplies it by `κ (x₀, x₁)`
  (`blkOp_pair`); `margin` makes the two incompatible.
* No normal `bΓ₃`-dilation: `Γ₃` is a compact closed boundary of `G₃`, so `bΓ₃ ⊆ Γ₃`.
-/

set_option autoImplicit false

open Set MvPolynomial
open scoped ComplexConjugate InnerProductSpace

namespace TridiscParrott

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

/-- The squared norm of the test value: `((1 - d²)(5/6))² ((2 + r)² + (r + 2r²)²)`,
`d = r₁^L`, at `r = 99/100`, `r₁ = 199/200`. -/
theorem test_value {L : ℕ} (hL : (199 / 200 : ℝ) ^ L < 1 / 200) :
    ‖(kap (199 / 200) L * ((![2 + 99 / 100, 99 / 100 + 2 * (99 / 100) ^ 2] 0 : ℝ) : ℂ)) •
        EuclideanSpace.single (Sum.inl 0 : Fin 2 ⊕ Fin 2) (1 : ℂ)‖ ^ 2 +
      ‖(kap (199 / 200) L * ((![2 + 99 / 100, 99 / 100 + 2 * (99 / 100) ^ 2] 1 : ℝ) : ℂ)) •
        EuclideanSpace.single (Sum.inl 1 : Fin 2 ⊕ Fin 2) (1 : ℂ)‖ ^ 2 =
      ((1 - ((199 / 200 : ℝ) ^ L) ^ 2) * (5 / 6)) ^ 2 *
        ((2 + 99 / 100) ^ 2 + (99 / 100 + 2 * (99 / 100) ^ 2) ^ 2) := by
  set d : ℝ := (199 / 200 : ℝ) ^ L
  have hd1 : d ^ 2 ≤ 1 := by
    have : d ≤ 1 := by linarith
    nlinarith [show (0 : ℝ) ≤ d by positivity]
  have hk : ‖kap (199 / 200) L‖ = (1 - d ^ 2) * (5 / 6) := by
    rw [kap_eq, Complex.norm_real, Real.norm_of_nonneg (by nlinarith)]
  simp only [norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul, hk, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **No dilation to the restriction of a commuting normal triple with joint spectrum in `Γ₃`.** -/
theorem not_hasDilationIn_witness :
    ¬ HasDilationIn.{0, v, w} closedSymmetrizedTridisc (parrottTriple witnessA) := by
  rintro ⟨K, i1, i2, i3, j, V, ⟨L, l1, l2, l3, e, N, hN, hV⟩, hd⟩
  have hd' := dilates_of_extension j e hV hd
  obtain ⟨n, l, hn, hl⟩ := exists_orders
  have hn' : 4 * (199 / 200 : ℝ) * (99 / 100) ^ (n + 4) ≤ (199 / 200) ^ 2 - (99 / 100) ^ 2 := by
    have hpw : (99 / 100 : ℝ) ^ (n + 4) ≤ (99 / 100) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith
  set W : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) →ₗᵢ[ℂ] L := e.comp j
  set x0 : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (Sum.inr 0) (1 : ℂ)
  set x1 : EuclideanSpace ℂ (Fin 2 ⊕ Fin 2) := EuclideanSpace.single (Sum.inr 1) (1 : ℂ)
  set P := phiMat (99 / 100) (199 / 200) (n + 4) l
  have hbb := block_bound hN P
    (C := Real.sqrt 6 * ((199 / 200) * (1 + (199 / 200) ^ l)) / (99 / 100)) (fun z hz v =>
      phiMat_form (by norm_num) (by norm_num) (by norm_num) l hn' hz v) (W x0) (W x1)
  have hW : ∀ u : L, ‖ContinuousLinearMap.adjoint W.toContinuousLinearMap u‖ ≤ ‖u‖ := fun u => by
    refine ((ContinuousLinearMap.adjoint W.toContinuousLinearMap).le_opNorm u).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) W.norm_toContinuousLinearMap_le
  have hrow : ∀ i : Fin 2,
      ‖(kap (199 / 200) l * ((![2 + 99 / 100, 99 / 100 + 2 * (99 / 100) ^ 2] i : ℝ) : ℂ)) •
          EuclideanSpace.single (Sum.inl i) (1 : ℂ)‖ ≤
        ‖polyEval N (P i 0) (W x0) + polyEval N (P i 1) (W x1)‖ := fun i => by
    have e1 : ContinuousLinearMap.adjoint W.toContinuousLinearMap
        (polyEval N (P i 0) (W x0) + polyEval N (P i 1) (W x1)) =
        (kap (199 / 200) l * ((![2 + 99 / 100, 99 / 100 + 2 * (99 / 100) ^ 2] i : ℝ) : ℂ)) •
          EuclideanSpace.single (Sum.inl i) (1 : ℂ) := by
      rw [map_add, ← polyEval_of_dilates W hd', ← polyEval_of_dilates W hd', polyEval_phiMat,
        polyEval_phiMat, blkOp_pair (by norm_num)]
    rw [← e1]
    exact hW _
  have hx0 : ‖W x0‖ = 1 := by rw [W.norm_map]; simp [x0]
  have hx1 : ‖W x1‖ = 1 := by rw [W.norm_map]; simp [x1]
  rw [hx0, hx1] at hbb
  have r0 := pow_le_pow_left₀ (norm_nonneg _) (hrow 0) 2
  have r1 := pow_le_pow_left₀ (norm_nonneg _) (hrow 1) 2
  have hv := test_value hl
  have hm := margin (d := (199 / 200 : ℝ) ^ l) (by positivity) hl
  norm_num at hbb
  linarith

/-- The closed symmetrized tridisc is a closed boundary of the open one. -/
theorem isClosedBoundary_closedSymmetrizedTridisc :
    IsClosedBoundary symmetrizedTridisc closedSymmetrizedTridisc := by
  refine ⟨isCompact_closedSymmetrizedTridisc.isClosed, closure_symmetrizedTridisc.symm.subset,
    fun f hf => ?_⟩
  have hc := hf.continuousOn
  rw [closure_symmetrizedTridisc] at hc ⊢
  obtain ⟨z, hz, hmax⟩ := isCompact_closedSymmetrizedTridisc.exists_isMaxOn
    ⟨0, zero_mem_closedSymmetrizedTridisc⟩ hc.norm
  exact ⟨z, hz, fun x hx => hmax hx⟩

theorem distinguishedBoundary_subset_closedSymmetrizedTridisc :
    distinguishedBoundary symmetrizedTridisc ⊆ closedSymmetrizedTridisc :=
  sInter_subset_of_mem isClosedBoundary_closedSymmetrizedTridisc

/-- **No normal `bΓ₃`-dilation.** -/
theorem not_hasNormalDilation_witness :
    ¬ HasNormalDilation.{0, v} (distinguishedBoundary symmetrizedTridisc)
      (parrottTriple witnessA) := by
  intro h
  obtain ⟨K, i1, i2, i3, j, V, ⟨L, l1, l2, l3, e, N, ⟨hc, hn, hs⟩, hV⟩, hd⟩ := h.hasDilationIn
  exact not_hasDilationIn_witness.{v, v}
    ⟨K, i1, i2, i3, j, V, ⟨L, l1, l2, l3, e, N,
      ⟨hc, hn, hs.trans distinguishedBoundary_subset_closedSymmetrizedTridisc⟩, hV⟩, hd⟩

/-- **Rational dilation fails on the symmetrized tridisc with a Parrott triple of `4 × 4`
matrices.** -/
theorem main : Statement.{v, w} :=
  ⟨witnessA, parrottTriple_commute witnessA, isRationalSpectralSet_witness,
    not_isCompleteRationalSpectralSet_witness, not_hasNormalDilation_witness,
    not_hasDilationIn_witness⟩

end TridiscParrott

namespace TridiscParrott

/-- The satisfiability telescope of `main`: `Statement` is an existential, so the hypotheses inside
its definitions (denominators without zeros on `Γ₃`, upper bounds `C`) are definitional clauses, and
the telescope is `True`. -/
theorem main_telescope : True := trivial

end TridiscParrott
