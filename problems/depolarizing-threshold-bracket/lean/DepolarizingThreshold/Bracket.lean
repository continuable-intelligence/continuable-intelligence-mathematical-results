import DepolarizingThreshold.Depolarizing

/-! The bracket of the test on all tensor powers of `D_p`: it fails for every
`p < 3 (2 - √2) / 8` (one use, through the ladder), and it holds at `p = 1/4` (the universal
symmetric cloner is a two-extension of `D_{1/4}`, and two-extensions pass to tensor powers). With
the monotonicity in `p`, the set of noise levels where it holds is an interval of
`[3 (2 - √2) / 8, 3/4]` containing `[1/4, 3/4]`. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-! ### One use as the tensor power of order one -/

section One

variable {κ α β : Type*} [Fintype κ] [Fintype β]

/-- The map of `K^{⊗1}` is the map of `K`, read on strings of length one. -/
theorem adjointMap_krausPow_one (K : κ → Matrix β α ℂ) (X : Matrix β β ℂ) :
    adjointMap (krausPow K 1) (X.submatrix (Equiv.funUnique (Fin 1) β)
      (Equiv.funUnique (Fin 1) β)) =
      (adjointMap K X).submatrix (Equiv.funUnique (Fin 1) α) (Equiv.funUnique (Fin 1) α) := by
  ext a b
  rw [adjointMap_krausPow_apply, submatrix_apply, adjointMap_apply,
    ← (Equiv.funUnique (Fin 1) β).symm.sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← (Equiv.funUnique (Fin 1) β).symm.sum_comp]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp

/-- The test on one use, written on strings of length one, gives the test for `K`. -/
theorem schwarzTest_of_krausPow_one [Fintype α] {K : κ → Matrix β α ℂ}
    (h : SchwarzTest (krausPow K 1)) : SchwarzTest K := by
  intro L
  set e := Equiv.funUnique (Fin 1) β
  set f := Equiv.funUnique (Fin 1) α
  have hadd : ∀ A B : Matrix β β ℂ, A.submatrix e e + B.submatrix e e = (A + B).submatrix e e :=
    fun _ _ => rfl
  have hsub : ∀ A B : Matrix α α ℂ, A.submatrix f f - B.submatrix f f = (A - B).submatrix f f :=
    fun _ _ => rfl
  have hsmul : ∀ (c : ℂ) (A : Matrix α α ℂ), c • A.submatrix f f = (c • A).submatrix f f :=
    fun _ _ => rfl
  have H := h (L.submatrix e e)
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, hadd,
    adjointMap_krausPow_one, adjointMap_krausPow_one, conjTranspose_submatrix,
    submatrix_mul_equiv, hsmul, hsub] at H
  have H2 := H.submatrix f.symm
  rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at H2

end One

/-- Lower end of the bracket: the test on all tensor powers (already at one use) forces `2 η² ≤ 1`,
i.e. `p ≥ 3 (2 - √2) / 8 = 3 (1 - 1/√2) / 4`. -/
theorem le_of_schwarzTest {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : SchwarzTest (krausPow (depolarizing p) 1)) : 3 * (2 - Real.sqrt 2) / 8 ≤ p := by
  have hη := (schwarzTest_depolarizing_iff h0 h1).mp (schwarzTest_of_krausPow_one h)
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s0 := Real.sqrt_nonneg 2
  rcases lt_or_ge p (3 * (2 - Real.sqrt 2) / 8) with hlt | hge
  · nlinarith [mul_self_nonneg (1 - 4 * p / 3 - Real.sqrt 2 / 2)]
  · exact hge

/-! ### Two-extensions pass to tensor powers -/

section ExtPow

variable {κ μ α β : Type*} [Fintype κ] [Fintype μ] [Fintype β] [DecidableEq β]

/-- The Kraus family of `W^{⊗m}` with its output strings of pairs regrouped as pairs of strings. -/
noncomputable def extPow (W : μ → Matrix (β × β) α ℂ) (m : ℕ) :
    (Fin m → μ) → Matrix ((Fin m → β) × (Fin m → β)) (Fin m → α) ℂ :=
  fun s => (krausPow W m s).submatrix
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => β) (fun _ => β)).symm id

omit [Fintype β] [DecidableEq β] in
theorem heisKernel_extPow (W : μ → Matrix (β × β) α ℂ) (m : ℕ)
    (y y' : (Fin m → β) × (Fin m → β)) (a b : Fin m → α) :
    heisKernel (extPow W m) y y' a b =
      ∏ i, heisKernel W (y.1 i, y.2 i) (y'.1 i, y'.2 i) (a i) (b i) :=
  heisKernel_krausPow W m _ _ a b

/-- First marginal of `W^{⊗m}`: if the first marginal of `W` is `N` (in kernel form), the first
marginal of `W^{⊗m}` is `N^{⊗m}`. -/
theorem adjointMap_extPow_left {N : κ → Matrix β α ℂ} {W : μ → Matrix (β × β) α ℂ}
    (hk : ∀ y y' a b, ∑ z, heisKernel W (y, z) (y', z) a b = heisKernel N y y' a b) (m : ℕ)
    (X : Matrix (Fin m → β) (Fin m → β) ℂ) :
    adjointMap (extPow W m) (X ⊗ₖ (1 : Matrix (Fin m → β) (Fin m → β) ℂ)) =
      adjointMap (krausPow N m) X := by
  ext a b
  rw [adjointMap_apply, adjointMap_krausPow_apply]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, heisKernel_extPow, one_apply, mul_ite,
    ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  simp_rw [← hk]
  rw [Fintype.prod_sum, Finset.mul_sum]

/-- Second marginal of `W^{⊗m}`. -/
theorem adjointMap_extPow_right {N : κ → Matrix β α ℂ} {W : μ → Matrix (β × β) α ℂ}
    (hk : ∀ y y' a b, ∑ z, heisKernel W (z, y) (z, y') a b = heisKernel N y y' a b) (m : ℕ)
    (X : Matrix (Fin m → β) (Fin m → β) ℂ) :
    adjointMap (extPow W m) ((1 : Matrix (Fin m → β) (Fin m → β) ℂ) ⊗ₖ X) =
      adjointMap (krausPow N m) X := by
  ext a b
  rw [adjointMap_apply, adjointMap_krausPow_apply]
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, heisKernel_extPow, one_apply, ite_mul,
    one_mul, zero_mul]
  conv_lhs =>
    enter [2, y, 2, z]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z' _ => ?_
  simp_rw [← hk]
  rw [Fintype.prod_sum, Finset.mul_sum]

omit [DecidableEq β] in
/-- Every tensor power of a channel with a two-extension (both marginals given in kernel form)
obeys the test. -/
theorem schwarzTest_krausPow_of_extension [Fintype α] [DecidableEq α] {N : κ → Matrix β α ℂ}
    {W : μ → Matrix (β × β) α ℂ} (hN : IsTracePreserving N)
    (hk1 : ∀ y y' a b, ∑ z, heisKernel W (y, z) (y', z) a b = heisKernel N y y' a b)
    (hk2 : ∀ y y' a b, ∑ z, heisKernel W (z, y) (z, y') a b = heisKernel N y y' a b) (m : ℕ) :
    SchwarzTest (krausPow N m) := by
  classical
  have hW : IsTracePreserving (extPow W m) := by
    rw [isTracePreserving_iff_adjointMap_one, ← one_kronecker_one, adjointMap_extPow_left hk1,
      adjointMap_one (isTracePreserving_krausPow hN m)]
  exact schwarzTest_of_twoExtension hW (adjointMap_extPow_left hk1 m)
    (adjointMap_extPow_right hk2 m)

end ExtPow

/-! ### The universal symmetric cloner and the upper end of the bracket -/

/-- Kraus operators of the universal symmetric qubit cloner `ρ ↦ (2/3) P_sym (ρ ⊗ 1) P_sym`, with
the factor `√(2/3)/2 = 1/√6` spread over six equal copies (so the entries are rational):
`W_{j,r} |a⟩ = (1/6) (|a j⟩ + |j a⟩)`. -/
noncomputable def cloner : Fin 2 × Fin 6 → Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  fun k => of fun y a =>
    (1 / 6 : ℂ) * ((if y.1 = a ∧ y.2 = k.1 then 1 else 0) +
      (if y.1 = k.1 ∧ y.2 = a then 1 else 0))

/-- The kernel of `D_{1/4}`: `χ(y, y', a, b) = (2/3) [y = a] [y' = b] + (1/6) [y = y'] [a = b]`. -/
theorem heisKernel_quarter (y y' a b : Fin 2) :
    heisKernel (depolarizing (1 / 4)) y y' a b =
      (2 / 3 : ℂ) * ((if y = a then 1 else 0) * (if y' = b then 1 else 0)) +
        (1 / 6 : ℂ) * ((if y = y' then 1 else 0) * (if a = b then 1 else 0)) := by
  rw [heisKernel_eq_adjointMap_single, adjointMap_depolarizing (by norm_num) (by norm_num)]
  have ht : (Matrix.single y y' (1 : ℂ)).trace = if y = y' then 1 else 0 := by
    split_ifs with h
    · rw [h, trace_single_eq_same]
    · exact trace_single_eq_of_ne y y' 1 h
  rw [ht]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, ite_and, one_apply,
    smul_eq_mul]
  split_ifs <;> norm_num

theorem cloner_left (y y' a b : Fin 2) :
    ∑ z, heisKernel cloner (y, z) (y', z) a b = heisKernel (depolarizing (1 / 4)) y y' a b := by
  have h6 : (starRingEnd ℂ) 6 = 6 := map_ofNat _ 6
  rw [heisKernel_quarter]
  fin_cases y <;> fin_cases y' <;> fin_cases a <;> fin_cases b <;>
    simp [heisKernel, cloner, Fin.sum_univ_two, Fintype.sum_prod_type, h6] <;> norm_num

theorem cloner_right (y y' a b : Fin 2) :
    ∑ z, heisKernel cloner (z, y) (z, y') a b = heisKernel (depolarizing (1 / 4)) y y' a b := by
  have h6 : (starRingEnd ℂ) 6 = 6 := map_ofNat _ 6
  rw [heisKernel_quarter]
  fin_cases y <;> fin_cases y' <;> fin_cases a <;> fin_cases b <;>
    simp [heisKernel, cloner, Fin.sum_univ_two, Fintype.sum_prod_type, h6] <;> norm_num

/-- Upper end of the bracket: every tensor power of `D_{1/4}` obeys the test. -/
theorem schwarzTest_quarter (m : ℕ) : SchwarzTest (krausPow (depolarizing (1 / 4)) m) :=
  schwarzTest_krausPow_of_extension (depolarizing_isTracePreserving (by norm_num) (by norm_num))
    cloner_left cloner_right m

/-- Every tensor power of `D_p` obeys the test on `[1/4, 3/4]`. -/
theorem schwarzTest_of_quarter_le {p : ℝ} (h1 : 1 / 4 ≤ p) (h2 : p ≤ 3 / 4) (m : ℕ) :
    SchwarzTest (krausPow (depolarizing p) m) :=
  schwarzTest_depolarizing_mono (by norm_num) h1 h2 (schwarzTest_quarter m)

end DepolarizingThreshold
