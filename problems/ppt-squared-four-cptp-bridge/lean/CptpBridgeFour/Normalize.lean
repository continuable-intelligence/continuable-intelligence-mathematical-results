import CptpBridgeFour.Congr

/-!
# Normalisation of a PPT map to a trace-preserving one

Every PPT map `Φ` of `M₄` factors as `Φ = Φ' ∘ Ad M` with `Φ'` PPT and trace preserving
(`normalize`). With `A = Φ*(1) = U diag(d) Uᴴ`: `M = diag(√d) Uᴴ`, `N = U diag((√d)⁻¹)` (the inverse
of `0` is `0`), `q = 1` where `d = 0` and `0` elsewhere, and
`Φ'(Y) = Φ(N Y Nᴴ) + tr(diag(q) Y) E₀₀`.
-/

set_option autoImplicit false

namespace CptpBridgeFour

open Matrix
open scoped ComplexOrder

theorem choi_add (Φ Ψ : Mat →ₗ[ℂ] Mat) : choi (Φ + Ψ) = choi Φ + choi Ψ := by
  ext x y
  simp [choi]

theorem partialTranspose_add (X Y : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    partialTranspose (X + Y) = partialTranspose X + partialTranspose Y := by
  ext x y
  simp [partialTranspose]

theorem ppt_add (Φ Ψ : Mat →ₗ[ℂ] Mat) (hΦ : IsPPT Φ) (hΨ : IsPPT Ψ) : IsPPT (Φ + Ψ) := by
  rw [IsPPT, choi_add, partialTranspose_add]
  exact ⟨hΦ.1.add hΨ.1, hΦ.2.add hΨ.2⟩

/-- The map `Y ↦ tr (diag(q) Y) E₀₀`. -/
def fillMap (q : Fin 4 → ℂ) : Mat →ₗ[ℂ] Mat where
  toFun Y := (Matrix.diagonal q * Y).trace • (Matrix.single 0 0 1 : Mat)
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add, add_smul]
  map_smul' c X := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul]
    rfl

theorem fillMap_apply (q : Fin 4 → ℂ) (Y : Mat) :
    fillMap q Y = (Matrix.diagonal q * Y).trace • (Matrix.single 0 0 1 : Mat) := rfl

theorem choi_fillMap (q : Fin 4 → ℂ) :
    choi (fillMap q) = Matrix.diagonal fun x => q x.1 * (if x.2 = 0 then 1 else 0) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [choi, Matrix.of_apply, fillMap_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.diagonal_apply, Prod.mk.injEq, Matrix.trace, Matrix.diag, Matrix.diagonal_mul,
    Matrix.single_apply]
  by_cases hij : i = j <;> by_cases hkl : k = l
  · subst hij hkl
    simp [eq_comm]
  · simp only [hkl, and_false, if_false]
    rw [if_neg fun h => hkl (h.1.symm.trans h.2), mul_zero]
  all_goals
    simp only [hij, false_and, if_false]
    rw [Finset.sum_eq_zero fun x _ => by rw [if_neg fun h => hij (h.1.trans h.2.symm), mul_zero],
      zero_mul]

theorem partialTranspose_choi_fillMap (q : Fin 4 → ℂ) :
    partialTranspose (choi (fillMap q)) = choi (fillMap q) := by
  rw [choi_fillMap]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [partialTranspose, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hij : i = j <;> by_cases hkl : k = l
  · subst hij hkl
    rfl
  · simp [hkl, Ne.symm hkl]
  · simp [hij]
  · simp [hij]

theorem fillMap_ppt (q : Fin 4 → ℂ) (hq : ∀ i, 0 ≤ q i) : IsPPT (fillMap q) := by
  have hd : 0 ≤ fun x : Fin 4 × Fin 4 => q x.1 * (if x.2 = 0 then 1 else 0) := fun x => by
    dsimp only
    split_ifs
    · simpa using hq x.1
    · simp
  refine ⟨?_, ?_⟩
  · rw [choi_fillMap]
    exact Matrix.PosSemidef.diagonal hd
  · rw [partialTranspose_choi_fillMap, choi_fillMap]
    exact Matrix.PosSemidef.diagonal hd

theorem trace_fillMap (q : Fin 4 → ℂ) (Y : Mat) :
    (fillMap q Y).trace = (Matrix.diagonal q * Y).trace := by
  rw [fillMap_apply, Matrix.trace_smul, Matrix.trace_single_eq_same, smul_eq_mul, mul_one]

/-- The normalisation, given a spectral decomposition `Φ*(1) = U diag(d) Uᴴ`. -/
theorem normalize_core (Φ : Mat →ₗ[ℂ] Mat) (h : IsPPT Φ) (U : Mat) (hU1 : Uᴴ * U = 1)
    (hU2 : U * Uᴴ = 1) (d : Fin 4 → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hA : traceMat Φ = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ) :
    ∃ (Φ' : Mat →ₗ[ℂ] Mat) (M : Mat), IsPPT Φ' ∧ TracePreserving Φ' ∧ Φ = Φ' ∘ₗ adMap M := by
  set s : Fin 4 → ℂ := fun i => ((√(d i) : ℝ) : ℂ) with hs
  set e : Fin 4 → ℂ := fun i => (((√(d i))⁻¹ : ℝ) : ℂ) with he
  set q : Fin 4 → ℂ := fun i => if d i = 0 then 1 else 0 with hqdef
  have f1 : ∀ i, q i * s i = 0 := by
    intro i
    simp only [hqdef, hs]
    split_ifs with h0
    · simp [h0]
    · simp
  have f2 : ∀ i, e i * s i = 1 - q i := by
    intro i
    simp only [hqdef, hs, he]
    split_ifs with h0
    · simp [h0]
    · have h1 : √(d i) ≠ 0 := Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (hd i) (Ne.symm h0))
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ h1]
      simp
  have f3 : ∀ i, star (e i) * ((d i : ℂ) * e i) = 1 - q i := by
    intro i
    have hd' : (d i : ℂ) = s i * s i := by
      simp only [hs]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
    have hse : star (e i) = e i := by simp [he]
    rw [hse, hd', show e i * (s i * s i * e i) = (e i * s i) * (e i * s i) by ring, f2]
    simp only [hqdef]
    split_ifs <;> simp
  have hq0 : ∀ i, 0 ≤ q i := by
    intro i
    simp only [hqdef]
    split_ifs <;> simp
  have hqstar : star q = q := by
    funext i
    simp only [Pi.star_apply, hqdef]
    split_ifs <;> simp
  have hU1' : ∀ X : Mat, Uᴴ * (U * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  -- the kernel condition of the support lemma
  have hker : ∀ t, q t ≠ 0 → traceMat Φ *ᵥ (fun i => U i t) = 0 := by
    intro t ht
    have h0 : d t = 0 := by
      by_contra h0
      simp [hqdef, h0] at ht
    have hAU : traceMat Φ * U = U * Matrix.diagonal (fun i => (d i : ℂ)) := by
      rw [hA, Matrix.mul_assoc, hU1, Matrix.mul_one]
    funext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    rw [← Matrix.mul_apply, hAU, Matrix.mul_diagonal, h0, Complex.ofReal_zero, mul_zero]
  -- the factorisation
  have hNM : (U * Matrix.diagonal e) * (Matrix.diagonal s * Uᴴ) =
      1 - U * Matrix.diagonal q * Uᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal e), Matrix.diagonal_mul_diagonal,
      show (fun i => e i * s i) = fun i => 1 - q i from funext f2,
      show Matrix.diagonal (fun i => 1 - q i) = 1 - Matrix.diagonal q by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub],
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hU2, Matrix.mul_assoc]
  have hNMh : ((U * Matrix.diagonal e) * (Matrix.diagonal s * Uᴴ))ᴴ =
      (U * Matrix.diagonal e) * (Matrix.diagonal s * Uᴴ) := by
    rw [hNM, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
      hqstar, Matrix.mul_assoc]
  have hqM : Matrix.diagonal q * (Matrix.diagonal s * Uᴴ) = 0 := by
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal,
      show (fun i => q i * s i) = fun _ => 0 from funext f1, Matrix.diagonal_zero, Matrix.zero_mul]
  refine ⟨Φ ∘ₗ adMap (U * Matrix.diagonal e) + fillMap q, Matrix.diagonal s * Uᴴ,
    ppt_add _ _ (ppt_comp_adMap Φ _ h) (fillMap_ppt q hq0), ?_, ?_⟩
  · -- trace preservation
    intro Y
    have hNAN : (U * Matrix.diagonal e)ᴴ * traceMat Φ * (U * Matrix.diagonal e) =
        Matrix.diagonal (fun i => 1 - q i) := by
      rw [hA, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
      simp only [Matrix.mul_assoc, hU1']
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      exact congrArg Matrix.diagonal (funext fun i => f3 i)
    rw [LinearMap.add_apply, Matrix.trace_add, LinearMap.comp_apply, adMap_apply, trace_map,
      trace_fillMap]
    have ht : (traceMat Φ * ((U * Matrix.diagonal e) * Y * (U * Matrix.diagonal e)ᴴ)).trace =
        ((U * Matrix.diagonal e)ᴴ * traceMat Φ * (U * Matrix.diagonal e) * Y).trace := by
      rw [show traceMat Φ * ((U * Matrix.diagonal e) * Y * (U * Matrix.diagonal e)ᴴ) =
          (traceMat Φ * (U * Matrix.diagonal e) * Y) * (U * Matrix.diagonal e)ᴴ by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [ht, hNAN, ← Matrix.trace_add, ← Matrix.add_mul, Matrix.diagonal_add,
      show (fun i => 1 - q i + q i) = fun _ => (1 : ℂ) from funext fun i => by ring,
      Matrix.diagonal_one, Matrix.one_mul]
  · -- the factorisation `Φ = Φ' ∘ Ad M`
    apply LinearMap.ext
    intro X
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, adMap_apply, adMap_apply,
      fillMap_apply]
    set N : Mat := U * Matrix.diagonal e with hN
    set M : Mat := Matrix.diagonal s * Uᴴ with hM
    set Q : Mat := U * Matrix.diagonal q * Uᴴ with hQ
    have h1 : N * (M * X * Mᴴ) * Nᴴ = (N * M) * X * (N * M)ᴴ := by
      rw [Matrix.conjTranspose_mul N M]
      simp only [Matrix.mul_assoc]
    have h2 : Matrix.diagonal q * (M * X * Mᴴ) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hqM, Matrix.zero_mul, Matrix.zero_mul]
    rw [h1, h2, Matrix.trace_zero, zero_smul, add_zero, hNMh, hNM]
    have h3 : (1 - Q) * X * (1 - Q) = X - Q * X - X * Q + Q * X * Q := by noncomm_ring
    have k1 : Φ (Q * X) = 0 := by
      rw [hQ, show U * Matrix.diagonal q * Uᴴ * X = U * Matrix.diagonal q * (Uᴴ * X) by
        simp only [Matrix.mul_assoc]]
      exact map_kernel_left Φ h.1 U q hker _
    have k2 : Φ (X * Q) = 0 := by
      rw [hQ, show X * (U * Matrix.diagonal q * Uᴴ) = X * U * Matrix.diagonal q * Uᴴ by
        simp only [Matrix.mul_assoc]]
      exact map_kernel_right Φ h.1 U q hker _
    have k3 : Φ (Q * X * Q) = 0 := by
      rw [show Q * X * Q = U * Matrix.diagonal q * (Uᴴ * X * Q) by
        rw [hQ]
        simp only [Matrix.mul_assoc]]
      exact map_kernel_left Φ h.1 U q hker _
    rw [h3, map_add, map_sub, map_sub, k1, k2, k3, sub_zero, sub_zero, add_zero]

/-- Every PPT map of `M₄` is a trace-preserving PPT map after a congruence: `Φ = Φ' ∘ Ad M`. -/
theorem normalize (Φ : Mat →ₗ[ℂ] Mat) (h : IsPPT Φ) :
    ∃ (Φ' : Mat →ₗ[ℂ] Mat) (M : Mat), IsPPT Φ' ∧ TracePreserving Φ' ∧ Φ = Φ' ∘ₗ adMap M := by
  have hA := traceMat_posSemidef Φ h.1
  have hH := hA.isHermitian
  refine normalize_core Φ h (hH.eigenvectorUnitary : Mat) ?_ ?_ hH.eigenvalues
    hA.eigenvalues_nonneg ?_
  · rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  · rw [← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self _
  · conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    rfl

end CptpBridgeFour
