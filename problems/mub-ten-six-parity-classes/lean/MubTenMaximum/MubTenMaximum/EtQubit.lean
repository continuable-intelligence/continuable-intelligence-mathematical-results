import MubTenMaximum.Statement

set_option autoImplicit false

/-!
# A flat pair in a two-dimensional invariant block

For a unitary `M` and two orthogonal vectors `u, u'` of equal norm whose span
is `M`-invariant, `M u = a u + c u'`, `M u' = b u + d u'`, the block `[[a, b], [c, d]]` is a
`2 x 2` unitary, and the equator `{u + w u' : |w| = 1}` meets its preimage in an antipodal pair
(two great circles of the Bloch sphere meet): with `γ = conj a b - conj c d`,
`w = i conj γ / |γ|` (`w = 1` if `γ = 0`) gives `|a ± b w| = |c ± d w| = 1`.

* `qubit_equator`: the scalar law.
* `unitary_dot`: a unitary preserves `star x ⬝ᵥ y`.
* `flat_pair_of_block`: the vector law (used for `et_exists`, a basis of `ℂ^10` flat to `1` and to
  `turynTen`).
* `qubit_equator_hyps_witness`, `flat_pair_of_block_hyps_witness`: the hypotheses are satisfiable
  (checks, not used in any proof).

Decide sites: none.
-/

namespace MubTenMaximum

open Matrix Complex ComplexConjugate

theorem normSq_add_mul_unit (a b w : ℂ) (hw : normSq w = 1) :
    normSq (a + b * w) = normSq a + normSq b + 2 * (conj a * b * w).re := by
  rw [normSq_add, normSq_mul, hw, mul_one, ← conj_re (a * conj (b * w))]
  simp only [map_mul, conj_conj]
  ring_nf

/-- Law Q, scalar form: the equator and its preimage under a `2 x 2` unitary meet in an antipodal
pair. -/
theorem qubit_equator {a b c d : ℂ} (hac : normSq a + normSq c = 1)
    (hbd : normSq b + normSq d = 1) (hab : conj a * b + conj c * d = 0) :
    ∃ w : ℂ, normSq w = 1 ∧ ∀ σ : ℂ, (σ = 1 ∨ σ = -1) →
      normSq (a + b * (σ * w)) = 1 ∧ normSq (c + d * (σ * w)) = 1 := by
  have hprod : normSq a * normSq b = normSq c * normSq d := by
    have h := congrArg normSq (eq_neg_of_add_eq_zero_left hab)
    simpa only [normSq_mul, normSq_conj, normSq_neg] using h
  have hsum : normSq a + normSq b = 1 := by
    linear_combination hprod + normSq d * hac + (1 - normSq a) * hbd
  set γ := conj a * b - conj c * d with hγ
  have key : ∀ w : ℂ, normSq w = 1 → (γ * w).re = 0 →
      normSq (a + b * w) = 1 ∧ normSq (c + d * w) = 1 := by
    intro w hw hre
    have h1 := normSq_add_mul_unit a b w hw
    have h2 := normSq_add_mul_unit c d w hw
    have hs : (conj a * b * w).re + (conj c * d * w).re = 0 := by
      rw [← add_re, ← add_mul, hab, zero_mul, zero_re]
    have hd : (conj a * b * w).re - (conj c * d * w).re = 0 := by
      rw [← sub_re, ← sub_mul]
      exact hre
    constructor <;> linarith
  have hσ1 : ∀ σ : ℂ, (σ = 1 ∨ σ = -1) → normSq σ = 1 := by
    rintro σ (rfl | rfl) <;> simp
  by_cases h0 : γ = 0
  · refine ⟨1, map_one normSq, fun σ hσ => key _ ?_ ?_⟩
    · rw [mul_one]
      exact hσ1 σ hσ
    · rw [h0, zero_mul, zero_re]
  · have hr : ‖γ‖ ≠ 0 := norm_ne_zero_iff.2 h0
    have hw : normSq (I * conj γ * ((‖γ‖⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [normSq_mul, normSq_mul, normSq_I, normSq_conj, normSq_ofReal, ← Complex.sq_norm]
      field_simp
    refine ⟨_, hw, fun σ hσ => key _ ?_ ?_⟩
    · rw [normSq_mul, hσ1 σ hσ, hw, one_mul]
    · have h : γ * (σ * (I * conj γ * ((‖γ‖⁻¹ : ℝ) : ℂ))) =
          σ * I * ((normSq γ * ‖γ‖⁻¹ : ℝ) : ℂ) := by
        push_cast
        rw [← mul_conj]
        ring
      rcases hσ with rfl | rfl <;> rw [h] <;> simp

/-- A unitary preserves `star x ⬝ᵥ y`. -/
theorem unitary_dot {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : M ∈ unitaryGroup (Fin n) ℂ)
    (x y : Fin n → ℂ) : star (M *ᵥ x) ⬝ᵥ (M *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    (mem_unitaryGroup_iff').1 hM, one_mulVec]

/-- Law Q, vector form: in a two-dimensional `M`-invariant block spanned by orthogonal vectors of
equal norm, the antipodal pair `u ± w u'` is mapped to `α u + β u'` with `|α| = |β| = 1`. -/
theorem flat_pair_of_block {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M ∈ unitaryGroup (Fin n) ℂ) {u u' : Fin n → ℂ} {N : ℂ} (hN : N ≠ 0)
    (huu : star u ⬝ᵥ u = N) (hvv : star u' ⬝ᵥ u' = N) (huv : star u ⬝ᵥ u' = 0) {a b c d : ℂ}
    (hMu : M *ᵥ u = a • u + c • u') (hMv : M *ᵥ u' = b • u + d • u') :
    ∃ w : ℂ, normSq w = 1 ∧ ∀ σ : ℂ, (σ = 1 ∨ σ = -1) →
      M *ᵥ (u + (σ * w) • u') = (a + b * (σ * w)) • u + (c + d * (σ * w)) • u' ∧
      normSq (a + b * (σ * w)) = 1 ∧ normSq (c + d * (σ * w)) = 1 := by
  have hvu : star u' ⬝ᵥ u = 0 := by
    rw [star_dotProduct, huv, star_zero]
  have e1 := unitary_dot hM u u
  have e2 := unitary_dot hM u' u'
  have e3 := unitary_dot hM u u'
  rw [hMu] at e1 e3
  rw [hMv] at e2 e3
  simp only [Complex.star_def, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, Complex.star_def, huu, hvv, huv, hvu, mul_zero, add_zero,
    zero_add] at e1 e2 e3
  have hac : normSq a + normSq c = 1 := by
    have : ((normSq a + normSq c : ℝ) : ℂ) * N = 1 * N := by
      push_cast
      rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
      linear_combination e1
    exact_mod_cast mul_right_cancel₀ hN this
  have hbd : normSq b + normSq d = 1 := by
    have : ((normSq b + normSq d : ℝ) : ℂ) * N = 1 * N := by
      push_cast
      rw [normSq_eq_conj_mul_self, normSq_eq_conj_mul_self]
      linear_combination e2
    exact_mod_cast mul_right_cancel₀ hN this
  have hab : conj a * b + conj c * d = 0 := by
    have : (conj a * b + conj c * d) * N = 0 * N := by
      linear_combination e3
    exact mul_right_cancel₀ hN this
  obtain ⟨w, hw, hq⟩ := qubit_equator hac hbd hab
  refine ⟨w, hw, fun σ hσ => ⟨?_, hq σ hσ⟩⟩
  rw [mulVec_add, mulVec_smul, hMu, hMv]
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A check, not used in any proof: the hypotheses of
`qubit_equator` are satisfiable (the identity block). -/
theorem qubit_equator_hyps_witness : ∃ a b c d : ℂ, normSq a + normSq c = 1 ∧
    normSq b + normSq d = 1 ∧ conj a * b + conj c * d = 0 :=
  ⟨1, 0, 0, 1, by simp, by simp, by simp⟩

/-- A check, not used in any proof: the hypotheses of
`flat_pair_of_block` are satisfiable (`M = 1` on `ℂ^2`, the standard basis). -/
theorem flat_pair_of_block_hyps_witness :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℂ) (u u' : Fin 2 → ℂ) (N a b c d : ℂ),
      M ∈ unitaryGroup (Fin 2) ℂ ∧ N ≠ 0 ∧ star u ⬝ᵥ u = N ∧
      star u' ⬝ᵥ u' = N ∧ star u ⬝ᵥ u' = 0 ∧ M *ᵥ u = a • u + c • u' ∧
      M *ᵥ u' = b • u + d • u' := by
  refine ⟨1, Pi.single 0 1, Pi.single 1 1, 1, 1, 0, 0, 1, Submonoid.one_mem _, one_ne_zero,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
  · simp [dotProduct, Fin.sum_univ_two]
  · rw [one_mulVec]
    ext j
    fin_cases j <;> simp
  · rw [one_mulVec]
    ext j
    fin_cases j <;> simp

end MubTenMaximum
