import MubTenMaximum.Blocks
import MubTenMaximum.Central

set_option autoImplicit false

/-!
# One unbiased pair read as four complex Hadamard blocks

This module proves the formula from mathlib and from the `Blocks` and `Central` modules.

* `IsComplexHadamard`: an `m × m` matrix with unimodular entries and `K Kᴴ = m · 1`.
* `pairK`: `√(2m) · H` read along two splits `σ₀` (rows) and `σ₁` (columns) of `Fin (2 m)`.
* `blocks_rows_of_unitary`: for a unitary `[[A, B], [C, D]]`, `A Aᴴ + B Bᴴ = 1 = C Cᴴ + D Dᴴ`.
* `scaled_gram_iff`: `(√(2m) X)(√(2m) X)ᴴ = m · 1` iff `X Xᴴ = ½ · 1`, for `m > 0`.
* `pair_blocks`: for `H` unitary of order `2 m`, unbiased to the standard basis, and balanced
  sign vectors `e₀`, `e₁`, there are the splits `σ₀`, `σ₁` of `balanced_sign_reindex`
  (`diagonal e_x` is the sign split after `σ_x`), and `diagonal e₀` anticommutes with
  `H diag(e₁) Hᴴ` iff the four `m × m` blocks of `√(2m) H`, read along `σ₀` and `σ₁`, are complex
  Hadamard of order `m`. Reindexing by `σ₀` carries the relation to `anticomm_diag_iff_blocks` for
  `H' = reindex σ₀ σ₁ H`; unbiasedness makes every entry of `√(2m) H` unimodular; unitarity gives
  the two right blocks from the two left ones.
* `pair_blocks_hyps_witness`: a check, not used in any proof: the hypotheses of `pair_blocks`
  hold at `m = 1` (`H` the Fourier matrix of order 2, `e₀ = e₁ = ![1, -1]`).

Decide sites: none; this module has no decide.
-/

namespace MubTenMaximum

open Matrix

/-- A complex Hadamard matrix of order `m`: unimodular entries and `K Kᴴ = m · 1`. -/
def IsComplexHadamard {m : ℕ} (K : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (∀ a b, ‖K a b‖ = 1) ∧ K * Kᴴ = (m : ℂ) • 1

/-- `√(2m) · H` read along the splits `σ₀` (rows) and `σ₁` (columns). -/
noncomputable def pairK {m : ℕ} (σ₀ σ₁ : Fin (2 * m) ≃ Fin m ⊕ Fin m)
    (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
  ((Real.sqrt ((2 * m : ℕ) : ℝ) : ℝ) : ℂ) • reindex σ₀ σ₁ H

/-- The block rows of a unitary matrix: `A Aᴴ + B Bᴴ = 1` and `C Cᴴ + D Dᴴ = 1`. -/
theorem blocks_rows_of_unitary {m : ℕ} (H : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)
    (hH : H ∈ unitaryGroup (Fin m ⊕ Fin m) ℂ) :
    H.toBlocks₁₁ * H.toBlocks₁₁ᴴ + H.toBlocks₁₂ * H.toBlocks₁₂ᴴ = 1 ∧
      H.toBlocks₂₁ * H.toBlocks₂₁ᴴ + H.toBlocks₂₂ * H.toBlocks₂₂ᴴ = 1 := by
  have hU : H * Hᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hH
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, H = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks H).symm⟩
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hU
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
    toBlocks_fromBlocks₂₂]
  exact ⟨hU.1, hU.2.2.2⟩

/-- Scaling by `√(2m)`: `(√(2m) X)(√(2m) X)ᴴ = m · 1` iff `X Xᴴ = ½ · 1`. -/
theorem scaled_gram_iff {m : ℕ} (hm : 0 < m) (X : Matrix (Fin m) (Fin m) ℂ) :
    ((Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ) • X) * ((Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ) • X)ᴴ =
        (m : ℂ) • 1 ↔ X * Xᴴ = (2⁻¹ : ℂ) • 1 := by
  have hr : (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ) * (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ) =
      2 * (m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast
    ring
  have hs : star (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ) = (Real.sqrt ((2 * m : ℕ) : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h2m : (2 * (m : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hm0
  rw [conjTranspose_smul, hs, smul_mul_smul_comm, hr]
  constructor
  · intro h
    calc X * Xᴴ = (2 * (m : ℂ))⁻¹ • ((2 * (m : ℂ)) • (X * Xᴴ)) := by
          rw [smul_smul, inv_mul_cancel₀ h2m, one_smul]
      _ = (2⁻¹ : ℂ) • 1 := by
          rw [h, smul_smul]
          congr 1
          field_simp
  · intro h
    rw [h, smul_smul]
    congr 1
    field_simp

/-- One unbiased pair read along two balanced splits. -/
theorem pair_blocks {m : ℕ} (H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hH : H ∈ unitaryGroup (Fin (2 * m)) ℂ) (hu : Unbiased 1 H) (e₀ e₁ : Fin (2 * m) → ℂ)
    (h₀ : BalancedSigns e₀) (h₁ : BalancedSigns e₁) :
    ∃ σ₀ σ₁ : Fin (2 * m) ≃ Fin m ⊕ Fin m,
      diagonal e₀ = reindex σ₀.symm σ₀.symm (fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 (-1)) ∧
      diagonal e₁ = reindex σ₁.symm σ₁.symm (fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 (-1)) ∧
      (diagonal e₀ * (H * diagonal e₁ * Hᴴ) = -(H * diagonal e₁ * Hᴴ * diagonal e₀) ↔
        IsComplexHadamard (pairK σ₀ σ₁ H).toBlocks₁₁ ∧
          IsComplexHadamard (pairK σ₀ σ₁ H).toBlocks₁₂ ∧
          IsComplexHadamard (pairK σ₀ σ₁ H).toBlocks₂₁ ∧
          IsComplexHadamard (pairK σ₀ σ₁ H).toBlocks₂₂) := by
  classical
  obtain ⟨σ₀, hσ₀⟩ := balanced_sign_reindex e₀ h₀.1 h₀.2
  obtain ⟨σ₁, hσ₁⟩ := balanced_sign_reindex e₁ h₁.1 h₁.2
  refine ⟨σ₀, σ₁, hσ₀, hσ₁, ?_⟩
  set J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := fromBlocks 1 0 0 (-1) with hJ
  set H' : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := reindex σ₀ σ₁ H with hH'
  have hU : H * Hᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hH
  have hU' : H' ∈ unitaryGroup (Fin m ⊕ Fin m) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hH', reindex_apply, conjTranspose_submatrix,
      submatrix_mul_equiv, hU, submatrix_one_equiv]
  have hJ0 : reindex σ₀ σ₀ (diagonal e₀) = J := by rw [hσ₀]; simp
  have hJ1 : reindex σ₁ σ₁ (diagonal e₁) = J := by rw [hσ₁]; simp
  have hX : reindex σ₀ σ₀ (H * diagonal e₁ * Hᴴ) = H' * J * H'ᴴ := by
    rw [← hJ1, hH']
    simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  have key : diagonal e₀ * (H * diagonal e₁ * Hᴴ) = -(H * diagonal e₁ * Hᴴ * diagonal e₀) ↔
      J * (H' * J * H'ᴴ) = -(H' * J * H'ᴴ * J) := by
    rw [← (reindexAlgEquiv ℂ ℂ σ₀).injective.eq_iff, map_neg,
      map_mul (reindexAlgEquiv ℂ ℂ σ₀) (diagonal e₀) (H * diagonal e₁ * Hᴴ),
      map_mul (reindexAlgEquiv ℂ ℂ σ₀) (H * diagonal e₁ * Hᴴ) (diagonal e₀)]
    simp only [coe_reindexAlgEquiv, hJ0, hX]
  refine key.trans ((anticomm_diag_iff_blocks H' hU').trans ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have had : ∀ K : Matrix (Fin 0) (Fin 0) ℂ, IsComplexHadamard K :=
      fun K => ⟨fun a => a.elim0, by ext a; exact a.elim0⟩
    exact iff_of_true ⟨by ext a; exact a.elim0, by ext a; exact a.elim0⟩
      ⟨had _, had _, had _, had _⟩
  have hpos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hent : ∀ i j, ‖pairK σ₀ σ₁ H i j‖ = 1 := by
    intro i j
    have h := hu (σ₀.symm i) (σ₁.symm j)
    rw [conjTranspose_one, one_mul] at h
    rw [pairK, Matrix.smul_apply, reindex_apply, submatrix_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      ← pow_left_inj₀ (by positivity) zero_le_one two_ne_zero, mul_pow, Real.sq_sqrt hpos.le, h,
      one_pow]
    exact mul_inv_cancel₀ hpos.ne'
  have sg := scaled_gram_iff hm
  obtain ⟨r1, r2⟩ := blocks_rows_of_unitary H' hU'
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : H'.toBlocks₁₂ * H'.toBlocks₁₂ᴴ = (2⁻¹ : ℂ) • 1 := by
      linear_combination (norm := module) r1 - h1
    have h4 : H'.toBlocks₂₂ * H'.toBlocks₂₂ᴴ = (2⁻¹ : ℂ) • 1 := by
      linear_combination (norm := module) r2 - h2
    exact ⟨⟨fun a b => hent _ _, (sg _).2 h1⟩, ⟨fun a b => hent _ _, (sg _).2 h3⟩,
      ⟨fun a b => hent _ _, (sg _).2 h2⟩, ⟨fun a b => hent _ _, (sg _).2 h4⟩⟩
  · rintro ⟨⟨-, k1⟩, -, ⟨-, k3⟩, -⟩
    exact ⟨(sg _).1 k1, (sg _).1 k3⟩

/-- A check, not used in any proof: the hypotheses of `pair_blocks`
hold at `m = 1`: the Fourier matrix of order 2 and `e₀ = e₁ = ![1, -1]`. -/
theorem pair_blocks_hyps_witness :
    ∃ (H : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) (e : Fin (2 * 1) → ℂ),
      H ∈ unitaryGroup (Fin (2 * 1)) ℂ ∧ Unbiased 1 H ∧ BalancedSigns e := by
  obtain ⟨e, he, hs⟩ := balanced_sign_order_two
  exact ⟨fourier (2 * 1), e, fourier_mem_unitaryGroup (by norm_num), unbiased_one_fourier _, he, hs⟩

end MubTenMaximum
