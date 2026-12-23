import Mathlib

set_option autoImplicit false

/-!
# Block form of anticommutation, odd Gaussian Hadamard matrices

* `anticomm_signSplit_iff`: a matrix `X` on `ℂ^(m ⊕ m)` anticommutes with the sign split
  `J = fromBlocks 1 0 0 (-1)` iff its two diagonal blocks vanish.
* `anticomm_diag_iff_blocks`: for a unitary `H = [[A, B], [C, D]]`, `J` anticommutes with
  `H J Hᴴ` iff `A Aᴴ = ½ · 1` and `C Cᴴ = ½ · 1`. The diagonal blocks of `H J Hᴴ` are
  `A Aᴴ - B Bᴴ` and `C Cᴴ - D Dᴴ`; unitarity gives `A Aᴴ + B Bᴴ = 1 = C Cᴴ + D Dᴴ`.
* `gaussianToZModTwo`: the ring map `ℤ[i] → ZMod 2`, `a + b i ↦ a + b`.
* `no_odd_gaussian_hadamard`: no `m × m` matrix with Gaussian-unit entries has
  `Q Qᴴ = m · 1` when `m` is odd and `m ≥ 3`: the map to `ZMod 2` sends every unit to `1`, so an
  off-diagonal entry of `Q Qᴴ`, a sum of `m` products of units, maps to `m = 1`, not to `0`.
* `balanced_sign_reindex`: a balanced sign vector on `Fin (2 m)` is the sign split after a
  relabelling `Fin (2 m) ≃ Fin m ⊕ Fin m` (both fibres have `m` points by the balance).
* `balanced_sign_order_two`, `gaussian_hadamard_order_one`: checks that the hypotheses can hold,
  not used in any proof.

Decide sites: none; this module has no decide.
-/

namespace MubTenMaximum

open Matrix

/-- A matrix on `ℂ^(m ⊕ m)` anticommutes with the sign split `fromBlocks 1 0 0 (-1)` iff its two
diagonal blocks vanish. -/
theorem anticomm_signSplit_iff {m : ℕ} (X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ) :
    fromBlocks 1 0 0 (-1) * X = -(X * fromBlocks 1 0 0 (-1)) ↔
      X.toBlocks₁₁ = 0 ∧ X.toBlocks₂₂ = 0 := by
  obtain ⟨P, Q, R, S, rfl⟩ : ∃ P Q R S, X = fromBlocks P Q R S :=
    ⟨_, _, _, _, (fromBlocks_toBlocks X).symm⟩
  simp only [fromBlocks_multiply, fromBlocks_neg, fromBlocks_inj, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₂₂, one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add, neg_mul,
    mul_neg, neg_neg, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination (norm := module) (2⁻¹ : ℂ) • h1
    · linear_combination (norm := module) (-(2⁻¹ : ℂ)) • h2
  · rintro ⟨rfl, rfl⟩
    simp

/-- A unitary `H` gives an involution `H J Hᴴ` anticommuting
with the sign split `J` iff its left blocks are `(1/√2)`-coisometries. -/
theorem anticomm_diag_iff_blocks {m : ℕ} (H : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ)
    (hH : H ∈ Matrix.unitaryGroup (Fin m ⊕ Fin m) ℂ) :
    let J : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ := Matrix.fromBlocks 1 0 0 (-1)
    J * (H * J * Hᴴ) = -((H * J * Hᴴ) * J) ↔
      H.toBlocks₁₁ * H.toBlocks₁₁ᴴ = (2⁻¹ : ℂ) • 1 ∧
        H.toBlocks₂₁ * H.toBlocks₂₁ᴴ = (2⁻¹ : ℂ) • 1 := by
  intro J
  have hU : H * Hᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hH
  rw [anticomm_signSplit_iff]
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, H = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks H).symm⟩
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, ← fromBlocks_one, fromBlocks_inj] at hU
  obtain ⟨h11, -, -, h22⟩ := hU
  simp only [J, fromBlocks_conjTranspose, fromBlocks_multiply, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, mul_one, mul_zero, add_zero, zero_add, mul_neg,
    neg_mul]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination (norm := module) (2⁻¹ : ℂ) • h1 + (2⁻¹ : ℂ) • h11
    · linear_combination (norm := module) (2⁻¹ : ℂ) • h2 + (2⁻¹ : ℂ) • h22
  · rintro ⟨h1, h2⟩
    constructor
    · linear_combination (norm := module) (2 : ℂ) • h1 - h11
    · linear_combination (norm := module) (2 : ℂ) • h2 - h22

/-- The ring map `ℤ[i] → ZMod 2`, `a + b i ↦ a + b` (`1 * 1 = -1` in `ZMod 2`). -/
def gaussianToZModTwo : GaussianInt →+* ZMod 2 :=
  Zsqrtd.lift ⟨1, by rw [mul_one, Int.cast_neg, Int.cast_one]; rfl⟩

/-- In `ZMod 2` a unit is `1` (from `x * x = x`, Fermat's little theorem). -/
theorem zmodTwo_eq_one_of_isUnit {x : ZMod 2} (hx : IsUnit x) : x = 1 := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have hxx : x * x = x := by rw [← pow_two]; exact ZMod.pow_card x
  calc x = x * (x * y) := by rw [hy, mul_one]
    _ = x * x * y := by rw [mul_assoc]
    _ = 1 := by rw [hxx, hy]

/-- No complex Hadamard matrix of odd order `m ≥ 3` with
Gaussian-unit entries. -/
theorem no_odd_gaussian_hadamard {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m)
    (Q : Matrix (Fin m) (Fin m) GaussianInt) (hunit : ∀ a b, IsUnit (Q a b))
    (hQ : Q * Qᴴ = (m : GaussianInt) • 1) : False := by
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp
  have hentry := congrFun (congrFun hQ ⟨0, by omega⟩) ⟨1, by omega⟩
  rw [Matrix.smul_apply, one_apply_ne h01, smul_zero, mul_apply] at hentry
  have hφ := congrArg gaussianToZModTwo hentry
  rw [map_sum, map_zero] at hφ
  have hterm : ∀ k : Fin m,
      gaussianToZModTwo (Q ⟨0, by omega⟩ k * Qᴴ k ⟨1, by omega⟩) = 1 := by
    intro k
    rw [conjTranspose_apply, map_mul,
      zmodTwo_eq_one_of_isUnit ((hunit _ k).map gaussianToZModTwo),
      zmodTwo_eq_one_of_isUnit (((hunit _ k).star).map gaussianToZModTwo), mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hφ
  rw [ZMod.natCast_eq_zero_iff_even] at hφ
  exact (Nat.not_even_iff_odd.mpr hm) hφ

/-- A balanced sign vector on `Fin (2 m)`
is the sign split `fromBlocks 1 0 0 (-1)` after a relabelling of `Fin (2 m)` by `Fin m ⊕ Fin m`. -/
theorem balanced_sign_reindex {m : ℕ} (e : Fin (2 * m) → ℂ) (he : ∀ a, e a = 1 ∨ e a = -1)
    (hsum : ∑ a, e a = 0) :
    ∃ σ : Fin (2 * m) ≃ Fin m ⊕ Fin m,
      diagonal e = reindex σ.symm σ.symm (fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 0 (-1)) := by
  classical
  let p : Fin (2 * m) → Prop := fun a => e a = 1
  have hcard : Fintype.card {a // p a} + Fintype.card {a // ¬ p a} = 2 * m := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl p), Fintype.card_fin]
  have hif : ∀ a, e a = if p a then 1 else -1 := by
    intro a
    by_cases h : p a
    · rw [if_pos h]; exact h
    · rw [if_neg h]; exact (he a).resolve_left h
  have hsplit : (Fintype.card {a // p a} : ℂ) = Fintype.card {a // ¬ p a} := by
    rw [Finset.sum_congr rfl (fun a _ => hif a), Finset.sum_ite, Finset.sum_const,
      Finset.sum_const] at hsum
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [nsmul_eq_mul, mul_one, mul_neg] at hsum
    linear_combination hsum
  have hk : Fintype.card {a // p a} = m := by
    have := Nat.cast_injective hsplit
    omega
  have hl : Fintype.card {a // ¬ p a} = m := by omega
  let σ : Fin (2 * m) ≃ Fin m ⊕ Fin m :=
    (Equiv.sumCompl p).symm.trans
      (Equiv.sumCongr (Fintype.equivFinOfCardEq hk) (Fintype.equivFinOfCardEq hl))
  refine ⟨σ, ?_⟩
  ext a b
  simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, diagonal_apply]
  by_cases ha : p a <;> by_cases hb : p b
  · simp only [σ, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos ha,
      Equiv.sumCompl_symm_apply_of_pos hb, Equiv.sumCongr_apply, Sum.map_inl, fromBlocks_apply₁₁,
      one_apply, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
    split_ifs with h
    · exact ha
    · rfl
  · have hab : a ≠ b := by rintro rfl; exact hb ha
    simp [σ, hab, Equiv.sumCompl_symm_apply_of_pos ha, Equiv.sumCompl_symm_apply_of_neg hb]
  · have hab : a ≠ b := by rintro rfl; exact ha hb
    simp [σ, hab, Equiv.sumCompl_symm_apply_of_neg ha, Equiv.sumCompl_symm_apply_of_pos hb]
  · by_cases hab : a = b
    · subst hab
      simpa [σ, Equiv.sumCompl_symm_apply_of_neg ha] using (he a).resolve_left ha
    · simp [σ, hab, Equiv.sumCompl_symm_apply_of_neg ha, Equiv.sumCompl_symm_apply_of_neg hb]

/-- A check, not used in any proof: the hypotheses of
`balanced_sign_reindex` are satisfiable, at `m = 1` by `e = ![1, -1]`. -/
theorem balanced_sign_order_two :
    ∃ e : Fin (2 * 1) → ℂ, (∀ a, e a = 1 ∨ e a = -1) ∧ ∑ a, e a = 0 :=
  ⟨![1, -1], Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩, by
    simp [Fin.sum_univ_two]⟩

/-- A check, not used in any proof: at `m = 1` the `1 × 1` matrix `[1]` has a Gaussian-unit entry
and `Q Qᴴ = 1 · 1`, so the hypothesis `3 ≤ m` of `no_odd_gaussian_hadamard` cannot be dropped. -/
theorem gaussian_hadamard_order_one :
    ∃ Q : Matrix (Fin 1) (Fin 1) GaussianInt,
      (∀ a b, IsUnit (Q a b)) ∧ Q * Qᴴ = ((1 : ℕ) : GaussianInt) • 1 :=
  ⟨1, fun a b => by rw [Subsingleton.elim a b, one_apply_eq]; exact isUnit_one, by simp⟩

end MubTenMaximum
