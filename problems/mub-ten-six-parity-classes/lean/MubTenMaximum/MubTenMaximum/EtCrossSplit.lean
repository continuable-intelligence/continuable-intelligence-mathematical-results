import MubTenMaximum.EtStarSplit

set_option autoImplicit false

/-!
# The cross-split law

For an integer conference matrix `C` of order `n`, `a² = n - 1`, `a ≠ 0`, with the
eigenprojectors `P = eigP C a`, `Q = eigQ C a` of `EtBalance`, and any `H₂`, `H₃`:

* `cross_split`: `H₂ᴴ H₃ = A + B` with `A = (P H₂)ᴴ (P H₃)`, `B = (Q H₂)ᴴ (Q H₃)`;
* `cross_gram_P`: `A Aᴴ = H₂ᴴ P H₂` when `H₃ H₃ᴴ = 1`;
* `cross_gram_Q`: `B Bᴴ = H₂ᴴ Q H₂ = 1 - H₂ᴴ P H₂` when also `H₂ᴴ H₂ = 1`.

The hypotheses hold together at `(paley9, 3, turynTen, turynTen)` (`cross_hyps_witness`, a check,
not used in any proof).

Decide sites: none.
-/

namespace MubTenMaximum

open Matrix

theorem eigQ_idem {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) (ha0 : a ≠ 0) : eigQ C a * eigQ C a = eigQ C a := by
  have hQ : eigQ C a = 1 - eigP C a := eq_sub_of_add_eq' (eigP_add_eigQ C ha0)
  calc eigQ C a * eigQ C a = (1 - eigP C a) * eigQ C a := by rw [← hQ]
    _ = eigQ C a := by rw [sub_mul, Matrix.one_mul, eigP_mul_eigQ hC ha, sub_zero]

/-- The cross-split law: `H₂ᴴ H₃ = (P H₂)ᴴ (P H₃) + (Q H₂)ᴴ (Q H₃)`. -/
theorem cross_split {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) (ha0 : a ≠ 0) (H₂ H₃ : Matrix (Fin n) (Fin n) ℂ) :
    H₂ᴴ * H₃ = (eigP C a * H₂)ᴴ * (eigP C a * H₃) + (eigQ C a * H₂)ᴴ * (eigQ C a * H₃) := by
  rw [conjTranspose_mul, conjTranspose_mul, eigP_conjTranspose hC, eigQ_conjTranspose hC,
    Matrix.mul_assoc, ← Matrix.mul_assoc (eigP C a), eigP_idem hC ha ha0, Matrix.mul_assoc,
    ← Matrix.mul_assoc (eigQ C a), eigQ_idem hC ha ha0, ← Matrix.mul_add, ← Matrix.add_mul,
    eigP_add_eigQ C ha0, Matrix.one_mul]

/-- `A Aᴴ = H₂ᴴ P H₂` for `A = (P H₂)ᴴ (P H₃)`, `H₃ H₃ᴴ = 1`. -/
theorem cross_gram_P {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) (ha0 : a ≠ 0) (H₂ : Matrix (Fin n) (Fin n) ℂ)
    {H₃ : Matrix (Fin n) (Fin n) ℂ} (h₃ : H₃ * H₃ᴴ = 1) :
    ((eigP C a * H₂)ᴴ * (eigP C a * H₃)) * ((eigP C a * H₂)ᴴ * (eigP C a * H₃))ᴴ =
      H₂ᴴ * eigP C a * H₂ := by
  have e : ((eigP C a * H₂)ᴴ * (eigP C a * H₃)) * ((eigP C a * H₂)ᴴ * (eigP C a * H₃))ᴴ =
      H₂ᴴ * ((eigP C a * eigP C a) * (H₃ * H₃ᴴ) * (eigP C a * eigP C a)) * H₂ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, eigP_conjTranspose hC,
      Matrix.mul_assoc]
  rw [e, eigP_idem hC ha ha0, h₃, Matrix.mul_one, eigP_idem hC ha ha0]

/-- `B Bᴴ = H₂ᴴ Q H₂ = 1 - H₂ᴴ P H₂` for `B = (Q H₂)ᴴ (Q H₃)` and
`H₂ᴴ H₂ = H₃ H₃ᴴ = 1`. -/
theorem cross_gram_Q {n : ℕ} {C : Matrix (Fin n) (Fin n) ℤ} (hC : IsConference C)
    {a : ℝ} (ha : a ^ 2 = (n : ℝ) - 1) (ha0 : a ≠ 0) {H₂ H₃ : Matrix (Fin n) (Fin n) ℂ}
    (h₂ : H₂ᴴ * H₂ = 1) (h₃ : H₃ * H₃ᴴ = 1) :
    ((eigQ C a * H₂)ᴴ * (eigQ C a * H₃)) * ((eigQ C a * H₂)ᴴ * (eigQ C a * H₃))ᴴ =
      1 - H₂ᴴ * eigP C a * H₂ := by
  have hQ : eigQ C a = 1 - eigP C a := eq_sub_of_add_eq' (eigP_add_eigQ C ha0)
  have e : ((eigQ C a * H₂)ᴴ * (eigQ C a * H₃)) * ((eigQ C a * H₂)ᴴ * (eigQ C a * H₃))ᴴ =
      H₂ᴴ * ((eigQ C a * eigQ C a) * (H₃ * H₃ᴴ) * (eigQ C a * eigQ C a)) * H₂ := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, eigQ_conjTranspose hC,
      Matrix.mul_assoc]
  rw [e, eigQ_idem hC ha ha0, h₃, Matrix.mul_one, eigQ_idem hC ha ha0, hQ, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, h₂]

/-- A check, not used in any proof: the hypotheses of the three laws
hold together at `paley9`, `a = 3`, `H₂ = H₃ = turynTen`. -/
theorem cross_hyps_witness : IsConference paley9 ∧ (3 : ℝ) ^ 2 = ((2 * 5 : ℕ) : ℝ) - 1 ∧
    (3 : ℝ) ≠ 0 ∧ turynTen * turynTenᴴ = 1 ∧ turynTenᴴ * turynTen = 1 := by
  refine ⟨paley9_isConference, by norm_num, by norm_num, ?_, ?_⟩
  · rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff).1 turynTen_mem_unitaryGroup
  · rw [← star_eq_conjTranspose]
    exact (mem_unitaryGroup_iff').1 turynTen_mem_unitaryGroup

end MubTenMaximum
