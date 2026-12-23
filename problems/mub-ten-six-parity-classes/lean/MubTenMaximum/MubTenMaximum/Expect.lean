import MubTenMaximum.Central

set_option autoImplicit false

/-!
# Zero expectation of a sign involution on an unbiased vector

Every vector `u` of a basis `H` unbiased to `B` has `⟨u| B diag(ε) Bᴴ |u⟩ = (1/d) Σ ε_a = 0` when
`Σ ε_a = 0`.

* `unbiased_expect_zero`: the diagonal of `Hᴴ (signInv B e) H` vanishes for every `B`, `H` with
  `Unbiased B H` and every `e` with `Σ e = 0` (unitarity and `±1` entries are not used).
* `unbiased_expect_zero_hyps_witness`: a check, not used in any proof: the hypotheses hold at
  `d = 2` for `B = 1`, `H = fourier 2`, `e = (1, -1)`.

Decide sites: none.
-/

namespace MubTenMaximum

open Matrix

/-- On a basis `H` unbiased to `B`, the involution `B diag(e) Bᴴ` of a
sign vector with zero sum has zero expectation on every basis vector of `H`. -/
theorem unbiased_expect_zero {d : ℕ} {B H : Matrix (Fin d) (Fin d) ℂ} (hu : Unbiased B H)
    {e : Fin d → ℂ} (he : ∑ a, e a = 0) (j : Fin d) : (Hᴴ * signInv B e * H) j j = 0 := by
  have hK : Hᴴ * signInv B e * H = (Bᴴ * H)ᴴ * diagonal e * (Bᴴ * H) := by
    rw [signInv, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hK, mul_apply]
  have hterm : ∀ a, ((Bᴴ * H)ᴴ * diagonal e) j a * (Bᴴ * H) a j = e a * ((d : ℝ)⁻¹ : ℂ) := by
    intro a
    rw [mul_diagonal, conjTranspose_apply, mul_comm (star _) (e a), mul_assoc, Complex.star_def,
      Complex.conj_mul', ← Complex.ofReal_pow, hu a j, Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_mul, he, zero_mul]

/-- A check, not used in any proof: the hypotheses of
`unbiased_expect_zero` hold at `d = 2`. -/
theorem unbiased_expect_zero_hyps_witness :
    Unbiased (1 : Matrix (Fin 2) (Fin 2) ℂ) (fourier 2) ∧ ∑ a, (![1, -1] : Fin 2 → ℂ) a = 0 :=
  ⟨unbiased_one_fourier 2, by simp [Fin.sum_univ_two]⟩

end MubTenMaximum
