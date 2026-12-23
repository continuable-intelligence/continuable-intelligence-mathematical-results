import BorderedHornSix.Symmetry

/-!
# `K_n^{(r)}` is a convex cone, and nonnegative matrices lie in `K_n^{(1)}`

`biquadratic_add`, `biquadratic_smul`, `parrilo_add`, `parrilo_smul` are copied verbatim from the
package `circulant-copositive-six-parrilo` (`Main.lean`, section `(Cv)`), with the namespace
changed. `nonneg_mem_parrilo_one` is ours: an entrywise nonnegative symmetric matrix `N` has
`∑ Nᵢⱼ xᵢ² xⱼ² = ∑ Nᵢⱼ (xᵢ xⱼ)²`, a sum of squares, and so does its product with `∑ xᵢ²`.
-/

set_option autoImplicit false

namespace BorderedHornSix

open MvPolynomial Matrix

theorem biquadratic_add {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) :
    biquadratic (M + N) = biquadratic M + biquadratic N := by
  simp only [biquadratic, Matrix.add_apply, C_add, add_mul, Finset.sum_add_distrib]

theorem biquadratic_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    biquadratic (c • M) = C c * biquadratic M := by
  simp only [biquadratic, Matrix.smul_apply, smul_eq_mul, C_mul, Finset.mul_sum, mul_assoc]

theorem parrilo_add {n r : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ} (hM : M ∈ parrilo n r)
    (hN : N ∈ parrilo n r) : M + N ∈ parrilo n r :=
  ⟨hM.1.add hN.1, by rw [biquadratic_add, mul_add]; exact hM.2.add hN.2⟩

theorem parrilo_smul {n r : ℕ} {c : ℝ} (hc : 0 ≤ c) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ parrilo n r) : c • M ∈ parrilo n r :=
  ⟨hM.1.smul c, by rw [biquadratic_smul, mul_left_comm]; exact (isSumSq_C hc).mul hM.2⟩


/-- An entrywise nonnegative symmetric matrix lies in `K_n^{(1)}`. -/
theorem nonneg_mem_parrilo_one {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ} (hs : N.IsSymm)
    (hN : ∀ i j, 0 ≤ N i j) : N ∈ parrilo n 1 := by
  refine ⟨hs, ?_⟩
  rw [pow_one]
  refine (isSumSq_sqNorm n).mul (IsSumSq.sum fun i _ => IsSumSq.sum fun j _ => ?_)
  rw [← mul_pow]
  exact (isSumSq_C (hN i j)).mul (isSumSq_sq _)

end BorderedHornSix
