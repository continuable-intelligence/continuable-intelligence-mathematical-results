import SinkhornUniform.Final

set_option autoImplicit false

/-!
# Sanity checks for the definitions
-/

namespace SinkhornUniform

/-- The uniform matrix is a kernel for every `κ ≥ 1`. -/
theorem kernel_uniform {n : ℕ} (hn : 0 < n) {κ : ℝ} (hκ : 1 ≤ κ) :
    Kernel n κ (Matrix.of fun _ _ => (n : ℝ)⁻¹) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hn)
  refine ⟨fun _ _ => hpos, fun _ => ?_, fun _ => ?_, fun _ _ _ _ => ?_⟩
  · simp [Finset.card_univ, hn']
  · simp [Finset.card_univ, hn']
  · simp only [Matrix.of_apply]
    nlinarith [sq_nonneg ((n : ℝ)⁻¹)]

/-- The hypotheses of the statement are satisfiable. -/
theorem main_witness : ∃ (n : ℕ) (κ : ℝ) (_ : 2 ≤ n) (_ : 1 ≤ κ), True :=
  ⟨2, 1, le_rfl, le_rfl, trivial⟩

/-- The class of kernels is not empty. -/
theorem exists_kernel_two : ∃ P : Matrix (Fin 2) (Fin 2) ℝ, Kernel 2 1 P :=
  ⟨_, kernel_uniform (by norm_num) le_rfl⟩

/-- For `κ = 1` the factor is zero. -/
theorem isFactor_one {n : ℕ} : IsFactor n 1 0 := by
  rw [IsFactor]
  split_ifs
  · simp
  · refine ⟨le_rfl, by norm_num, by ring⟩

/-- For `n = 3` the factor is smaller than Birkhoff's constant when `κ > 1`. -/
theorem three_lt_birkhoff {κ t : ℝ} (hκ : 1 < κ) (ht : IsFactor 3 κ t) :
    t < (√κ - 1) / (√κ + 1) := by
  have hreg : ¬ (Even 3 ∨ ((3 : ℕ) - 1 : ℝ) ^ 2 ≤ κ * ((3 : ℕ) - 3) ^ 2) := by norm_num
  rw [IsFactor, if_neg hreg] at ht
  obtain ⟨ht0, ht1, heq⟩ := ht
  norm_num at ht1 heq
  have hs1 : 1 < √κ := Real.lt_sqrt_of_sq_lt (by linarith)
  have hs2 : √κ ^ 2 = κ := Real.sq_sqrt (by linarith)
  rw [lt_div_iff₀ (by linarith)]
  by_contra h
  push Not at h
  -- with `t ≥ T` the left side of the equation is too small
  have hT : (√κ - 1) / (√κ + 1) ≤ t := by rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : κ * (1 - t) ^ 2 ≤ ((1 + t) / 2) ^ 2 * 4 := by
    have h2 : √κ * (1 - t) ≤ 1 + t := by linarith
    have h3 : (√κ * (1 - t)) ^ 2 ≤ (1 + t) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h2 2
    rw [mul_pow, hs2] at h3
    linarith
  nlinarith

end SinkhornUniform
