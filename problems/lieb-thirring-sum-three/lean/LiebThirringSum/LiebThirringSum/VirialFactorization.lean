import LiebThirringSum.Kinetic

set_option autoImplicit false

/-!
# The virial factorization at a self-consistent Fermi projection on the line

For a `1`-periodic density matrix `0 ≤ γ ≤ 1` on the line with kinetic energy `T`, density `ρ`,
`N = ∫₀¹ ρ`, `X = ∫₀¹ ρ^{5/3}` and `Y = ∫₀¹ ρ²`, the ratio `Φ = 3 T N²/(K₃^cl X³)` is the
ratio of the kinetic inequality on the product state `γ ⊗ γ ⊗ γ`. A critical point of `Φ` is
the Fermi projection of `H = -d² - (5T/X) ρ^{2/3}` at the level `μ = -2T/N` with its own
density. With `U = (5T/X) ρ^{2/3} - 2T/N`, the trace identity at the Fermi projection gives
`Tr(-d² - U)₋ = 2T`; writing `Tr(-d² - U)₋ = L ∫ U₊^{3/2}` and `∫ U₊^{3/2} = T^{3/2} J`, the
relation `2T = L T^{3/2} J` fixes `T`, and `Φ` factors through the Hölder factor
`G = J² X³/N²` and the Lieb-Thirring ratio `L/L^cl`, `L^cl = 2/(3π)`.

* `fermi_level_trace`: `T - (5T/X) X - μ N = -2T` at `μ = -2T/N`;
* `virial_factorization`: `Φ = (π²/K₃^cl) (27/G) (L^cl/L)²` under `2T = L T^{3/2} J`;
* `one_le_phi_iff`: `1 ≤ Φ` iff `L ≤ ((π²/K₃^cl)(27/G))^{1/2} L^cl`;
* `phi_ge_of_ratio_le`: `G ≤ 27` and `L ≤ b L^cl` give `π²/(K₃^cl b²) ≤ Φ`;
* `phi_three_halves_split`: `Φ = (9/K₃^cl) P H`, `P = T N/(3Y²)`, `H = N Y²/X³`;
* `weyl_level_factor`, `weyl_second_level`: the levels of the Weyl limit of the critical
  point law, `3σ³ - 5σ + 2 = (σ - 1)(3σ² + 3σ - 2)` with roots `1` and `(√33 - 3)/6`.
-/

open Real

namespace LiebThirringSum

/-- The trace of `(H - μ) γ` at the Fermi projection from the definitions
`Tr(-d² γ) = T`, `∫ ρ^{2/3} ρ = X`, `Tr γ = N` and `μ = -2T/N`: it equals `-2T`. -/
theorem fermi_level_trace {T N X : ℝ} (hN : N ≠ 0) (hX : X ≠ 0) :
    T - 5 * T / X * X - (-(2 * T / N)) * N = -(2 * T) := by
  field_simp
  ring

/-- The virial factorization: `2T = L T^{3/2} J` with `T, J, L > 0` gives
`3 T N²/(K₃^cl X³) = (π²/K₃^cl) (27/G) (L^cl/L)²`, `G = J² X³/N²`, `L^cl = 2/(3π)`. -/
theorem virial_factorization {T N X J L : ℝ} (hT : 0 < T) (hN : 0 < N) (hX : 0 < X)
    (hJ : 0 < J) (hL : 0 < L) (hvir : 2 * T = L * (T ^ ((3 : ℝ) / 2) * J)) :
    3 * T * N ^ 2 / (Kcl3 * X ^ 3)
      = π ^ 2 / Kcl3 * (27 / (J ^ 2 * X ^ 3 / N ^ 2)) * (2 / (3 * π) / L) ^ 2 := by
  have hK : 0 < Kcl3 := by
    rw [Kcl3]
    positivity
  have hpi : 0 < π := Real.pi_pos
  have h32 : T ^ ((3 : ℝ) / 2) = T * √T := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hT, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [h32] at hvir
  have h2 : T * (L * √T * J) = T * 2 := by
    rw [show T * (L * √T * J) = L * (T * √T * J) by ring, ← hvir]
    ring
  have h3 : L * √T * J = 2 := mul_left_cancel₀ hT.ne' h2
  have hs : √T = 2 / (L * J) := by
    rw [eq_div_iff (by positivity)]
    linarith
  have hTv : T = (2 / (L * J)) ^ 2 := by
    rw [← hs, Real.sq_sqrt hT.le]
  rw [hTv]
  field_simp
  ring

/-- The law at a critical point as a bound on the Lieb-Thirring ratio: under
`2T = L T^{3/2} J`, `1 ≤ 3 T N²/(K₃^cl X³)` iff `L ≤ ((π²/K₃^cl)(27/G))^{1/2} · 2/(3π)`. -/
theorem one_le_phi_iff {T N X J L : ℝ} (hT : 0 < T) (hN : 0 < N) (hX : 0 < X)
    (hJ : 0 < J) (hL : 0 < L) (hvir : 2 * T = L * (T ^ ((3 : ℝ) / 2) * J)) :
    1 ≤ 3 * T * N ^ 2 / (Kcl3 * X ^ 3)
      ↔ L ≤ √(π ^ 2 / Kcl3 * (27 / (J ^ 2 * X ^ 3 / N ^ 2))) * (2 / (3 * π)) := by
  have hK : 0 < Kcl3 := by
    rw [Kcl3]
    positivity
  rw [virial_factorization hT hN hX hJ hL hvir]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, π ^ 2 / Kcl3 * (27 / (J ^ 2 * X ^ 3 / N ^ 2)) = a := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [← ha]
    positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 2 / (3 * π) = c := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [← hc]
    positivity
  rw [ha, hc]
  have hsa : √a ^ 2 = a := Real.sq_sqrt ha0.le
  have hs0 : 0 ≤ √a := Real.sqrt_nonneg a
  have hform : a * (c / L) ^ 2 = (√a * c) ^ 2 / L ^ 2 := by
    rw [div_pow, mul_pow, hsa]
    ring
  rw [hform, le_div_iff₀ (by positivity), one_mul]
  constructor
  · intro h
    exact (pow_le_pow_iff_left₀ hL.le (by positivity) two_ne_zero).1 h
  · intro h
    exact pow_le_pow_left₀ hL.le h 2

/-- The bound of a critical point by its two factors: `G ≤ 27` and `L ≤ b · 2/(3π)` with
`b > 0` give `π²/(K₃^cl b²) ≤ 3 T N²/(K₃^cl X³)`; at `b = 2/√3` this is `(3/4) π²/K₃^cl`. -/
theorem phi_ge_of_ratio_le {T N X J L b : ℝ} (hT : 0 < T) (hN : 0 < N) (hX : 0 < X)
    (hJ : 0 < J) (hL : 0 < L) (hb : 0 < b) (hvir : 2 * T = L * (T ^ ((3 : ℝ) / 2) * J))
    (hG : J ^ 2 * X ^ 3 / N ^ 2 ≤ 27) (hLb : L ≤ b * (2 / (3 * π))) :
    π ^ 2 / (Kcl3 * b ^ 2) ≤ 3 * T * N ^ 2 / (Kcl3 * X ^ 3) := by
  have hK : 0 < Kcl3 := by
    rw [Kcl3]
    positivity
  have hpi : 0 < π := Real.pi_pos
  rw [virial_factorization hT hN hX hJ hL hvir]
  have hG0 : 0 < J ^ 2 * X ^ 3 / N ^ 2 := by positivity
  have h27 : 1 ≤ 27 / (J ^ 2 * X ^ 3 / N ^ 2) := by
    rw [le_div_iff₀ hG0, one_mul]
    exact hG
  have hratio : 1 / b ^ 2 ≤ (2 / (3 * π) / L) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), div_mul_eq_mul_div, one_mul,
      div_le_iff₀ (by positivity)]
    have h1 : L ^ 2 ≤ (b * (2 / (3 * π))) ^ 2 := pow_le_pow_left₀ hL.le hLb 2
    nlinarith [h1]
  calc π ^ 2 / (Kcl3 * b ^ 2) = π ^ 2 / Kcl3 * 1 * (1 / b ^ 2) := by
        field_simp
    _ ≤ π ^ 2 / Kcl3 * (27 / (J ^ 2 * X ^ 3 / N ^ 2)) * (2 / (3 * π) / L) ^ 2 := by
        gcongr

/-- The split of `Φ` along the exponent `3/2`: `3 T N²/(K₃^cl X³) = (9/K₃^cl) P H` with
`P = T N/(3 Y²)` (at least `1` by the sharp exponent-`3/2` law) and `H = N Y²/X³`
(at least `1` by Hölder). -/
theorem phi_three_halves_split {T N X Y : ℝ} (hN : N ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) :
    3 * T * N ^ 2 / (Kcl3 * X ^ 3) = 9 / Kcl3 * (T * N / (3 * Y ^ 2)) * (N * Y ^ 2 / X ^ 3) := by
  have hK : 0 < Kcl3 := by
    rw [Kcl3]
    positivity
  field_simp
  ring

/-- The Weyl levels of the critical point law on the line: in the semiclassical limit the
level equation at `σ = N ρ^{2/3}/X` reads `3σ³ = 5σ - 2`, and
`3σ³ - 5σ + 2 = (σ - 1)(3σ² + 3σ - 2)`. -/
theorem weyl_level_factor (σ : ℝ) :
    3 * σ ^ 3 - 5 * σ + 2 = (σ - 1) * (3 * σ ^ 2 + 3 * σ - 2) := by
  ring

/-- The second positive Weyl level: `σ₁ = (√33 - 3)/6` solves `3σ² + 3σ - 2 = 0`. -/
theorem weyl_second_level : 3 * ((√33 - 3) / 6) ^ 2 + 3 * ((√33 - 3) / 6) - 2 = 0 := by
  have h : √33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 12 : ℝ) * h

end LiebThirringSum
