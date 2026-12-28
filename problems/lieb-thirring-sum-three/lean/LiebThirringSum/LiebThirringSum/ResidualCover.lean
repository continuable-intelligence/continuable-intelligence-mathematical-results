import LiebThirringSum.Kinetic

set_option autoImplicit false

/-!
# The residual class of the two kinetic certificates on the line

For a `1`-periodic state on the line with kinetic energy `T`, `N = ∫₀¹ ρ`, `X = ∫₀¹ ρ^{5/3}`
and `Y = ∫₀¹ ρ²`, two lower bounds on `T` are used here: the exponent-`3/2` law in the form
`3 Y² ≤ T N` and the bathtub law `π² N³ ≤ 3 T`. The ratio `Φ = 3 T N²/(K₃^cl X³)` is at least
`1` unless the state lies in the residual class `9 N Y² < K₃^cl X³` and
`π² N⁵ < K₃^cl X³`.

* `residual_of_phi_lt_one`: `3 T N² < K₃^cl X³` puts the state in the residual class;
* `one_le_phi_of_not_residual`: outside the residual class `K₃^cl X³ ≤ 3 T N²`;
* `flat_droplet_residual`: the flat density of height `c` on a part `p` of the period has
  `9 N Y² < K₃^cl X³` and lies in the residual class iff `π² p² < K₃^cl`.
-/

open Real

namespace LiebThirringSum

/-- A state with ratio below one lies in the residual class of the two certificates. -/
theorem residual_of_phi_lt_one {T N X Y : ℝ} (hN : 0 < N) (hP : 3 * Y ^ 2 ≤ T * N)
    (hB : π ^ 2 * N ^ 3 ≤ 3 * T) (hlt : 3 * T * N ^ 2 < Kcl3 * X ^ 3) :
    9 * N * Y ^ 2 < Kcl3 * X ^ 3 ∧ π ^ 2 * N ^ 5 < Kcl3 * X ^ 3 := by
  constructor
  · have h := mul_le_mul_of_nonneg_left hP (by positivity : (0 : ℝ) ≤ 3 * N)
    nlinarith [h]
  · have h := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ N ^ 2)
    nlinarith [h]

/-- Outside the residual class the ratio is at least one: either certificate gives
`K₃^cl X³ ≤ 3 T N²`. -/
theorem one_le_phi_of_not_residual {T N X Y : ℝ} (hN : 0 < N) (hP : 3 * Y ^ 2 ≤ T * N)
    (hB : π ^ 2 * N ^ 3 ≤ 3 * T)
    (hR : Kcl3 * X ^ 3 ≤ 9 * N * Y ^ 2 ∨ Kcl3 * X ^ 3 ≤ π ^ 2 * N ^ 5) :
    Kcl3 * X ^ 3 ≤ 3 * T * N ^ 2 := by
  by_contra h
  obtain ⟨h1, h2⟩ := residual_of_phi_lt_one hN hP hB (lt_of_not_ge h)
  rcases hR with hR | hR <;> linarith

/-- The flat droplet: `N = c p`, `X = c^{5/3} p` (written `X³ = c⁵ p³`), `Y = c² p` with
`0 < p < 1`. Its Hölder factor `N Y²/X³` is `1`, below `K₃^cl/9`, and its bathtub factor
`N⁵/X³ = p²`. -/
theorem flat_droplet_residual {c p X : ℝ} (hc : 0 < c) (hp : 0 < p) (hX : X ^ 3 = c ^ 5 * p ^ 3)
    (hK : 9 < Kcl3) :
    9 * (c * p) * (c ^ 2 * p) ^ 2 < Kcl3 * X ^ 3 ∧
      (π ^ 2 * (c * p) ^ 5 < Kcl3 * X ^ 3 ↔ π ^ 2 * p ^ 2 < Kcl3) := by
  have hc5 : 0 < c ^ 5 * p ^ 3 := by positivity
  rw [hX]
  constructor
  · have e : 9 * (c * p) * (c ^ 2 * p) ^ 2 = 9 * (c ^ 5 * p ^ 3) := by ring
    rw [e]
    exact mul_lt_mul_of_pos_right hK hc5
  · have e : π ^ 2 * (c * p) ^ 5 = π ^ 2 * p ^ 2 * (c ^ 5 * p ^ 3) := by ring
    rw [e]
    exact mul_lt_mul_iff_of_pos_right hc5

end LiebThirringSum
