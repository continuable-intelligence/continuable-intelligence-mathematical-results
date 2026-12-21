import G1OddZamesFalb.Test.OneTap

set_option autoImplicit false

/-!
# The storage: one exact dissipation inequality at the boundary `κ = 37/17`

The plant `G₁` in the variable `q` of `q_{t+1} = -1.8 q_t - 0.9 q_{t-1} + y_t` has output
`o_t = 1.1 q_t + 0.6 q_{t-1}`. Write `Q₀ = q_{t+1}, Q₁ = q_t, Q₂ = q_{t-1}, Q₃ = q_{t-2}`; then
`y_t = Q₀ + 1.8 Q₁ + 0.9 Q₂`, `y_{t-1} = Q₁ + 1.8 Q₂ + 0.9 Q₃`, `o_t = 1.1 Q₁ + 0.6 Q₂`,
`o_{t-1} = 1.1 Q₂ + 0.6 Q₃`. With the multiplier `M = 1 + a* z⁻¹` (`aStar`, the vertex of `disc`)
and `μ₀ = 17/37 = G₁(1)`, the supply of one step is

`y_t (o_t + a* o_{t-1}) - μ₀ (y_t² + a* y_t y_{t-1})`,

the time-domain form of `Re {M (G₁ - μ₀)} ≤ 0` (zero only at `ω = 0`). `kyp`: with the storage
`stor(q_t, q_{t-1}, q_{t-2})` (`stor ≥ 0`, `stor_nonneg`),

`stor(Q₀, Q₁, Q₂) - stor(Q₁, Q₂, Q₃) + supply ≤ 0`.

Both are sums of squares with positive rational weights: the storage in `(z₀, z₁, z₂)`, the
negative of the left side in the differences `Q₀ - Q₁, Q₁ - Q₂, Q₂ - Q₃` (the left side vanishes
on constant `Q`, the steady state at `ω = 0`). The six entries of the storage were found by a
floating-point search and rounded (three entries to denominator `1000`, three solved exactly
from the condition at constant `Q`); the kernel checks both identities by `ring`.
-/

namespace G1OddZamesFalb

/-- The storage `stor(q_t, q_{t-1}, q_{t-2})`. -/
noncomputable def stor (z0 z1 z2 : ℝ) : ℝ :=
  (99075649 / 259786000 : ℝ) * z0 ^ 2 + 2 * (51848723 / 129893000 : ℝ) * z0 * z1 +
    2 * (3609001 / 51957200 : ℝ) * z0 * z2 + (259 / 500 : ℝ) * z1 ^ 2 +
    2 * (141 / 1000 : ℝ) * z1 * z2 + (79 / 1000 : ℝ) * z2 ^ 2

theorem stor_eq (z0 z1 z2 : ℝ) :
    stor z0 z1 z2 =
      (99075649 / 259786000 : ℝ) *
          (z0 + (103697446 / 99075649 : ℝ) * z1 + (18045005 / 99075649 : ℝ) * z2) ^ 2 +
        (322420670819267 / 3217308318889250 : ℝ) *
          (z1 + (439475713037461 / 644841341638534 : ℝ) * z2) ^ 2 +
        (2553770536555261 / 128968268327706800 : ℝ) * z2 ^ 2 := by
  unfold stor
  ring

theorem stor_nonneg (z0 z1 z2 : ℝ) : 0 ≤ stor z0 z1 z2 := by
  rw [stor_eq]
  positivity

/-- The supply of one step at the boundary slope `37/17`. -/
noncomputable def supply (Q0 Q1 Q2 Q3 : ℝ) : ℝ :=
  (Q0 + 9 / 5 * Q1 + 9 / 10 * Q2) *
      ((11 / 10 * Q1 + 3 / 5 * Q2) + aStar * (11 / 10 * Q2 + 3 / 5 * Q3)) -
    17 / 37 * ((Q0 + 9 / 5 * Q1 + 9 / 10 * Q2) ^ 2 +
      aStar * (Q0 + 9 / 5 * Q1 + 9 / 10 * Q2) * (Q1 + 9 / 5 * Q2 + 9 / 10 * Q3))

theorem kyp_eq (Q0 Q1 Q2 Q3 : ℝ) :
    stor Q0 Q1 Q2 - stor Q1 Q2 Q3 + supply Q0 Q1 Q2 Q3 =
      -((750562987 / 9612082000 : ℝ) * ((Q0 - Q1) + (1429266485 / 750562987 : ℝ) * (Q1 - Q2) +
            (751979250 / 750562987 : ℝ) * (Q2 - Q3)) ^ 2 +
        (2977658125674851 / 1442894595441786800 : ℝ) *
          ((Q1 - Q2) + (887660541542291 / 2977658125674851 : ℝ) * (Q2 - Q3)) ^ 2 +
        (337481125758798812499 / 773553893836566841886000 : ℝ) * (Q2 - Q3) ^ 2) := by
  unfold stor supply aStar
  ring

/-- **The boundary dissipation inequality** (exact, rational). -/
theorem kyp (Q0 Q1 Q2 Q3 : ℝ) :
    stor Q0 Q1 Q2 - stor Q1 Q2 Q3 + supply Q0 Q1 Q2 Q3 ≤ 0 := by
  rw [kyp_eq]
  have : 0 ≤ (750562987 / 9612082000 : ℝ) * ((Q0 - Q1) +
        (1429266485 / 750562987 : ℝ) * (Q1 - Q2) + (751979250 / 750562987 : ℝ) * (Q2 - Q3)) ^ 2 +
      (2977658125674851 / 1442894595441786800 : ℝ) *
        ((Q1 - Q2) + (887660541542291 / 2977658125674851 : ℝ) * (Q2 - Q3)) ^ 2 +
      (337481125758798812499 / 773553893836566841886000 : ℝ) * (Q2 - Q3) ^ 2 := by
    positivity
  linarith

end G1OddZamesFalb
