import SeidelVolumeSampling.Ineq
import SeidelVolumeSampling.Main
import SeidelVolumeSampling.TwoLevel

set_option autoImplicit false

/-!
# Table 1 of the note and the formula of Holden

The two differences of `ineq_three` and `ineq_four` in the variables `d`, `u = c - d`, `v = b - c`,
`w = a - b`, written as polynomials with coefficients affine in the constant, the positivity of the
coefficients, and the comparison of `level` with Holden's formula.
-/

namespace SeidelVolumeSampling

/-- The polynomial of Table 1 (3): `a`, `b`, `c`, `d` are `d + u + v + w`, `d + u + v`, `d + u`,
`d`, and `k ^ 2 = 3 k - 1`. -/
theorem table_three {d u v w k : ℝ} (hk : k ^ 2 = 3 * k - 1) :
    0 - ((d + u + v + w) * (d + u) * ((d + u + v) + d) * s1 (d + u + v + w) (d + u + v) (d + u)
      d - k * s2 (d + u + v + w) (d + u + v) (d + u) d * (s2 (d + u + v + w) (d + u + v) (d + u)
      d + (d + u + v + w) * (d + u) - (d + u + v) * d) + (k * s2 (d + u + v + w) (d + u + v) (d
      + u) d) ^ 2) =
      (28-72 * k) * (d^4) + (38-96 * k) * (d^2 * v^2) + (48-118 * k) * (d * u * v * w) + (8-19 *
        k) * (u^3 * w) + (1-2 * k) * (v^4) + (82-210 * k) * (d^3 * u) + (37-90 * k) * (d^2 * v *
        w) + (9-19 * k) * (d * u * w^2) + (15-39 * k) * (u^2 * v^2) + (2-4 * k) * (v^3 * w) +
        (56-144 * k) * (d^3 * v) + (7-15 * k) * (d^2 * w^2) + (10-24 * k) * (d * v^3) + (15-37 *
        k) * (u^2 * v * w) + (1-2 * k) * (v^2 * w^2) + (26-66 * k) * (d^3 * w) + (38-96 * k) *
        (d * u^3) + (15-35 * k) * (d * v^2 * w) + (3-6 * k) * (u^2 * w^2) + (86-219 * k) * (d^2
        * u^2) + (77-197 * k) * (d * u^2 * v) + (5-11 * k) * (d * v * w^2) + (6-15 * k) * (u *
        v^3) + (117-300 * k) * (d^2 * u * v) + (37-91 * k) * (d * u^2 * w) + (6-15 * k) * (u^4)
        + (9-22 * k) * (u * v^2 * w) + (55-138 * k) * (d^2 * u * w) + (49-125 * k) * (d * u *
        v^2) + (16-41 * k) * (u^3 * v) + (3-7 * k) * (u * v * w^2) := by
  rw [mul_pow, hk]; unfold s1 s2; ring

/-- The coefficients of Table 1 (3) are positive. -/
theorem table_three_pos {k : ℝ} (h2 : k ≤ 0.382) :
    0 < (28-72 * k : ℝ) ∧ 0 < (38-96 * k : ℝ) ∧ 0 < (48-118 * k : ℝ) ∧ 0 < (8-19 * k : ℝ) ∧ 0 <
      (1-2 * k : ℝ) ∧ 0 < (82-210 * k : ℝ) ∧ 0 < (37-90 * k : ℝ) ∧ 0 < (9-19 * k : ℝ) ∧ 0 <
      (15-39 * k : ℝ) ∧ 0 < (2-4 * k : ℝ) ∧ 0 < (56-144 * k : ℝ) ∧ 0 < (7-15 * k : ℝ) ∧ 0 <
      (10-24 * k : ℝ) ∧ 0 < (15-37 * k : ℝ) ∧ 0 < (1-2 * k : ℝ) ∧ 0 < (26-66 * k : ℝ) ∧ 0 <
      (38-96 * k : ℝ) ∧ 0 < (15-35 * k : ℝ) ∧ 0 < (3-6 * k : ℝ) ∧ 0 < (86-219 * k : ℝ) ∧ 0 <
      (77-197 * k : ℝ) ∧ 0 < (5-11 * k : ℝ) ∧ 0 < (6-15 * k : ℝ) ∧ 0 < (117-300 * k : ℝ) ∧ 0 <
      (37-91 * k : ℝ) ∧ 0 < (6-15 * k : ℝ) ∧ 0 < (9-22 * k : ℝ) ∧ 0 < (55-138 * k : ℝ) ∧ 0 <
      (49-125 * k : ℝ) ∧ 0 < (16-41 * k : ℝ) ∧ 0 < (3-7 * k : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The polynomial of Table 1 (4). -/
theorem table_four {d u v w k : ℝ} (hk : k ^ 2 = 3 * k - 1) :
    (d + u + v + w) * (k * s2 (d + u + v + w) (d + u + v) (d + u) d) * ((d + u + v + w) - (d +
      u)) - (s2 (d + u + v + w) (d + u + v) (d + u) d - (d + u) * ((d + u + v) + d) - 2 * (k *
      s2 (d + u + v + w) (d + u + v) (d + u) d)) * ((d + u + v + w) * s1 (d + u + v + w) (d + u
      + v) (d + u) d - k * s2 (d + u + v + w) (d + u + v) (d + u) d) =
      (56-144 * k) * (d^4) + (54-132 * k) * (d^2 * v^2) + (45-95 * k) * (d * u * v * w) + (29-70
        * k) * (u^3 * v) + (17 * k-5) * (u * v * w^2) + (164-420 * k) * (d^3 * u) + (37-84 * k)
        * (d^2 * v * w) + (16 * k-4) * (d * u * w^2) + (10-23 * k) * (u^3 * w) + (6 * k-2) * (u
        * w^3) + (100-252 * k) * (d^3 * v) + (6 * k-1) * (d^2 * w^2) + (8-18 * k) * (d * v^3) +
        (22-50 * k) * (u^2 * v^2) + (3 * k-1) * (v^3 * w) + (40-96 * k) * (d^3 * w) + (76-192 *
        k) * (d * u^3) + (4-4 * k) * (d * v^2 * w) + (13-25 * k) * (u^2 * v * w) + (6 * k-2) *
        (v^2 * w^2) + (172-438 * k) * (d^2 * u^2) + (138-340 * k) * (d * u^2 * v) + (23 * k-7) *
        (d * v * w^2) + (7 * k-2) * (u^2 * w^2) + (3 * k-1) * (v * w^3) + (209-522 * k) * (d^2 *
        u * v) + (51-119 * k) * (d * u^2 * w) + (9 * k-3) * (d * w^3) + (5-10 * k) * (u * v^3) +
        (81-192 * k) * (d^2 * u * w) + (70-166 * k) * (d * u * v^2) + (12-30 * k) * (u^4) +
        (2+k) * (u * v^2 * w) := by
  set e := s2 (d + u + v + w) (d + u + v) (d + u) d with he2
  have he : 2 * (k * e) * (k * e) = 2 * (3 * k - 1) * e ^ 2 := by
    rw [← hk]
    ring
  have key : ∀ X Y : ℝ, (X - 2 * (k * e)) * (Y - k * e) =
      X * Y - X * (k * e) - 2 * (k * e) * Y + 2 * (3 * k - 1) * e ^ 2 := by
    intro X Y
    rw [← he]
    ring
  rw [key, he2]
  unfold s1 s2
  ring

/-- The coefficients of Table 1 (4) are positive. -/
theorem table_four_pos {k : ℝ} (h1 : 0.381 ≤ k) (h2 : k ≤ 0.382) :
    0 < (56-144 * k : ℝ) ∧ 0 < (54-132 * k : ℝ) ∧ 0 < (45-95 * k : ℝ) ∧ 0 < (29-70 * k : ℝ) ∧ 0
      < (17 * k-5 : ℝ) ∧ 0 < (164-420 * k : ℝ) ∧ 0 < (37-84 * k : ℝ) ∧ 0 < (16 * k-4 : ℝ) ∧ 0 <
      (10-23 * k : ℝ) ∧ 0 < (6 * k-2 : ℝ) ∧ 0 < (100-252 * k : ℝ) ∧ 0 < (6 * k-1 : ℝ) ∧ 0 <
      (8-18 * k : ℝ) ∧ 0 < (22-50 * k : ℝ) ∧ 0 < (3 * k-1 : ℝ) ∧ 0 < (40-96 * k : ℝ) ∧ 0 <
      (76-192 * k : ℝ) ∧ 0 < (4-4 * k : ℝ) ∧ 0 < (13-25 * k : ℝ) ∧ 0 < (6 * k-2 : ℝ) ∧ 0 <
      (172-438 * k : ℝ) ∧ 0 < (138-340 * k : ℝ) ∧ 0 < (23 * k-7 : ℝ) ∧ 0 < (7 * k-2 : ℝ) ∧ 0 <
      (3 * k-1 : ℝ) ∧ 0 < (209-522 * k : ℝ) ∧ 0 < (51-119 * k : ℝ) ∧ 0 < (9 * k-3 : ℝ) ∧ 0 <
      (5-10 * k : ℝ) ∧ 0 < (81-192 * k : ℝ) ∧ 0 < (70-166 * k : ℝ) ∧ 0 < (12-30 * k : ℝ) ∧ 0 <
      (2+k : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- `(1 + q) / level q` is Holden's formula for `x_2 (L, L, 1, 1)` at `L = 1 + q`. -/
theorem holden_form {q : ℝ} (hq : 0 < q) :
    (1 + q) * (level q)⁻¹ = (3 * ((1 + q) + 1) + √(((1 + q) + 1) * (5 * (1 + q) - 3))) / ((1 +
      q) + 3) := by
  have hl := level_pos hq
  rw [mul_inv_eq_iff_eq_mul₀ hl.ne']
  have h2 : (0:ℝ) < q + 2 := by linarith
  have hs : √(((1 + q) + 1) * (5 * (1 + q) - 3)) = (q + 2) * √((5 * q + 2) / (q + 2)) := by
    rw [show ((1 + q) + 1) * (5 * (1 + q) - 3) = (q + 2) ^ 2 * ((5 * q + 2) / (q + 2)) by
      field_simp; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq h2.le]
  have hr := Real.sq_sqrt (show 0 ≤ (5 * q + 2) / (q + 2) by positivity)
  rw [hs]; unfold level
  set r := √((5 * q + 2) / (q + 2))
  have hr' : r ^ 2 * (q + 2) = 5 * q + 2 := by rw [hr]; field_simp
  field_simp
  linear_combination (q + 1) * hr'

end SeidelVolumeSampling
