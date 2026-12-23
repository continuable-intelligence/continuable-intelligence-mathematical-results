import Mathlib

/-!
# The real inequality behind the bound on the outer set

Variables: `x = |a₁| ∈ [0, 1/3]`, `z = |a₃| ∈ [0, 1]`, `Y = |a₂|²`, `R = Re(a₁ a₃ ā₂²)`, `s = √5`,
`D = 5 − 9x²` and `B(Y) = s (D² − 36 Y) + D (D − 4)` (`bS`), the right side of `star`
(`YesOuter.star`). The witness matrix `M(a) = [[√6 a₁, −(√3/2) a₂], [(√3/2) a₂, √(2/3) a₃]]` has
`‖M‖_F² = 6x² + (3/2)Y + (2/3)z²` and `|det M|² = 4x²z² + (9/16)Y² + 3R`, and `‖M‖ ≤ 6/5` follows
from `(6/5)⁴ − (6/5)²‖M‖_F² + |det M|² ≥ 0` (`reduce_real`) and `2 (6/5)² ≥ ‖M‖_F²`.

`star` gives two facts about `R`: squared, `864 D R ≥ 16 D² z² + 11664 x² Y² − B²`; and the moduli
give `R ≥ −x Y z` together with `B ≥ |4Dz − 108 x Y|`. The proof splits on the sign of
`c₁ = 4Dz + 108xY − B`:

* `c₁ ≤ 0` (the anti-phase `R = −xYz` is admissible): `piece_anti`, the anti-phase value
  `ρ⁴ − ρ²‖M‖_F² + (2xz − 3Y/4)²` is nonnegative.
* `c₁ > 0`: the `star` value
  `gS = 288 D (ρ⁴ − ρ²‖M‖_F² + 4x²z² + (9/16)Y²) + 16D²z² + 11664x²Y² − B²`
  is a concave quadratic in `Y` (`gS_concave`, leading coefficient
  `−(6480 − 162D − 11664x²)`); on the admissible interval its lower end has `c₁ = 0`, where
  `gS = 288 D` times the anti-phase value (`piece_anti`), and its upper end has
  `B = |4Dz − 108xY|`, where `gS = 288 D` times the aligned value
  `ρ⁴ − ρ²‖M‖_F² + (2xz + 3Y/4)²` (`piece_aligned`).

The two polynomial pieces are closed by `nlinarith` with the products of the side conditions listed
at each call; no grid enters. The split into the anti-phase and the `star` regime was read off a
numerical exploration.
-/

set_option autoImplicit false

namespace TridiscTetrablockParrott.Tridisc

/-- The right side of `star` as a function of `Y = |a₂|²`. -/
def bS (x s Y : ℝ) : ℝ := s * ((5 - 9 * x ^ 2) ^ 2 - 36 * Y) + (5 - 9 * x ^ 2) * (1 - 9 * x ^ 2)

/-- `ρ⁴ − ρ² ‖M‖_F² + 4x²z² + (9/16) Y²` at `ρ = 6/5`. -/
noncomputable def phiS (x z Y : ℝ) : ℝ :=
  (36 / 25) ^ 2 - 36 / 25 * (6 * x ^ 2 + 3 / 2 * Y + 2 / 3 * z ^ 2) + 4 * x ^ 2 * z ^ 2 +
    9 / 16 * Y ^ 2

/-- The `star` value: `288 D` times the determinant margin at the smallest `R` that `star`
allows. -/
noncomputable def gS (x z s Y : ℝ) : ℝ :=
  288 * (5 - 9 * x ^ 2) * phiS x z Y + 16 * (5 - 9 * x ^ 2) ^ 2 * z ^ 2 +
    11664 * x ^ 2 * Y ^ 2 - bS x s Y ^ 2

set_option maxHeartbeats 400000 in
-- `nlinarith` with nine product hints: 182079 heartbeats measured under
-- `set_option Elab.async false`; the default 200000 leaves too little room.
/-- **Anti-phase piece.** Where the anti-phase `R = −xYz` is admissible, the determinant margin
at `ρ = 6/5` is nonnegative. -/
theorem piece_anti {x z Y s : ℝ} (hs : s ^ 2 = 5) (hs1 : 2 < s) (hs2 : s < 9 / 4) (hx0 : 0 ≤ x)
    (hx : 3 * x ≤ 1) (hz0 : 0 ≤ z) (hz : z ≤ 1) (hY : 0 ≤ Y)
    (hB : 4 * (5 - 9 * x ^ 2) * z + 108 * x * Y ≤ bS x s Y) :
    0 ≤ (36 / 25) ^ 2 - 36 / 25 * (6 * x ^ 2 + 3 / 2 * Y + 2 / 3 * z ^ 2) +
      (2 * x * z - 3 / 4 * Y) ^ 2 := by
  unfold bS at hB
  nlinarith [mul_nonneg hz0 (sub_nonneg.2 hz), mul_nonneg hx0 (sub_nonneg.2 hx), mul_nonneg hY hz0,
    mul_nonneg hY hx0, mul_nonneg hx0 hz0, sq_nonneg (Y - 1 / 6), sq_nonneg (x - 1 / 3),
    sq_nonneg (z - 1), mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hx)]

set_option maxHeartbeats 400000 in
-- `nlinarith` with six product hints: 300443 heartbeats measured under
-- `set_option Elab.async false`.
/-- **Aligned piece.** Where `B ≥ |4Dz − 108xY|`, the aligned value is nonnegative. -/
theorem piece_aligned {x z Y s : ℝ} (hs : s ^ 2 = 5) (hs1 : 2 < s) (hs2 : s < 9 / 4)
    (hx0 : 0 ≤ x) (hx : 3 * x ≤ 1) (hz0 : 0 ≤ z) (hz : z ≤ 1)
    (hc2 : 4 * (5 - 9 * x ^ 2) * z - 108 * x * Y ≤ bS x s Y)
    (hc3 : 108 * x * Y - 4 * (5 - 9 * x ^ 2) * z ≤ bS x s Y) :
    0 ≤ (36 / 25) ^ 2 - 36 / 25 * (6 * x ^ 2 + 3 / 2 * Y + 2 / 3 * z ^ 2) +
      (2 * x * z + 3 / 4 * Y) ^ 2 := by
  unfold bS at hc2 hc3
  nlinarith [mul_nonneg hz0 (sub_nonneg.2 hz), mul_nonneg hx0 (sub_nonneg.2 hx),
    mul_nonneg hx0 hz0, sq_nonneg (x - 1 / 3), sq_nonneg (z - 1),
    mul_nonneg (sub_nonneg.2 hz) (sub_nonneg.2 hx)]

/-- `gS` is a concave quadratic in `Y`: the three-point form of concavity. -/
theorem gS_concave (x z s : ℝ) (hs : s ^ 2 = 5) (p t q : ℝ) :
    (q - p) * gS x z s t - (q - t) * gS x z s p - (t - p) * gS x z s q =
      (6480 - 162 * (5 - 9 * x ^ 2) - 11664 * x ^ 2) * ((t - p) * (q - t) * (q - p)) := by
  unfold gS phiS bS
  linear_combination (1296 * ((t - p) * (q - t) * (q - p))) * hs

/-- On the boundary `c₁ = 0` the `star` value is `288 D` times the anti-phase value. -/
theorem gS_of_anti {x z s Y : ℝ} (h : bS x s Y = 4 * (5 - 9 * x ^ 2) * z + 108 * x * Y) :
    gS x z s Y = 288 * (5 - 9 * x ^ 2) *
      ((36 / 25) ^ 2 - 36 / 25 * (6 * x ^ 2 + 3 / 2 * Y + 2 / 3 * z ^ 2) +
        (2 * x * z - 3 / 4 * Y) ^ 2) := by
  unfold gS phiS
  rw [h]
  ring

/-- Where `B = |4Dz − 108xY|` the `star` value is `288 D` times the aligned value. -/
theorem gS_of_aligned {x z s Y : ℝ}
    (h : (bS x s Y - (4 * (5 - 9 * x ^ 2) * z - 108 * x * Y)) *
      (bS x s Y - (108 * x * Y - 4 * (5 - 9 * x ^ 2) * z)) = 0) :
    gS x z s Y = 288 * (5 - 9 * x ^ 2) *
      ((36 / 25) ^ 2 - 36 / 25 * (6 * x ^ 2 + 3 / 2 * Y + 2 / 3 * z ^ 2) +
        (2 * x * z + 3 / 4 * Y) ^ 2) := by
  unfold gS phiS
  linear_combination (-1 : ℝ) * h

/-- **The `star` piece.** Where the anti-phase is not admissible (`c₁ ≥ 0`) and `B ≥ |4Dz − 108xY|`,
the `star` value is nonnegative. -/
theorem piece_star {x z Y s : ℝ} (hs : s ^ 2 = 5) (hs1 : 2 < s) (hs2 : s < 9 / 4) (hx0 : 0 ≤ x)
    (hx : 3 * x ≤ 1) (hz0 : 0 ≤ z) (hz : z ≤ 1)
    (hc1 : bS x s Y ≤ 4 * (5 - 9 * x ^ 2) * z + 108 * x * Y)
    (hc2 : 4 * (5 - 9 * x ^ 2) * z - 108 * x * Y ≤ bS x s Y)
    (hc3 : 108 * x * Y - 4 * (5 - 9 * x ^ 2) * z ≤ bS x s Y) :
    0 ≤ gS x z s Y := by
  set D := 5 - 9 * x ^ 2 with hD
  have hD4 : 4 ≤ D := by nlinarith
  have hDpos : 0 < D := by linarith
  set E := s * (D ^ 2) + D * (D - 4) - 4 * D * z with hE
  have hBE : ∀ t, bS x s t = E + 4 * D * z - 36 * s * t := by
    intro t; simp only [bS, hE, hD]; ring
  have hk1 : 0 < 36 * s + 108 * x := by linarith
  have hk2 : 0 < 36 * s - 108 * x := by linarith
  -- the admissible interval `[Y₀, Yu]`
  set Y₀ := E / (36 * s + 108 * x) with hY₀
  set Y₂ := E / (36 * s - 108 * x) with hY₂
  set Y₃ := (E + 8 * D * z) / (36 * s + 108 * x) with hY₃
  set Yu := min Y₂ Y₃ with hYu
  rw [hBE] at hc1 hc2 hc3
  have hE0 : 0 ≤ E := by nlinarith
  have hY0nn : 0 ≤ Y₀ := div_nonneg hE0 hk1.le
  have hlo : Y₀ ≤ Y := by rw [hY₀, div_le_iff₀ hk1]; linarith
  have hup2 : Y ≤ Y₂ := by rw [hY₂, le_div_iff₀ hk2]; linarith
  have hup3 : Y ≤ Y₃ := by rw [hY₃, le_div_iff₀ hk1]; linarith
  have hup : Y ≤ Yu := le_min hup2 hup3
  have hY₀u : Y₀ ≤ Yu := hlo.trans hup
  have hYunn : 0 ≤ Yu := hY0nn.trans hY₀u
  -- value at the lower end
  have hg0 : 0 ≤ gS x z s Y₀ := by
    have hb : bS x s Y₀ = 4 * D * z + 108 * x * Y₀ := by
      rw [hBE]
      have : (36 * s + 108 * x) * Y₀ = E := by rw [hY₀]; field_simp
      linarith
    rw [gS_of_anti hb]
    exact mul_nonneg (by positivity) (piece_anti hs hs1 hs2 hx0 hx hz0 hz hY0nn hb.ge)
  -- value at the upper end
  have hgu : 0 ≤ gS x z s Yu := by
    have h2 : (36 * s - 108 * x) * Y₂ = E := by rw [hY₂]; field_simp
    have h3 : (36 * s + 108 * x) * Y₃ = E + 8 * D * z := by rw [hY₃]; field_simp
    have hu2 : Yu ≤ Y₂ := min_le_left _ _
    have hu3 : Yu ≤ Y₃ := min_le_right _ _
    have hc2u : 4 * D * z - 108 * x * Yu ≤ bS x s Yu := by
      rw [hBE]; nlinarith
    have hc3u : 108 * x * Yu - 4 * D * z ≤ bS x s Yu := by
      rw [hBE]; nlinarith
    have hprod : (bS x s Yu - (4 * D * z - 108 * x * Yu)) *
        (bS x s Yu - (108 * x * Yu - 4 * D * z)) = 0 := by
      rw [hBE]
      rcases min_choice Y₂ Y₃ with h | h
      · rw [hYu, h]
        have : E + 4 * D * z - 36 * s * Y₂ - (4 * D * z - 108 * x * Y₂) = 0 := by linarith
        rw [this, zero_mul]
      · rw [hYu, h]
        have : E + 4 * D * z - 36 * s * Y₃ - (108 * x * Y₃ - 4 * D * z) = 0 := by linarith
        rw [this, mul_zero]
    rw [gS_of_aligned hprod]
    exact mul_nonneg (by positivity) (piece_aligned hs hs1 hs2 hx0 hx hz0 hz hc2u hc3u)
  -- concavity between the two ends
  have hconc := gS_concave x z s hs Y₀ Y Yu
  have hlead : 0 ≤ 6480 - 162 * D - 11664 * x ^ 2 := by nlinarith
  have hprod3 : 0 ≤ (Y - Y₀) * (Yu - Y) * (Yu - Y₀) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hlo) (sub_nonneg.2 hup)) (sub_nonneg.2 hY₀u)
  rcases eq_or_lt_of_le hY₀u with heq | hlt
  · have : Y = Y₀ := le_antisymm (heq ▸ hup) hlo
    rw [this]; exact hg0
  · have h1 : 0 ≤ (Yu - Y) * gS x z s Y₀ := mul_nonneg (sub_nonneg.2 hup) hg0
    have h2 : 0 ≤ (Y - Y₀) * gS x z s Yu := mul_nonneg (sub_nonneg.2 hlo) hgu
    have h3 : 0 ≤ (Yu - Y₀) * gS x z s Y := by linarith [mul_nonneg hlead hprod3]
    exact (mul_nonneg_iff_of_pos_left (sub_pos.2 hlt)).1 h3

/-- **The real form.** With `R = Re(a₁ a₃ ā₂²)` bounded below by the moduli (`hT`) and by `star`
squared (`hS`), and `B ≥ |4Dz − 108xY|`, the determinant margin of `M(a)` at `ρ = 6/5` is
nonnegative. -/
theorem reduce_real {x z Y s R : ℝ} (hs : s ^ 2 = 5) (hs1 : 2 < s) (hs2 : s < 9 / 4)
    (hx0 : 0 ≤ x) (hx : 3 * x ≤ 1) (hz0 : 0 ≤ z) (hz : z ≤ 1) (hY : 0 ≤ Y)
    (hT : -(x * Y * z) ≤ R)
    (hS : 16 * (5 - 9 * x ^ 2) ^ 2 * z ^ 2 + 11664 * x ^ 2 * Y ^ 2 - bS x s Y ^ 2 ≤
      864 * (5 - 9 * x ^ 2) * R)
    (hc2 : 4 * (5 - 9 * x ^ 2) * z - 108 * x * Y ≤ bS x s Y)
    (hc3 : 108 * x * Y - 4 * (5 - 9 * x ^ 2) * z ≤ bS x s Y) :
    0 ≤ (36 / 25) ^ 2 - 36 / 25 * (6 * x ^ 2 + 3 / 2 * Y + 2 / 3 * z ^ 2) + 4 * x ^ 2 * z ^ 2 +
      9 / 16 * Y ^ 2 + 3 * R := by
  by_cases hA : 4 * (5 - 9 * x ^ 2) * z + 108 * x * Y ≤ bS x s Y
  · have h := piece_anti hs hs1 hs2 hx0 hx hz0 hz hY hA
    nlinarith
  · rw [not_le] at hA
    have h := piece_star hs hs1 hs2 hx0 hx hz0 hz hA.le hc2 hc3
    unfold gS phiS at h
    have hD : 0 < 5 - 9 * x ^ 2 := by nlinarith
    have h2 : 0 ≤ 288 * (5 - 9 * x ^ 2) * ((36 / 25) ^ 2 - 36 / 25 *
        (6 * x ^ 2 + 3 / 2 * Y + 2 / 3 * z ^ 2) + 4 * x ^ 2 * z ^ 2 + 9 / 16 * Y ^ 2 + 3 * R) := by
      nlinarith
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h2

end TridiscTetrablockParrott.Tridisc
