import LiebThirringSum.WellLevelHalf

set_option autoImplicit false

/-!
# The cube level sum at large depth

The three layers of `B(g) = ∑_m ∑_l ∑_j d_j(d_l(d_m(g)))` are summed with the level laws of the
unit well: exponent one in the inner layer, exponents three halves and one half in the middle layer
(the inner remainder `(π/4) √s` summed over `l` is the exponent one half sum), exponents two, three
halves, one and one half in the outer layer (the three halves law enters from below, with the
negative coefficient `(2/(3π))(4/(3π) - 1/2)`). For every `g > 0`

  `B(g) ≤ g^(5/2)/(15π²) - A g² + C g √g + D g + E √g`

with `A = 5/(64π) - 1/(6π²)`, `C = 1/(24√3) + 1/24 + 1/(4π) - 8/(9π²) + 32/(27π³)`,
`D = 3/16 - 1/(6π) - π/32 + π²/256` and `E = π/32 + π²/64 + (π/4)(2/π - 1/2 + π/16)²`. Hence
`B(g) ≤ g^(5/2)/(15π²)` wherever `C g √g + D g + E √g ≤ A g²`, in particular for every `g ≥ 169`.

* `sum_sum_wellDepth_le`: the two inner layers;
* `cubeLevelSum_le_sub`: the three layers with the explicit lower-order terms;
* `cubeLevelSum_le_of_cubic`, `cubic_le_of_ge`, `cubeLevelSum_le_of_ge`.
-/

open Real

namespace LiebThirringSum

theorem rpow_three_halves_eq_mul_sqrt {s : ℝ} (hs : 0 < s) : s ^ (3 / 2 : ℝ) = s * √s := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hs, Real.rpow_one,
    ← Real.sqrt_eq_rpow]

/-- The two inner layers of the cube level sum, for every `u > 0`. -/
theorem sum_sum_wellDepth_le {u : ℝ} (hu : 0 < u) :
    ∑ l ∈ Finset.Icc 1 (wellCount u), ∑ j ∈ Finset.Icc 1 (wellCount (wellDepth u l)),
        wellDepth (wellDepth u l) j ≤
      1 / (8 * π) * u ^ 2 + (8 / (9 * π ^ 2) - 1 / (3 * π)) * (u * √u) +
        (1 / 8 + π / 16) * u + (1 / 2 - π / 8 + π ^ 2 / 64) * √u := by
  have hπ : 0 < π := pi_pos
  have hπ0 : π ≠ 0 := hπ.ne'
  have hinner : ∀ l ∈ Finset.Icc 1 (wellCount u),
      ∑ j ∈ Finset.Icc 1 (wellCount (wellDepth u l)), wellDepth (wellDepth u l) j ≤
        2 / (3 * π) * wellDepth u l ^ (3 / 2 : ℝ) + π / 4 * √(wellDepth u l) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hd := wellDepth_pos hu hl.1 hl.2
    have h := (abs_lt.1 (abs_sum_wellDepth_sub_lt hd)).2
    rw [rpow_three_halves_eq_mul_sqrt hd]
    linarith
  have h32 := (abs_lt.1 (abs_sum_rpow_wellDepth_sub_lt hu)).2
  have h12 := (abs_le.1 (abs_sum_sqrt_wellDepth_sub_le hu)).2
  calc _ ≤ ∑ l ∈ Finset.Icc 1 (wellCount u),
          (2 / (3 * π) * wellDepth u l ^ (3 / 2 : ℝ) + π / 4 * √(wellDepth u l)) :=
        Finset.sum_le_sum hinner
    _ = 2 / (3 * π) * ∑ l ∈ Finset.Icc 1 (wellCount u), wellDepth u l ^ (3 / 2 : ℝ) +
          π / 4 * ∑ l ∈ Finset.Icc 1 (wellCount u), √(wellDepth u l) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 / (3 * π) * (3 / 16 * u ^ 2 + (4 / (3 * π) - 1 / 2) * (u * √u) + 3 * π * u / 16) +
          π / 4 * (u / 4 + (2 / π - 1 / 2) * √u + π * √u / 16) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ = _ := by
        field_simp
        ring

/-- The three layers: for every `g > 0`,
`B(g) ≤ g^(5/2)/(15π²) - A g² + C g √g + D g + E √g` with the constants of the module header. -/
theorem cubeLevelSum_le_sub {g : ℝ} (hg : 0 < g) :
    cubeLevelSum g ≤ g ^ 2 * √g / (15 * π ^ 2) - (5 / (64 * π) - 1 / (6 * π ^ 2)) * g ^ 2 +
      (1 / (24 * √3) + 1 / 24 + 1 / (4 * π) - 8 / (9 * π ^ 2) + 32 / (27 * π ^ 3)) * (g * √g) +
      (3 / 16 - 1 / (6 * π) - π / 32 + π ^ 2 / 256) * g +
      (π / 32 + π ^ 2 / 64 + π / 4 * (2 / π - 1 / 2 + π / 16) ^ 2) * √g := by
  have hπ : 0 < π := pi_pos
  have hπ0 : π ≠ 0 := hπ.ne'
  have hπ3 : 3 < π := pi_gt_three
  have h3 : 0 < √3 := sqrt_pos.2 (by norm_num)
  have h30 : √3 ≠ 0 := h3.ne'
  have hmid : ∀ m ∈ Finset.Icc 1 (wellCount g),
      ∑ l ∈ Finset.Icc 1 (wellCount (wellDepth g m)),
          ∑ j ∈ Finset.Icc 1 (wellCount (wellDepth (wellDepth g m) l)),
            wellDepth (wellDepth (wellDepth g m) l) j ≤
        1 / (8 * π) * wellDepth g m ^ 2 +
          (8 / (9 * π ^ 2) - 1 / (3 * π)) * (wellDepth g m * √(wellDepth g m)) +
          (1 / 8 + π / 16) * wellDepth g m + (1 / 2 - π / 8 + π ^ 2 / 64) * √(wellDepth g m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    exact sum_sum_wellDepth_le (wellDepth_pos hg hm.1 hm.2)
  have h2 := (abs_lt.1 (abs_sum_sq_wellDepth_sub_lt hg)).2
  have h32 := (abs_lt.1 (abs_sum_rpow_wellDepth_sub_lt hg)).1
  have h1 := (abs_lt.1 (abs_sum_wellDepth_sub_lt hg)).2
  have h12 := (abs_le.1 (abs_sum_sqrt_wellDepth_sub_le hg)).2
  have hS : ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m ^ (3 / 2 : ℝ) =
      ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m * √(wellDepth g m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_Icc] at hm
    exact rpow_three_halves_eq_mul_sqrt (wellDepth_pos hg hm.1 hm.2)
  rw [hS] at h32
  have ha : 8 / (9 * π ^ 2) - 1 / (3 * π) ≤ 0 := by
    have he : 8 / (9 * π ^ 2) - 1 / (3 * π) = (8 - 3 * π) / (9 * π ^ 2) := by
      field_simp
      ring
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hb : 0 ≤ 1 / 2 - π / 8 + π ^ 2 / 64 := by nlinarith [sq_nonneg (π / 8 - 1 / 2)]
  calc cubeLevelSum g ≤ ∑ m ∈ Finset.Icc 1 (wellCount g),
        (1 / (8 * π) * wellDepth g m ^ 2 +
          (8 / (9 * π ^ 2) - 1 / (3 * π)) * (wellDepth g m * √(wellDepth g m)) +
          (1 / 8 + π / 16) * wellDepth g m + (1 / 2 - π / 8 + π ^ 2 / 64) * √(wellDepth g m)) := by
        unfold cubeLevelSum
        exact Finset.sum_le_sum hmid
    _ = 1 / (8 * π) * ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m ^ 2 +
          (8 / (9 * π ^ 2) - 1 / (3 * π)) *
            ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m * √(wellDepth g m) +
          (1 / 8 + π / 16) * ∑ m ∈ Finset.Icc 1 (wellCount g), wellDepth g m +
          (1 / 2 - π / 8 + π ^ 2 / 64) * ∑ m ∈ Finset.Icc 1 (wellCount g), √(wellDepth g m) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 1 / (8 * π) * (8 / (15 * π) * (g ^ 2 * √g) - g ^ 2 / 8 + π / (3 * √3) * (g * √g)) +
          (8 / (9 * π ^ 2) - 1 / (3 * π)) *
            (3 / 16 * g ^ 2 + (4 / (3 * π) - 1 / 2) * (g * √g) - 3 * π * g / 16) +
          (1 / 8 + π / 16) * (2 / (3 * π) * (g * √g) + π / 4 * √g) +
          (1 / 2 - π / 8 + π ^ 2 / 64) * (g / 4 + (2 / π - 1 / 2) * √g + π * √g / 16) :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
          (mul_le_mul_of_nonpos_left (by linarith) ha))
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
          (mul_le_mul_of_nonneg_left (by linarith) hb)
    _ = _ := by
        field_simp
        ring

/-- The cube level bound wherever the lower-order terms are dominated: `C g √g + D g + E √g ≤ A g²`
gives `B(g) ≤ g^(5/2)/(15π²)`. -/
theorem cubeLevelSum_le_of_cubic {g : ℝ} (hg : 0 < g)
    (hcub : (1 / (24 * √3) + 1 / 24 + 1 / (4 * π) - 8 / (9 * π ^ 2) + 32 / (27 * π ^ 3)) *
        (g * √g) + (3 / 16 - 1 / (6 * π) - π / 32 + π ^ 2 / 256) * g +
        (π / 32 + π ^ 2 / 64 + π / 4 * (2 / π - 1 / 2 + π / 16) ^ 2) * √g ≤
      (5 / (64 * π) - 1 / (6 * π ^ 2)) * g ^ 2) :
    cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hpow : g ^ ((5 : ℝ) / 2) = g ^ 2 * √g := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add hg]
    norm_num
  rw [hpow]
  have h := cubeLevelSum_le_sub hg
  linarith

/-- The lower-order terms are dominated at every `x ≥ 13` (`g = x²`): from `3.1415 < π < 3.1416`
and `1.732 < √3`, `A ≥ 797/100000`, `C ≤ 47/500`, `D ≤ 3/40`, `E ≤ 17/50`, and
`797/100000 x⁴ - (47/500) x³ - (3/40) x² - (17/50) x` has nonnegative coefficients in `x - 13`
after the factor `x`. -/
theorem cubic_le_of_ge {x : ℝ} (hx : 13 ≤ x) :
    (1 / (24 * √3) + 1 / 24 + 1 / (4 * π) - 8 / (9 * π ^ 2) + 32 / (27 * π ^ 3)) *
        (x ^ 2 * x) + (3 / 16 - 1 / (6 * π) - π / 32 + π ^ 2 / 256) * x ^ 2 +
        (π / 32 + π ^ 2 / 64 + π / 4 * (2 / π - 1 / 2 + π / 16) ^ 2) * x ≤
      (5 / (64 * π) - 1 / (6 * π ^ 2)) * (x ^ 2) ^ 2 := by
  have hπ : 0 < π := pi_pos
  have hπ0 : π ≠ 0 := hπ.ne'
  have hl : (31415 / 10000 : ℝ) < π := by
    have h := pi_gt_d4
    norm_num at h ⊢
    linarith
  have hu : π < (31416 / 10000 : ℝ) := by
    have h := pi_lt_d4
    norm_num at h ⊢
    linarith
  have hπ2u : π ^ 2 ≤ (31416 / 10000 : ℝ) ^ 2 := pow_le_pow_left₀ hπ.le hu.le 2
  have hπ3l : (31415 / 10000 : ℝ) ^ 3 ≤ π ^ 3 := pow_le_pow_left₀ (by norm_num) hl.le 3
  norm_num at hπ2u hπ3l
  have h3 : (1732 / 1000 : ℝ) < √3 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have hA : (797 / 100000 : ℝ) ≤ 5 / (64 * π) - 1 / (6 * π ^ 2) := by
    have he : 5 / (64 * π) - 1 / (6 * π ^ 2) = (30 * π - 64) / (384 * π ^ 2) := by
      field_simp
      ring
    rw [he, le_div_iff₀ (by positivity)]
    linarith
  have hC1 : 1 / (24 * √3) ≤ 125 / 5196 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hC2 : 1 / (4 * π) - 8 / (9 * π ^ 2) + 32 / (27 * π ^ 3) =
      (27 * π ^ 2 - 96 * π + 128) / (108 * π ^ 3) := by
    field_simp
    ring
  have hC3 : (27 * π ^ 2 - 96 * π + 128) / (108 * π ^ 3) ≤ 7 / 250 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hC : 1 / (24 * √3) + 1 / 24 + 1 / (4 * π) - 8 / (9 * π ^ 2) + 32 / (27 * π ^ 3) ≤
      47 / 500 := by
    linarith
  have hD1 : 625 / 11781 ≤ 1 / (6 * π) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hD : 3 / 16 - 1 / (6 * π) - π / 32 + π ^ 2 / 256 ≤ 3 / 40 := by
    linarith
  have hy0 : 0 ≤ 2 / π - 1 / 2 + π / 16 := by
    have h : 2500 / 3927 ≤ 2 / π := by
      rw [le_div_iff₀ hπ]
      linarith
    linarith
  have hyh : 2 / π - 1 / 2 + π / 16 ≤ 4000 / 6283 - 1 / 2 + 31416 / 160000 := by
    have h : 2 / π ≤ 4000 / 6283 := by
      rw [div_le_iff₀ hπ]
      linarith
    linarith
  have hEy : π / 4 * (2 / π - 1 / 2 + π / 16) ^ 2 ≤ 871 / 10000 := by
    calc π / 4 * (2 / π - 1 / 2 + π / 16) ^ 2
        ≤ 31416 / 40000 * (4000 / 6283 - 1 / 2 + 31416 / 160000) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ hy0 hyh 2) (sq_nonneg _) (by norm_num)
      _ ≤ 871 / 10000 := by norm_num
  have hE : π / 32 + π ^ 2 / 64 + π / 4 * (2 / π - 1 / 2 + π / 16) ^ 2 ≤ 17 / 50 := by
    linarith
  have hx0 : 0 ≤ x := by linarith
  have hy : 0 ≤ x - 13 := by linarith
  have hpoly : 47 / 500 * (x ^ 2 * x) + 3 / 40 * x ^ 2 + 17 / 50 * x ≤
      797 / 100000 * (x ^ 2) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hx0 hy) hy) hy, mul_nonneg (mul_nonneg hx0 hy) hy,
      mul_nonneg hx0 hy]
  have hx3 : 0 ≤ x ^ 2 * x := by positivity
  have hx2 : 0 ≤ x ^ 2 := by positivity
  have hx4 : 0 ≤ (x ^ 2) ^ 2 := by positivity
  calc _ ≤ 47 / 500 * (x ^ 2 * x) + 3 / 40 * x ^ 2 + 17 / 50 * x :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC hx3)
          (mul_le_mul_of_nonneg_right hD hx2)) (mul_le_mul_of_nonneg_right hE hx0)
    _ ≤ 797 / 100000 * (x ^ 2) ^ 2 := hpoly
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hx4

/-- The cube level bound for every `g ≥ 169`: `B(g) ≤ g^(5/2)/(15π²)`. -/
theorem cubeLevelSum_le_of_ge {g : ℝ} (hg : 169 ≤ g) :
    cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hg0 : 0 < g := by linarith
  have h13 : (13 : ℝ) ≤ √g := by
    have h := sqrt_le_sqrt hg
    rwa [show (169 : ℝ) = 13 ^ 2 by norm_num, sqrt_sq (by norm_num)] at h
  have h := cubic_le_of_ge h13
  rw [sq_sqrt hg0.le] at h
  exact cubeLevelSum_le_of_cubic hg0 h

end LiebThirringSum
