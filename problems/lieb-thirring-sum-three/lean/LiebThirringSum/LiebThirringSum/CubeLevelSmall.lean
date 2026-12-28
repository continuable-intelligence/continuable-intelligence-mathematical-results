import LiebThirringSum.CubeLevelRise

set_option autoImplicit false

/-!
# The cube level sum on the small range: power laws of the ground level

For `t > 0` the ground level of the unit well is `d_1(t) = t sin² v` with `√t = 2 v / cos v`,
`v ∈ (0, π/2)` (`exists_wellGround`). A bound `sin v ^ m * cos v ≤ b v` on `(0, 1]` gives the
power law `d_1(t)^m ≤ (b²/4) t^(m+1)` at every depth with `√t ≤ 192/53`, since `√t ≤ 192/53`
forces `v ≤ 1` (`wellDepth_one_pow_le`). The bounds for `m = 2, 3, 4` follow from
`sin v ≤ v (1 - 47 v²/300)`, `cos v ≤ 1 - 43 v²/96` and one Bernstein certificate on `[0, 1]`
each. The exponents `3/2, 4/3, 5/4` of the three layers multiply to `5/2`:

  `d_1(d_1(d_1(g))) ≤ (25137/4000000) g² √g`  for `√g ≤ 192/53`,

and `15 π² · 25137/4000000 < 1`. On `(π², (3379/1000)²]` the sum `B(g)` has the two terms
`d_1(d_1(d_1(g))) + d_1(d_1(d_2(g)))` with `d_2(g) < g - π²`, so `B(g) ≤ g^(5/2)/(15π²)` for
every `0 < g ≤ (3379/1000)²`; with `cubeLevelSum_le_of_ge_3379` this holds for every `g > 0`.

* `sin_le_cubic_of_le_one`, `cos_le_quadratic_of_le_one`, `sin_pow_mul_cos_le_of_poly`;
* `sin_sq_mul_cos_le`, `sin_cube_mul_cos_le`, `sin_pow_four_mul_cos_le`;
* `wellDepth_one_pow_le`, `wellDepth_one_sq_le`, `wellDepth_one_cube_le`,
  `wellDepth_one_pow_four_le`, `wellDepth_one_mem`;
* `wellDepth_one_one_le`, `wellDepth_one_one_one_le`;
* `cubeLevelSum_le_of_le_pi_sq`, `cubeLevelSum_le_of_le_3379`, `cubeLevelSum_le_five_halves`.
-/

open Real Set

namespace LiebThirringSum

/-- `sin v ≤ v (1 - 47 v² / 300)` on `[0, 1]`. -/
theorem sin_le_cubic_of_le_one {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    sin v ≤ v * (1 - 47 / 300 * v ^ 2) := by
  have h := sin_bound (x := v) (by rw [abs_of_nonneg hv0]; exact hv1)
  rw [abs_of_nonneg hv0] at h
  have h1 := (abs_le.mp h).2
  have h5 : v ^ 5 ≤ v ^ 3 := pow_le_pow_of_le_one hv0 hv1 (by norm_num)
  have e : v * (1 - 47 / 300 * v ^ 2) = v - v ^ 3 / 6 + v ^ 3 / 100 := by ring
  rw [e]
  linarith

/-- `cos v ≤ 1 - 43 v² / 96` on `[0, 1]`. -/
theorem cos_le_quadratic_of_le_one {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    cos v ≤ 1 - 43 / 96 * v ^ 2 := by
  have h := cos_bound (x := v) (by rw [abs_of_nonneg hv0]; exact hv1)
  rw [abs_of_nonneg hv0] at h
  have h1 := (abs_le.mp h).2
  have h4 : v ^ 4 ≤ v ^ 2 := pow_le_pow_of_le_one hv0 hv1 (by norm_num)
  linarith

/-- If `v^m (1 - 47 v²/300)^m (1 - 43 v²/96) ≤ b v` on `[0, 1]`, then `sin v ^ m * cos v ≤ b v`. -/
theorem sin_pow_mul_cos_le_of_poly (m : ℕ) {b v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hpoly : v ^ m * (1 - 47 / 300 * v ^ 2) ^ m * (1 - 43 / 96 * v ^ 2) ≤ b * v) :
    sin v ^ m * cos v ≤ b * v := by
  have hpi : (1 : ℝ) ≤ π / 2 := by linarith [pi_gt_three]
  have hs0 : 0 ≤ sin v := sin_nonneg_of_nonneg_of_le_pi hv0 (by linarith)
  have hc0 : 0 ≤ cos v := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hv2 : v ^ 2 ≤ 1 := pow_le_one₀ hv0 hv1
  have ha0 : 0 ≤ v * (1 - 47 / 300 * v ^ 2) := mul_nonneg hv0 (by linarith)
  have hs := sin_le_cubic_of_le_one hv0 hv1
  have hc := cos_le_quadratic_of_le_one hv0 hv1
  calc sin v ^ m * cos v ≤ (v * (1 - 47 / 300 * v ^ 2)) ^ m * (1 - 43 / 96 * v ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ hs0 hs m) hc hc0 (pow_nonneg ha0 m)
    _ = v ^ m * (1 - 47 / 300 * v ^ 2) ^ m * (1 - 43 / 96 * v ^ 2) := by rw [mul_pow]
    _ ≤ b * v := hpoly

/-- `sin² v cos v ≤ (49/100) v` on `[0, 1]`. -/
theorem sin_sq_mul_cos_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    sin v ^ 2 * cos v ≤ 49 / 100 * v := by
  refine sin_pow_mul_cos_le_of_poly 2 hv0 hv1 ?_
  have hcert : ∀ y : ℝ, 0 ≤ y → 0 ≤ v * (
      (49 / 100 : ℝ) * y ^ 11 +
      (439 / 100 : ℝ) * v * y ^ 10 +
      (339 / 20 : ℝ) * v ^ 2 * y ^ 9 +
      (29289 / 800 : ℝ) * v ^ 3 * y ^ 8 +
      (4779 / 100 : ℝ) * v ^ 4 * y ^ 7 +
      (4503613 / 120000 : ℝ) * v ^ 5 * y ^ 6 +
      (320413 / 20000 : ℝ) * v ^ 6 * y ^ 5 +
      (21817027 / 8640000 : ℝ) * v ^ 7 * y ^ 4 +
      (488467 / 2160000 : ℝ) * v ^ 8 * y ^ 3 +
      (1234927 / 1440000 : ℝ) * v ^ 9 * y ^ 2 +
      (1154791 / 2160000 : ℝ) * v ^ 10 * y +
      (841123 / 8640000 : ℝ) * v ^ 11) := fun y hy => by positivity
  have key : 49 / 100 * v - v ^ 2 * (1 - 47 / 300 * v ^ 2) ^ 2 * (1 - 43 / 96 * v ^ 2) = v * (
      (49 / 100 : ℝ) * (1 - v) ^ 11 +
      (439 / 100 : ℝ) * v * (1 - v) ^ 10 +
      (339 / 20 : ℝ) * v ^ 2 * (1 - v) ^ 9 +
      (29289 / 800 : ℝ) * v ^ 3 * (1 - v) ^ 8 +
      (4779 / 100 : ℝ) * v ^ 4 * (1 - v) ^ 7 +
      (4503613 / 120000 : ℝ) * v ^ 5 * (1 - v) ^ 6 +
      (320413 / 20000 : ℝ) * v ^ 6 * (1 - v) ^ 5 +
      (21817027 / 8640000 : ℝ) * v ^ 7 * (1 - v) ^ 4 +
      (488467 / 2160000 : ℝ) * v ^ 8 * (1 - v) ^ 3 +
      (1234927 / 1440000 : ℝ) * v ^ 9 * (1 - v) ^ 2 +
      (1154791 / 2160000 : ℝ) * v ^ 10 * (1 - v) +
      (841123 / 8640000 : ℝ) * v ^ 11) := by ring
  have h := hcert (1 - v) (by linarith)
  rw [← key] at h
  linarith

/-- `sin³ v cos v ≤ (9/25) v` on `[0, 1]`. -/
theorem sin_cube_mul_cos_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    sin v ^ 3 * cos v ≤ 9 / 25 * v := by
  refine sin_pow_mul_cos_le_of_poly 3 hv0 hv1 ?_
  have hcert : ∀ y : ℝ, 0 ≤ y → 0 ≤ v * (
      (9 / 25 : ℝ) * y ^ 10 +
      (18 / 5 : ℝ) * v * y ^ 9 +
      (76 / 5 : ℝ) * v ^ 2 * y ^ 8 +
      (176 / 5 : ℝ) * v ^ 3 * y ^ 7 +
      (116443 / 2400 : ℝ) * v ^ 4 * y ^ 6 +
      (16091 / 400 : ℝ) * v ^ 5 * y ^ 5 +
      (4580303 / 240000 : ℝ) * v ^ 6 * y ^ 4 +
      (265303 / 60000 : ℝ) * v ^ 7 * y ^ 3 +
      (64940809 / 216000000 : ℝ) * v ^ 8 * y ^ 2 +
      (4810009 / 108000000 : ℝ) * v ^ 9 * y +
      (74823319 / 2592000000 : ℝ) * v ^ 10) := fun y hy => by positivity
  have key : 9 / 25 * v - v ^ 3 * (1 - 47 / 300 * v ^ 2) ^ 3 * (1 - 43 / 96 * v ^ 2) = v * (
      (9 / 25 : ℝ) * (1 - v) ^ 10 +
      (18 / 5 : ℝ) * v * (1 - v) ^ 9 +
      (76 / 5 : ℝ) * v ^ 2 * (1 - v) ^ 8 +
      (176 / 5 : ℝ) * v ^ 3 * (1 - v) ^ 7 +
      (116443 / 2400 : ℝ) * v ^ 4 * (1 - v) ^ 6 +
      (16091 / 400 : ℝ) * v ^ 5 * (1 - v) ^ 5 +
      (4580303 / 240000 : ℝ) * v ^ 6 * (1 - v) ^ 4 +
      (265303 / 60000 : ℝ) * v ^ 7 * (1 - v) ^ 3 +
      (64940809 / 216000000 : ℝ) * v ^ 8 * (1 - v) ^ 2 +
      (4810009 / 108000000 : ℝ) * v ^ 9 * (1 - v) +
      (74823319 / 2592000000 : ℝ) * v ^ 10) := by ring
  have h := hcert (1 - v) (by linarith)
  rw [← key] at h
  linarith

/-- `sin⁴ v cos v ≤ (57/200) v` on `[0, 1]`. -/
theorem sin_pow_four_mul_cos_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    sin v ^ 4 * cos v ≤ 57 / 200 * v := by
  refine sin_pow_mul_cos_le_of_poly 4 hv0 hv1 ?_
  have hcert : ∀ y : ℝ, 0 ≤ y → 0 ≤ v * (
      (57 / 200 : ℝ) * y ^ 13 +
      (741 / 200 : ℝ) * v * y ^ 12 +
      (2223 / 100 : ℝ) * v ^ 2 * y ^ 11 +
      (8051 / 100 : ℝ) * v ^ 3 * y ^ 10 +
      (7751 / 40 : ℝ) * v ^ 4 * y ^ 9 +
      (774887 / 2400 : ℝ) * v ^ 5 * y ^ 8 +
      (113297 / 300 : ℝ) * v ^ 6 * y ^ 7 +
      (55569667 / 180000 : ℝ) * v ^ 7 * y ^ 6 +
      (1724039 / 10000 : ℝ) * v ^ 8 * y ^ 5 +
      (6767038193 / 108000000 : ℝ) * v ^ 9 * y ^ 4 +
      (363226193 / 27000000 : ℝ) * v ^ 10 * y ^ 3 +
      (22347754613 / 16200000000 : ℝ) * v ^ 11 * y ^ 2 +
      (358778813 / 8100000000 : ℝ) * v ^ 12 * y +
      (4466939707 / 777600000000 : ℝ) * v ^ 13) := fun y hy => by positivity
  have key : 57 / 200 * v - v ^ 4 * (1 - 47 / 300 * v ^ 2) ^ 4 * (1 - 43 / 96 * v ^ 2) = v * (
      (57 / 200 : ℝ) * (1 - v) ^ 13 +
      (741 / 200 : ℝ) * v * (1 - v) ^ 12 +
      (2223 / 100 : ℝ) * v ^ 2 * (1 - v) ^ 11 +
      (8051 / 100 : ℝ) * v ^ 3 * (1 - v) ^ 10 +
      (7751 / 40 : ℝ) * v ^ 4 * (1 - v) ^ 9 +
      (774887 / 2400 : ℝ) * v ^ 5 * (1 - v) ^ 8 +
      (113297 / 300 : ℝ) * v ^ 6 * (1 - v) ^ 7 +
      (55569667 / 180000 : ℝ) * v ^ 7 * (1 - v) ^ 6 +
      (1724039 / 10000 : ℝ) * v ^ 8 * (1 - v) ^ 5 +
      (6767038193 / 108000000 : ℝ) * v ^ 9 * (1 - v) ^ 4 +
      (363226193 / 27000000 : ℝ) * v ^ 10 * (1 - v) ^ 3 +
      (22347754613 / 16200000000 : ℝ) * v ^ 11 * (1 - v) ^ 2 +
      (358778813 / 8100000000 : ℝ) * v ^ 12 * (1 - v) +
      (4466939707 / 777600000000 : ℝ) * v ^ 13) := by ring
  have h := hcert (1 - v) (by linarith)
  rw [← key] at h
  linarith

/-- The power law of the ground level: if `sin v ^ m * cos v ≤ b v` on `(0, 1]`, then
`d_1(t)^m ≤ (b²/4) t^(m+1)` at every depth `t` with `√t ≤ 192/53`. -/
theorem wellDepth_one_pow_le (m : ℕ) {t b : ℝ} (ht : 0 < t) (htU : √t ≤ 192 / 53)
    (hlaw : ∀ v : ℝ, 0 < v → v ≤ 1 → sin v ^ m * cos v ≤ b * v) :
    wellDepth t 1 ^ m ≤ b ^ 2 / 4 * t ^ (m + 1) := by
  obtain ⟨v, ⟨hv0, hv1⟩, hsq, _, hdepth⟩ := exists_wellGround ht
  have hc : 0 < cos v := cos_pos_of_mem_Ioo ⟨by linarith, hv1⟩
  have hcne : cos v ≠ 0 := hc.ne'
  have hvle : v ≤ 1 := by
    by_contra hnot
    have hlt : 1 < v := not_le.mp hnot
    have hcos1 : cos 1 ≤ 53 / 96 := by
      have h := cos_bound (x := 1) (by norm_num)
      have h1 := (abs_le.mp h).2
      norm_num at h1
      linarith
    have hcv : cos v < cos 1 :=
      cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [pi_pos]) hlt
    have hgt : 192 / 53 < 2 * v / cos v := by
      rw [lt_div_iff₀ hc]
      linarith
    linarith
  have hs0 : 0 ≤ sin v := sin_nonneg_of_nonneg_of_le_pi hv0.le (by linarith [pi_pos])
  have hP := hlaw v hv0 hvle
  have hprod0 : 0 ≤ sin v ^ m * cos v := by positivity
  have ht' : t = (2 * v / cos v) ^ 2 := by rw [← hsq, sq_sqrt ht.le]
  have h2 : (sin v ^ m * cos v) ^ 2 ≤ (b * v) ^ 2 := pow_le_pow_left₀ hprod0 hP 2
  have key : (sin v ^ m) ^ 2 ≤ b ^ 2 / 4 * t := by
    have e1 : b ^ 2 / 4 * t = (b * v) ^ 2 / cos v ^ 2 := by
      rw [ht', div_pow]
      ring
    have e2 : (sin v ^ m) ^ 2 = (sin v ^ m * cos v) ^ 2 / cos v ^ 2 := by
      rw [mul_pow, mul_div_assoc, div_self (pow_ne_zero 2 hcne), mul_one]
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h2 (by positivity)
  calc wellDepth t 1 ^ m = t ^ m * (sin v ^ m) ^ 2 := by rw [hdepth]; ring
    _ ≤ t ^ m * (b ^ 2 / 4 * t) := by gcongr
    _ = b ^ 2 / 4 * t ^ (m + 1) := by ring

theorem wellDepth_one_sq_le {t : ℝ} (ht : 0 < t) (htU : √t ≤ 192 / 53) :
    wellDepth t 1 ^ 2 ≤ 2401 / 40000 * t ^ 3 := by
  have h := wellDepth_one_pow_le 2 ht htU fun _ hv0 hv1 => sin_sq_mul_cos_le hv0.le hv1
  calc wellDepth t 1 ^ 2 ≤ (49 / 100) ^ 2 / 4 * t ^ (2 + 1) := h
    _ = 2401 / 40000 * t ^ 3 := by norm_num

theorem wellDepth_one_cube_le {t : ℝ} (ht : 0 < t) (htU : √t ≤ 192 / 53) :
    wellDepth t 1 ^ 3 ≤ 81 / 2500 * t ^ 4 := by
  have h := wellDepth_one_pow_le 3 ht htU fun _ hv0 hv1 => sin_cube_mul_cos_le hv0.le hv1
  calc wellDepth t 1 ^ 3 ≤ (9 / 25) ^ 2 / 4 * t ^ (3 + 1) := h
    _ = 81 / 2500 * t ^ 4 := by norm_num

theorem wellDepth_one_pow_four_le {t : ℝ} (ht : 0 < t) (htU : √t ≤ 192 / 53) :
    wellDepth t 1 ^ 4 ≤ 3249 / 160000 * t ^ 5 := by
  have h := wellDepth_one_pow_le 4 ht htU fun _ hv0 hv1 => sin_pow_four_mul_cos_le hv0.le hv1
  calc wellDepth t 1 ^ 4 ≤ (57 / 200) ^ 2 / 4 * t ^ (4 + 1) := h
    _ = 3249 / 160000 * t ^ 5 := by norm_num

theorem wellDepth_one_mem {t : ℝ} (ht : 0 < t) (htU : √t ≤ 192 / 53) :
    0 < wellDepth t 1 ∧ wellDepth t 1 < t ∧ √(wellDepth t 1) ≤ 192 / 53 := by
  have h1 := one_le_wellCount ht
  have hlt := wellDepth_lt ht le_rfl h1
  exact ⟨wellDepth_pos ht le_rfl h1, hlt, (sqrt_le_sqrt hlt.le).trans htU⟩

/-- Two ground layers: `d_1(d_1(x)) ≤ (441/10000) x²` for `√x ≤ 192/53`. -/
theorem wellDepth_one_one_le {x : ℝ} (hx : 0 < x) (hxU : √x ≤ 192 / 53) :
    wellDepth (wellDepth x 1) 1 ≤ 441 / 10000 * x ^ 2 := by
  obtain ⟨hy0, -, hyU⟩ := wellDepth_one_mem hx hxU
  obtain ⟨hz0, -, -⟩ := wellDepth_one_mem hy0 hyU
  have h3 := wellDepth_one_cube_le hx hxU
  have h2 := wellDepth_one_sq_le hy0 hyU
  have hsq : wellDepth (wellDepth x 1) 1 ^ 2 ≤ (441 / 10000 * x ^ 2) ^ 2 := by
    calc wellDepth (wellDepth x 1) 1 ^ 2 ≤ 2401 / 40000 * wellDepth x 1 ^ 3 := h2
      _ ≤ 2401 / 40000 * (81 / 2500 * x ^ 4) := by gcongr
      _ = (441 / 10000 * x ^ 2) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hz0.le (by positivity) two_ne_zero).mp hsq

/-- Three ground layers: the exponents `5/4`, `4/3`, `3/2` multiply to `5/2`, so
`d_1(d_1(d_1(g))) ≤ (25137/4000000) g² √g` for `√g ≤ 192/53`. -/
theorem wellDepth_one_one_one_le {g : ℝ} (hg : 0 < g) (hgU : √g ≤ 192 / 53) :
    wellDepth (wellDepth (wellDepth g 1) 1) 1 ≤ 25137 / 4000000 * (g ^ 2 * √g) := by
  obtain ⟨h10, -, h1U⟩ := wellDepth_one_mem hg hgU
  obtain ⟨h20, -, h2U⟩ := wellDepth_one_mem h10 h1U
  obtain ⟨h30, -, -⟩ := wellDepth_one_mem h20 h2U
  have h4 := wellDepth_one_pow_four_le hg hgU
  have h3 := wellDepth_one_cube_le h10 h1U
  have h2 := wellDepth_one_sq_le h20 h2U
  have hs : √g ^ 2 = g := sq_sqrt hg.le
  have hsq : wellDepth (wellDepth (wellDepth g 1) 1) 1 ^ 2 ≤
      (25137 / 4000000 * (g ^ 2 * √g)) ^ 2 := by
    calc wellDepth (wellDepth (wellDepth g 1) 1) 1 ^ 2
        ≤ 2401 / 40000 * wellDepth (wellDepth g 1) 1 ^ 3 := h2
      _ ≤ 2401 / 40000 * (81 / 2500 * wellDepth g 1 ^ 4) := by gcongr
      _ ≤ 2401 / 40000 * (81 / 2500 * (3249 / 160000 * g ^ 5)) := by gcongr
      _ = (25137 / 4000000) ^ 2 * (g ^ 2) ^ 2 * √g ^ 2 := by rw [hs]; ring
      _ = (25137 / 4000000 * (g ^ 2 * √g)) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ h30.le (by positivity) two_ne_zero).mp hsq

theorem rpow_five_halves_eq_sq_mul_sqrt {g : ℝ} (hg : 0 < g) :
    g ^ ((5 : ℝ) / 2) = g ^ 2 * √g := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add hg]
  norm_num

/-- The cube inequality for `0 < g ≤ π²`, where `B(g) = d_1(d_1(d_1(g)))`. -/
theorem cubeLevelSum_le_of_le_pi_sq {g : ℝ} (hg : 0 < g) (hgp : g ≤ π ^ 2) :
    cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  rw [cubeLevelSum_eq_of_le hg hgp, rpow_five_halves_eq_sq_mul_sqrt hg]
  have hpiU := pi_lt_d4_div
  have hspi : √g ≤ π := by
    calc √g ≤ √(π ^ 2) := sqrt_le_sqrt hgp
      _ = π := sqrt_sq pi_pos.le
  have hB := wellDepth_one_one_one_le hg (by linarith)
  have hX : 0 ≤ g ^ 2 * √g := by positivity
  have hP : 15 * π ^ 2 ≤ 15 * (31416 / 10000) ^ 2 := by nlinarith [pi_pos]
  have hK : (25137 / 4000000 : ℝ) * (15 * (31416 / 10000) ^ 2) ≤ 1 := by norm_num
  rw [le_div_iff₀ (by positivity)]
  calc wellDepth (wellDepth (wellDepth g 1) 1) 1 * (15 * π ^ 2)
      ≤ 25137 / 4000000 * (g ^ 2 * √g) * (15 * π ^ 2) :=
        mul_le_mul_of_nonneg_right hB (by positivity)
    _ ≤ 25137 / 4000000 * (g ^ 2 * √g) * (15 * (31416 / 10000) ^ 2) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ g ^ 2 * √g := by nlinarith

/-- The cube inequality for `0 < g ≤ (3379/1000)²`: on `(π², (3379/1000)²]` the sum has the
two terms `d_1(d_1(d_1(g))) + d_1(d_1(d_2(g)))` and `d_2(g) < g - π²`. -/
theorem cubeLevelSum_le_of_le_3379 {g : ℝ} (hg : 0 < g) (hgU : g ≤ (3379 / 1000) ^ 2) :
    cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  rcases le_or_gt g (π ^ 2) with hgp | hgp
  · exact cubeLevelSum_le_of_le_pi_sq hg hgp
  have hpiL := pi_gt_d4_div
  have hpiU := pi_lt_d4_div
  have hpi2 : (9869 / 1000 : ℝ) ≤ π ^ 2 := by nlinarith
  have hsU : √g ≤ 3379 / 1000 := by
    calc √g ≤ √((3379 / 1000) ^ 2) := sqrt_le_sqrt hgU
      _ = 3379 / 1000 := sqrt_sq (by norm_num)
  have hs : √g ≤ 192 / 53 := by linarith
  have hspi : π < √g := (lt_sqrt pi_pos.le).2 hgp
  have h2c : 2 ≤ wellCount g := by
    rw [le_wellCount_iff (by norm_num)]
    norm_num
    exact hspi
  have h3c : ¬ 3 ≤ wellCount g := by
    rw [le_wellCount_iff (by norm_num)]
    norm_num
    linarith
  have hcount : wellCount g = 2 := by omega
  obtain ⟨h10, h1lt, h1U⟩ := wellDepth_one_mem hg hs
  have h4 := wellDepth_one_pow_four_le hg hs
  have h1p : wellDepth g 1 ≤ π ^ 2 := by
    by_contra hnot
    have h : π ^ 2 < wellDepth g 1 := not_le.mp hnot
    have h8 : (9869 / 1000 : ℝ) ^ 4 ≤ wellDepth g 1 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 4
    have hg5 : g ^ 5 ≤ ((3379 / 1000) ^ 2) ^ 5 := pow_le_pow_left₀ hg.le hgU 5
    norm_num at h8 hg5
    linarith
  obtain ⟨h20, h2lt, -⟩ := wellDepth_one_mem h10 h1U
  have hx0 : 0 < wellDepth g 2 := wellDepth_pos hg (by norm_num) h2c
  have hk := (wellRoot_mem_Ioo hg (by norm_num) h2c).1
  norm_num at hk
  have hxlt : wellDepth g 2 < g - π ^ 2 := by
    rw [wellDepth]
    nlinarith [pi_pos]
  have hxp : wellDepth g 2 ≤ π ^ 2 := by nlinarith
  have hxU : √(wellDepth g 2) ≤ 192 / 53 := by
    calc √(wellDepth g 2) ≤ √g := sqrt_le_sqrt (by nlinarith [pi_pos])
      _ ≤ 192 / 53 := hs
  obtain ⟨hy0, hylt, -⟩ := wellDepth_one_mem hx0 hxU
  have c11 : wellCount (wellDepth g 1) = 1 := wellCount_eq_one h10 h1p
  have c12 : wellCount (wellDepth (wellDepth g 1) 1) = 1 := wellCount_eq_one h20 (by linarith)
  have c21 : wellCount (wellDepth g 2) = 1 := wellCount_eq_one hx0 hxp
  have c22 : wellCount (wellDepth (wellDepth g 2) 1) = 1 := wellCount_eq_one hy0 (by linarith)
  have hI : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [cubeLevelSum, hcount, hI, Finset.sum_pair (by norm_num)]
  simp only [c11, c12, c21, c22, Finset.Icc_self, Finset.sum_singleton]
  rw [rpow_five_halves_eq_sq_mul_sqrt hg]
  have hB := wellDepth_one_one_one_le hg hs
  have hE := wellDepth_one_one_le hx0 hxU
  have hxx : wellDepth g 2 ^ 2 ≤ (1548641 / 1000000) ^ 2 := by
    have hxc : wellDepth g 2 ≤ 1548641 / 1000000 := by nlinarith
    exact pow_le_pow_left₀ hx0.le hxc 2
  have hX : (31415 / 10000 : ℝ) ^ 5 ≤ g ^ 2 * √g := by
    have hg2 : (π ^ 2) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) hgp.le 2
    have hp5 : (31415 / 10000 : ℝ) ^ 5 ≤ π ^ 5 := pow_le_pow_left₀ (by norm_num) hpiL.le 5
    calc (31415 / 10000 : ℝ) ^ 5 ≤ π ^ 5 := hp5
      _ = (π ^ 2) ^ 2 * π := by ring
      _ ≤ g ^ 2 * √g := mul_le_mul hg2 hspi.le pi_pos.le (by positivity)
  have hP : 15 * π ^ 2 ≤ 15 * (31416 / 10000) ^ 2 := by nlinarith [pi_pos]
  have hsum : wellDepth (wellDepth (wellDepth g 1) 1) 1 + wellDepth (wellDepth (wellDepth g 2) 1) 1
      ≤ 25137 / 4000000 * (g ^ 2 * √g) + 441 / 10000 * (1548641 / 1000000) ^ 2 := by
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc (wellDepth (wellDepth (wellDepth g 1) 1) 1 + wellDepth (wellDepth (wellDepth g 2) 1) 1) *
        (15 * π ^ 2)
      ≤ (25137 / 4000000 * (g ^ 2 * √g) + 441 / 10000 * (1548641 / 1000000) ^ 2) *
        (15 * π ^ 2) := mul_le_mul_of_nonneg_right hsum (by positivity)
    _ ≤ (25137 / 4000000 * (g ^ 2 * √g) + 441 / 10000 * (1548641 / 1000000) ^ 2) *
        (15 * (31416 / 10000) ^ 2) := mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ g ^ 2 * √g := by
        norm_num at hX ⊢
        linarith

/-- The cube level bound: `B(g) ≤ g^(5/2)/(15 π²)` for every `g > 0`. -/
theorem cubeLevelSum_le_five_halves {g : ℝ} (hg : 0 < g) :
    cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  rcases le_or_gt g ((3379 / 1000) ^ 2) with h | h
  · exact cubeLevelSum_le_of_le_3379 hg h
  · exact cubeLevelSum_le_of_ge_3379 h.le

end LiebThirringSum
