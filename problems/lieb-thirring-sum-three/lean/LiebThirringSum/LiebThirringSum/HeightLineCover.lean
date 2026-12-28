import LiebThirringSum.StationaryLevel

/-!
# The whole height line of the trapezoid family

On the height line `a = 3/26` of the trapezoid family `φ_{A,a}` (the line of the soft box
`φ_{13, 3/26}`) the member `A = 117/11` carries `N = 9` particles per period; there no constant
level and not the soft box certificate reach the threshold (`heightNine_certificates_fail`). A third
form certificate of the same zone type closes the line.

* The potential `W = w₀ - d χ_Z` on `[0, 1]`, `Z = [0, 1/8] ∪ [7/8, 1]`, `w₀ = 11379/10`,
  `d = 3428/5`, the splitting weight `η = 11/100`, nine test vectors in the first `26` sine modes
  and nine levels with `∑_i λ_i = -64765307/10000`.
* A rational form on `26` modes with a factorization `L D Lᵀ` and a diagonally dominant residual,
  checked once by the kernel (`nineBox_table`).
* On the line, the cone of a zone certificate is an interval in `A`: the value
  `3 p² (A m + ∑ λ) - K₃^cl q³ A³` is concave in `A ≥ 0` and lies above its chord, since
  `A₁³ + (A - A₁)(A₁² + A₁A₂ + A₂²) - A³ = (A - A₁)(A₂ - A)(A + A₁ + A₂)`.

The three intervals `[0, 99/10]` (stationary level), `[99/10, 12]` (this certificate) and
`[12, 763/50]` (soft box) cover the line up to `A = 763/50`.

* `nineBox_certificate : BoxCertificate nineW nineE nineLam`;
* `jointLattice_trapezoid_nine`: the cone of the certificate on the family;
* `Kcl3_lt_sharp : K₃^cl < 91157/10000`;
* `jointLattice_heightNine`: the member `N = 9` of the line;
* `jointLattice_heightLine`: `JointLattice φ_{A, 3/26}` for every `0 ≤ A ≤ 763/50`.
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- Numerators of the nine test vectors `ê_i` at the scale `10⁸`: coefficients in the
orthonormal sine basis `√2 sin(kπy)`, `k = 1, …, 26`. -/
def nineENum : List (List ℤ) :=
  [[
    98617792, 0, -15243848, 0, -5973336, 0, -2389423, 0, -619674, 0, 185142, 0, 418617, 0, 347200,
    0, 165292, 0, -983, 0, -91984, 0, -102524, 0, -60877, 0],
  [
    0, 95851625, 0, -26841430, 0, -9018076, 0, -2994650, 0, -304371, 0, 718616, 0, 833657, 0,
    535523, 0, 157474, 0, -112362, 0, -212768, 0, -173178, 0, -66587],
  [
    -11633520, 0, -91543155, 0, 37037091, 0, 10144317, 0, 2471253, 0, -500550, 0, -1325216, 0,
    -1113537, 0, -541092, 0, -16092, 0, 274177, 0, 313848, 0, 190271, 0],
  [
    0, 19477061, 0, 86156356, 0, -45762718, 0, -9721469, 0, -1228522, 0, 1483884, 0, 1824096, 0,
    1195282, 0, 382466, 0, -202561, 0, -429841, 0, -360788, 0, -147027],
  [
    7457598, 0, 25455008, 0, 80367058, 0, -52538174, 0, -8073368, 0, 376898, 0, 2404622, 0,
    2106588, 0, 1072859, 0, 109513, 0, -437367, 0, -537268, 0, -341890, 0],
  [
    0, 13683772, 0, 30207476, 0, 75131968, 0, -56606101, 0, -5651377, 0, 1979782, 0, 3067214, 0,
    2120797, 0, 783796, 0, -206922, 0, -626433, 0, -564686, 0, -256550],
  [
    -6424681, 0, -19367150, 0, -34245448, 0, -71724587, 0, 56839681, 0, 3145189, 0, -3178033, 0,
    -3320485, 0, -1876787, 0, -410491, 0, 481437, 0, 720766, 0, 508580, 0],
  [
    0, 12418374, 0, 24439001, 0, 37686533, 0, 71522681, 0, -51825593, 0, -1533627, 0, 3496899, 0,
    3039093, 0, 1442055, 0, 84586, 0, -603980, 0, -669473, 0, -374557],
  [
    5765220, 0, 16915113, 0, 27383851, 0, 39186180, 0, 74849726, 0, -42149485, 0, -1627175, 0,
    2640195, 0, 2254326, 0, 986115, 0, -29797, 0, -491543, 0, -480980, 0]]

/-- Numerators of the unit lower triangular factor `L` at the scale `10⁸`. -/
def nineLNum : List (List ℤ) :=
  [[
    100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    119573921, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, 123128614, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    162528242, 0, 110774756, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [
    0, 139114579, 0, 103340541, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0],
  [
    164944577, 0, 126719862, 0, 137893302, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0],
  [
    0, 122018284, 0, 141441486, 0, 177636335, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0],
  [
    147400372, 0, 141212609, 0, 251745204, 0, 199581116, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, 141687307, 0, 243194803, 0, 378736797, 0, 208378595, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0],
  [
    402364903, 0, 373385826, 0, 633522370, 0, 497052702, 0, 225880868, 0, 100000000, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, 192056154, 0, 481923753, 0, 843628642, 0, 470704237, 0, -83105697, 0, 100000000, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -486592968, 0, -158839379, 0, 582882464, 0, 707600109, 0, 368567380, 0, -386301918, 0,
    100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -929501334, 0, -117749316, 0, 732372494, 0, 606170011, 0, 238722147, 0, -27323762, 0,
    100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -1361973608, 0, -732830641, 0, 308206479, 0, 713337217, 0, 521250086, 0, 238940514, 0,
    -40077863, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -1365352316, 0, -463806308, 0, 458194303, 0, 552935048, 0, 494885041, 0, 22764316, 0,
    -63859566, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -1295163314, 0, -760845499, 0, 15991604, 0, 446599688, 0, 485453490, 0, 536588039, 0,
    24169000, 0, -72896127, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    0, -896089261, 0, -441369907, 0, 48775786, 0, 295449421, 0, 527016685, 0, 54140758, 0,
    -32922721, 0, -64252746, 0, 100000000, 0, 0, 0, 0, 0, 0, 0, 0],
  [
    -441382387, 0, -320816113, 0, -233282651, 0, 9907139, 0, 304803875, 0, 495651099, 0, 72366315,
    0, -17614926, 0, -49934272, 0, 100000000, 0, 0, 0, 0, 0, 0, 0],
  [
    0, 62046932, 0, -176151727, 0, -344202949, 0, -33081526, 0, 383833328, 0, 63843081, 0,
    17284107, 0, 10860015, 0, 4288645, 0, 100000000, 0, 0, 0, 0, 0, 0],
  [
    588863855, 0, 249977922, 0, -363023857, 0, -377779342, 0, 79425161, 0, 249328332, 0, 90679058,
    0, 45237274, 0, 29881774, 0, 1986805, 0, 100000000, 0, 0, 0, 0, 0],
  [
    0, 884625427, 0, 124955039, 0, -544045442, 0, -273716460, 0, 157696833, 0, 51733865, 0,
    55792908, 0, 73693476, 0, 41794823, 0, -4161541, 0, 100000000, 0, 0, 0, 0],
  [
    1181045066, 0, 605924759, 0, -327295375, 0, -529404343, 0, -99575897, 0, -29531025, 0,
    73434441, 0, 78773612, 0, 82790626, 0, 26124478, 0, -22046036, 0, 100000000, 0, 0, 0],
  [
    0, 1121111838, 0, 292333864, 0, -465568233, 0, -330080360, 0, -56302947, 0, 23718139, 0,
    61830370, 0, 90587113, 0, 53338988, 0, -3797281, 0, -40771516, 0, 100000000, 0, 0],
  [
    1052456557, 0, 577368811, 0, -150084787, 0, -393481209, 0, -180388849, 0, -205779456, 0,
    29397267, 0, 67238678, 0, 83521445, 0, 32336295, 0, -16095192, 0, -51393239, 0, 100000000, 0],
  [
    0, 708583315, 0, 264556975, 0, -166873084, 0, -207866448, 0, -187784265, 0, -8585308, 0,
    34875928, 0, 57592146, 0, 35853776, 0, -629650, 0, -23971635, 0, -39659642, 0, 100000000]]

/-- Numerators of the diagonal factor `D` at the scale `10⁴`. -/
def nineDNum : List ℤ :=
  [
    8809, 17718, 21390, 16798, 17278, 21709, 31695, 37130, 36583, 47299, 98047, 1503543, 2541672,
    5173483, 5928809, 6813474, 8254605, 14804865, 18890615, 27727848, 27932549, 27200794,
    25925115, 27302941, 30814274, 44728402]

/-- Numerators of the nine levels `λ_i` at the scale `10⁴`. -/
def nineLamNum : List ℤ :=
  [
    -11245986, -10818219, -10109824, -9128947, -7890241, -6420838, -4771958, -3038416, -1340878]

/-- The test vector `ê_i`, coefficient of the mode `a + 1`. -/
def nineEQ (i a : ℕ) : ℚ := ((nineENum.getD i []).getD a 0 : ℚ) / 100000000

/-- The factor `L`. -/
def nineLQ (a c : ℕ) : ℚ := ((nineLNum.getD a []).getD c 0 : ℚ) / 100000000

/-- The factor `D`. -/
def nineDQ (c : ℕ) : ℚ := (nineDNum.getD c 0 : ℚ) / 10000

/-- The levels `λ_i`. -/
def nineLamQ (i : ℕ) : ℚ := (nineLamNum.getD i 0 : ℚ) / 10000

/-- The plateau level `w₀` of the potential. -/
def nineW0 : ℚ := 11379 / 10

/-- The depth `d` of the zone well. -/
def nineDepth : ℚ := 3428 / 5

/-- The splitting weight `η`. -/
def nineEta : ℚ := 11 / 100

/-- The rational form on the first `26` modes. -/
def nineFormT (a b : ℕ) : ℚ :=
  (if a = b then ((a + 1 : ℕ) : ℚ) * ((a + 1 : ℕ) : ℚ) * (piLoT * piLoT) - nineW0 - reserveT
    else 0)
    + nineDepth * (1 - nineEta) * zoneGramT a b
    - sumTo (fun i ↦ nineLamQ i * nineEQ i a * nineEQ i b) 9

/-- The residual of the factorization. -/
def nineResidualT (a b : ℕ) : ℚ :=
  nineFormT a b - sumTo (fun c ↦ nineLQ a c * nineDQ c * nineLQ b c) 26

/-- The fixed certificate at nine particles, checked once by the kernel (`decide +kernel` on this
one table): `D ≥ 0`, `λ_i ≤ 0`, `∑_k ê_ik² ≤ 1`, the residual is diagonally dominant, and
`∑_i λ_i = -64765307/10000`. -/
theorem nineBox_table :
    (∀ c < 26, 0 ≤ nineDQ c) ∧ (∀ i < 9, nineLamQ i ≤ 0) ∧
      (∀ i < 9, sumTo (fun a ↦ nineEQ i a * nineEQ i a) 26 ≤ 1) ∧
      (∀ a < 26, sumTo (fun b ↦ qabs (nineResidualT a b) + qabs (nineResidualT b a)) 26
        ≤ 4 * nineResidualT a a) ∧
      sumTo (fun i ↦ nineLamQ i) 9 = -64765307 / 10000 := by
  decide +kernel

/-- The potential of the certificate: `w₀ - d` on `(-∞, 1/8] ∪ (7/8, ∞)` and `w₀` on
`(1/8, 7/8]`. -/
noncomputable def nineW (y : ℝ) : ℝ :=
  if y ≤ 1 / 8 then 11379 / 10 - 3428 / 5
  else if y ≤ 7 / 8 then 11379 / 10 else 11379 / 10 - 3428 / 5

/-- `∫₀¹ W f = w₀ ∫₀¹ f - d ∫_Z f` for a continuous `f`. -/
theorem integral_nineW_mul {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable (fun y ↦ nineW y * f y) volume 0 1 ∧
      ∫ y in (0 : ℝ)..1, nineW y * f y
        = 11379 / 10 * (∫ y in (0 : ℝ)..1, f y)
          - 3428 / 5 * ((∫ y in (0 : ℝ)..1 / 8, f y) + ∫ y in (7 / 8 : ℝ)..1, f y) := by
  obtain ⟨i1, e1⟩ := integral_piece (F := fun y ↦ nineW y * f y)
    (G := fun y ↦ (11379 / 10 - 3428 / 5) * f y) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    ((hf.intervalIntegrable _ _).const_mul _) fun y hy ↦ by simp only [nineW, if_pos hy.2]
  obtain ⟨i2, e2⟩ := integral_piece (F := fun y ↦ nineW y * f y) (G := fun y ↦ 11379 / 10 * f y)
    (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8) ((hf.intervalIntegrable _ _).const_mul _)
    fun y hy ↦ by simp only [nineW, if_neg (not_le.2 hy.1), if_pos hy.2]
  obtain ⟨i3, e3⟩ := integral_piece (F := fun y ↦ nineW y * f y)
    (G := fun y ↦ (11379 / 10 - 3428 / 5) * f y) (by norm_num : (7 / 8 : ℝ) ≤ 1)
    ((hf.intervalIntegrable _ _).const_mul _) fun y hy ↦ by
      simp only [nineW, if_neg (not_le.2 (lt_trans (by norm_num : (1 / 8 : ℝ) < 7 / 8) hy.1)),
        if_neg (not_le.2 hy.1)]
  refine ⟨(i1.trans i2).trans i3, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2, e1, e2, e3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (7 / 8))
      (hf.intervalIntegrable (7 / 8) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (1 / 8))
      (hf.intervalIntegrable (1 / 8) (7 / 8))]
  ring

theorem nineW_intervalIntegrable : IntervalIntegrable nineW volume 0 1 := by
  have h := (integral_nineW_mul (f := fun _ ↦ (1 : ℝ)) continuous_const).1
  simpa using h

/-- The nine test functions `e_i(y) = √2 ∑_a ê_ia sin((a+1)πy)` on `[0, 1]`, extended by `0`
through the clamp `max 0 (min y 1)`. -/
noncomputable def nineE (i : Fin 9) (x : ℝ) : ℂ :=
  ((√2 * ∑ a ∈ Finset.range 26,
    (nineEQ i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * max 0 (min x 1)) : ℝ) : ℂ)

/-- The nine levels as real numbers. -/
noncomputable def nineLam (i : Fin 9) : ℝ := (nineLamQ i : ℝ)

theorem nineE_of_mem {i : Fin 9} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    nineE i x = ((√2 * ∑ a ∈ Finset.range 26,
      (nineEQ i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * x) : ℝ) : ℂ) := by
  rw [nineE, min_eq_left hx.2, max_eq_right hx.1]

theorem nineE_continuous (i : Fin 9) : Continuous (nineE i) := by
  have h : Continuous fun x : ℝ ↦ √2 * ∑ a ∈ Finset.range 26,
      (nineEQ i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * max 0 (min x 1)) := by fun_prop
  exact Complex.continuous_ofReal.comp h

theorem nineE_zero (i : Fin 9) (x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) : nineE i x = 0 := by
  rcases le_or_gt x 0 with h | h
  · have hc : max 0 (min x 1) = 0 := by
      rw [min_eq_left (by linarith), max_eq_left h]
    rw [nineE, hc]
    simp
  · have h1 : 1 ≤ x := by
      by_contra h'
      exact hx ⟨h, not_le.1 h'⟩
    have hc : max 0 (min x 1) = 1 := by
      rw [min_eq_right h1, max_eq_right zero_le_one]
    have hs : ∀ a : ℕ, Real.sin (((a + 1 : ℕ) : ℝ) * π * 1) = 0 := fun a ↦ by
      rw [mul_one]
      exact Real.sin_nat_mul_pi _
    rw [nineE, hc]
    simp only [hs, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero]

theorem nineE_norm (i : Fin 9) : ∫ x in (0 : ℝ)..1, ‖nineE i x‖ ^ 2 ≤ 1 := by
  have h : ∫ x in (0 : ℝ)..1, ‖nineE i x‖ ^ 2 = ∫ x in (0 : ℝ)..1,
      (∑ a ∈ Finset.range 26,
        √2 * (nineEQ i a : ℝ) * Real.sin (((a + 1 : ℕ) : ℝ) * π * x)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [nineE_of_mem hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h, integral_sine_sum_sq (fun a ↦ √2 * (nineEQ i a : ℝ)) 26]
  have h2 : ∀ a, (√2 * (nineEQ i a : ℝ)) ^ 2 / 2 = (nineEQ i a : ℝ) * (nineEQ i a : ℝ) :=
    fun a ↦ by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
  simp_rw [h2]
  obtain ⟨-, -, hE, -, -⟩ := nineBox_table
  have h' : ((sumTo (fun a ↦ nineEQ i a * nineEQ i a) 26 : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast hE i i.2
  rw [sumTo_eq] at h'
  push_cast at h'
  simpa using h'

theorem nineE_inner (i : Fin 9) {v : ℝ → ℂ} (hv : Continuous v) :
    ∫ x in (0 : ℝ)..1, starRingEnd ℂ (nineE i x) * v x
      = ∑ a ∈ Finset.range 26, ((√2 * (nineEQ i a : ℝ) : ℝ) : ℂ) * sineCoeff v (a + 1) := by
  have h : ∀ x ∈ uIcc (0 : ℝ) 1, starRingEnd ℂ (nineE i x) * v x
      = ∑ a ∈ Finset.range 26, ((√2 * (nineEQ i a : ℝ) : ℝ) : ℂ)
        * ((Real.sin (((a + 1 : ℕ) : ℝ) * π * x) : ℂ) * v x) := by
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    rw [nineE_of_mem hx, Complex.conj_ofReal, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_finsetSum
    (f := fun a x ↦ ((√2 * (nineEQ i a : ℝ) : ℝ) : ℂ)
      * ((Real.sin (((a + 1 : ℕ) : ℝ) * π * x) : ℂ) * v x))
    fun a _ ↦ by apply Continuous.intervalIntegrable; fun_prop]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, sineCoeff]

theorem nineE_term {v : ℝ → ℂ} (hv : Continuous v) (i : Fin 9) :
    ‖∫ x in (0 : ℝ)..1, starRingEnd ℂ (nineE i x) * v x‖ ^ 2
      = 2 * (∑ a ∈ Finset.range 26, (nineEQ i a : ℝ) * (sineCoeff v (a + 1)).re) ^ 2
        + 2 * (∑ a ∈ Finset.range 26, (nineEQ i a : ℝ) * (sineCoeff v (a + 1)).im) ^ 2 := by
  rw [nineE_inner i hv]
  have h := norm_sq_real_comb 26 (fun a ↦ √2 * (nineEQ i a : ℝ)) (fun a ↦ sineCoeff v (a + 1))
  beta_reduce at h
  rw [h]
  have hs : ∀ w : ℕ → ℝ, (∑ a ∈ Finset.range 26, √2 * (nineEQ i a : ℝ) * w a) ^ 2
      = 2 * (∑ a ∈ Finset.range 26, (nineEQ i a : ℝ) * w a) ^ 2 := by
    intro w
    have e : ∑ a ∈ Finset.range 26, √2 * (nineEQ i a : ℝ) * w a
        = √2 * ∑ a ∈ Finset.range 26, (nineEQ i a : ℝ) * w a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [e, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs fun a ↦ (sineCoeff v (a + 1)).re, hs fun a ↦ (sineCoeff v (a + 1)).im]

/-- The diagonal of the rational form. -/
def nineDiagT (a : ℕ) : ℚ :=
  ((a + 1 : ℕ) : ℚ) * ((a + 1 : ℕ) : ℚ) * (piLoT * piLoT) - nineW0 - reserveT

/-- The finite form of the certificate is nonnegative on every real vector of `26` modes. -/
theorem nineForm_nonneg (x : ℕ → ℝ) :
    0 ≤ ∑ k ∈ Finset.range 26, (((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
      - 11379 / 10 * ∑ k ∈ Finset.range 26, 2 * x k ^ 2
      + 3428 / 5 * (89 / 100) * ∑ k ∈ Finset.range 26, ∑ l ∈ Finset.range 26,
          2 * x k * x l * (zoneCos (natDist k l) - zoneCos (k + l + 2))
      - 2 * ∑ i : Fin 9, nineLam i * (∑ a ∈ Finset.range 26, (nineEQ i a : ℝ) * x a) ^ 2 := by
  obtain ⟨hD, -, -, hdom, -⟩ := nineBox_table
  have hF : 0 ≤ ∑ a ∈ Finset.range 26, ∑ b ∈ Finset.range 26, (nineFormT a b : ℝ) * x a * x b := by
    refine quad_nonneg_of_ldl 26 (fun a b ↦ (nineFormT a b : ℝ)) (fun a c ↦ (nineLQ a c : ℝ))
      (fun c ↦ (nineDQ c : ℝ)) (fun c hc ↦ by exact_mod_cast hD c hc) (fun a ha ↦ ?_) x
    have h := hdom a ha
    simp only [sumTo_eq, nineResidualT, qabs_eq] at h
    exact_mod_cast h
  have hrow : ∀ a b, (nineFormT a b : ℝ) * x a * x b
      = (if a = b then (nineDiagT a : ℝ) * x a ^ 2 else 0)
        + 3428 / 5 * (89 / 100) * ((zoneGramT a b : ℝ) * x a * x b)
        - (∑ i ∈ Finset.range 9, (nineEQ i a : ℝ) * (nineLamQ i : ℝ) * (nineEQ i b : ℝ))
          * x a * x b := by
    intro a b
    have hq : nineFormT a b = (if a = b then nineDiagT a else 0)
        + nineDepth * (1 - nineEta) * zoneGramT a b
        - ∑ i ∈ Finset.range 9, nineEQ i a * nineLamQ i * nineEQ i b := by
      simp only [nineFormT, nineDiagT, sumTo_eq]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hq]
    split_ifs with h
    · subst h
      push_cast [nineDepth, nineEta]
      ring
    · push_cast [nineDepth, nineEta]
      ring
  have hi := sum_sum_ite_eq 26 (fun a _ ↦ (nineDiagT a : ℝ) * x a ^ 2)
  have hq := quad_gram 26 9 (fun a i ↦ (nineEQ i a : ℝ)) (fun i ↦ (nineLamQ i : ℝ)) x
  beta_reduce at hi hq
  have hexp : ∑ a ∈ Finset.range 26, ∑ b ∈ Finset.range 26, (nineFormT a b : ℝ) * x a * x b
      = ∑ a ∈ Finset.range 26, ∑ b ∈ Finset.range 26,
          (if a = b then (nineDiagT a : ℝ) * x a ^ 2 else 0)
        + 3428 / 5 * (89 / 100) * ∑ a ∈ Finset.range 26, ∑ b ∈ Finset.range 26,
            (zoneGramT a b : ℝ) * x a * x b
        - ∑ a ∈ Finset.range 26, ∑ b ∈ Finset.range 26,
            (∑ i ∈ Finset.range 9, (nineEQ i a : ℝ) * (nineLamQ i : ℝ) * (nineEQ i b : ℝ))
              * x a * x b := by
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hpert := quad_perturb 26 (fun a b ↦ zoneCos (natDist a b) - zoneCos (a + b + 2))
    (fun a b ↦ (zoneGramT a b : ℝ)) (ε := 2 / 10000000) (by norm_num)
    (fun a _ b _ ↦ zoneGram_enclosure a b) x
  beta_reduce at hpert
  simp only [Nat.cast_ofNat] at hpert
  have hA2 : ∑ k ∈ Finset.range 26, ∑ l ∈ Finset.range 26,
        2 * x k * x l * (zoneCos (natDist k l) - zoneCos (k + l + 2))
      = 2 * ∑ k ∈ Finset.range 26, ∑ l ∈ Finset.range 26,
        (zoneCos (natDist k l) - zoneCos (k + l + 2)) * x k * x l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hP2 : ∑ k ∈ Finset.range 26, 2 * x k ^ 2 = 2 * ∑ k ∈ Finset.range 26, x k ^ 2 := by
    rw [Finset.mul_sum]
  have hP4 : ∑ i : Fin 9, nineLam i * (∑ a ∈ Finset.range 26, (nineEQ i a : ℝ) * x a) ^ 2
      = ∑ i ∈ Finset.range 9,
        (nineLamQ i : ℝ) * (∑ a ∈ Finset.range 26, (nineEQ i a : ℝ) * x a) ^ 2 :=
    Fin.sum_univ_eq_sum_range
      (fun i ↦ (nineLamQ i : ℝ) * (∑ a ∈ Finset.range 26, (nineEQ i a : ℝ) * x a) ^ 2) 9
  have hpi : (3141592 / 1000000 : ℝ) ^ 2 ≤ π ^ 2 := by
    have h : (3141592 / 1000000 : ℝ) < π := lt_of_eq_of_lt (by norm_num) Real.pi_gt_d6
    exact pow_le_pow_left₀ (by norm_num) h.le 2
  have hdiag : 0 ≤ ∑ k ∈ Finset.range 26, ((((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
      - 11379 / 10 * (2 * x k ^ 2) - 2 * ((nineDiagT k : ℝ) * x k ^ 2) - 3 / 250 * x k ^ 2) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hc : (nineDiagT k : ℝ)
        = ((k : ℝ) + 1) ^ 2 * (3141592 / 1000000) ^ 2 - 11379 / 10 - 3 / 500 := by
      simp only [nineDiagT, piLoT, nineW0, reserveT]
      push_cast
      ring
    have hk : 0 ≤ ((k : ℝ) + 1) ^ 2 * x k ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left hpi hk
    rw [hc]
    nlinarith [h]
  have hdsplit : ∑ k ∈ Finset.range 26, ((((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
      - 11379 / 10 * (2 * x k ^ 2) - 2 * ((nineDiagT k : ℝ) * x k ^ 2) - 3 / 250 * x k ^ 2)
      = ∑ k ∈ Finset.range 26, (((k : ℝ) + 1) * π) ^ 2 * (2 * x k ^ 2)
        - 11379 / 10 * ∑ k ∈ Finset.range 26, 2 * x k ^ 2
        - 2 * ∑ k ∈ Finset.range 26, (nineDiagT k : ℝ) * x k ^ 2
        - 3 / 250 * ∑ k ∈ Finset.range 26, x k ^ 2 := by
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hx2 : 0 ≤ ∑ k ∈ Finset.range 26, x k ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k)
  linarith [hF, hexp, hi, hq, hpert, hA2, hP2, hP4, hdiag, hdsplit, hx2]

/-- The certificate at nine particles: the nine test functions, the nine levels and the potential
`nineW` satisfy every clause of `BoxCertificate`. -/
theorem nineBox_certificate : BoxCertificate nineW nineE nineLam := by
  obtain ⟨-, hlam, -, -, -⟩ := nineBox_table
  unfold BoxCertificate
  refine ⟨nineW_intervalIntegrable, nineE_continuous, nineE_zero, nineE_norm, fun i ↦ ?_, ?_⟩
  · unfold nineLam
    exact_mod_cast hlam i i.2
  intro S v v' hS hv hd hi hi2 h0 h1
  have ht := sine_tail hS hv hd hi hi2 h0 h1 26
  have hb : ∀ k : ℕ, ‖sineCoeff v (k + 1)‖ ^ 2
      = (sineCoeff v (k + 1)).re ^ 2 + (sineCoeff v (k + 1)).im ^ 2 := fun k ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hT : ∑ k ∈ Finset.range 26, (((k : ℝ) + 1) * π) ^ 2 * (2 * ‖sineCoeff v (k + 1)‖ ^ 2)
      = ∑ k ∈ Finset.range 26, (((k : ℝ) + 1) * π) ^ 2 * (2 * (sineCoeff v (k + 1)).re ^ 2)
        + ∑ k ∈ Finset.range 26, (((k : ℝ) + 1) * π) ^ 2 * (2 * (sineCoeff v (k + 1)).im ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hb]; ring
  have hS2 : ∑ k ∈ Finset.range 26, 2 * ‖sineCoeff v (k + 1)‖ ^ 2
      = ∑ k ∈ Finset.range 26, 2 * (sineCoeff v (k + 1)).re ^ 2
        + ∑ k ∈ Finset.range 26, 2 * (sineCoeff v (k + 1)).im ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hb]; ring
  have hI := integral_norm_sq_split hv 0 1
  have h27 : (((26 : ℕ) : ℝ) + 1) * π = 27 * π := by norm_num
  rw [hT, hS2, hI, h27] at ht
  have hcr : Continuous fun y ↦ (v y).re := Complex.continuous_re.comp hv
  have hci : Continuous fun y ↦ (v y).im := Complex.continuous_im.comp hv
  have hη1 : (1 : ℝ) - 11 / 100 = 89 / 100 := by norm_num
  have hη2 : (1 : ℝ) - 1 / (11 / 100) = -(89 / 11) := by norm_num
  have hzr := zone_lower (fun y ↦ (v y).re) hcr 26 (fun k ↦ (sineCoeff v (k + 1)).re)
    (fun k ↦ (sineCoeff_re hv (k + 1)).symm) (η := 11 / 100) (by norm_num) (by norm_num)
  have hzi := zone_lower (fun y ↦ (v y).im) hci 26 (fun k ↦ (sineCoeff v (k + 1)).im)
    (fun k ↦ (sineCoeff_im hv (k + 1)).symm) (η := 11 / 100) (by norm_num) (by norm_num)
  beta_reduce at hzr hzi
  rw [hη1, hη2] at hzr hzi
  have hRr : 0 ≤ (∫ y in (0 : ℝ)..1, (v y).re ^ 2)
      - ∑ k ∈ Finset.range 26, 2 * (sineCoeff v (k + 1)).re ^ 2 := by
    rw [← integral_sub_proj_sq (fun y ↦ (v y).re) hcr 26 (fun k ↦ (sineCoeff v (k + 1)).re)
      fun k ↦ (sineCoeff_re hv (k + 1)).symm]
    exact intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ sq_nonneg _
  have hRi : 0 ≤ (∫ y in (0 : ℝ)..1, (v y).im ^ 2)
      - ∑ k ∈ Finset.range 26, 2 * (sineCoeff v (k + 1)).im ^ 2 := by
    rw [← integral_sub_proj_sq (fun y ↦ (v y).im) hci 26 (fun k ↦ (sineCoeff v (k + 1)).im)
      fun k ↦ (sineCoeff_im hv (k + 1)).symm]
    exact intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ sq_nonneg _
  obtain ⟨-, hW⟩ := integral_nineW_mul (f := fun y ↦ ‖v y‖ ^ 2) (by fun_prop)
  have hI1 := integral_norm_sq_split hv 0 (1 / 8)
  have hI2 := integral_norm_sq_split hv (7 / 8) 1
  have hFr := nineForm_nonneg fun k ↦ (sineCoeff v (k + 1)).re
  have hFi := nineForm_nonneg fun k ↦ (sineCoeff v (k + 1)).im
  beta_reduce at hFr hFi
  have hlo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi : (9.8696 : ℝ) < π ^ 2 := by nlinarith
  have hκ : 0 ≤ 729 * π ^ 2 - 11379 / 10 + 3428 / 5 * -(89 / 11) := by linarith
  have hκr := mul_nonneg hκ hRr
  have hκi := mul_nonneg hκ hRi
  have hΛ : ∑ i : Fin 9, nineLam i * ‖∫ x in (0 : ℝ)..1, starRingEnd ℂ (nineE i x) * v x‖ ^ 2
      = 2 * ∑ i : Fin 9, nineLam i
          * (∑ a ∈ Finset.range 26, (nineEQ i a : ℝ) * (sineCoeff v (a + 1)).re) ^ 2
        + 2 * ∑ i : Fin 9, nineLam i
          * (∑ a ∈ Finset.range 26, (nineEQ i a : ℝ) * (sineCoeff v (a + 1)).im) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [nineE_term hv i]; ring
  rw [hΛ, hW]
  linarith [ht, hzr, hzi, hI, hI1, hI2, hFr, hFi, hκr, hκi]

/-- `∑_i λ_i = -64765307/10000`. -/
theorem nineLam_sum : ∑ i : Fin 9, nineLam i = -64765307 / 10000 := by
  obtain ⟨-, -, -, -, h⟩ := nineBox_table
  have h' : ((sumTo (fun i ↦ nineLamQ i) 9 : ℚ) : ℝ) = -64765307 / 10000 := by
    rw [h]
    norm_num
  rw [sumTo_eq] at h'
  push_cast at h'
  rw [← h']
  exact Fin.sum_univ_eq_sum_range (fun i ↦ (nineLamQ i : ℝ)) 9

theorem trapPhi_nineW_integral {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha8 : a ≤ 1 / 8) :
    ∫ x in (0 : ℝ)..1, nineW x * trapPhi A a x ^ 2
      = 11379 / 10 * (A * (1 - 4 * a / 3)) - 3428 / 5 * (A * (1 / 4 - 4 * a / 3)) := by
  have e : ∫ x in (0 : ℝ)..1, nineW x * trapPhi A a x ^ 2
      = ∫ x in (0 : ℝ)..1, nineW x * (A * trapProfile a x ^ 2) := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le zero_le_one] at hy
    simp only [trapPhi_sq_of_mem hA ha hy]
  obtain ⟨-, hW⟩ := integral_nineW_mul (f := fun y ↦ A * trapProfile a y ^ 2)
    (continuous_const.mul ((trapProfile_continuous a).pow 2))
  have hp := integral_trapProfile ha (by linarith) (H := fun s ↦ A * s ^ 2) (by fun_prop)
  obtain ⟨z1, z2⟩ := integral_trapProfile_zone ha ha8 (H := fun s ↦ A * s ^ 2) (by fun_prop)
  have hu : ∫ u in (0 : ℝ)..1, A * u ^ 2 = A / 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [e, hW, hp, z1, z2, hu]
  ring

/-- The cone of the certificate at nine particles on the trapezoid family: for `a ≤ 1/8`,
`K₃^cl A³ q³ ≤ 3 p² (A (w₀ p - d (1/4 - 4a/3)) + ∑ λ)` gives `JointLattice φ_{A,a}`. -/
theorem jointLattice_trapezoid_nine {A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a) (ha8 : a ≤ 1 / 8)
    (h : Kcl3 * A ^ 3 * (1 - 20 * a / 13) ^ 3
      ≤ 3 * (1 - 4 * a / 3) ^ 2 * (A * (11379 / 10 * (1 - 4 * a / 3)
        - 3428 / 5 * (1 / 4 - 4 * a / 3)) - 64765307 / 10000)) :
    JointLattice (trapPhi A a) := by
  have ha2 : a ≤ 1 / 2 := by linarith
  refine jointLattice_of_boxCertificate (trapPhi_periodic A a) (trapPhi_zero ha)
    nineBox_certificate ?_
  rw [trapPhi_sq_integral hA ha ha2, trapPhi_rpow_integral hA ha ha2,
    trapPhi_nineW_integral hA ha ha8, nineLam_sum, mul_pow, rpow_five_thirds_pow_three hA]
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  calc Kcl3 * (A ^ 5 * (1 - 20 * a / 13) ^ 3)
      = A ^ 2 * (Kcl3 * A ^ 3 * (1 - 20 * a / 13) ^ 3) := by ring
    _ ≤ A ^ 2 * (3 * (1 - 4 * a / 3) ^ 2 * (A * (11379 / 10 * (1 - 4 * a / 3)
        - 3428 / 5 * (1 / 4 - 4 * a / 3)) - 64765307 / 10000)) :=
      mul_le_mul_of_nonneg_left h hA2
    _ = _ := by ring

/-- `K₃^cl < 91157/10000`. -/
theorem Kcl3_lt_sharp : Kcl3 < 91157 / 10000 := by
  have h6 : (0 : ℝ) ≤ 6 * Real.pi ^ 2 := by positivity
  have hy : ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 = (6 * Real.pi ^ 2) ^ 2 := by
    rw [← Real.rpow_mul_natCast h6]
    norm_num
  have hhi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hp2 : Real.pi ^ 2 < 9.8697 := by nlinarith [Real.pi_pos]
  have hp4 : (Real.pi ^ 2) ^ 2 < 97.411 := by nlinarith [pow_pos Real.pi_pos 2]
  refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
  rw [Kcl3, mul_pow, hy]
  nlinarith

/-- The member `N = 9` of the height line, where the stationary level and the soft box fail
(`heightNine_certificates_fail`), lies in the cone of the certificate at nine particles. -/
theorem jointLattice_heightNine : JointLattice (trapPhi (117 / 11) (3 / 26)) := by
  refine jointLattice_trapezoid_nine (by norm_num) (by norm_num) (by norm_num) ?_
  have hK := Kcl3_lt_sharp
  norm_num
  nlinarith

/-- The whole height line `a = 3/26` up to `A = 763/50`: the stationary level on `[0, 99/10]`, the
certificate at nine particles on `[99/10, 12]` and the soft box on `[12, 763/50]`. On each piece
the cone inequality is concave in `A` and holds at both ends; between them the chord
`A₁³ + (A - A₁)(A₁² + A₁A₂ + A₂²)` bounds `A³` from above. -/
theorem jointLattice_heightLine {A : ℝ} (hA : 0 ≤ A) (hAM : A ≤ 763 / 50) :
    JointLattice (trapPhi A (3 / 26)) := by
  have hK := Kcl3_lt_sharp
  have hp : (1 - 4 * (3 / 26 : ℝ) / 3) = 11 / 13 := by norm_num
  have hq : (1 - 20 * (3 / 26 : ℝ) / 13) = 139 / 169 := by norm_num
  have hz : (1 / 4 - 4 * (3 / 26 : ℝ) / 3) = 5 / 52 := by norm_num
  rcases le_total A (99 / 10) with h1 | h1
  · refine jointLattice_trapezoid hA (by norm_num) (by norm_num) ?_
    rw [hp, hq]
    have hlo : (3.141592 : ℝ) < π := Real.pi_gt_d6
    have hpi : (9.8696 : ℝ) < π ^ 2 := by nlinarith
    have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
    have hKA : Kcl3 * A ^ 2 ≤ 91157 / 10000 * A ^ 2 := mul_le_mul_of_nonneg_right hK.le hA2
    have hB : 0 ≤ A ^ 2 * (11 / 13 : ℝ) ^ 5 + 3 / 2 * A * (11 / 13) ^ 4 + 1 / 2 * (11 / 13) ^ 3 :=
      by positivity
    have hPB := mul_le_mul_of_nonneg_right hpi.le hB
    have hAA : A ^ 2 ≤ 99 / 10 * A := by nlinarith
    nlinarith [hKA, hPB, hAA, hA, h1]
  · rcases le_total A 12 with h2 | h2
    · refine jointLattice_trapezoid_nine hA (by norm_num) (by norm_num) ?_
      rw [hp, hq, hz]
      have hc : A ^ 3
          ≤ (99 / 10) ^ 3 + (A - 99 / 10) * ((99 / 10) ^ 2 + 99 / 10 * 12 + 12 ^ 2) := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2))
          (by linarith : (0 : ℝ) ≤ A + 99 / 10 + 12)]
      have hKA : Kcl3 * A ^ 3 ≤ 91157 / 10000 * A ^ 3 :=
        mul_le_mul_of_nonneg_right hK.le (pow_nonneg hA 3)
      nlinarith [hc, hKA, h1, h2]
    · refine jointLattice_trapezoid_soft hA (by norm_num) (by norm_num) ?_
      rw [hp, hq, hz]
      have hc : A ^ 3 ≤ 12 ^ 3 + (A - 12) * (12 ^ 2 + 12 * (763 / 50) + (763 / 50) ^ 2) := by
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hAM))
          (by linarith : (0 : ℝ) ≤ A + 12 + 763 / 50)]
      have hKA : Kcl3 * A ^ 3 ≤ 91157 / 10000 * A ^ 3 :=
        mul_le_mul_of_nonneg_right hK.le (pow_nonneg hA 3)
      nlinarith [hc, hKA, h2, hAM]

end LiebThirringSum
