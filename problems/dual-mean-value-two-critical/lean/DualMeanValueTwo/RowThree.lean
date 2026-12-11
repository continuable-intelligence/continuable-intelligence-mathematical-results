import DualMeanValueTwo.UnitDisk

set_option autoImplicit false

/-!
# Row `k = 3` by the modulus split

Double Abel summation against the Fejér kernels turns a convex coefficient sequence into a
nonnegative combination of kernels (`abel_fejer`, `re_sum_nonneg_of_convex`); applied to the tilted
coefficients `C(m,j)/C(k+m,j) R^j` it gives `Re S_{k,m} ≥ 0` on the disk with diameter `[0, R]`
(`re_shiftedS_nonneg_tilted`). For `k = 3`, `R = m/(m-1)` (`re_shiftedS_three_tilted`); on the
complementary disk with diameter `[0, m]` in `x = 1 - v` the far value has `|q| ≥ 1`
(`one_le_norm_q_three`, an explicit certificate polynomial with nonnegative coefficients). Together:
the key inequality on the whole row `k = 3` (`key_three`).
-/

namespace DualMeanValueTwo

open Finset Complex

/-! ### Double Abel summation against the Fejér kernels -/

lemma abel_fejer (e : ℕ → ℂ) (M : ℕ) (ξ : ℂ) :
    ∑ b ∈ range M, (e (b + 1) - 2 * e (b + 2) + e (b + 3)) * fejer (b + 1) ξ
      = ∑ j ∈ range M, e (j + 1) * ξ ^ (j + 1) - e (M + 1) * ∑ j ∈ range M, ξ ^ (j + 1)
        - (e (M + 1) - e (M + 2)) * fejer M ξ := by
  induction M with
  | zero => simp [fejer]
  | succ M ih =>
    have hg : ξ * ∑ i ∈ range (M + 1), ξ ^ i = ∑ j ∈ range M, ξ ^ (j + 1) + ξ ^ (M + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · ring
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, fejer_succ]
    have e2 : M + 1 + 1 = M + 2 := rfl
    have e3 : M + 1 + 2 = M + 3 := rfl
    simp only [e2, e3]
    linear_combination (e (M + 1) - e (M + 2)) * hg

/-- A convex sequence vanishing after `M` gives a sum with nonnegative real part on the disk with
diameter `[0, 1]`. -/
lemma re_sum_nonneg_of_convex (e : ℕ → ℝ) (M : ℕ)
    (hconv : ∀ b, 0 ≤ e (b + 1) - 2 * e (b + 2) + e (b + 3))
    (h1 : e (M + 1) = 0) (h2 : e (M + 2) = 0) (ξ : ℂ) (h : Complex.normSq ξ ≤ ξ.re) :
    0 ≤ (∑ j ∈ range M, ((e (j + 1) : ℝ) : ℂ) * ξ ^ (j + 1)).re := by
  have hab := abel_fejer (fun j => (e j : ℂ)) M ξ
  simp only [h1, h2, Complex.ofReal_zero, zero_mul, sub_zero, sub_self] at hab
  rw [← hab, Complex.re_sum]
  refine Finset.sum_nonneg fun b _ => ?_
  have e' : ((e (b + 1) : ℂ) - 2 * (e (b + 2) : ℂ) + (e (b + 3) : ℂ))
      = ((e (b + 1) - 2 * e (b + 2) + e (b + 3) : ℝ) : ℂ) := by push_cast; ring
  rw [e', Complex.re_ofReal_mul]
  exact mul_nonneg (hconv b) (re_fejer_nonneg_disk (b + 1) ξ h)

/-- The tilted coefficients `C(m,j)/C(k+m,j) R^j` of `S_{k,m}(R ξ)`. -/
noncomputable def tilt (k m : ℕ) (R : ℝ) (j : ℕ) : ℝ :=
  (m.choose j : ℝ) / ((k + m).choose j : ℝ) * R ^ j

lemma tilt_eq_zero (k m : ℕ) (R : ℝ) (j : ℕ) (hj : m < j) : tilt k m R j = 0 := by
  simp [tilt, Nat.choose_eq_zero_of_lt hj]

/-- Tilted Fejér step: if the tilted coefficients are convex, then `Re S_{k,m} ≥ 0` on the
closed disk with diameter `[0, R]`. -/
theorem re_shiftedS_nonneg_tilted (k m : ℕ) (R : ℝ) (hR : 0 < R)
    (hconv : ∀ b, 0 ≤ tilt k m R (b + 1) - 2 * tilt k m R (b + 2) + tilt k m R (b + 3))
    (ζ : ℂ) (h : Complex.normSq ζ ≤ R * ζ.re) : 0 ≤ (shiftedS k m ζ).re := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  set ξ := ζ / (R : ℂ) with hξ
  have hζ : ζ = (R : ℂ) * ξ := by rw [hξ]; field_simp
  have hdisk : Complex.normSq ξ ≤ ξ.re := by
    rw [hξ, Complex.normSq_div, Complex.normSq_ofReal, Complex.div_ofReal_re,
      div_le_div_iff₀ (by positivity) hR]
    nlinarith [mul_le_mul_of_nonneg_left h hR.le]
  have hsum : shiftedS k m ζ = ∑ j ∈ range m, ((tilt k m R (j + 1) : ℝ) : ℂ) * ξ ^ (j + 1) := by
    rw [shiftedS]
    have hI : Icc 1 m = Ico 1 (m + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hζ, tilt, add_comm 1 i, mul_pow]
    push_cast
    ring
  rw [hsum]
  exact re_sum_nonneg_of_convex (tilt k m R) m hconv (tilt_eq_zero k m R _ (by omega))
    (tilt_eq_zero k m R _ (by omega)) ξ hdisk

/-! ### Row `k = 3`: the tilted disk with `R = m/(m-1)` -/

lemma coeff_K_real (k m j : ℕ) (hj : j ≤ m) :
    ((m.choose j : ℝ) / ((k + m).choose j : ℝ))
      = ((m + k - j).choose k : ℝ) / ((m + k).choose k : ℝ) := by
  have h := Nat.choose_mul (n := m + k) (k := m) (s := j) hj
  have e1 : (m + k).choose m = (m + k).choose k := Nat.choose_symm_of_eq_add rfl
  have e2 : (m + k - j).choose (m - j) = (m + k - j).choose k :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [e1, e2] at h
  have hp1 : 0 < (k + m).choose j := Nat.choose_pos (by omega)
  have hp2 : 0 < (m + k).choose k := Nat.choose_pos (by omega)
  have hne1 : ((k + m).choose j : ℝ) ≠ 0 := by exact_mod_cast hp1.ne'
  have hne2 : ((m + k).choose k : ℝ) ≠ 0 := by exact_mod_cast hp2.ne'
  rw [div_eq_div_iff hne1 hne2, add_comm k m]
  have hc : ((m + k).choose k : ℝ) * (m.choose j : ℝ)
      = ((m + k).choose j : ℝ) * ((m + k - j).choose k : ℝ) := by exact_mod_cast h
  linear_combination hc

lemma cast_choose_three_real (N : ℕ) : (N.choose 3 : ℝ) = N * (N - 1) * (N - 2) / 6 := by
  rcases lt_or_ge N 3 with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    interval_cases N <;> norm_num
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
    have h3 : (n + 3) * (n + 2).choose 2 = (n + 3).choose 3 * 3 :=
      Nat.add_one_mul_choose_eq (n + 2) 2
    have e : ((n + 3).choose 3 : ℝ) * 3 = ((n : ℝ) + 3) * ((n + 2).choose 2 : ℝ) := by
      exact_mod_cast h3.symm
    rw [Nat.cast_choose_two] at e
    push_cast at e ⊢
    linear_combination e / 3

lemma tilt_three (m : ℕ) (R : ℝ) (j : ℕ) (hj : j ≤ m) :
    tilt 3 m R j = ((m : ℝ) + 3 - j) * ((m : ℝ) + 2 - j) * ((m : ℝ) + 1 - j)
      / (((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1)) * R ^ j := by
  rw [tilt, coeff_K_real 3 m j hj]
  have hN : (((m + 3 - j).choose 3 : ℕ) : ℝ)
      = ((m : ℝ) + 3 - j) * ((m : ℝ) + 2 - j) * ((m : ℝ) + 1 - j) / 6 := by
    rw [cast_choose_three_real, Nat.cast_sub (by omega : j ≤ m + 3)]; push_cast; ring
  have hD : (((m + 3).choose 3 : ℕ) : ℝ) = ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) / 6 := by
    rw [cast_choose_three_real]; push_cast; ring
  rw [hN, hD]
  have h1 : ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp

lemma tilt_three' (m : ℕ) (R : ℝ) (j : ℕ) (hj : j ≤ m + 3) :
    tilt 3 m R j = ((m : ℝ) + 3 - j) * ((m : ℝ) + 2 - j) * ((m : ℝ) + 1 - j)
      / (((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1)) * R ^ j := by
  rcases le_or_gt j m with h | h
  · exact tilt_three m R j h
  · rw [tilt_eq_zero 3 m R j h]
    have hz : ((m : ℝ) + 3 - j) * ((m : ℝ) + 2 - j) * ((m : ℝ) + 1 - j) = 0 := by
      obtain ⟨i, hi, rfl⟩ : ∃ i, i < 3 ∧ j = m + 1 + i := ⟨j - (m + 1), by omega, by omega⟩
      interval_cases i <;> push_cast <;> ring
    rw [hz]; simp

/-- The algebra of the second difference at `R = m/(m-1)`: with `L = m - 1 - b`, it equals
`R^(b+1) (L+1) (L² - (6M+1) L + 6M²) / ((m+1)(m+2)(m+3) M²)`, `M = m - 1`, and
`L² - (6M+1) L + 6M² = (M - L)(6M - L) + (M - 1) L ≥ 0` for `0 ≤ L ≤ M`. -/
lemma conv_alg (m b P : ℝ) (hP : 0 ≤ P) (hm : 2 ≤ m) (hb0 : 0 ≤ b) (hb : b + 1 ≤ m) :
    0 ≤ (m + 3 - (b + 1)) * (m + 2 - (b + 1)) * (m + 1 - (b + 1))
          / ((m + 3) * (m + 2) * (m + 1)) * P
      - 2 * ((m + 3 - (b + 2)) * (m + 2 - (b + 2)) * (m + 1 - (b + 2))
          / ((m + 3) * (m + 2) * (m + 1)) * (P * (m / (m - 1))))
      + (m + 3 - (b + 3)) * (m + 2 - (b + 3)) * (m + 1 - (b + 3))
          / ((m + 3) * (m + 2) * (m + 1)) * (P * (m / (m - 1)) ^ 2) := by
  have hM : 0 < m - 1 := by linarith
  have hne : m - 1 ≠ 0 := hM.ne'
  have hD : 0 < (m + 3) * (m + 2) * (m + 1) := by positivity
  have key : (m + 3 - (b + 1)) * (m + 2 - (b + 1)) * (m + 1 - (b + 1))
          / ((m + 3) * (m + 2) * (m + 1)) * P
      - 2 * ((m + 3 - (b + 2)) * (m + 2 - (b + 2)) * (m + 1 - (b + 2))
          / ((m + 3) * (m + 2) * (m + 1)) * (P * (m / (m - 1))))
      + (m + 3 - (b + 3)) * (m + 2 - (b + 3)) * (m + 1 - (b + 3))
          / ((m + 3) * (m + 2) * (m + 1)) * (P * (m / (m - 1)) ^ 2)
      = P * (m - b) * ((m - 1 - b) ^ 2 - (6 * (m - 1) + 1) * (m - 1 - b) + 6 * (m - 1) ^ 2)
          / ((m + 3) * (m + 2) * (m + 1) * (m - 1) ^ 2) := by
    field_simp
    ring
  rw [key]
  have hQ : 0 ≤ (m - 1 - b) ^ 2 - (6 * (m - 1) + 1) * (m - 1 - b) + 6 * (m - 1) ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b) (by linarith : (0 : ℝ) ≤ 5 * (m - 1) + b),
      mul_nonneg (by linarith : (0 : ℝ) ≤ m - 2) (by linarith : (0 : ℝ) ≤ m - 1 - b)]
  have hmb : 0 ≤ m - b := by linarith
  positivity

/-- Convexity of the tilted coefficients of `S_{3,m}` at `R = m/(m-1)`. -/
lemma conv_three (m : ℕ) (hm : 2 ≤ m) (b : ℕ) :
    0 ≤ tilt 3 m ((m : ℝ) / ((m : ℝ) - 1)) (b + 1)
      - 2 * tilt 3 m ((m : ℝ) / ((m : ℝ) - 1)) (b + 2)
      + tilt 3 m ((m : ℝ) / ((m : ℝ) - 1)) (b + 3) := by
  set R := (m : ℝ) / ((m : ℝ) - 1) with hR
  rcases lt_or_ge b m with hb | hb
  · have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hbR : (b : ℝ) + 1 ≤ m := by exact_mod_cast hb
    rw [tilt_three' m R _ (by omega), tilt_three' m R _ (by omega), tilt_three' m R _ (by omega)]
    have hR0 : 0 ≤ R := by rw [hR]; apply div_nonneg <;> linarith
    have e2 : R ^ (b + 2) = R ^ (b + 1) * R := by ring
    have e3 : R ^ (b + 3) = R ^ (b + 1) * R ^ 2 := by ring
    rw [e2, e3]
    push_cast
    exact conv_alg (m : ℝ) (b : ℝ) (R ^ (b + 1)) (pow_nonneg hR0 _) hmR (by positivity) hbR
  · rw [tilt_eq_zero 3 m R _ (by omega), tilt_eq_zero 3 m R _ (by omega),
      tilt_eq_zero 3 m R _ (by omega)]
    norm_num

/-- `Re S_{3,m} ≥ 0` on the closed disk with diameter `[0, m/(m-1)]`, every `m ≥ 2`. -/
theorem re_shiftedS_three_tilted (m : ℕ) (hm : 2 ≤ m) (ζ : ℂ)
    (h : Complex.normSq ζ ≤ (m : ℝ) / ((m : ℝ) - 1) * ζ.re) : 0 ≤ (shiftedS 3 m ζ).re := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  exact re_shiftedS_nonneg_tilted 3 m _ (div_pos (by linarith) (by linarith)) (conv_three m hm) ζ h

/-! ### Row `k = 3`: the modulus of `q` on the disk with diameter `[0, m]` -/

/-- The certificate polynomial for `|1 + S_{m,3}| ≥ 1` (all coefficients nonnegative). -/
noncomputable def b3Poly (m σ τ : ℝ) : ℝ :=
  2 * m + 4 * m * τ ^ 2 + 2 * m * τ ^ 4 + 10 * m * σ + 12 * m * σ * τ ^ 2 + 2 * m * σ * τ ^ 4
    + 20 * m * σ ^ 2 + 12 * m * σ ^ 2 * τ ^ 2 + 20 * m * σ ^ 3 + 4 * m * σ ^ 3 * τ ^ 2
    + 10 * m * σ ^ 4 + 2 * m * σ ^ 5 + (29/3) * m ^ 2 + (46/3) * m ^ 2 * τ ^ 2
    + (17/3) * m ^ 2 * τ ^ 4 + (136/3) * m ^ 2 * σ + 44 * m ^ 2 * σ * τ ^ 2
    + (20/3) * m ^ 2 * σ * τ ^ 4 + (254/3) * m ^ 2 * σ ^ 2 + 42 * m ^ 2 * σ ^ 2 * τ ^ 2
    + (236/3) * m ^ 2 * σ ^ 3 + (40/3) * m ^ 2 * σ ^ 3 * τ ^ 2 + (109/3) * m ^ 2 * σ ^ 4
    + (20/3) * m ^ 2 * σ ^ 5 + (127/6) * m ^ 3 + 19 * m ^ 3 * τ ^ 2 + (35/6) * m ^ 3 * τ ^ 4
    + (535/6) * m ^ 3 * σ + 59 * m ^ 3 * σ * τ ^ 2 + (17/2) * m ^ 3 * σ * τ ^ 4
    + 149 * m ^ 3 * σ ^ 2 + 57 * m ^ 3 * σ ^ 2 * τ ^ 2 + (371/3) * m ^ 3 * σ ^ 3
    + 17 * m ^ 3 * σ ^ 3 * τ ^ 2 + (307/6) * m ^ 3 * σ ^ 4 + (17/2) * m ^ 3 * σ ^ 5
    + (103/4) * m ^ 4 + (59/6) * m ^ 4 * τ ^ 2 + (11/4) * m ^ 4 * τ ^ 4 + (187/2) * m ^ 4 * σ
    + 38 * m ^ 4 * σ * τ ^ 2 + (31/6) * m ^ 4 * σ * τ ^ 4 + (805/6) * m ^ 4 * σ ^ 2
    + (75/2) * m ^ 4 * σ ^ 2 * τ ^ 2 + 96 * m ^ 4 * σ ^ 3 + (31/3) * m ^ 4 * σ ^ 3 * τ ^ 2
    + (139/4) * m ^ 4 * σ ^ 4 + (31/6) * m ^ 4 * σ ^ 5 + (55/3) * m ^ 5 + 3 * m ^ 5 * τ ^ 2
    + (2/3) * m ^ 5 * τ ^ 4 + (317/6) * m ^ 5 * σ + 13 * m ^ 5 * σ * τ ^ 2
    + (3/2) * m ^ 5 * σ * τ ^ 4 + 61 * m ^ 5 * σ ^ 2 + 12 * m ^ 5 * σ ^ 2 * τ ^ 2
    + (109/3) * m ^ 5 * σ ^ 3 + 3 * m ^ 5 * σ ^ 3 * τ ^ 2 + (34/3) * m ^ 5 * σ ^ 4
    + (3/2) * m ^ 5 * σ ^ 5 + (85/12) * m ^ 6 + (5/6) * m ^ 6 * τ ^ 2 + (1/12) * m ^ 6 * τ ^ 4
    + (79/6) * m ^ 6 * σ + 2 * m ^ 6 * σ * τ ^ 2 + (1/6) * m ^ 6 * σ * τ ^ 4
    + (67/6) * m ^ 6 * σ ^ 2 + (3/2) * m ^ 6 * σ ^ 2 * τ ^ 2 + (16/3) * m ^ 6 * σ ^ 3
    + (1/3) * m ^ 6 * σ ^ 3 * τ ^ 2 + (17/12) * m ^ 6 * σ ^ 4 + (1/6) * m ^ 6 * σ ^ 5

lemma b3Poly_nonneg (m σ τ : ℝ) (hm : 0 ≤ m) (hσ : 0 ≤ σ) : 0 ≤ b3Poly m σ τ := by
  unfold b3Poly; positivity

/-- The certificate identity: with `D = (m+1)(m+2)(m+3)`, `A + iB = 6 P(u)` for
`P(u) = 1 + (m+1) u + C(m+2,2) u² + C(m+3,3) u³`, `u = s + i t`:
`m⁶ (A² + B² - D² (s² + t²)³) = 36 · b3Poly(m, m s - 1, m t)`. -/
lemma b3_identity (m s t : ℝ) :
    m ^ 6 * ((6 + 6 * (m + 1) * s + 3 * (m + 1) * (m + 2) * (s ^ 2 - t ^ 2)
          + (m + 1) * (m + 2) * (m + 3) * (s ^ 3 - 3 * s * t ^ 2))
        * (6 + 6 * (m + 1) * s + 3 * (m + 1) * (m + 2) * (s ^ 2 - t ^ 2)
          + (m + 1) * (m + 2) * (m + 3) * (s ^ 3 - 3 * s * t ^ 2))
        + (6 * (m + 1) * t + 3 * (m + 1) * (m + 2) * (2 * s * t)
          + (m + 1) * (m + 2) * (m + 3) * (3 * s ^ 2 * t - t ^ 3))
        * (6 * (m + 1) * t + 3 * (m + 1) * (m + 2) * (2 * s * t)
          + (m + 1) * (m + 2) * (m + 3) * (3 * s ^ 2 * t - t ^ 3))
        - ((m + 1) * (m + 2) * (m + 3)) ^ 2 * (s ^ 2 + t ^ 2) ^ 3)
      = 36 * b3Poly m (m * s - 1) (m * t) := by
  unfold b3Poly; ring

lemma cubic_re (a0 a1 a2 a3 : ℝ) (u : ℂ) :
    ((a0 : ℂ) + (a1 : ℂ) * u + (a2 : ℂ) * u ^ 2 + (a3 : ℂ) * u ^ 3).re
      = a0 + a1 * u.re + a2 * (u.re ^ 2 - u.im ^ 2) + a3 * (u.re ^ 3 - 3 * u.re * u.im ^ 2) := by
  have p2 : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by rw [pow_two, Complex.mul_re]; ring
  have p3 : (u ^ 3).re = u.re ^ 3 - 3 * u.re * u.im ^ 2 := by
    rw [pow_succ, pow_two, Complex.mul_re, Complex.mul_re, Complex.mul_im]; ring
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, p2, p3]

lemma cubic_im (a0 a1 a2 a3 : ℝ) (u : ℂ) :
    ((a0 : ℂ) + (a1 : ℂ) * u + (a2 : ℂ) * u ^ 2 + (a3 : ℂ) * u ^ 3).im
      = a1 * u.im + a2 * (2 * u.re * u.im) + a3 * (3 * u.re ^ 2 * u.im - u.im ^ 3) := by
  have p2 : (u ^ 2).im = 2 * u.re * u.im := by rw [pow_two, Complex.mul_im]; ring
  have p3 : (u ^ 3).im = 3 * u.re ^ 2 * u.im - u.im ^ 3 := by
    rw [pow_succ, pow_two, Complex.mul_im, Complex.mul_re, Complex.mul_im]; ring
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, p2, p3]
  ring

/-- `|1 + S_{m,3}(x)| ≥ 1` on the closed disk with diameter `[0, m]`, every `m ≥ 1`. -/
theorem one_le_norm_q_three (m : ℕ) (hm : 1 ≤ m) (x : ℂ)
    (h : Complex.normSq x ≤ (m : ℝ) * x.re) : 1 ≤ ‖1 + shiftedS m 3 x‖ := by
  by_cases hx : x = 0
  · subst hx; simp [shiftedS_three]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = x⁻¹ := ⟨_, rfl⟩
  have hxu : x * u = 1 := by rw [hu]; exact mul_inv_cancel₀ hx
  have hq0 : (((m : ℂ) + 3) * ((m : ℂ) + 2) * ((m : ℂ) + 1)) * (1 + shiftedS m 3 x)
      = ((m : ℂ) + 3) * ((m : ℂ) + 2) * ((m : ℂ) + 1) + 3 * ((m : ℂ) + 2) * ((m : ℂ) + 1) * x
        + 6 * ((m : ℂ) + 1) * x ^ 2 + 6 * x ^ 3 := by
    rw [shiftedS_three]
    have h3 : (m : ℂ) + 3 ≠ 0 := by norm_cast
    have h2 : (m : ℂ) + 2 ≠ 0 := by norm_cast
    have h1 : (m : ℂ) + 1 ≠ 0 := by norm_cast
    field_simp
    ring
  -- `D u³ q = 6 P(u)` with real coefficients
  have hid : ((((m + 1) * (m + 2) * (m + 3) : ℝ) : ℂ)) * u ^ 3 * (1 + shiftedS m 3 x)
      = ((6 : ℝ) : ℂ) + ((6 * (m + 1) : ℝ) : ℂ) * u + ((3 * (m + 1) * (m + 2) : ℝ) : ℂ) * u ^ 2
        + (((m + 1) * (m + 2) * (m + 3) : ℝ) : ℂ) * u ^ 3 := by
    push_cast
    linear_combination u ^ 3 * hq0
      + (3 * ((m : ℂ) + 2) * ((m : ℂ) + 1) * u ^ 2 + 6 * ((m : ℂ) + 1) * u * (x * u + 1)
        + 6 * ((x * u) ^ 2 + x * u + 1)) * hxu
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = u.re := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = u.im := ⟨_, rfl⟩
  have hnx : 0 < Complex.normSq x := Complex.normSq_pos.mpr hx
  have hsx : s = x.re / Complex.normSq x := by rw [hs, hu, Complex.inv_re]
  have hms : 0 ≤ (m : ℝ) * s - 1 := by
    rw [hsx, mul_div_assoc', sub_nonneg, le_div_iff₀ hnx]; linarith
  have hcert : ((m + 1) * (m + 2) * (m + 3) : ℝ) ^ 2 * (s ^ 2 + t ^ 2) ^ 3
      ≤ Complex.normSq (((6 : ℝ) : ℂ) + ((6 * (m + 1) : ℝ) : ℂ) * u
        + ((3 * (m + 1) * (m + 2) : ℝ) : ℂ) * u ^ 2
        + (((m + 1) * (m + 2) * (m + 3) : ℝ) : ℂ) * u ^ 3) := by
    rw [Complex.normSq_apply, cubic_re, cubic_im, ← hs, ← ht]
    have hb := b3_identity (m : ℝ) s t
    have hp := b3Poly_nonneg (m : ℝ) ((m : ℝ) * s - 1) ((m : ℝ) * t) (by positivity) hms
    have hm6 : 0 < (m : ℝ) ^ 6 := by positivity
    have h0 : 0 ≤ (m : ℝ) ^ 6 * ((6 + 6 * (m + 1) * s + 3 * (m + 1) * (m + 2) * (s ^ 2 - t ^ 2)
          + (m + 1) * (m + 2) * (m + 3) * (s ^ 3 - 3 * s * t ^ 2))
        * (6 + 6 * (m + 1) * s + 3 * (m + 1) * (m + 2) * (s ^ 2 - t ^ 2)
          + (m + 1) * (m + 2) * (m + 3) * (s ^ 3 - 3 * s * t ^ 2))
        + (6 * (m + 1) * t + 3 * (m + 1) * (m + 2) * (2 * s * t)
          + (m + 1) * (m + 2) * (m + 3) * (3 * s ^ 2 * t - t ^ 3))
        * (6 * (m + 1) * t + 3 * (m + 1) * (m + 2) * (2 * s * t)
          + (m + 1) * (m + 2) * (m + 3) * (3 * s ^ 2 * t - t ^ 3))
        - ((m + 1) * (m + 2) * (m + 3)) ^ 2 * (s ^ 2 + t ^ 2) ^ 3) := by
      rw [hb]; exact mul_nonneg (by norm_num) hp
    have h1 := (mul_nonneg_iff_of_pos_left hm6).mp h0
    linarith
  have hnu : Complex.normSq u = s ^ 2 + t ^ 2 := by rw [Complex.normSq_apply, hs, ht]; ring
  have hu0 : 0 < Complex.normSq u := Complex.normSq_pos.mpr (by rw [hu]; exact inv_ne_zero hx)
  have hnorm : ((m + 1) * (m + 2) * (m + 3) : ℝ) ^ 2 * (s ^ 2 + t ^ 2) ^ 3
      * Complex.normSq (1 + shiftedS m 3 x)
      = Complex.normSq (((6 : ℝ) : ℂ) + ((6 * (m + 1) : ℝ) : ℂ) * u
        + ((3 * (m + 1) * (m + 2) : ℝ) : ℂ) * u ^ 2
        + (((m + 1) * (m + 2) * (m + 3) : ℝ) : ℂ) * u ^ 3) := by
    rw [← hid, Complex.normSq_mul, Complex.normSq_mul, map_pow, hnu, Complex.normSq_ofReal]
    ring
  have hpos : 0 < ((m + 1) * (m + 2) * (m + 3) : ℝ) ^ 2 * (s ^ 2 + t ^ 2) ^ 3 := by
    rw [← hnu]; positivity
  have hq1 : 1 ≤ Complex.normSq (1 + shiftedS m 3 x) := by
    by_contra hlt
    rw [not_le] at hlt
    have := mul_lt_mul_of_pos_left hlt hpos
    rw [mul_one, hnorm] at this
    linarith
  rw [Complex.normSq_eq_norm_sq] at hq1
  nlinarith [norm_nonneg (1 + shiftedS m 3 x)]

/-- The split for `k = 3`: inside the disk with diameter `[0, m]` in `x = 1 - v` the far value has
`|q| ≥ 1` (B3); outside it `1 - 1/v` lies in the disk with diameter `[0, m/(m-1)]`, where `Re p ≥ 1`
(A3). Hence the key inequality holds on the whole row `k = 3`. -/
theorem key_three (m : ℕ) (hm : 2 ≤ m) (v : ℂ) : KeyAt 3 m v := by
  unfold KeyAt
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  by_cases hd : Complex.normSq (1 - v) ≤ (m : ℝ) * (1 - v).re
  · exact Or.inr (one_le_norm_q_three m (by omega) (1 - v) hd)
  · left
    rw [not_le] at hd
    have hv : v ≠ 0 := by
      rintro rfl
      simp at hd
      linarith
    have hn : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
    have hn' : Complex.normSq v = v.re * v.re + v.im * v.im := Complex.normSq_apply v
    have hd' : (m : ℝ) * (1 - v.re) < Complex.normSq v - 2 * v.re + 1 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im] at hd
      rw [hn']; nlinarith
    have hζ : Complex.normSq (1 - v⁻¹) ≤ (m : ℝ) / ((m : ℝ) - 1) * (1 - v⁻¹).re := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.inv_re, Complex.inv_im,
        Complex.one_re, Complex.one_im]
      set n := Complex.normSq v
      have e : (1 - v.re / n) * (1 - v.re / n) + (0 - -v.im / n) * (0 - -v.im / n)
          = 1 - 2 * (v.re / n) + (v.re * v.re + v.im * v.im) / (n * n) := by ring
      have e2 : (v.re * v.re + v.im * v.im) / (n * n) = 1 / n := by
        rw [← hn']; field_simp
      rw [e, e2]
      have hm1 : (0 : ℝ) < m - 1 := by linarith
      have key : (m : ℝ) / ((m : ℝ) - 1) * (1 - v.re / n) - (1 - 2 * (v.re / n) + 1 / n)
          = ((n - 2 * v.re + 1) - m * (1 - v.re)) / (((m : ℝ) - 1) * n) := by
        field_simp; ring
      have : 0 ≤ ((n - 2 * v.re + 1) - m * (1 - v.re)) / (((m : ℝ) - 1) * n) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hre := re_shiftedS_three_tilted m hm _ hζ
    calc (1 : ℝ) ≤ (1 + shiftedS 3 m (1 - v⁻¹)).re := by
          rw [Complex.add_re, Complex.one_re]; linarith
      _ ≤ ‖1 + shiftedS 3 m (1 - v⁻¹)‖ := Complex.re_le_norm _

end DualMeanValueTwo
