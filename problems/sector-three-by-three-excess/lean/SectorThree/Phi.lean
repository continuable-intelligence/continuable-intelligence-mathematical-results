import SectorThree.Statement

/-! # The supremum of the `2 × 2` formula at `α = π/16` is at most `1.576`

With `u = α y`, `a = e^u`, `w = a + 1/a` the inequality `phi α y ≤ c` becomes a polynomial
inequality in `w ≥ 2`; its certificate is a square plus a positive constant plus `(w - 2)^3` times
a polynomial with positive coefficients.
-/

set_option autoImplicit false

namespace SectorThree

open Real

/-- An upper bound for `sin (π/16)` from the nested square roots. -/
theorem sin_pi_div_sixteen_le : sin (π / 16) ≤ 1951 / 10000 := by
  rw [sin_pi_div_sixteen]
  have h2 : (14142135 / 10000000 : ℝ) ≤ √2 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h3 : (18477441 / 10000000 : ℝ) ≤ √(2 + √2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
  have h4 : √(2 - √(2 + √2)) ≤ 3902 / 10000 := by
    rw [show (3902 / 10000 : ℝ) = √((3902 / 10000) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- The polynomial certificate. -/
theorem poly_nonneg {w : ℝ} (hw : 2 ≤ w) :
    0 ≤ 4 * (197 / 125) * ((w ^ 2 - 2) ^ 2 - 2) *
        ((197 / 125) * ((w ^ 2 - 2) ^ 2 - 2) - 2 * (1951 / 10000) * (2 * w * (w ^ 2 - 2))) -
      (w ^ 2 - 4) * (2 * w * (w ^ 2 - 2)) ^ 2 := by
  obtain ⟨z, hz, rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ w = z + 2 := ⟨w - 2, by linarith, by ring⟩
  have e : 4 * (197 / 125) * (((z + 2) ^ 2 - 2) ^ 2 - 2) *
        ((197 / 125) * (((z + 2) ^ 2 - 2) ^ 2 - 2) -
          2 * (1951 / 10000) * (2 * (z + 2) * ((z + 2) ^ 2 - 2))) -
      ((z + 2) ^ 2 - 4) * (2 * (z + 2) * ((z + 2) ^ 2 - 2)) ^ 2 =
      58941036 / 78125 * (z - 31067 / 1403358) ^ 2 + 247582569 / 18272890625 +
        z ^ 3 * (7390338 / 3125 + 44294492 / 15625 * z + 133236294 / 78125 * z ^ 2 +
          42841862 / 78125 * z ^ 3 + 7034533 / 78125 * z ^ 4 + 92736 / 15625 * z ^ 5) := by
    ring
  rw [e]
  have h1 : 0 ≤ 7390338 / 3125 + 44294492 / 15625 * z + 133236294 / 78125 * z ^ 2 +
      42841862 / 78125 * z ^ 3 + 7034533 / 78125 * z ^ 4 + 92736 / 15625 * z ^ 5 := by
    have := pow_nonneg hz 2
    have := pow_nonneg hz 3
    have := pow_nonneg hz 4
    have := pow_nonneg hz 5
    linarith
  have h2 := mul_nonneg (pow_nonneg hz 3) h1
  have h3 := sq_nonneg (z - 31067 / 1403358)
  linarith

/-- The bound in the variables `a = e^u`, `b = e^{-u}`. -/
theorem bound_ab {a b σ : ℝ} (hab : a * b = 1) (ha1 : 1 < a) (hσ : σ ≤ 1951 / 10000) :
    (a ^ 4 - b ^ 4) / (a ^ 4 + b ^ 4) * ((σ + √(σ ^ 2 + ((a - b) / 2) ^ 2)) / ((a - b) / 2)) ≤
      197 / 125 := by
  have hb1 : b < 1 := by nlinarith
  obtain ⟨w, hw_def⟩ : ∃ w, w = a + b := ⟨_, rfl⟩
  obtain ⟨d, hd_def⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hd_def]; linarith
  have hw2 : 2 ≤ w := by rw [hw_def]; nlinarith [sq_nonneg (a - b)]
  obtain ⟨Nn, hNn_def⟩ : ∃ Nn, Nn = (w ^ 2 - 2) ^ 2 - 2 := ⟨_, rfl⟩
  obtain ⟨G, hG_def⟩ : ∃ G, G = 2 * w * (w ^ 2 - 2) := ⟨_, rfl⟩
  have hplus : a ^ 4 + b ^ 4 = Nn := by
    rw [hNn_def, hw_def]
    linear_combination (-2 * (a * b + 1) - 4 * (a ^ 2 + b ^ 2) - 4 * (a * b - 1)) * hab
  have hminus : a ^ 4 - b ^ 4 = d * w * (w ^ 2 - 2) := by
    rw [hd_def, hw_def]
    linear_combination (-2 * (a - b) * (a + b)) * hab
  have hsh2 : ((a - b) / 2) ^ 2 = (w ^ 2 - 4) / 4 := by
    rw [hw_def]
    linear_combination (-1 : ℝ) * hab
  have hw4 : 4 ≤ w ^ 2 := by nlinarith
  have hNn : 2 ≤ Nn := by rw [hNn_def]; nlinarith
  have hG : 0 < G := by rw [hG_def]; nlinarith
  have hP := poly_nonneg hw2
  rw [← hNn_def, ← hG_def] at hP
  have key1 : (w ^ 2 - 4) * G ^ 2 / 4 ≤ 197 / 125 * Nn * (197 / 125 * Nn - 2 * σ * G) := by
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Nn) hG.le) (sub_nonneg.2 hσ)]
  have key2 : 0 ≤ 197 / 125 * Nn - σ * G := by
    have h1 : 0 ≤ 197 / 125 * Nn * (197 / 125 * Nn - 2 * σ * G) := by
      have : 0 ≤ (w ^ 2 - 4) * G ^ 2 / 4 := by positivity
      linarith
    have h2 : 0 ≤ 197 / 125 * Nn - 2 * σ * G :=
      (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 197 / 125 * Nn)).1 h1
    linarith
  obtain ⟨R, hR_def⟩ : ∃ R, R = √(σ ^ 2 + ((a - b) / 2) ^ 2) := ⟨_, rfl⟩
  have hR : R ≤ (197 / 125 * Nn - σ * G) / G := by
    rw [hR_def, hsh2]
    rw [show (197 / 125 * Nn - σ * G) / G = √(((197 / 125 * Nn - σ * G) / G) ^ 2) by
      rw [Real.sqrt_sq (div_nonneg key2 hG.le)]]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith [key1]
  rw [← hR_def, hplus, hminus, ← hd_def]
  have e2 : d * w * (w ^ 2 - 2) / Nn * ((σ + R) / (d / 2)) = G * (σ + R) / Nn := by
    rw [hG_def]
    field_simp
  rw [e2, div_le_iff₀ (by linarith)]
  have := mul_le_mul_of_nonneg_left hR hG.le
  rw [mul_div_cancel₀ _ hG.ne'] at this
  nlinarith

/-- **The bound for the `2 × 2` formula** at `α = π/16`. -/
theorem phi_le {y : ℝ} (hy : 0 < y) : phi (π / 16) y ≤ 197 / 125 := by
  have hu : 0 < π / 16 * y := by positivity
  have hab : exp (π / 16 * y) * exp (-(π / 16 * y)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have ha1 : 1 < exp (π / 16 * y) := by
    have := Real.add_one_lt_exp hu.ne'
    linarith
  have h := bound_ab hab ha1 sin_pi_div_sixteen_le
  have ha4 : exp (4 * (π / 16 * y)) = exp (π / 16 * y) ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hb4 : exp (-(4 * (π / 16 * y))) = exp (-(π / 16 * y)) ^ 4 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hth : tanh (π * y / 4) = (exp (π / 16 * y) ^ 4 - exp (-(π / 16 * y)) ^ 4) /
      (exp (π / 16 * y) ^ 4 + exp (-(π / 16 * y)) ^ 4) := by
    rw [show π * y / 4 = 4 * (π / 16 * y) by ring, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
      Real.cosh_eq, ha4, hb4]
    field_simp
  rw [phi, hth, Real.sinh_eq]
  exact h

/-- The image of `phi (π/16)` on `y > 0` is bounded above by `1.576`. -/
theorem phi_bddAbove : BddAbove (phi (π / 16) '' Set.Ioi 0) := by
  refine ⟨197 / 125, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact phi_le hy

theorem sSup_phi_le : sSup (phi (π / 16) '' Set.Ioi 0) ≤ 197 / 125 := by
  refine csSup_le ⟨phi (π / 16) 1, 1, Set.mem_Ioi.2 one_pos, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  exact phi_le hy

end SectorThree
