import LiebThirringSum.Kinetic

set_option autoImplicit false

/-!
# The exponent pair (3/2, 2) in one dimension and the product class

For a one-dimensional density matrix `0 ≤ γ ≤ 1` with density `ρ` (on one cell of a periodic
state, or on the line) write `N = ∫ ρ`, `Y = ∫ ρ²`, `X = ∫ ρ^{5/3}`, `T` for the kinetic
energy and `M = Tr γ³ ≤ N`. The sharp Lieb-Thirring law at the exponent `3/2` in one dimension
(constant `3/16`), read through the trace Hölder inequality, says that
`(max (∫ V ρ - T) 0)³ ≤ (3/16)² (∫ V²)² M` for every `V ≥ 0`.

* `legendre_three_halves`: for `ρ ≥ 0` in `L²` and `M > 0` that family of bounds holds for every
  `V ≥ 0` in `L²` if and only if `3 Y² ≤ T M`. The backward direction tests the matched
  potential `V = (12 Y / M) ρ`; the forward direction is Cauchy-Schwarz with the weighted
  arithmetic-geometric step `young_three_halves`, whose certificate is
  `27 (a + b)⁴ - 256 a³ b = (a - 3b)² (27 a² + 14 a b + 3 b²)` (`quartic_amgm`).
* `holder_two_one`: `X³ ≤ Y² N` (exponents `3/2` and `3` on `ρ^{4/3} · ρ^{1/3}`).
* `prod_of_three_halves`: `3 Y² ≤ T M` with `0 < M ≤ N` gives `9 X³ ≤ 3 T N²`, the kinetic
  inequality for `γ ⊗ γ ⊗ γ` in three dimensions with the constant `9` in place of `Kcl3`.
* `nine_div_Kcl3_bounds`: `49/50 < 9 / Kcl3 < 1`; `phi_lower`: the ratio
  `3 T N² / (Kcl3 X³)` is at least `49/50`.
-/

open MeasureTheory

namespace LiebThirringSum

/-- The certificate of the weighted arithmetic-geometric step with weights `3/4` and `1/4`. -/
theorem quartic_amgm (a b : ℝ) :
    27 * (a + b) ^ 4 - 256 * a ^ 3 * b =
      (a - 3 * b) ^ 2 * (27 * a ^ 2 + 14 * a * b + 3 * b ^ 2) := by
  ring

/-- `256 a³ b ≤ 27 (a + b)⁴` for `a, b ≥ 0`. -/
theorem amgm_three_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    256 * a ^ 3 * b ≤ 27 * (a + b) ^ 4 := by
  have h := quartic_amgm a b
  have : 0 ≤ (a - 3 * b) ^ 2 * (27 * a ^ 2 + 14 * a * b + 3 * b ^ 2) := by positivity
  linarith

/-- The scalar Legendre step of the exponent pair `(3/2, 2)`: from `A² ≤ Q Y` and
`3 Y² ≤ T M` follows `(max (A - T) 0)³ ≤ (3/16)² Q² M`. -/
theorem young_three_halves {A Q Y T M : ℝ} (hM : 0 < M) (hCS : A ^ 2 ≤ Q * Y)
    (hT : 3 * Y ^ 2 ≤ T * M) : (max (A - T) 0) ^ 3 ≤ (3 / 16) ^ 2 * Q ^ 2 * M := by
  rcases le_total (A - T) 0 with h | h
  · rw [max_eq_right h]
    have : (0 : ℝ) ≤ (3 / 16) ^ 2 * Q ^ 2 * M := by positivity
    simpa using this
  · rw [max_eq_left h]
    set a := A - T with ha
    set b := 3 * Y ^ 2 / M with hb
    have hb0 : 0 ≤ b := by positivity
    have hbM : b * M = 3 * Y ^ 2 := by
      rw [hb]
      field_simp
    have hbT : b ≤ T := by
      rw [hb, div_le_iff₀ hM]
      linarith
    have hab0 : 0 ≤ a + b := by linarith
    have hab : a + b ≤ A := by linarith
    have h2 : (a + b) ^ 2 ≤ Q * Y := le_trans (pow_le_pow_left₀ hab0 hab 2) hCS
    have h4 : (a + b) ^ 4 ≤ (Q * Y) ^ 2 := by
      have := pow_le_pow_left₀ (sq_nonneg (a + b)) h2 2
      calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
        _ ≤ (Q * Y) ^ 2 := this
    have key : 256 * a ^ 3 * b ≤ 9 * Q ^ 2 * M * b := by
      have e : 27 * (Q * Y) ^ 2 = 9 * Q ^ 2 * M * b := by
        have : 27 * (Q * Y) ^ 2 = 9 * Q ^ 2 * (3 * Y ^ 2) := by ring
        rw [this, ← hbM]
        ring
      calc 256 * a ^ 3 * b ≤ 27 * (a + b) ^ 4 := amgm_three_one h hb0
        _ ≤ 27 * (Q * Y) ^ 2 := by linarith
        _ = 9 * Q ^ 2 * M * b := e
    rcases eq_or_lt_of_le hb0 with hb' | hb'
    · have hY : Y = 0 := by
        have : 3 * Y ^ 2 = 0 := by rw [← hbM, ← hb']; ring
        have : Y ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      rw [hY, mul_zero] at h2
      have ha0 : a = 0 := by
        have : (a + b) ^ 2 = 0 := le_antisymm h2 (sq_nonneg _)
        have : a + b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
        rw [← hb'] at this
        linarith
      rw [ha0]
      have : (0 : ℝ) ≤ (3 / 16) ^ 2 * Q ^ 2 * M := by positivity
      simpa using this
    · have h256 : 256 * a ^ 3 ≤ 9 * Q ^ 2 * M := le_of_mul_le_mul_right key hb'
      nlinarith

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Cauchy-Schwarz for nonnegative functions in `L²`, squared. -/
theorem sq_integral_mul_le {f g : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal 2) μ := by simpa using hg
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hf0) (Filter.Eventually.of_forall hg0) hf' hg'
  have e : ∀ h : α → ℝ, ∫ x, h x ^ (2 : ℝ) ∂μ = ∫ x, h x ^ 2 ∂μ := fun h ↦ by
    congr 1
    ext x
    exact_mod_cast Real.rpow_natCast (h x) 2
  rw [e f, e g] at hH
  have hA : 0 ≤ ∫ x, f x * g x ∂μ := integral_nonneg fun x ↦ mul_nonneg (hf0 x) (hg0 x)
  have hB : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hC : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  calc (∫ x, f x * g x ∂μ) ^ 2
      ≤ ((∫ x, f x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * (∫ x, g x ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hA hH 2
    _ = (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hB, ← Real.rpow_mul_natCast hC]
        norm_num

/-- The Legendre law of the exponent pair `(3/2, 2)`: `3 (∫ ρ²)² ≤ T M` holds if and only if
`(max (∫ V ρ - T) 0)³ ≤ (3/16)² (∫ V²)² M` for every `V ≥ 0` in `L²`. -/
theorem legendre_three_halves {ρ : α → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x) (hρ : MemLp ρ 2 μ) {T M : ℝ}
    (hM : 0 < M) :
    3 * (∫ x, ρ x ^ 2 ∂μ) ^ 2 ≤ T * M ↔
      ∀ V : α → ℝ, (∀ x, 0 ≤ V x) → MemLp V 2 μ →
        (max (∫ x, V x * ρ x ∂μ - T) 0) ^ 3 ≤ (3 / 16) ^ 2 * (∫ x, V x ^ 2 ∂μ) ^ 2 * M := by
  set Y := ∫ x, ρ x ^ 2 ∂μ with hY
  constructor
  · intro h V hV0 hV
    exact young_three_halves hM (sq_integral_mul_le hV0 hρ0 hV hρ) h
  · intro h
    have hY0 : 0 ≤ Y := integral_nonneg fun x ↦ sq_nonneg _
    set t := 12 * Y / M with ht
    have ht0 : 0 ≤ t := by positivity
    have h2 := h (fun x ↦ t * ρ x) (fun x ↦ mul_nonneg ht0 (hρ0 x)) (hρ.const_mul t)
    have e1 : ∫ x, t * ρ x * ρ x ∂μ = t * Y := by
      rw [hY, ← integral_const_mul]
      congr 1
      ext x
      ring
    have e2 : ∫ x, (t * ρ x) ^ 2 ∂μ = t ^ 2 * Y := by
      rw [hY, ← integral_const_mul]
      congr 1
      ext x
      ring
    simp only [e1, e2] at h2
    have e3 : (3 / 16 : ℝ) ^ 2 * (t ^ 2 * Y) ^ 2 * M = (9 * Y ^ 2 / M) ^ 3 := by
      rw [ht]
      field_simp
      ring
    rw [e3] at h2
    have hc : max (t * Y - T) 0 ≤ 9 * Y ^ 2 / M :=
      le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity) h2
    have h4 : t * Y - T ≤ 9 * Y ^ 2 / M := le_trans (le_max_left _ _) hc
    have e4 : t * Y = 12 * Y ^ 2 / M := by
      rw [ht]
      ring
    rw [e4] at h4
    have h5 : 3 * Y ^ 2 / M ≤ T := by
      have : 12 * Y ^ 2 / M - 9 * Y ^ 2 / M = 3 * Y ^ 2 / M := by ring
      linarith
    rwa [div_le_iff₀ hM] at h5

/-- Hölder with exponents `3/2` and `3` on `ρ^{4/3} · ρ^{1/3}`:
`(∫ ρ^{5/3})³ ≤ (∫ ρ²)² ∫ ρ`. -/
theorem holder_two_one {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (h1 : Integrable ρ μ) (h2 : Integrable (fun x ↦ ρ x ^ 2) μ) :
    (∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ) ^ 3 ≤ (∫ x, ρ x ^ 2 ∂μ) ^ 2 * ∫ x, ρ x ∂μ := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 :=
    Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have hsq : ∀ x, ρ x ^ ((2 : ℝ)) = ρ x ^ 2 := fun x ↦ by
    exact_mod_cast Real.rpow_natCast (ρ x) 2
  have hf : MemLp (fun x ↦ ρ x ^ ((4 : ℝ) / 3)) (ENNReal.ofReal (3 / 2)) μ := by
    refine (integrable_norm_rpow_iff (hm.pow_const _).aestronglyMeasurable (by norm_num)
      (by norm_num)).1 ?_
    refine h2.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only
    rw [ENNReal.toReal_ofReal (by norm_num), Real.norm_of_nonneg (Real.rpow_nonneg (h0 x) _),
      ← Real.rpow_mul (h0 x), show (4 : ℝ) / 3 * (3 / 2) = 2 by norm_num, hsq]
  have hg : MemLp (fun x ↦ ρ x ^ ((1 : ℝ) / 3)) (ENNReal.ofReal 3) μ := by
    refine (integrable_norm_rpow_iff (hm.pow_const _).aestronglyMeasurable (by norm_num)
      (by norm_num)).1 ?_
    refine h1.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only
    rw [ENNReal.toReal_ofReal (by norm_num), Real.norm_of_nonneg (Real.rpow_nonneg (h0 x) _),
      ← Real.rpow_mul (h0 x), show (1 : ℝ) / 3 * 3 = 1 by norm_num, Real.rpow_one]
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (h0 x) _)
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (h0 x) _) hf hg
  have e1 : ∀ x, ρ x ^ ((5 : ℝ) / 3) = ρ x ^ ((4 : ℝ) / 3) * ρ x ^ ((1 : ℝ) / 3) := fun x ↦ by
    rw [← Real.rpow_add' (h0 x) (by norm_num)]
    norm_num
  have e2 : ∀ x, (ρ x ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 2) = ρ x ^ 2 := fun x ↦ by
    rw [← Real.rpow_mul (h0 x), show (4 : ℝ) / 3 * (3 / 2) = 2 by norm_num, hsq]
  have e3 : ∀ x, (ρ x ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) = ρ x := fun x ↦ by
    rw [← Real.rpow_mul (h0 x), show (1 : ℝ) / 3 * 3 = 1 by norm_num, Real.rpow_one]
  simp_rw [e2, e3] at hH
  simp_rw [e1]
  have hA : 0 ≤ ∫ x, ρ x ^ ((4 : ℝ) / 3) * ρ x ^ ((1 : ℝ) / 3) ∂μ :=
    integral_nonneg fun x ↦ mul_nonneg (Real.rpow_nonneg (h0 x) _) (Real.rpow_nonneg (h0 x) _)
  have hB : 0 ≤ ∫ x, ρ x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  have hC : 0 ≤ ∫ x, ρ x ∂μ := integral_nonneg h0
  calc (∫ x, ρ x ^ ((4 : ℝ) / 3) * ρ x ^ ((1 : ℝ) / 3) ∂μ) ^ 3
      ≤ ((∫ x, ρ x ^ 2 ∂μ) ^ (1 / ((3 : ℝ) / 2)) * (∫ x, ρ x ∂μ) ^ (1 / (3 : ℝ))) ^ 3 :=
        pow_le_pow_left₀ hA hH 3
    _ = (∫ x, ρ x ^ 2 ∂μ) ^ 2 * ∫ x, ρ x ∂μ := by
        rw [mul_pow, ← Real.rpow_mul_natCast hB, ← Real.rpow_mul_natCast hC]
        norm_num

/-- The product law of the exponent `3/2`: `3 (∫ ρ²)² ≤ T M` with `0 < M ≤ ∫ ρ` gives
`9 (∫ ρ^{5/3})³ ≤ 3 T (∫ ρ)²`. -/
theorem prod_of_three_halves {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (h1 : Integrable ρ μ) (h2 : Integrable (fun x ↦ ρ x ^ 2) μ) {T M : ℝ} (hM : 0 < M)
    (hMN : M ≤ ∫ x, ρ x ∂μ) (hT : 3 * (∫ x, ρ x ^ 2 ∂μ) ^ 2 ≤ T * M) :
    9 * (∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ) ^ 3 ≤ 3 * T * (∫ x, ρ x ∂μ) ^ 2 := by
  have hH := holder_two_one h0 hm h1 h2
  set N := ∫ x, ρ x ∂μ
  set Y := ∫ x, ρ x ^ 2 ∂μ
  have hN0 : 0 ≤ N := integral_nonneg h0
  have hT0 : 0 ≤ T := by
    have : 0 ≤ T * M := le_trans (by positivity) hT
    exact nonneg_of_mul_nonneg_left this hM
  calc 9 * (∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ) ^ 3 ≤ 9 * (Y ^ 2 * N) := by linarith
    _ = 3 * N * (3 * Y ^ 2) := by ring
    _ ≤ 3 * N * (T * M) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ ≤ 3 * N * (T * N) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hMN hT0
    _ = 3 * T * N ^ 2 := by ring

/-- `49/50 < 9 / Kcl3 < 1`. -/
theorem nine_div_Kcl3_bounds : 49 / 50 < 9 / Kcl3 ∧ 9 / Kcl3 < 1 := by
  have h6 : (0 : ℝ) ≤ 6 * Real.pi ^ 2 := by positivity
  have hy : ((6 * Real.pi ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 = (6 * Real.pi ^ 2) ^ 2 := by
    rw [← Real.rpow_mul_natCast h6]
    norm_num
  have hK0 : 0 < Kcl3 := by
    rw [Kcl3]
    positivity
  have hlo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hhi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hp2lo : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hp2hi : Real.pi ^ 2 < (9.93 : ℝ) := by nlinarith
  have h9 : (9 : ℝ) < Kcl3 := by
    refine lt_of_pow_lt_pow_left₀ 3 hK0.le ?_
    rw [Kcl3, mul_pow, hy]
    nlinarith
  have hK : Kcl3 < 450 / 49 := by
    refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ?_
    rw [Kcl3, mul_pow, hy]
    nlinarith
  constructor
  · rw [lt_div_iff₀ hK0]
    linarith
  · rw [div_lt_one hK0]
    exact h9

/-- The product class of the exponent `3/2`: `3 (∫ ρ²)² ≤ T M` with `0 < M ≤ ∫ ρ` gives
`(49/50) Kcl3 (∫ ρ^{5/3})³ ≤ 3 T (∫ ρ)²`. -/
theorem phi_lower {ρ : α → ℝ} (h0 : ∀ x, 0 ≤ ρ x) (hm : Measurable ρ)
    (h1 : Integrable ρ μ) (h2 : Integrable (fun x ↦ ρ x ^ 2) μ) {T M : ℝ} (hM : 0 < M)
    (hMN : M ≤ ∫ x, ρ x ∂μ) (hT : 3 * (∫ x, ρ x ^ 2 ∂μ) ^ 2 ≤ T * M) :
    49 / 50 * Kcl3 * (∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ) ^ 3 ≤ 3 * T * (∫ x, ρ x ∂μ) ^ 2 := by
  have hP := prod_of_three_halves h0 hm h1 h2 hM hMN hT
  have hK0 : 0 < Kcl3 := by
    rw [Kcl3]
    positivity
  have hb := nine_div_Kcl3_bounds.1
  rw [lt_div_iff₀ hK0] at hb
  have hX : 0 ≤ (∫ x, ρ x ^ ((5 : ℝ) / 3) ∂μ) ^ 3 :=
    pow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (h0 x) _) 3
  nlinarith

end LiebThirringSum
