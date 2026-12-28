import LiebThirringSum.Kinetic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Calibrations of the one-band control problem and rest points

For `u = log r` the one-band dynamics reads `u' = v`, `v' = 4A - 4β e^{2u/3} - v²`, with the window
value `A` as control. A calibration with partial derivatives `φu`, `φv` and multipliers `l₀, l₁, l₂`
is a function whose integrand
`l₀ + l₁ eᵘ + l₂ e^{2u} - e^{5u/3} + φu v + φv (4A - 4β e^{2u/3} - v²)` is nonnegative on the
band admissible set `a ≤ A ≤ a + w`,
`e^{2u} (A - (3β/4) e^{2u/3} - v²/4) ≥ w² / (4π²)`; integrated over a period it gives
`X ≤ l₀ P + l₁ + l₂`.

At a rest point `v = 0`, `A = β e^{2u/3}` the derivative term vanishes, so a mixture of admissible
rest points with moments `∑ m r = ∑ m r² = 1` bounds `l₀ P + l₁ + l₂` from below by its
`∑ m r^{5/3}` (`moment_le_of_calibration`). An explicit mixture of two rest points meets `Φ < 1`,
the Bloch bound, `K₃^cl P² X³ > π²`, the gap and the width bound, and has `K₃^cl X³ > 9`
(`calibration_bound_ge_restPoint_pair`): at its parameters no calibration bound gives
`X ≤ (9/K₃^cl)^{1/3}`.
-/

open Real

namespace LiebThirringSum

/-- The calibration integrand of the one-band control problem: the moment part
`l₀ + l₁ eᵘ + l₂ e^{2u} - e^{5u/3}` and the derivative of a calibration with partial derivatives
`φu`, `φv` along `u' = v`, `v' = 4A - 4β e^{2u/3} - v²`. -/
noncomputable def calibrationIntegrand (β l₀ l₁ l₂ : ℝ) (φu φv : ℝ → ℝ → ℝ) (u v A : ℝ) : ℝ :=
  l₀ + l₁ * exp u + l₂ * exp (2 * u) - exp (5 * u / 3) + φu u v * v +
    φv u v * (4 * A - 4 * β * exp (2 * u / 3) - v ^ 2)

/-- The band admissible set: the window `a ≤ A ≤ a + w` and the Pauli floor
`e^{2u} (A - (3β/4) e^{2u/3} - v²/4) ≥ w² / (4π²)`. -/
def BandAdmissible (β a w u v A : ℝ) : Prop :=
  a ≤ A ∧ A ≤ a + w ∧
    w ^ 2 / (4 * π ^ 2) ≤ exp (2 * u) * (A - 3 * β / 4 * exp (2 * u / 3) - v ^ 2 / 4)

/-- At a rest point the calibration term vanishes. -/
theorem calibrationIntegrand_restPoint (β l₀ l₁ l₂ : ℝ) (φu φv : ℝ → ℝ → ℝ) (u : ℝ) :
    calibrationIntegrand β l₀ l₁ l₂ φu φv u 0 (β * exp (2 * u / 3)) =
      l₀ + l₁ * exp u + l₂ * exp (2 * u) - exp (5 * u / 3) := by
  unfold calibrationIntegrand
  ring

/-- A mixture of two admissible rest points bounds every calibration bound from below. -/
theorem moment_le_of_calibration {β a w l₀ l₁ l₂ : ℝ} {φu φv : ℝ → ℝ → ℝ}
    (hcal : ∀ u v A, BandAdmissible β a w u v A →
      0 ≤ calibrationIntegrand β l₀ l₁ l₂ φu φv u v A)
    {u₁ u₂ m₁ m₂ : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (h₁ : BandAdmissible β a w u₁ 0 (β * exp (2 * u₁ / 3)))
    (h₂ : BandAdmissible β a w u₂ 0 (β * exp (2 * u₂ / 3))) :
    m₁ * exp (5 * u₁ / 3) + m₂ * exp (5 * u₂ / 3) ≤
      l₀ * (m₁ + m₂) + l₁ * (m₁ * exp u₁ + m₂ * exp u₂) +
        l₂ * (m₁ * exp (2 * u₁) + m₂ * exp (2 * u₂)) := by
  have e₁ := hcal _ _ _ h₁
  have e₂ := hcal _ _ _ h₂
  rw [calibrationIntegrand_restPoint] at e₁ e₂
  nlinarith [mul_nonneg hm₁ e₁, mul_nonneg hm₂ e₂]

/-- `exp y = σⁿ` for `y = n log σ`. -/
theorem exp_eq_pow_of_eq_natCast_mul_log {σ y : ℝ} (hσ : 0 < σ) {n : ℕ}
    (hy : y = n * log σ) : exp y = σ ^ n := by
  rw [hy, Real.exp_nat_mul, Real.exp_log hσ]

/-- The rest point `r = σ³` is band admissible when its window value `β σ²` lies in the window
and its Pauli product `(β/4) σ⁸` lies above the floor. -/
theorem restPoint_bandAdmissible {β a w σ : ℝ} (hσ : 0 < σ) (ha : a ≤ β * σ ^ 2)
    (hw : β * σ ^ 2 ≤ a + w) (hfl : w ^ 2 / (4 * π ^ 2) ≤ β / 4 * σ ^ 8) :
    BandAdmissible β a w (3 * log σ) 0 (β * exp (2 * (3 * log σ) / 3)) := by
  have e2 : exp (2 * (3 * log σ) / 3) = σ ^ 2 :=
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have e6 : exp (2 * (3 * log σ)) = σ ^ 6 :=
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]; exact ha
  · rw [e2]; exact hw
  · rw [e2, e6]
    calc w ^ 2 / (4 * π ^ 2) ≤ β / 4 * σ ^ 8 := hfl
      _ = σ ^ 6 * (β * σ ^ 2 - 3 * β / 4 * σ ^ 2 - 0 ^ 2 / 4) := by ring

/-- `K₃^cl > 9.11559974`. -/
theorem Kcl3_gt_eight_decimals : (911559974 / 100000000 : ℝ) < Kcl3 := by
  have h6 : (0 : ℝ) ≤ 6 * π ^ 2 := by positivity
  have hy : ((6 * π ^ 2) ^ ((2 : ℝ) / 3)) ^ 3 = (6 * π ^ 2) ^ 2 := by
    rw [← Real.rpow_mul_natCast h6]
    norm_num
  have hK0 : 0 < Kcl3 := by
    rw [Kcl3]
    positivity
  have hlo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have hp : (3.14159265358979323846 : ℝ) ^ 4 < π ^ 4 := by gcongr
  refine lt_of_pow_lt_pow_left₀ 3 hK0.le ?_
  rw [Kcl3, mul_pow, hy]
  nlinarith [hp]

/-- A closed measure on two band admissible rest points `r_i = σ_i³` with masses `m_i`, moments
`∑ m r = ∑ m r² = 1`, period `P = ∑ m` and `X = ∑ m r^{5/3}` meets the gap `β X < 2a`, the width
bound `(5/4) β X - a ≤ w` (`T_P = βX/4`, `T_W = 0`), `Φ < 1` (`3β < 4 K₃^cl X²`), the Bloch bound
`4π² ≤ 3 β X P²` and `π² < K₃^cl P² X³`, and has `K₃^cl X³ > 9`; every calibration bound
`l₀ P + l₁ + l₂` at its parameters is at least `X`. The witness is the fixed object
`σ₁ = 8624971/10⁷`, `σ₂ = 10298784/10⁷`, `β = 120509349/10⁷`, decided by `norm_num`. -/
theorem calibration_bound_ge_restPoint_pair :
    ∃ β a w u₁ u₂ m₁ m₂ P X : ℝ,
      0 < m₁ ∧ 0 < m₂ ∧
      m₁ * exp u₁ + m₂ * exp u₂ = 1 ∧ m₁ * exp (2 * u₁) + m₂ * exp (2 * u₂) = 1 ∧
      P = m₁ + m₂ ∧ X = m₁ * exp (5 * u₁ / 3) + m₂ * exp (5 * u₂ / 3) ∧
      BandAdmissible β a w u₁ 0 (β * exp (2 * u₁ / 3)) ∧
      BandAdmissible β a w u₂ 0 (β * exp (2 * u₂ / 3)) ∧
      β * X < 2 * a ∧ 5 * β * X / 4 - a ≤ w ∧
      3 * β < 4 * Kcl3 * X ^ 2 ∧ 4 * π ^ 2 ≤ 3 * β * X * P ^ 2 ∧
      π ^ 2 < Kcl3 * P ^ 2 * X ^ 3 ∧ 9 < Kcl3 * X ^ 3 ∧
      ∀ (l₀ l₁ l₂ : ℝ) (φu φv : ℝ → ℝ → ℝ),
        (∀ u v A, BandAdmissible β a w u v A →
          0 ≤ calibrationIntegrand β l₀ l₁ l₂ φu φv u v A) →
        X ≤ l₀ * P + l₁ + l₂ := by
  set σ₁ : ℝ := 8624971 / 10000000 with hσ₁
  set σ₂ : ℝ := 10298784 / 10000000 with hσ₂
  set β : ℝ := 120509349 / 10000000 with hβ
  set m₁ : ℝ := 13191432766953193472000000000000000000000 /
    41313197820273467745991740915393856829489 with hm₁
  set m₂ : ℝ := 57868324778338098175048828125000000 /
    79498700892722990998305078361816261 with hm₂
  set X : ℝ := 3740784040449939638234647 / 3756721400178027343750000 with hX
  set P : ℝ := 829572548230272312774658203125000000 /
    792167608563439042124027372903798429 with hP
  set a : ℝ := β * σ₁ ^ 2 with ha
  set w : ℝ := β * (5 * X / 4 - σ₁ ^ 2) with hw
  have p₁ : 0 < σ₁ := by norm_num [hσ₁]
  have p₂ : 0 < σ₂ := by norm_num [hσ₂]
  have x1 : exp (3 * log σ₁) = σ₁ ^ 3 :=
    exp_eq_pow_of_eq_natCast_mul_log p₁ (by push_cast; ring)
  have x2 : exp (3 * log σ₂) = σ₂ ^ 3 :=
    exp_eq_pow_of_eq_natCast_mul_log p₂ (by push_cast; ring)
  have y1 : exp (2 * (3 * log σ₁)) = σ₁ ^ 6 :=
    exp_eq_pow_of_eq_natCast_mul_log p₁ (by push_cast; ring)
  have y2 : exp (2 * (3 * log σ₂)) = σ₂ ^ 6 :=
    exp_eq_pow_of_eq_natCast_mul_log p₂ (by push_cast; ring)
  have z1 : exp (5 * (3 * log σ₁) / 3) = σ₁ ^ 5 :=
    exp_eq_pow_of_eq_natCast_mul_log p₁ (by push_cast; ring)
  have z2 : exp (5 * (3 * log σ₂) / 3) = σ₂ ^ 5 :=
    exp_eq_pow_of_eq_natCast_mul_log p₂ (by push_cast; ring)
  have hlo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have hhi : π < 3.14159265358979323847 := Real.pi_lt_d20
  have hπ0 : 0 < π := Real.pi_pos
  have hsqhi : π ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by gcongr
  have hK := Kcl3_gt_eight_decimals
  have floor_of : ∀ σ : ℝ, w ^ 2 / (4 * (3.14159265358979323846 : ℝ) ^ 2) ≤ β / 4 * σ ^ 8 →
      w ^ 2 / (4 * π ^ 2) ≤ β / 4 * σ ^ 8 := by
    intro σ h
    refine le_trans ?_ h
    gcongr
  have A₁ : BandAdmissible β a w (3 * log σ₁) 0 (β * exp (2 * (3 * log σ₁) / 3)) :=
    restPoint_bandAdmissible p₁ le_rfl (by norm_num [ha, hw, hβ, hσ₁, hX])
      (floor_of σ₁ (by norm_num [hw, hβ, hσ₁, hX]))
  have A₂ : BandAdmissible β a w (3 * log σ₂) 0 (β * exp (2 * (3 * log σ₂) / 3)) :=
    restPoint_bandAdmissible p₂ (by norm_num [ha, hβ, hσ₁, hσ₂])
      (by norm_num [ha, hw, hβ, hσ₁, hσ₂, hX])
      (floor_of σ₂ (by norm_num [hw, hβ, hσ₁, hσ₂, hX]))
  have M₁ : m₁ * exp (3 * log σ₁) + m₂ * exp (3 * log σ₂) = 1 := by
    rw [x1, x2]; norm_num [hm₁, hm₂, hσ₁, hσ₂]
  have M₂ : m₁ * exp (2 * (3 * log σ₁)) + m₂ * exp (2 * (3 * log σ₂)) = 1 := by
    rw [y1, y2]; norm_num [hm₁, hm₂, hσ₁, hσ₂]
  have MX : X = m₁ * exp (5 * (3 * log σ₁) / 3) + m₂ * exp (5 * (3 * log σ₂) / 3) := by
    rw [z1, z2]; norm_num [hm₁, hm₂, hσ₁, hσ₂, hX]
  have MP : P = m₁ + m₂ := by norm_num [hm₁, hm₂, hP]
  have q₁ : 0 < m₁ := by norm_num [hm₁]
  have q₂ : 0 < m₂ := by norm_num [hm₂]
  refine ⟨β, a, w, 3 * log σ₁, 3 * log σ₂, m₁, m₂, P, X, q₁, q₂, M₁, M₂, MP, MX, A₁, A₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [ha, hβ, hσ₁, hX]
  · exact le_of_eq (by rw [hw, ha]; ring)
  · have h : 3 * β < 4 * (911559974 / 100000000 : ℝ) * X ^ 2 := by norm_num [hβ, hX]
    have hX2 : 0 < X ^ 2 := by positivity
    have h4 : 4 * (911559974 / 100000000 : ℝ) < 4 * Kcl3 :=
      (mul_lt_mul_iff_of_pos_left (by norm_num)).mpr hK
    exact lt_trans h (mul_lt_mul_of_pos_right h4 hX2)
  · have h : 4 * (3.14159265358979323847 : ℝ) ^ 2 ≤ 3 * β * X * P ^ 2 := by
      norm_num [hβ, hX, hP]
    exact le_trans (mul_le_mul_of_nonneg_left hsqhi.le (by norm_num)) h
  · have h : (3.14159265358979323847 : ℝ) ^ 2 <
        (911559974 / 100000000 : ℝ) * P ^ 2 * X ^ 3 := by
      norm_num [hX, hP]
    have hPX : 0 < P ^ 2 * X ^ 3 := by positivity
    have h5 := mul_lt_mul_of_pos_right hK hPX
    calc π ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := hsqhi
      _ < (911559974 / 100000000 : ℝ) * P ^ 2 * X ^ 3 := h
      _ = (911559974 / 100000000 : ℝ) * (P ^ 2 * X ^ 3) := by ring
      _ < Kcl3 * (P ^ 2 * X ^ 3) := h5
      _ = Kcl3 * P ^ 2 * X ^ 3 := by ring
  · have h : 9 < (911559974 / 100000000 : ℝ) * X ^ 3 := by norm_num [hX]
    have hX3 : 0 < X ^ 3 := by positivity
    exact lt_trans h (mul_lt_mul_of_pos_right hK hX3)
  · intro l₀ l₁ l₂ φu φv hcal
    have hb := moment_le_of_calibration hcal q₁.le q₂.le A₁ A₂
    rw [M₁, M₂, ← MX, ← MP] at hb
    linarith

end LiebThirringSum
