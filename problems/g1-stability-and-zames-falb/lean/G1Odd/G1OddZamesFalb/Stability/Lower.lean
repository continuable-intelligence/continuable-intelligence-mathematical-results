import G1OddZamesFalb.Stability.Kyp
import G1OddZamesFalb.Stability.Rearrangement

set_option autoImplicit false

/-!
# Robust stability over the odd members of `Δ₁(0, κ)` for every `κ < 37/17`

Let `φ ∈ Δ₁(0, κ)` be odd, `0 < κ < 37/17`, and let `(u₁, u₂, e₁, e₂)` solve the loop. Put
`y = φ(e₂)`, `q` the plant variable driven by `y` (`qseq`), `o = G₁ y = 1.1 q_t + 0.6 q_{t-1}`
(`pout`), `d = G₁ u₁ + u₂`; then `e₂ = o + d` (`loop_decomp`). With `x = e₂ - y/κ` (the loop
transform), the multiplier `M = 1 + a* z⁻¹` and `p_t = y_t (x_t + a* x_{t-1})`:

* (window inequality, one tap) `∑_{t<T} p_t ≥ 0` for every `T` (`zf_sum`, from `abs_pair` of the
  rearrangement module, telescoped);
* (dissipation) with `1/κ = 17/37 + δ`, `δ > 0`, the exact boundary inequality `kyp` gives
  `p_t ≤ -δ (y_t² + a* y_t y_{t-1}) + y_t (d_t + a* d_{t-1}) + V_t - V_{t+1}`, `V = stor ≥ 0`,
  `V_0 = 0` (`step_le`).

Summing and completing squares with `c = δ (1 - a*) > 0`: `c² ∑ y² ≤ 4 ∑ d²`. The plant bound
`∑ (G₁ v)² ≤ 900 ∑ v²` of our note on `G₁` then gives
`‖P e‖² ≤ (2 + 1800 (2 + 7208/c²)) ‖P u‖²` for every odd member (`odd_loop_energy`), a gain that
depends on `κ` only: `oddRobustlyStable`.
-/

namespace G1OddZamesFalb

open G1AbsStability Finset

/-- The plant variable driven by `y`, shifted by two: `qseq y n = q_{n-2}`, zero initial state. -/
noncomputable def qseq (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | n + 3 => -(9 / 5) * qseq y (n + 2) - 9 / 10 * qseq y (n + 1) + y n

theorem qseq_succ (y : ℕ → ℝ) (n : ℕ) :
    qseq y (n + 3) = -(9 / 5) * qseq y (n + 2) - 9 / 10 * qseq y (n + 1) + y n := by
  rw [qseq]

theorem y_eq (y : ℕ → ℝ) (t : ℕ) :
    y t = qseq y (t + 3) + 9 / 5 * qseq y (t + 2) + 9 / 10 * qseq y (t + 1) := by
  rw [qseq_succ]
  ring

/-- The output `G₁ y = 1.1 q_t + 0.6 q_{t-1}`. -/
noncomputable def pout (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  11 / 10 * qseq y (t + 2) + 3 / 5 * qseq y (t + 1)

theorem g1Out_pout (y : ℕ → ℝ) : G1Out y (pout y) := by
  refine ⟨by simp [pout, qseq], ?_, fun t => ?_⟩
  · have h := qseq_succ y 0
    simp only [pout, zero_add] at h ⊢
    rw [h]
    simp [qseq]
  · have h1 : y (t + 1) = qseq y (t + 4) + 9 / 5 * qseq y (t + 3) + 9 / 10 * qseq y (t + 2) :=
      y_eq y (t + 1)
    have h0 := y_eq y t
    change 11 / 10 * qseq y (t + 4) + 3 / 5 * qseq y (t + 3) +
        9 / 5 * (11 / 10 * qseq y (t + 3) + 3 / 5 * qseq y (t + 2)) +
        9 / 10 * (11 / 10 * qseq y (t + 2) + 3 / 5 * qseq y (t + 1)) =
      11 / 10 * y (t + 1) + 3 / 5 * y t
    rw [h1, h0]
    ring

/-- The loop transform: `e₂ = G₁ φ(e₂) + (G₁ u₁ + u₂)`. -/
theorem loop_decomp {φ : ℝ → ℝ} {u₁ u₂ e₁ e₂ : ℕ → ℝ} (hl : Loop φ u₁ u₂ e₁ e₂) (t : ℕ) :
    e₂ t = pout (fun s => φ (e₂ s)) t + (pout u₁ t + u₂ t) := by
  have hadd : G1Out (fun s => u₁ s + φ (e₂ s))
      (fun s => pout u₁ s + pout (fun s => φ (e₂ s)) s) := by
    obtain ⟨a0, a1, as⟩ := g1Out_pout u₁
    obtain ⟨b0, b1, bs⟩ := g1Out_pout (fun s => φ (e₂ s))
    refine ⟨by simp only [a0, b0, add_zero], by simp only [a1, b1]; ring, fun s => ?_⟩
    have := as s
    have := bs s
    beta_reduce
    linarith
  have he : e₁ = fun s => u₁ s + φ (e₂ s) := funext hl.2
  have h2 : G1Out (fun s => u₁ s + φ (e₂ s)) (fun s => e₂ s - u₂ s) := by
    have := hl.1
    rwa [he] at this
  have := congrFun (KalmanPeriodThree.g1Out_unique ((g1Out_iff _ _).mp h2)
    ((g1Out_iff _ _).mp hadd)) t
  beta_reduce at this
  linarith

/-- The signal delayed by one sample, zero at time `0`. -/
def prev (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => f n

theorem sum_prev_sq (f : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ range T, prev f t ^ 2 ≤ ∑ t ∈ range T, f t ^ 2 := by
  cases T with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', sum_range_succ]
    simp only [prev]
    nlinarith [sq_nonneg (f n)]

theorem telescope_le {f g V : ℕ → ℝ} (h : ∀ t, f t ≤ g t + (V t - V (t + 1))) (T : ℕ) :
    ∑ t ∈ range T, f t ≤ ∑ t ∈ range T, g t + (V 0 - V T) := by
  induction T with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith [h n]

/-- **The window inequality for the one-tap multiplier along a signal.** For an odd `φ ∈ Δ₁(0, κ)`,
`0 ≤ a ≤ 1` and `x = v - φ(v)/κ`: `∑_{t<T} φ(v_t) (x_t + a x_{t-1}) ≥ 0`. -/
theorem zf_sum {κ : ℝ} (hκ : 0 < κ) {φ : ℝ → ℝ} (hφ : SlopeRestricted κ φ) (ho : IsOddFun φ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (v : ℕ → ℝ) (T : ℕ) :
    0 ≤ ∑ t ∈ range T, φ (v t) * (oddX κ φ (v t) + a * oddX κ φ (prev v t)) := by
  have step : ∀ t, a * oddP κ φ (prev v (t + 1)) - a * oddP κ φ (prev v t) ≤
      φ (v t) * (oddX κ φ (v t) + a * oddX κ φ (prev v t)) := by
    intro t
    have k1 := (abs_le.mp (abs_pair hκ hφ ho (v t) (prev v t))).1
    have k2 := oddP_le hκ hφ ho (v t)
    have k3 := oddP_nonneg hκ hφ ho (v t)
    have k5 := mul_le_mul_of_nonneg_left k1 ha0
    have k6 : 0 ≤ (1 - a) * (φ (v t) * oddX κ φ (v t)) :=
      mul_nonneg (by linarith) (by linarith)
    change a * oddP κ φ (v t) - a * oddP κ φ (prev v t) ≤ _
    nlinarith
  calc (0 : ℝ) ≤ a * oddP κ φ (prev v T) := mul_nonneg ha0 (oddP_nonneg hκ hφ ho _)
    _ = ∑ t ∈ range T, (a * oddP κ φ (prev v (t + 1)) - a * oddP κ φ (prev v t)) := by
        rw [sum_range_sub (fun t => a * oddP κ φ (prev v t))]
        simp [prev, oddP_zero hφ.1]
    _ ≤ _ := sum_le_sum fun t _ => step t

theorem energy_add_le' (n : ℕ) (f g : ℕ → ℝ) :
    KalmanPeriodThree.energy n (fun t => f t + g t) ≤
      2 * KalmanPeriodThree.energy n f + 2 * KalmanPeriodThree.energy n g := by
  unfold KalmanPeriodThree.energy
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun t _ => by nlinarith [sq_nonneg (f t - g t)]

/-- `c = (1/κ - 17/37)(1 - a*)`, the margin of the multiplier at the slope bound `κ`. -/
noncomputable def margin (κ : ℝ) : ℝ := (1 / κ - 17 / 37) * (1 - aStar)

theorem margin_pos {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 37 / 17) : 0 < margin κ := by
  have h1 : 0 < 1 / κ - 17 / 37 := by
    rw [sub_pos, lt_div_iff₀ hκ0]
    linarith
  have h2 : 0 < 1 - aStar := by linarith [(bounds_of_disc disc_aStar.le).2]
  exact mul_pos h1 h2

/-- The squared gain `2 + 1800 (2 + 7208/c²)`. -/
noncomputable def gainSq (κ : ℝ) : ℝ := 2 + 1800 * (2 + 7208 / margin κ ^ 2)

/-- One step of the dissipation inequality along the loop signals. -/
theorem step_le {κ : ℝ} {φ : ℝ → ℝ} (hφ : SlopeRestricted κ φ)
    {u₁ u₂ e₁ e₂ : ℕ → ℝ} (hl : Loop φ u₁ u₂ e₁ e₂) (t : ℕ) :
    φ (e₂ t) * (oddX κ φ (e₂ t) + aStar * oddX κ φ (prev e₂ t)) ≤
      (-(1 / κ - 17 / 37) * (φ (e₂ t) ^ 2 + aStar * (φ (e₂ t) * prev (fun s => φ (e₂ s)) t)) +
          φ (e₂ t) * ((pout u₁ t + u₂ t) + aStar * prev (fun s => pout u₁ s + u₂ s) t)) +
        (stor (qseq (fun s => φ (e₂ s)) (t + 2)) (qseq (fun s => φ (e₂ s)) (t + 1))
            (qseq (fun s => φ (e₂ s)) t) -
          stor (qseq (fun s => φ (e₂ s)) (t + 3)) (qseq (fun s => φ (e₂ s)) (t + 2))
            (qseq (fun s => φ (e₂ s)) (t + 1))) := by
  set y : ℕ → ℝ := fun s => φ (e₂ s) with hy
  set q := qseq y with hq
  set d : ℕ → ℝ := fun s => pout u₁ s + u₂ s with hd
  have k := kyp (q (t + 3)) (q (t + 2)) (q (t + 1)) (q t)
  have hyt : φ (e₂ t) = y t := rfl
  have e1 : y t = q (t + 3) + 9 / 5 * q (t + 2) + 9 / 10 * q (t + 1) := y_eq y t
  have hv : e₂ t = (11 / 10 * q (t + 2) + 3 / 5 * q (t + 1)) + d t := loop_decomp hl t
  have hpy : prev y t = q (t + 2) + 9 / 5 * q (t + 1) + 9 / 10 * q t := by
    cases t with
    | zero => simp [prev, hq, qseq]
    | succ n => exact y_eq y n
  have hpv : prev e₂ t = (11 / 10 * q (t + 1) + 3 / 5 * q t) + prev d t := by
    cases t with
    | zero => simp [prev, hq, qseq]
    | succ n => exact loop_decomp hl n
  have hx : oddX κ φ (e₂ t) = e₂ t - y t * (1 / κ) := by
    rw [oddX, hyt, div_eq_mul_one_div]
  have hxp : oddX κ φ (prev e₂ t) = prev e₂ t - prev y t * (1 / κ) := by
    cases t with
    | zero => simp [oddX, prev, hφ.1]
    | succ n => rw [oddX, div_eq_mul_one_div]; rfl
  rw [hyt, hx, hxp, hv, hpv, hpy, e1]
  unfold supply at k
  set m := 1 / κ with hm
  linear_combination k

/-- **Energy bound.** Every solution of the loop with an odd member of `Δ₁(0, κ)`,
`0 < κ < 37/17`, has `‖P_T e‖² ≤ gainSq κ ‖P_T u‖²` for every `T`. -/
theorem odd_loop_energy {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 37 / 17) {φ : ℝ → ℝ}
    (hφ : SlopeRestricted κ φ) (ho : IsOddFun φ) {u₁ u₂ e₁ e₂ : ℕ → ℝ}
    (hl : Loop φ u₁ u₂ e₁ e₂) (T : ℕ) :
    KalmanPeriodThree.energy T e₁ + KalmanPeriodThree.energy T e₂ ≤
      gainSq κ * (KalmanPeriodThree.energy T u₁ + KalmanPeriodThree.energy T u₂) := by
  set y : ℕ → ℝ := fun s => φ (e₂ s) with hy
  set d : ℕ → ℝ := fun s => pout u₁ s + u₂ s with hd
  set a := aStar with ha
  set δ := 1 / κ - 17 / 37 with hδ
  set c := margin κ with hc
  have hc0 : 0 < c := margin_pos hκ0 hκ
  have hcd : c = δ * (1 - a) := rfl
  obtain ⟨ha0, ha1⟩ := bounds_of_disc disc_aStar.le
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos, lt_div_iff₀ hκ0]
    linarith
  set E := KalmanPeriodThree.energy T with hE
  -- the two sums
  have hdis : ∑ t ∈ range T, y t * (oddX κ φ (e₂ t) + a * oddX κ φ (prev e₂ t)) ≤
      ∑ t ∈ range T, (-δ * (y t ^ 2 + a * (y t * prev y t)) + y t * (d t + a * prev d t)) +
        (stor (qseq y 2) (qseq y 1) (qseq y 0) -
          stor (qseq y (T + 2)) (qseq y (T + 1)) (qseq y T)) :=
    telescope_le (step_le hφ hl) T
  have hV0 : stor (qseq y 2) (qseq y 1) (qseq y 0) = 0 := by
    simp [qseq, stor]
  have hVT := stor_nonneg (qseq y (T + 2)) (qseq y (T + 1)) (qseq y T)
  have hzf : 0 ≤ ∑ t ∈ range T, y t * (oddX κ φ (e₂ t) + a * oddX κ φ (prev e₂ t)) :=
    zf_sum hκ0 hφ ho ha0.le ha1.le e₂ T
  -- termwise completion of squares
  have hterm : ∀ t, 2 * c * (-δ * (y t ^ 2 + a * (y t * prev y t)) +
        y t * (d t + a * prev d t)) ≤
      -c ^ 2 * y t ^ 2 + (c * δ * a) * prev y t ^ 2 - (c * δ * a) * y t ^ 2 +
        2 * d t ^ 2 + 2 * prev d t ^ 2 := by
    intro t
    have p1 : 0 ≤ c * δ * a * (y t + prev y t) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hc0.le hδ0.le) ha0.le) (sq_nonneg _)
    have p2 := sq_nonneg (c * y t - (d t + a * prev d t))
    have p3 := sq_nonneg (d t - a * prev d t)
    have p4 : 0 ≤ (1 - a ^ 2) * prev d t ^ 2 :=
      mul_nonneg (by nlinarith) (sq_nonneg _)
    rw [hcd] at p1 p2 ⊢
    nlinarith
  have hsum : 2 * c * ∑ t ∈ range T, (-δ * (y t ^ 2 + a * (y t * prev y t)) +
        y t * (d t + a * prev d t)) ≤
      ∑ t ∈ range T, (-c ^ 2 * y t ^ 2 + (c * δ * a) * prev y t ^ 2 - (c * δ * a) * y t ^ 2 +
        2 * d t ^ 2 + 2 * prev d t ^ 2) := by
    rw [mul_sum]
    exact sum_le_sum fun t _ => hterm t
  have hrhs : ∑ t ∈ range T, (-c ^ 2 * y t ^ 2 + (c * δ * a) * prev y t ^ 2 -
        (c * δ * a) * y t ^ 2 + 2 * d t ^ 2 + 2 * prev d t ^ 2) =
      -c ^ 2 * ∑ t ∈ range T, y t ^ 2 + (c * δ * a) * ∑ t ∈ range T, prev y t ^ 2 -
        (c * δ * a) * ∑ t ∈ range T, y t ^ 2 + 2 * ∑ t ∈ range T, d t ^ 2 +
        2 * ∑ t ∈ range T, prev d t ^ 2 := by
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have hpy := sum_prev_sq y T
  have hpd := sum_prev_sq d T
  have hEy : E y = ∑ t ∈ range T, y t ^ 2 := rfl
  have hEd : E d = ∑ t ∈ range T, d t ^ 2 := rfl
  -- c² E(y) ≤ 4 E(d)
  have hcda : 0 ≤ c * δ * a := mul_nonneg (mul_nonneg hc0.le hδ0.le) ha0.le
  have key : c ^ 2 * E y ≤ 4 * E d := by
    have m1 := mul_le_mul_of_nonneg_left hpy hcda
    have m2 : 0 ≤ 2 * c * ∑ t ∈ range T, (-δ * (y t ^ 2 + a * (y t * prev y t)) +
        y t * (d t + a * prev d t)) := by
      have : 0 ≤ ∑ t ∈ range T, (-δ * (y t ^ 2 + a * (y t * prev y t)) +
          y t * (d t + a * prev d t)) := by linarith
      positivity
    rw [hEy, hEd]
    linarith
  have hy_le : E y ≤ 4 * E d / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  -- plant bounds
  have hd_le : E d ≤ 1800 * E u₁ + 2 * E u₂ := by
    have a1 : E d ≤ 2 * E (pout u₁) + 2 * E u₂ := energy_add_le' T (pout u₁) u₂
    have a2 : E (pout u₁) ≤ 900 * E u₁ :=
      KalmanPeriodThree.g1_energy_le ((g1Out_iff _ _).mp (g1Out_pout u₁)) T
    linarith
  have he1 : E e₁ ≤ 2 * E u₁ + 2 * E y := by
    have he : e₁ = fun t => u₁ t + y t := funext hl.2
    rw [he]
    exact energy_add_le' T u₁ y
  have he2 : E e₂ ≤ 1800 * E y + 2 * E d := by
    have a1 : E (fun t => pout y t + d t) ≤ 2 * E (pout y) + 2 * E d :=
      energy_add_le' T (pout y) d
    have a2 : E (pout y) ≤ 900 * E y :=
      KalmanPeriodThree.g1_energy_le ((g1Out_iff _ _).mp (g1Out_pout y)) T
    have he : e₂ = fun t => pout y t + d t := funext fun t => loop_decomp hl t
    rw [he]
    linarith
  have hu1 := KalmanPeriodThree.energy_nonneg T u₁
  have hu2 := KalmanPeriodThree.energy_nonneg T u₂
  have hK : 0 ≤ 7208 / c ^ 2 := by positivity
  have m3 : 7208 / c ^ 2 * E d ≤ 7208 / c ^ 2 * (1800 * (E u₁ + E u₂)) :=
    mul_le_mul_of_nonneg_left (by linarith) hK
  have m4 : 1802 * E y ≤ 1802 * (4 * E d / c ^ 2) := by linarith
  have e4 : 1802 * (4 * E d / c ^ 2) = 7208 / c ^ 2 * E d := by ring
  have hEd0 : 0 ≤ E d := KalmanPeriodThree.energy_nonneg T d
  rw [gainSq, ← hc]
  nlinarith

/-- For every `0 < κ < 37/17` the loop of `G₁` is robustly stable over the odd members of
`Δ₁(0, κ)`, with the gain `√(gainSq κ)` for all of them and offset `0`. -/
theorem oddRobustlyStable {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < 37 / 17) : OddRobustlyStable κ := by
  refine ⟨fun φ _ _ => ⟨total φ, causal φ⟩, Real.sqrt (gainSq κ),
    fun φ hφ ho => ⟨0, fun u₁ u₂ e₁ e₂ hl N => ?_⟩⟩
  have h := odd_loop_energy hκ0 hκ hφ ho hl (N + 1)
  have hK : 0 ≤ gainSq κ := by
    have := margin_pos hκ0 hκ
    unfold gainSq
    positivity
  rw [cutNorm_eq, cutNorm_eq, add_zero, ← Real.sqrt_mul hK]
  exact Real.sqrt_le_sqrt h

end G1OddZamesFalb
