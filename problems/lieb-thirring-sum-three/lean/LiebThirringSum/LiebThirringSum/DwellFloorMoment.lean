import LiebThirringSum.CalibrationRestPoint

/-!
# The dwell floor of the one-band problem and the moment problem

For `u = log r` on the band admissible set the speed obeys `v² ≤ v_max(u)²`,
`v_max(u)² = 4(a + w) - 3β e^{2u/3} - (w²/π²) e^{-2u}` (`sq_le_bandSpeedSq`): the energy
step of the dwell law, by which a periodic profile spends at least `2 du / v_max(u)` at every
level between its extremes.

A measure `m₁ δ_{u₁} + m₂ δ_{u₂} + g(u) du` with `g(u) = (c/3) e^{-u/3} ≥ 2 / v_max(u)` on
`[u₁, u₂]`, moments `∫ eᵘ = ∫ e^{2u} = 1`, period `P = ∫ 1`, `X = ∫ e^{5u/3}`, the turning
signs, the gap, the width bound, `Φ < 1`, the Bloch bound and `K₃^cl P² X³ > π²` has
`K₃^cl X³ > 9` (`exists_dwellFloor_measure_nine_lt`): the moment problem with the dwell floor
and the scalar conditions does not give `X ≤ (9/K₃^cl)^{1/3}`.
-/

open Real

namespace LiebThirringSum

/-- The squared speed bound `4(a + w) - 3β e^{2u/3} - (w²/π²) e^{-2u}` of the band admissible
set. -/
noncomputable def bandSpeedSq (β a w u : ℝ) : ℝ :=
  4 * (a + w) - 3 * β * exp (2 * u / 3) - w ^ 2 / π ^ 2 * exp (-(2 * u))

/-- On the band admissible set the speed obeys `v² ≤ bandSpeedSq β a w u`. -/
theorem sq_le_bandSpeedSq {β a w u v A : ℝ} (h : BandAdmissible β a w u v A) :
    v ^ 2 ≤ bandSpeedSq β a w u := by
  obtain ⟨_, hA, hQ⟩ := h
  have hinv : exp (-(2 * u)) * exp (2 * u) = 1 := by rw [← exp_add]; simp
  have hπ : 0 < π ^ 2 := by positivity
  have he : 0 ≤ 4 * exp (-(2 * u)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hQ he
  have h2 : 4 * exp (-(2 * u)) * (w ^ 2 / (4 * π ^ 2)) = w ^ 2 / π ^ 2 * exp (-(2 * u)) := by
    field_simp
  have h3 : 4 * exp (-(2 * u)) * (exp (2 * u) * (A - 3 * β / 4 * exp (2 * u / 3) - v ^ 2 / 4)) =
      4 * (A - 3 * β / 4 * exp (2 * u / 3) - v ^ 2 / 4) := by
    rw [← mul_assoc, mul_assoc 4, hinv]; ring
  rw [h2, h3] at h1
  unfold bandSpeedSq
  nlinarith

/-- `∫_a^b e^{kx} dx = (e^{kb} - e^{ka}) / k` for `k ≠ 0`. -/
theorem integral_exp_mul_of_ne_zero {k : ℝ} (hk : k ≠ 0) (a b : ℝ) :
    ∫ x in a..b, exp (k * x) = (exp (k * b) - exp (k * a)) / k := by
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => exp (k * x) / k) (exp (k * x)) x := by
    intro x _
    have h : HasDerivAt (fun x => exp (k * x)) (exp (k * x) * k) x := by
      simpa using ((hasDerivAt_id' x).const_mul k).exp
    have h2 := h.div_const k
    rwa [mul_div_assoc, div_self hk, mul_one] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · ring
  · exact (by fun_prop : Continuous fun x => exp (k * x)).intervalIntegrable a b

/-- The chord bound of the convex function `t ↦ (t³)⁻¹` on `[t₁, t₂] ⊂ (0, ∞)`. -/
theorem inv_pow_three_le_chord {t₁ t₂ t : ℝ} (h₁ : 0 < t₁) (h₁₂ : t₁ < t₂) (ht₁ : t₁ ≤ t)
    (ht₂ : t ≤ t₂) :
    (t ^ 3)⁻¹ ≤ ((t₂ - t) * (t₁ ^ 3)⁻¹ + (t - t₁) * (t₂ ^ 3)⁻¹) / (t₂ - t₁) := by
  have hd : 0 < t₂ - t₁ := sub_pos.2 h₁₂
  have hab : (t₂ - t) / (t₂ - t₁) + (t - t₁) / (t₂ - t₁) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hd.ne']; ring
  have hc := (convexOn_zpow (𝕜 := ℝ) (-3)).2 (Set.mem_Ioi.2 h₁)
    (Set.mem_Ioi.2 (h₁.trans h₁₂)) (div_nonneg (sub_nonneg.2 ht₂) hd.le)
    (div_nonneg (sub_nonneg.2 ht₁) hd.le) hab
  simp only [smul_eq_mul] at hc
  have ht : (t₂ - t) / (t₂ - t₁) * t₁ + (t - t₁) / (t₂ - t₁) * t₂ = t := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring
  rw [ht] at hc
  simp only [zpow_neg, zpow_ofNat] at hc
  calc (t ^ 3)⁻¹
      ≤ (t₂ - t) / (t₂ - t₁) * (t₁ ^ 3)⁻¹ + (t - t₁) / (t₂ - t₁) * (t₂ ^ 3)⁻¹ := hc
    _ = ((t₂ - t) * (t₁ ^ 3)⁻¹ + (t - t₁) * (t₂ ^ 3)⁻¹) / (t₂ - t₁) := by ring

/-- A function `p - q t - W t⁻³` with `W ≥ 0`, nonnegative at both ends of
`[t₁, t₂] ⊂ (0, ∞)`, is nonnegative on the interval. -/
theorem nonneg_of_ends_inv_pow_three {p q W t₁ t₂ t : ℝ} (hW : 0 ≤ W) (h₁ : 0 < t₁)
    (h₁₂ : t₁ < t₂) (ht₁ : t₁ ≤ t) (ht₂ : t ≤ t₂)
    (e₁ : 0 ≤ p - q * t₁ - W * (t₁ ^ 3)⁻¹) (e₂ : 0 ≤ p - q * t₂ - W * (t₂ ^ 3)⁻¹) :
    0 ≤ p - q * t - W * (t ^ 3)⁻¹ := by
  have hc := mul_le_mul_of_nonneg_left (inv_pow_three_le_chord h₁ h₁₂ ht₁ ht₂) hW
  have hd : 0 < t₂ - t₁ := sub_pos.2 h₁₂
  have hn : 0 ≤ ((t₂ - t) * (p - q * t₁ - W * (t₁ ^ 3)⁻¹) +
      (t - t₁) * (p - q * t₂ - W * (t₂ ^ 3)⁻¹)) / (t₂ - t₁) :=
    div_nonneg (add_nonneg (mul_nonneg (sub_nonneg.2 ht₂) e₁)
      (mul_nonneg (sub_nonneg.2 ht₁) e₂)) hd.le
  have key : ((t₂ - t) * (p - q * t₁ - W * (t₁ ^ 3)⁻¹) +
      (t - t₁) * (p - q * t₂ - W * (t₂ ^ 3)⁻¹)) / (t₂ - t₁) =
      p - q * t - W * (((t₂ - t) * (t₁ ^ 3)⁻¹ + (t - t₁) * (t₂ ^ 3)⁻¹) / (t₂ - t₁)) := by
    rw [div_eq_iff hd.ne']
    field_simp
    ring
  linarith

/-- A measure `m₁ δ_{u₁} + m₂ δ_{u₂} + g(u) du`, `g(u) = (c/3) e^{-u/3}`, on `[u₁, u₂]` with
`g ≥ 2 / v_max` (the dwell floor), moments `∫ eᵘ = ∫ e^{2u} = 1`, period `P = ∫ 1` and
`X = ∫ e^{5u/3}` meets the turning signs `a ≤ β e^{2u₂/3}`, `β e^{2u₁/3} ≤ a + w`, the gap
`β X < 2a`, the width bound `(5/4) β X - a ≤ w`, `Φ < 1`, the Bloch bound and
`π² < K₃^cl P² X³`, and has `K₃^cl X³ > 9`. The object is fixed: `u_i = 3 log s_i`,
`s₁ = 3997809/5000000`, `s₂ = 1025907/1000000`, `w = 52028947/5000000`,
`β = 60302159/5000000`, `a = β s₂²`, `c = 9185559/10000000`; the floor follows from the chord
of the concave function `t ↦ v_max²` in `t = e^{2u/3}` and its two end values, decided by
`norm_num`. -/
theorem exists_dwellFloor_measure_nine_lt :
    ∃ β a w u₁ u₂ c m₁ m₂ P X : ℝ, u₁ < u₂ ∧ 0 < m₁ ∧ 0 < m₂ ∧
      (∀ u ∈ Set.Icc u₁ u₂, 0 < bandSpeedSq β a w u ∧
        2 / Real.sqrt (bandSpeedSq β a w u) ≤ c / 3 * exp (-(u / 3))) ∧
      m₁ * exp u₁ + m₂ * exp u₂ + ∫ u in u₁..u₂, exp u * (c / 3 * exp (-(u / 3))) = 1 ∧
      m₁ * exp (2 * u₁) + m₂ * exp (2 * u₂) +
        ∫ u in u₁..u₂, exp (2 * u) * (c / 3 * exp (-(u / 3))) = 1 ∧
      P = m₁ + m₂ + ∫ u in u₁..u₂, c / 3 * exp (-(u / 3)) ∧
      X = m₁ * exp (5 * u₁ / 3) + m₂ * exp (5 * u₂ / 3) +
        ∫ u in u₁..u₂, exp (5 * u / 3) * (c / 3 * exp (-(u / 3))) ∧
      a ≤ β * exp (2 * u₂ / 3) ∧ β * exp (2 * u₁ / 3) ≤ a + w ∧
      β * X < 2 * a ∧ 5 * β * X / 4 - a ≤ w ∧
      3 * β < 4 * Kcl3 * X ^ 2 ∧ 4 * π ^ 2 ≤ 3 * β * X * P ^ 2 ∧
      π ^ 2 < Kcl3 * P ^ 2 * X ^ 3 ∧ 9 < Kcl3 * X ^ 3 := by
  set s₁ : ℝ := 3997809 / 5000000 with hs₁
  set s₂ : ℝ := 1025907 / 1000000 with hs₂
  set w : ℝ := 52028947 / 5000000 with hw
  set β : ℝ := 60302159 / 5000000 with hβ
  set c : ℝ := 9185559 / 10000000 with hc
  set a : ℝ := β * s₂ ^ 2 with ha
  set m₁ : ℝ := 1842979289559430652090042282349896870617 /
    22706358433807538716294954894842667793670 with hm₁
  set m₂ : ℝ := 56819669779758973215918645386331086063 /
    79806981586063883882099701582406486250 with hm₂
  set X : ℝ := 20364248378418213628484660766561838040126143319 /
    20443198992682617187500000000000000000000000000 with hX
  set P : ℝ := 75088562307117177816919815666380603062 /
    71745662255833812687112802202441091875 with hP
  have p₁ : 0 < s₁ := by norm_num [hs₁]
  have p₂ : 0 < s₂ := by norm_num [hs₂]
  have x1 : ∀ {σ : ℝ}, 0 < σ → exp (3 * log σ) = σ ^ 3 := fun hσ =>
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have x2 : ∀ {σ : ℝ}, 0 < σ → exp (2 * (3 * log σ)) = σ ^ 6 := fun hσ =>
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have x5 : ∀ {σ : ℝ}, 0 < σ → exp (5 * (3 * log σ) / 3) = σ ^ 5 := fun hσ =>
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have x23 : ∀ {σ : ℝ}, 0 < σ → exp (2 * (3 * log σ) / 3) = σ ^ 2 := fun hσ =>
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have y23 : ∀ {σ : ℝ}, 0 < σ → exp (2 / 3 * (3 * log σ)) = σ ^ 2 := fun hσ =>
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have y53 : ∀ {σ : ℝ}, 0 < σ → exp (5 / 3 * (3 * log σ)) = σ ^ 5 := fun hσ =>
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have y43 : ∀ {σ : ℝ}, 0 < σ → exp (4 / 3 * (3 * log σ)) = σ ^ 4 := fun hσ =>
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have yinv : ∀ {σ : ℝ}, 0 < σ → exp (-1 / 3 * (3 * log σ)) = σ⁻¹ := fun {σ} hσ => by
    rw [show -1 / 3 * (3 * log σ) = -log σ by ring, exp_neg, exp_log hσ]
  -- the four integrals of the density
  have I0 : ∫ u in 3 * log s₁..3 * log s₂, c / 3 * exp (-(u / 3)) =
      c / 3 * ((s₂⁻¹ - s₁⁻¹) / (-1 / 3)) := by
    have h : ∀ u : ℝ, c / 3 * exp (-(u / 3)) = c / 3 * exp (-1 / 3 * u) := fun u => by ring_nf
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_of_ne_zero (by norm_num),
      yinv p₁, yinv p₂]
  have I1 : ∫ u in 3 * log s₁..3 * log s₂, exp u * (c / 3 * exp (-(u / 3))) =
      c / 3 * ((s₂ ^ 2 - s₁ ^ 2) / (2 / 3)) := by
    have h : ∀ u : ℝ, exp u * (c / 3 * exp (-(u / 3))) = c / 3 * exp (2 / 3 * u) := fun u => by
      rw [mul_left_comm, ← exp_add]; ring_nf
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_of_ne_zero (by norm_num),
      y23 p₁, y23 p₂]
  have I2 : ∫ u in 3 * log s₁..3 * log s₂, exp (2 * u) * (c / 3 * exp (-(u / 3))) =
      c / 3 * ((s₂ ^ 5 - s₁ ^ 5) / (5 / 3)) := by
    have h : ∀ u : ℝ, exp (2 * u) * (c / 3 * exp (-(u / 3))) = c / 3 * exp (5 / 3 * u) :=
      fun u => by rw [mul_left_comm, ← exp_add]; ring_nf
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_of_ne_zero (by norm_num),
      y53 p₁, y53 p₂]
  have I53 : ∫ u in 3 * log s₁..3 * log s₂, exp (5 * u / 3) * (c / 3 * exp (-(u / 3))) =
      c / 3 * ((s₂ ^ 4 - s₁ ^ 4) / (4 / 3)) := by
    have h : ∀ u : ℝ, exp (5 * u / 3) * (c / 3 * exp (-(u / 3))) = c / 3 * exp (4 / 3 * u) :=
      fun u => by rw [mul_left_comm, ← exp_add]; ring_nf
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_of_ne_zero (by norm_num),
      y43 p₁, y43 p₂]
  -- the bounds on π and Kcl3
  have hlo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have hhi : π < 3.14159265358979323847 := Real.pi_lt_d20
  have hπ0 : 0 < π := Real.pi_pos
  have hsqhi : π ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by gcongr
  have hK := Kcl3_gt_eight_decimals
  -- the dwell floor
  have hfloor : ∀ u ∈ Set.Icc (3 * log s₁) (3 * log s₂), 0 < bandSpeedSq β a w u ∧
      2 / Real.sqrt (bandSpeedSq β a w u) ≤ c / 3 * exp (-(u / 3)) := by
    intro u hu
    have t1 : s₁ ^ 2 ≤ exp (2 * u / 3) := by
      rw [← x23 p₁]; exact exp_le_exp.2 (by linarith [hu.1])
    have t2 : exp (2 * u / 3) ≤ s₂ ^ 2 := by
      rw [← x23 p₂]; exact exp_le_exp.2 (by linarith [hu.2])
    have h2u : exp (-(2 * u)) = (exp (2 * u / 3) ^ 3)⁻¹ := by
      rw [← exp_nat_mul, ← exp_neg]; congr 1; push_cast; ring
    have hW0 : 0 ≤ c ^ 2 * (w ^ 2 / π ^ 2) := by positivity
    have hWle : c ^ 2 * (w ^ 2 / π ^ 2) ≤
        c ^ 2 * (w ^ 2 / (3.14159265358979323846 : ℝ) ^ 2) := by gcongr
    have end_of : ∀ τ : ℝ, 0 < τ →
        0 ≤ c ^ 2 * (4 * (a + w)) - (3 * β * c ^ 2 + 36) * τ -
          c ^ 2 * (w ^ 2 / (3.14159265358979323846 : ℝ) ^ 2) * (τ ^ 3)⁻¹ →
        0 ≤ c ^ 2 * (4 * (a + w)) - (3 * β * c ^ 2 + 36) * τ -
          c ^ 2 * (w ^ 2 / π ^ 2) * (τ ^ 3)⁻¹ := by
      intro τ hτ h
      have hi : 0 ≤ (τ ^ 3)⁻¹ := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hWle hi]
    have e₁ := end_of (s₁ ^ 2) (by positivity)
      (by norm_num [ha, hw, hβ, hc, hs₁, hs₂])
    have e₂ := end_of (s₂ ^ 2) (by positivity)
      (by norm_num [ha, hw, hβ, hc, hs₁, hs₂])
    have key := nonneg_of_ends_inv_pow_three hW0 (by positivity)
      (by norm_num [hs₁, hs₂] : s₁ ^ 2 < s₂ ^ 2) t1 t2 e₁ e₂
    have hV : c ^ 2 * bandSpeedSq β a w u = c ^ 2 * (4 * (a + w)) - 3 * β * c ^ 2 *
        exp (2 * u / 3) - c ^ 2 * (w ^ 2 / π ^ 2) * (exp (2 * u / 3) ^ 3)⁻¹ := by
      unfold bandSpeedSq; rw [h2u]; ring
    have h36 : 36 * exp (2 * u / 3) ≤ c ^ 2 * bandSpeedSq β a w u := by rw [hV]; linarith
    have hc0 : 0 < c := by norm_num [hc]
    have ht0 : 0 < exp (2 * u / 3) := exp_pos _
    have hVpos : 0 < bandSpeedSq β a w u :=
      (mul_pos_iff_of_pos_left (by positivity : (0 : ℝ) < c ^ 2)).1
        (lt_of_lt_of_le (by positivity) h36)
    refine ⟨hVpos, ?_⟩
    have het : exp (-(u / 3)) ^ 2 * exp (2 * u / 3) = 1 := by
      rw [← exp_nat_mul, ← exp_add]; norm_num; ring
    have hsq := Real.sq_sqrt hVpos.le
    have hs0 := Real.sqrt_pos.2 hVpos
    have hprod : 4 ≤ (c / 3 * exp (-(u / 3)) * Real.sqrt (bandSpeedSq β a w u)) ^ 2 := by
      rw [mul_pow, hsq]
      have hm := mul_le_mul_of_nonneg_left h36 (sq_nonneg (exp (-(u / 3))))
      calc (4 : ℝ) = exp (-(u / 3)) ^ 2 * (36 * exp (2 * u / 3)) / 9 := by
            rw [show exp (-(u / 3)) ^ 2 * (36 * exp (2 * u / 3)) =
              36 * (exp (-(u / 3)) ^ 2 * exp (2 * u / 3)) by ring, het]; norm_num
        _ ≤ exp (-(u / 3)) ^ 2 * (c ^ 2 * bandSpeedSq β a w u) / 9 := by gcongr
        _ = (c / 3 * exp (-(u / 3))) ^ 2 * bandSpeedSq β a w u := by ring
    have hnn : 0 ≤ c / 3 * exp (-(u / 3)) * Real.sqrt (bandSpeedSq β a w u) := by positivity
    rw [div_le_iff₀ hs0]
    nlinarith [hprod, hnn]
  have q₁ : 0 < m₁ := by norm_num [hm₁]
  have q₂ : 0 < m₂ := by norm_num [hm₂]
  refine ⟨β, a, w, 3 * log s₁, 3 * log s₂, c, m₁, m₂, P, X,
    by linarith [log_lt_log p₁ (by norm_num [hs₁, hs₂] : s₁ < s₂)], q₁, q₂, hfloor,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [x1 p₁, x1 p₂, I1]; norm_num [hm₁, hm₂, hc, hs₁, hs₂]
  · rw [x2 p₁, x2 p₂, I2]; norm_num [hm₁, hm₂, hc, hs₁, hs₂]
  · rw [I0]; norm_num [hm₁, hm₂, hc, hs₁, hs₂, hP]
  · rw [x5 p₁, x5 p₂, I53]; norm_num [hm₁, hm₂, hc, hs₁, hs₂, hX]
  · rw [x23 p₂]
  · rw [x23 p₁]; norm_num [ha, hw, hβ, hs₁, hs₂]
  · norm_num [ha, hβ, hs₂, hX]
  · norm_num [ha, hw, hβ, hs₂, hX]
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

end LiebThirringSum
