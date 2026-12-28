import LiebThirringSum.DwellFloorMoment

/-!
# The turn ceiling of the one-band problem and the moment problem

In the zone `r < (a/β)^{3/2}` a member of the band class is strictly convex,
`r'' ≥ 4 ψ(r)`, `ψ(r) = r (a - β r^{2/3}) > 0`. On the rising leg of an excursion from its bottom
`r(c)` the first integral gives `r'² ≥ 8 Ψ(r(c), r)`, `Ψ(ρ, r) = ∫_ρ^r ψ`
(`turnPotential_eq_integral`, `eight_turnPotential_le_sq`), so the dwell density of one excursion
is at most `2 / √(8 Ψ)` and has no atom.

`2 Ψ(ρ, r) ≤ κ (r² - ρ²)`, `κ = a - β ρ^{2/3}` (`two_turnPotential_le`), and `2y (x³ - y³) ≤ x⁴`
give `8 Ψ(ρ, r) ρ^{2/3} ≤ 2 κ r^{8/3}` (`eight_turnPotential_mul_le`). A measure
`m₂ δ_{u₂} + (c/3) e^{-u/3} du` on `[u₀, u₂]` with the dwell floor, this ceiling on the zone
`u < u₂`, its only atom at a rest point of the band admissible set on the zone edge, moments
`∫ eᵘ = ∫ e^{2u} = 1`, the turning sign, the gap, the width bound, `Φ < 1`, the Bloch bound and
`K₃^cl P² X³ > π²` has `K₃^cl X³ > 9` (`exists_turnCeiling_measure_nine_lt`).
-/

open Real Set

namespace LiebThirringSum

/-- The turn potential `Ψ(ρ, r) = a (r² - ρ²)/2 - 3β (r^{8/3} - ρ^{8/3})/8`. -/
noncomputable def turnPotential (β a ρ r : ℝ) : ℝ :=
  a * (r ^ 2 - ρ ^ 2) / 2 - 3 * β * (r ^ (8 / 3 : ℝ) - ρ ^ (8 / 3 : ℝ)) / 8

/-- `t^{5/3} = t · t^{2/3}` for `t > 0`. -/
theorem rpow_eight_thirds_sub_one {t : ℝ} (ht : 0 < t) :
    t ^ ((8 / 3 : ℝ) - 1) = t * t ^ (2 / 3 : ℝ) := by
  rw [show (8 / 3 : ℝ) - 1 = 1 + 2 / 3 by norm_num, Real.rpow_add ht, Real.rpow_one]

/-- `(t^{2/3})³ = t²` for `t ≥ 0`. -/
theorem rpow_two_thirds_pow_three {t : ℝ} (ht : 0 ≤ t) : (t ^ (2 / 3 : ℝ)) ^ 3 = t ^ 2 := by
  rw [← Real.rpow_natCast (t ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul ht]
  norm_num

/-- `(t^{2/3})⁴ = t^{8/3}` for `t ≥ 0`. -/
theorem rpow_two_thirds_pow_four {t : ℝ} (ht : 0 ≤ t) :
    (t ^ (2 / 3 : ℝ)) ^ 4 = t ^ (8 / 3 : ℝ) := by
  rw [← Real.rpow_natCast (t ^ (2 / 3 : ℝ)) 4, ← Real.rpow_mul ht]
  norm_num

/-- `Ψ(ρ, r) = ∫_ρ^r s (a - β s^{2/3}) ds` for `ρ, r > 0`. -/
theorem turnPotential_eq_integral {β a ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    turnPotential β a ρ r = ∫ s in ρ..r, s * (a - β * s ^ (2 / 3 : ℝ)) := by
  have hd : ∀ s ∈ Set.uIcc ρ r, HasDerivAt (fun t ↦ a * t ^ 2 / 2 - 3 * β * t ^ (8 / 3 : ℝ) / 8)
      (s * (a - β * s ^ (2 / 3 : ℝ))) s := by
    intro s hs
    have hs0 : 0 < s := by
      rcases Set.mem_uIcc.1 hs with h | h <;> linarith [h.1]
    have h1 := ((hasDerivAt_pow 2 s).const_mul a).div_const 2
    have h2 := ((Real.hasDerivAt_rpow_const (x := s) (p := 8 / 3)
      (Or.inl hs0.ne')).const_mul (3 * β)).div_const 8
    refine (h1.sub h2).congr_deriv ?_
    rw [rpow_eight_thirds_sub_one hs0]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · unfold turnPotential
    ring
  · exact (continuous_id.mul (continuous_const.sub (continuous_const.mul
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 2 / 3))))).intervalIntegrable ρ r

/-- The turn law on the rising leg of an excursion: if `r > 0`, `r'' ≥ 4 r (a - β r^{2/3})` and
`r' ≥ 0` on `[c, d]` and `r'(c) = 0`, then `r'(x)² ≥ 8 Ψ(r(c), r(x))` on `[c, d]`. -/
theorem eight_turnPotential_le_sq {r r' r'' : ℝ → ℝ} {β a c d : ℝ} (hcd : c ≤ d)
    (hpos : ∀ y ∈ Icc c d, 0 < r y)
    (hr : ∀ y ∈ Icc c d, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc c d, HasDerivAt r' (r'' y) y)
    (hconv : ∀ y ∈ Icc c d, 4 * (r y * (a - β * r y ^ (2 / 3 : ℝ))) ≤ r'' y)
    (hrise : ∀ y ∈ Icc c d, 0 ≤ r' y) (h0 : r' c = 0) {x : ℝ} (hx : x ∈ Icc c d) :
    8 * turnPotential β a (r c) (r x) ≤ r' x ^ 2 := by
  set F : ℝ → ℝ := fun y ↦ r' y ^ 2 / 2 - 4 * (a * r y ^ 2 / 2 - 3 * β * r y ^ (8 / 3 : ℝ) / 8)
    with hF
  have hFd : ∀ y ∈ Icc c d, HasDerivAt F
      (r' y * (r'' y - 4 * (r y * (a - β * r y ^ (2 / 3 : ℝ))))) y := by
    intro y hy
    have h1 := ((hr' y hy).pow 2).div_const 2
    have h2 := (((hr y hy).pow 2).const_mul a).div_const 2
    have h3 := (((hr y hy).rpow_const (p := 8 / 3) (Or.inl (hpos y hy).ne')).const_mul
      (3 * β)).div_const 8
    refine (h1.sub ((h2.sub h3).const_mul 4)).congr_deriv ?_
    rw [rpow_eight_thirds_sub_one (hpos y hy)]
    push_cast
    ring
  have hmono : MonotoneOn F (Icc c d) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc c d) ?_ ?_ ?_
    · exact fun y hy ↦ (hFd y hy).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun y hy ↦ (hFd y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have hy' := Ioo_subset_Icc_self hy
      rw [(hFd y hy').deriv]
      exact mul_nonneg (hrise y hy') (by linarith [hconv y hy'])
  have hle := hmono (left_mem_Icc.2 hcd) hx hx.1
  simp only [hF, h0] at hle
  unfold turnPotential
  linarith

/-- `2 Ψ(ρ, r) ≤ (a - β ρ^{2/3}) (r² - ρ²)` for `β ≥ 0` and `ρ, r ≥ 0`. -/
theorem two_turnPotential_le {β a ρ r : ℝ} (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hr : 0 ≤ r) :
    2 * turnPotential β a ρ r ≤ (a - β * ρ ^ (2 / 3 : ℝ)) * (r ^ 2 - ρ ^ 2) := by
  unfold turnPotential
  rw [← rpow_two_thirds_pow_three hρ, ← rpow_two_thirds_pow_three hr,
    ← rpow_two_thirds_pow_four hρ, ← rpow_two_thirds_pow_four hr]
  set x := r ^ (2 / 3 : ℝ)
  set y := ρ ^ (2 / 3 : ℝ)
  have key : (a - β * y) * (x ^ 3 - y ^ 3) -
      2 * (a * (x ^ 3 - y ^ 3) / 2 - 3 * β * (x ^ 4 - y ^ 4) / 8) =
      β / 4 * ((x - y) ^ 2 * ((x + y) ^ 2 + 2 * x ^ 2)) := by ring
  have : 0 ≤ β / 4 * ((x - y) ^ 2 * ((x + y) ^ 2 + 2 * x ^ 2)) := by positivity
  linarith

/-- `8 Ψ(ρ, r) ρ^{2/3} ≤ 2 (a - β ρ^{2/3}) r^{8/3}` for `β ≥ 0`, `ρ, r ≥ 0` and
`β ρ^{2/3} ≤ a`. -/
theorem eight_turnPotential_mul_le {β a ρ r : ℝ} (hβ : 0 ≤ β) (hρ : 0 ≤ ρ) (hr : 0 ≤ r)
    (hκ : β * ρ ^ (2 / 3 : ℝ) ≤ a) :
    8 * turnPotential β a ρ r * ρ ^ (2 / 3 : ℝ) ≤
      2 * (a - β * ρ ^ (2 / 3 : ℝ)) * r ^ (8 / 3 : ℝ) := by
  have h2 := two_turnPotential_le (a := a) hβ hρ hr
  rw [← rpow_two_thirds_pow_three hρ, ← rpow_two_thirds_pow_three hr] at h2
  rw [← rpow_two_thirds_pow_four hr]
  have hy : 0 ≤ ρ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hρ _
  set x := r ^ (2 / 3 : ℝ)
  set y := ρ ^ (2 / 3 : ℝ)
  set T := turnPotential β a ρ r
  have hk : 0 ≤ a - β * y := by linarith
  have h4 := mul_le_mul_of_nonneg_right h2 hy
  have sos : 0 ≤ (x ^ 2 - x * y - y ^ 2) ^ 2 + y ^ 2 * (x - y) ^ 2 := by positivity
  have h5 : 0 ≤ (a - β * y) * ((x ^ 2 - x * y - y ^ 2) ^ 2 + y ^ 2 * (x - y) ^ 2) :=
    mul_nonneg hk sos
  have e : (x ^ 2 - x * y - y ^ 2) ^ 2 + y ^ 2 * (x - y) ^ 2 =
      x ^ 4 - 2 * y * (x ^ 3 - y ^ 3) := by
    ring
  rw [e] at h5
  nlinarith

/-- `d √b ≤ 2` from `d ≥ 0` and `d² b ≤ 4`. -/
theorem mul_sqrt_le_two {d b : ℝ} (hd : 0 ≤ d) (h : d ^ 2 * b ≤ 4) : d * Real.sqrt b ≤ 2 := by
  rcases le_or_gt b 0 with hb | hb
  · rw [Real.sqrt_eq_zero'.2 hb, mul_zero]
    norm_num
  · have e : d * Real.sqrt b = Real.sqrt (d ^ 2 * b) := by
      rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd]
    calc d * Real.sqrt b = Real.sqrt (d ^ 2 * b) := e
      _ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num]
        exact Real.sqrt_sq (by norm_num)

/-- The dwell floor `(c/3) e^{-u/3} ≥ 2 / v_max(u)` on `[3 log s₁, 3 log s₂]` from its two end
values: `v_max²` is concave in `t = e^{2u/3}`, so the chord of the end checks (with the lower
decimal bound of `π`) decides it. -/
theorem dwellFloor_of_ends {β a w c s₁ s₂ : ℝ} (p₁ : 0 < s₁) (h₁₂ : s₁ < s₂) (hc0 : 0 < c)
    (e₁ : 0 ≤ c ^ 2 * (4 * (a + w)) - (3 * β * c ^ 2 + 36) * s₁ ^ 2 -
      c ^ 2 * (w ^ 2 / (3.14159265358979323846 : ℝ) ^ 2) * ((s₁ ^ 2) ^ 3)⁻¹)
    (e₂ : 0 ≤ c ^ 2 * (4 * (a + w)) - (3 * β * c ^ 2 + 36) * s₂ ^ 2 -
      c ^ 2 * (w ^ 2 / (3.14159265358979323846 : ℝ) ^ 2) * ((s₂ ^ 2) ^ 3)⁻¹) :
    ∀ u ∈ Icc (3 * log s₁) (3 * log s₂), 0 < bandSpeedSq β a w u ∧
      2 / Real.sqrt (bandSpeedSq β a w u) ≤ c / 3 * exp (-(u / 3)) := by
  have p₂ : 0 < s₂ := p₁.trans h₁₂
  have x23 : ∀ {σ : ℝ}, 0 < σ → exp (2 * (3 * log σ) / 3) = σ ^ 2 := fun hσ ↦
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have hlo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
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
  have f₁ := end_of (s₁ ^ 2) (by positivity) e₁
  have f₂ := end_of (s₂ ^ 2) (by positivity) e₂
  have key := nonneg_of_ends_inv_pow_three hW0 (by positivity)
    (by nlinarith : s₁ ^ 2 < s₂ ^ 2) t1 t2 f₁ f₂
  have hV : c ^ 2 * bandSpeedSq β a w u = c ^ 2 * (4 * (a + w)) - 3 * β * c ^ 2 *
      exp (2 * u / 3) - c ^ 2 * (w ^ 2 / π ^ 2) * (exp (2 * u / 3) ^ 3)⁻¹ := by
    unfold bandSpeedSq; rw [h2u]; ring
  have h36 : 36 * exp (2 * u / 3) ≤ c ^ 2 * bandSpeedSq β a w u := by rw [hV]; linarith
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

/-- A measure `m₂ δ_{u₂} + g(u) du`, `g(u) = (c/3) e^{-u/3}`, on `[u₀, u₂]` with the dwell floor
`g ≥ 2 / v_max`, the turn ceiling of one excursion from its bottom `e^{u₀}` on the zone
`β e^{2u/3} < a` (density in `r = eᵘ` times `√(8 Ψ(e^{u₀}, r))` at most `2`), its only atom at the
rest point `u₂` of the band admissible set on the zone edge `β e^{2u₂/3} = a`, moments
`∫ eᵘ = ∫ e^{2u} = 1`, period `P = ∫ 1`, `X = ∫ e^{5u/3}`, the turning sign, the gap, the width
bound, `Φ < 1`, the Bloch bound and `π² < K₃^cl P² X³` has `K₃^cl X³ > 9`. The object is fixed:
`u₀ = 3 log s₀`, `u₂ = 3 log s₂`, `s₀ = 7578687/10⁷`, `s₂ = 10250789/10⁷`, `w = 22605879/2500000`,
`β = 60311767/5000000`, `a = β s₂²`, `c` and `m₂` the solution of the two moment equations;
decided by `norm_num`. -/
theorem exists_turnCeiling_measure_nine_lt :
    ∃ β a w u₀ u₂ c m₂ P X : ℝ, u₀ < u₂ ∧ 0 < m₂ ∧
      (∀ u ∈ Icc u₀ u₂, 0 < bandSpeedSq β a w u ∧
        2 / Real.sqrt (bandSpeedSq β a w u) ≤ c / 3 * exp (-(u / 3))) ∧
      (∀ u ∈ Ico u₀ u₂, β * exp (2 * u / 3) < a) ∧
      (∀ u ∈ Icc u₀ u₂, c / 3 * exp (-(u / 3)) / exp u *
        Real.sqrt (8 * turnPotential β a (exp u₀) (exp u)) ≤ 2) ∧
      β * exp (2 * u₂ / 3) = a ∧ BandAdmissible β a w u₂ 0 (β * exp (2 * u₂ / 3)) ∧
      m₂ * exp u₂ + ∫ u in u₀..u₂, exp u * (c / 3 * exp (-(u / 3))) = 1 ∧
      m₂ * exp (2 * u₂) + ∫ u in u₀..u₂, exp (2 * u) * (c / 3 * exp (-(u / 3))) = 1 ∧
      P = m₂ + ∫ u in u₀..u₂, c / 3 * exp (-(u / 3)) ∧
      X = m₂ * exp (5 * u₂ / 3) + ∫ u in u₀..u₂, exp (5 * u / 3) * (c / 3 * exp (-(u / 3))) ∧
      β * exp (2 * u₀ / 3) ≤ a + w ∧ β * X < 2 * a ∧ 5 * β * X / 4 - a ≤ w ∧
      3 * β < 4 * Kcl3 * X ^ 2 ∧ 4 * π ^ 2 ≤ 3 * β * X * P ^ 2 ∧
      π ^ 2 < Kcl3 * P ^ 2 * X ^ 3 ∧ 9 < Kcl3 * X ^ 3 := by
  set s₀ : ℝ := 7578687 / 10000000 with hs₀
  set s₂ : ℝ := 10250789 / 10000000 with hs₂
  set w : ℝ := 22605879 / 2500000 with hw
  set β : ℝ := 60311767 / 5000000 with hβ
  set a : ℝ := β * s₂ ^ 2 with ha
  set c : ℝ := 19284831770127979767250000000000000 /
    20055252462493396150249236253049739 with hc
  set m₂ : ℝ := 11572459043020783345620186679000000000000000000000 /
    16168769861240264282121329566513419201340558399941 with hm₂
  set X : ℝ := 1119278743151281522414284803313370259 /
    1123523240887969596033900000000000000 with hX
  set P : ℝ := 95978773530867491454154061318000000000000000000000 /
    91716593119105030265668939889608170217117514614617 with hP
  have p₀ : 0 < s₀ := by norm_num [hs₀]
  have p₂ : 0 < s₂ := by norm_num [hs₂]
  have h02 : s₀ < s₂ := by norm_num [hs₀, hs₂]
  have x1 : ∀ {σ : ℝ}, 0 < σ → exp (3 * log σ) = σ ^ 3 := fun hσ ↦
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have x2 : ∀ {σ : ℝ}, 0 < σ → exp (2 * (3 * log σ)) = σ ^ 6 := fun hσ ↦
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have x5 : ∀ {σ : ℝ}, 0 < σ → exp (5 * (3 * log σ) / 3) = σ ^ 5 := fun hσ ↦
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have x23 : ∀ {σ : ℝ}, 0 < σ → exp (2 * (3 * log σ) / 3) = σ ^ 2 := fun hσ ↦
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have y23 : ∀ {σ : ℝ}, 0 < σ → exp (2 / 3 * (3 * log σ)) = σ ^ 2 := fun hσ ↦
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have y53 : ∀ {σ : ℝ}, 0 < σ → exp (5 / 3 * (3 * log σ)) = σ ^ 5 := fun hσ ↦
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have y43 : ∀ {σ : ℝ}, 0 < σ → exp (4 / 3 * (3 * log σ)) = σ ^ 4 := fun hσ ↦
    exp_eq_pow_of_eq_natCast_mul_log hσ (by push_cast; ring)
  have yinv : ∀ {σ : ℝ}, 0 < σ → exp (-1 / 3 * (3 * log σ)) = σ⁻¹ := fun {σ} hσ ↦ by
    rw [show -1 / 3 * (3 * log σ) = -log σ by ring, exp_neg, exp_log hσ]
  -- the four integrals of the density
  have I0 : ∫ u in 3 * log s₀..3 * log s₂, c / 3 * exp (-(u / 3)) =
      c / 3 * ((s₂⁻¹ - s₀⁻¹) / (-1 / 3)) := by
    have h : ∀ u : ℝ, c / 3 * exp (-(u / 3)) = c / 3 * exp (-1 / 3 * u) := fun u ↦ by ring_nf
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_of_ne_zero (by norm_num),
      yinv p₀, yinv p₂]
  have I1 : ∫ u in 3 * log s₀..3 * log s₂, exp u * (c / 3 * exp (-(u / 3))) =
      c / 3 * ((s₂ ^ 2 - s₀ ^ 2) / (2 / 3)) := by
    have h : ∀ u : ℝ, exp u * (c / 3 * exp (-(u / 3))) = c / 3 * exp (2 / 3 * u) := fun u ↦ by
      rw [mul_left_comm, ← exp_add]; ring_nf
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_of_ne_zero (by norm_num),
      y23 p₀, y23 p₂]
  have I2 : ∫ u in 3 * log s₀..3 * log s₂, exp (2 * u) * (c / 3 * exp (-(u / 3))) =
      c / 3 * ((s₂ ^ 5 - s₀ ^ 5) / (5 / 3)) := by
    have h : ∀ u : ℝ, exp (2 * u) * (c / 3 * exp (-(u / 3))) = c / 3 * exp (5 / 3 * u) :=
      fun u ↦ by rw [mul_left_comm, ← exp_add]; ring_nf
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_of_ne_zero (by norm_num),
      y53 p₀, y53 p₂]
  have I53 : ∫ u in 3 * log s₀..3 * log s₂, exp (5 * u / 3) * (c / 3 * exp (-(u / 3))) =
      c / 3 * ((s₂ ^ 4 - s₀ ^ 4) / (4 / 3)) := by
    have h : ∀ u : ℝ, exp (5 * u / 3) * (c / 3 * exp (-(u / 3))) = c / 3 * exp (4 / 3 * u) :=
      fun u ↦ by rw [mul_left_comm, ← exp_add]; ring_nf
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_of_ne_zero (by norm_num),
      y43 p₀, y43 p₂]
  -- the bounds on π and Kcl3
  have hlo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have hhi : π < 3.14159265358979323847 := Real.pi_lt_d20
  have hπ0 : 0 < π := Real.pi_pos
  have hsqhi : π ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by gcongr
  have hK := Kcl3_gt_eight_decimals
  have hc0 : 0 < c := by norm_num [hc]
  have hβ0 : 0 < β := by norm_num [hβ]
  -- the dwell floor
  have hfloor := dwellFloor_of_ends (β := β) (a := a) (w := w) p₀ h02 hc0
    (by norm_num [ha, hw, hβ, hc, hs₀, hs₂]) (by norm_num [ha, hw, hβ, hc, hs₀, hs₂])
  -- the zone
  have hzone : ∀ u ∈ Ico (3 * log s₀) (3 * log s₂), β * exp (2 * u / 3) < a := by
    intro u hu
    have h : exp (2 * u / 3) < s₂ ^ 2 := by
      rw [← x23 p₂]; exact exp_lt_exp.2 (by linarith [hu.2])
    rw [ha]
    exact mul_lt_mul_of_pos_left h hβ0
  -- the turn ceiling
  have hceil : ∀ u ∈ Icc (3 * log s₀) (3 * log s₂), c / 3 * exp (-(u / 3)) / exp u *
      Real.sqrt (8 * turnPotential β a (exp (3 * log s₀)) (exp u)) ≤ 2 := by
    intro u _
    set T := turnPotential β a (exp (3 * log s₀)) (exp u) with hT
    have ey : exp (3 * log s₀) ^ (2 / 3 : ℝ) = s₀ ^ 2 := by
      rw [← Real.exp_mul]
      exact exp_eq_pow_of_eq_natCast_mul_log p₀ (by push_cast; ring)
    have hκ : β * exp (3 * log s₀) ^ (2 / 3 : ℝ) ≤ a := by
      rw [ey, ha]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hβ0.le
    have hTb := eight_turnPotential_mul_le (a := a) hβ0.le (exp_pos (3 * log s₀)).le
      (exp_pos u).le hκ
    rw [← hT, ey] at hTb
    set σ := exp (u / 3) with hσ
    have σ0 : 0 < σ := exp_pos _
    have eu : exp u = σ ^ 3 := by
      rw [hσ, ← exp_nat_mul]; congr 1; push_cast; ring
    have en : exp (-(u / 3)) = σ⁻¹ := by rw [hσ, exp_neg]
    have e8 : exp u ^ (8 / 3 : ℝ) = σ ^ 8 := by
      rw [← Real.exp_mul, hσ, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [e8] at hTb
    have hcert : c ^ 2 * (a - β * s₀ ^ 2) ≤ 18 * s₀ ^ 2 := by
      norm_num [ha, hβ, hc, hs₀, hs₂]
    apply mul_sqrt_le_two (by positivity)
    rw [eu, en]
    have e2 : (c / 3 * σ⁻¹ / σ ^ 3) ^ 2 = c ^ 2 / (9 * σ ^ 8) := by
      field_simp
      ring
    rw [e2, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hs : 0 < s₀ ^ 2 := by positivity
    have h8 : 0 < σ ^ 8 := by positivity
    have k1 : c ^ 2 * (8 * T * s₀ ^ 2) ≤ c ^ 2 * (2 * (a - β * s₀ ^ 2) * σ ^ 8) :=
      mul_le_mul_of_nonneg_left hTb (sq_nonneg c)
    have k2 : c ^ 2 * (a - β * s₀ ^ 2) * σ ^ 8 ≤ 18 * s₀ ^ 2 * σ ^ 8 :=
      mul_le_mul_of_nonneg_right hcert h8.le
    have k3 : c ^ 2 * (8 * T) * s₀ ^ 2 ≤ 4 * (9 * σ ^ 8) * s₀ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_right k3 hs
  -- the rest point of the top atom
  have floor_of : ∀ σ : ℝ, w ^ 2 / (4 * (3.14159265358979323846 : ℝ) ^ 2) ≤ β / 4 * σ ^ 8 →
      w ^ 2 / (4 * π ^ 2) ≤ β / 4 * σ ^ 8 := by
    intro σ h
    refine le_trans ?_ h
    gcongr
  have A₂ : BandAdmissible β a w (3 * log s₂) 0 (β * exp (2 * (3 * log s₂) / 3)) :=
    restPoint_bandAdmissible p₂ (by rw [ha]) (by norm_num [ha, hw, hβ, hs₂])
      (floor_of s₂ (by norm_num [hw, hβ, hs₂]))
  have q₂ : 0 < m₂ := by norm_num [hm₂]
  refine ⟨β, a, w, 3 * log s₀, 3 * log s₂, c, m₂, P, X,
    by linarith [log_lt_log p₀ h02], q₂, hfloor, hzone, hceil, by rw [x23 p₂], A₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [x1 p₂, I1]; norm_num [hm₂, hc, hs₀, hs₂]
  · rw [x2 p₂, I2]; norm_num [hm₂, hc, hs₀, hs₂]
  · rw [I0]; norm_num [hm₂, hc, hs₀, hs₂, hP]
  · rw [x5 p₂, I53]; norm_num [hm₂, hc, hs₀, hs₂, hX]
  · rw [x23 p₀]; norm_num [ha, hw, hβ, hs₀, hs₂]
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
