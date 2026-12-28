import LiebThirringSum.CubeLevelPeak

set_option autoImplicit false

/-!
# The cube level sum below the middle range: the rise of the remainder weights

On the rise `[0, c]` of a remainder weight `ω` the phase `y = φ_t(k)/π` turns `ω` into a
function `W(y)` whose slope is `V = π ω' / φ'`. For the three weights of the level laws
`V' ≤ 0` on the rise and `V(c) = 0` at the peak. The periodic cubic `sawtoothCubic` is a primitive
of `sawtoothPrimitive + 1/12`, vanishes at the integers and is at most `401/50000` in absolute
value (its exact maximum is `√3/216`), so integration by parts gives

  `∫₀ᶜ sawtoothPrimitive(φ/π) ω' = -ω(c)/12 + ε`,  `|ε| ≤ (401/50000) V(0)`

(`abs_integral_sawtoothPrimitive_comp_mul_add_le`). With the fall `[c, √t]` the remainder of a level
law lies in `[-ω(c)/12 - (401/50000) V(0), ω(c)/24 + (401/50000) V(0)]`
(`integral_sawtoothPrimitive_comp_mul_mem_rise`). At the bottom of the well
`V(0) = 2π²t/(√t+2)², 3π²t√t/(√t+2)², 4π²t²/(√t+2)²` for the exponents `1, 3/2, 2`, at most
`(π²/4)√t, (3π²/8)t, (π²/2)t√t`. The level laws with these remainders feed the cube chain
(`cubeLevelSum_le_of_rise_arcs`), and three exact-peak steps from the depth `(1142/125)²` give
`B(g) ≤ g^(5/2)/(15π²)` for `g ≥ (3379/1000)²` (`cubeLevelSum_le_of_ge_3379`).
-/

open MeasureTheory Set Real

namespace LiebThirringSum

/-- The periodic cubic `(f³ - 3f²/2 + f/2)/6`, `f = fract y`: a primitive of
`sawtoothPrimitive + 1/12` vanishing at the integers. -/
noncomputable def sawtoothCubic (y : ℝ) : ℝ :=
  (Int.fract y ^ 3 - 3 / 2 * Int.fract y ^ 2 + Int.fract y / 2) / 6

theorem continuous_sawtoothCubic : Continuous sawtoothCubic := by
  have h : ContinuousOn (fun x : ℝ => (x ^ 3 - 3 / 2 * x ^ 2 + x / 2) / 6) (Icc 0 1) := by
    fun_prop
  exact h.comp_fract'' (by norm_num)

theorem sawtoothCubic_zero : sawtoothCubic 0 = 0 := by
  simp [sawtoothCubic]

theorem hasDerivAt_sawtoothCubic {y : ℝ} (hy : y ∉ range ((↑) : ℤ → ℝ)) :
    HasDerivAt sawtoothCubic (sawtoothPrimitive y + 1 / 12) y := by
  have hne : y ≠ ⌊y⌋ := fun h => hy ⟨⌊y⌋, h.symm⟩
  have hlo : (⌊y⌋ : ℝ) < y := lt_of_le_of_ne (Int.floor_le y) (Ne.symm hne)
  have hhi : y < ⌊y⌋ + 1 := Int.lt_floor_add_one y
  have hev : sawtoothCubic =ᶠ[nhds y]
      fun x => ((x - ⌊y⌋) ^ 3 - 3 / 2 * (x - ⌊y⌋) ^ 2 + (x - ⌊y⌋) / 2) / 6 := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with x hx
    have hfx : Int.fract x = x - ⌊y⌋ := by
      rw [← Int.self_sub_floor, Int.floor_eq_iff.2 ⟨hx.1.le, hx.2⟩]
    simp [sawtoothCubic, hfx]
  have hlin := (hasDerivAt_id y).sub_const (⌊y⌋ : ℝ)
  have hd := (((hlin.pow 3).sub ((hlin.pow 2).const_mul (3 / 2))).add
    (hlin.div_const 2)).div_const 6
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [sawtoothPrimitive, ← Int.self_sub_floor]
  simp only [id, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one]
  ring

theorem abs_sawtoothCubic_le (y : ℝ) : |sawtoothCubic y| ≤ 401 / 50000 := by
  have h0 := Int.fract_nonneg y
  have h1 := Int.fract_lt_one y
  rw [sawtoothCubic, abs_le]
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (Int.fract y - 1 / 2 - 11547 / 40000))
      (by linarith : (0 : ℝ) ≤ 11547 / 20000 + (Int.fract y - 1 / 2))]
  · nlinarith [mul_nonneg (sq_nonneg (Int.fract y - 1 / 2 + 11547 / 40000))
      (by linarith : (0 : ℝ) ≤ 11547 / 20000 - (Int.fract y - 1 / 2))]

/-- On a rise `[a, c]` where `ω' = V ψ'`, `V` decreases to `0` at `c` and `ψ a = 0`, the integral
of `sawtoothPrimitive ∘ ψ` against `ω'` is `-(ω c - ω a)/12` up to `(401/50000) V a`. -/
theorem abs_integral_sawtoothPrimitive_comp_mul_add_le {ψ ψ' ω ω' V V' : ℝ → ℝ} {a c : ℝ}
    (hac : a ≤ c) (hψ : StrictMono ψ) (hψc : Continuous ψ)
    (hψd : ∀ x ∈ Ioo a c, HasDerivAt ψ (ψ' x) x) (hψa : ψ a = 0)
    (hωc : ContinuousOn ω (Icc a c)) (hωd : ∀ x ∈ Ioo a c, HasDerivAt ω (ω' x) x)
    (hω' : IntervalIntegrable ω' volume a c) (hVc : ContinuousOn V (Icc a c))
    (hVd : ∀ x ∈ Ioo a c, HasDerivAt V (V' x) x) (hV' : ∀ x ∈ Ioo a c, V' x ≤ 0)
    (hVz : V c = 0) (hωV : ∀ x ∈ Ioo a c, V x * ψ' x = ω' x) :
    |(∫ x in a..c, sawtoothPrimitive (ψ x) * ω' x) + (ω c - ω a) / 12| ≤ 401 / 50000 * V a := by
  have hs : (ψ ⁻¹' range ((↑) : ℤ → ℝ)).Countable :=
    (countable_range _).preimage hψ.injective
  have hV'i : IntervalIntegrable V' volume a c := by
    have h := intervalIntegral.intervalIntegrable_deriv_of_nonneg (g := fun x => -V x)
      (g' := fun x => -V' x) (a := a) (b := c) (by rw [uIcc_of_le hac]; exact hVc.neg)
      (by rw [min_eq_left hac, max_eq_right hac]; exact fun x hx => (hVd x hx).neg)
      (by rw [min_eq_left hac, max_eq_right hac]; exact fun x hx => neg_nonneg.2 (hV' x hx))
    have h2 : IntervalIntegrable (fun x => -(fun x => -V' x) x) volume a c := h.neg
    simpa using h2
  have hI1 : IntervalIntegrable (fun x => (sawtoothPrimitive (ψ x) + 1 / 12) * ω' x)
      volume a c :=
    hω'.continuousOn_mul
      ((continuous_sawtoothPrimitive.comp hψc).add continuous_const).continuousOn
  have hI2 : IntervalIntegrable (fun x => sawtoothCubic (ψ x) * V' x) volume a c :=
    hV'i.continuousOn_mul (continuous_sawtoothCubic.comp hψc).continuousOn
  have hF := integral_eq_of_hasDerivAt_off_countable_of_le
    (fun x => sawtoothCubic (ψ x) * V x)
    (fun x => (sawtoothPrimitive (ψ x) + 1 / 12) * ω' x + sawtoothCubic (ψ x) * V' x) hac hs
    ((continuous_sawtoothCubic.comp hψc).continuousOn.mul hVc)
    (fun x hx => by
      have h1 := ((hasDerivAt_sawtoothCubic (y := ψ x) hx.2).comp x (hψd x hx.1)).mul
        (hVd x hx.1)
      refine h1.congr_deriv ?_
      simp only [Function.comp_apply]
      rw [← hωV x hx.1]
      ring)
    (hI1.add hI2)
  rw [intervalIntegral.integral_add hI1 hI2, hVz, hψa, sawtoothCubic_zero] at hF
  have hsplit : ∫ x in a..c, (sawtoothPrimitive (ψ x) + 1 / 12) * ω' x =
      (∫ x in a..c, sawtoothPrimitive (ψ x) * ω' x) + (ω c - ω a) / 12 := by
    have hJ1 : IntervalIntegrable (fun x => sawtoothPrimitive (ψ x) * ω' x) volume a c :=
      hω'.continuousOn_mul (continuous_sawtoothPrimitive.comp hψc).continuousOn
    have hJ2 : IntervalIntegrable (fun x => 1 / 12 * ω' x) volume a c := hω'.const_mul _
    have he : (fun x => (sawtoothPrimitive (ψ x) + 1 / 12) * ω' x) =
        fun x => sawtoothPrimitive (ψ x) * ω' x + 1 / 12 * ω' x := by
      funext x
      ring
    rw [he, intervalIntegral.integral_add hJ1 hJ2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac hωc hωd hω']
    ring
  have hVint : ∫ x in a..c, V' x = V c - V a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac hVc hVd hV'i
  have hlo : ∫ x in a..c, 401 / 50000 * V' x ≤ ∫ x in a..c, sawtoothCubic (ψ x) * V' x :=
    intervalIntegral.integral_mono_on_of_le_Ioo hac (hV'i.const_mul _) hI2 fun x hx => by
      have hb := abs_le.1 (abs_sawtoothCubic_le (ψ x))
      nlinarith [mul_nonneg (sub_nonneg.2 hb.2) (neg_nonneg.2 (hV' x hx))]
  have hhi : ∫ x in a..c, sawtoothCubic (ψ x) * V' x ≤ ∫ x in a..c, -(401 / 50000) * V' x :=
    intervalIntegral.integral_mono_on_of_le_Ioo hac hI2 (hV'i.const_mul _) fun x hx => by
      have hb := abs_le.1 (abs_sawtoothCubic_le (ψ x))
      nlinarith [mul_nonneg (by linarith [hb.1] : (0 : ℝ) ≤ sawtoothCubic (ψ x) + 401 / 50000)
        (neg_nonneg.2 (hV' x hx))]
  rw [intervalIntegral.integral_const_mul, hVint] at hlo hhi
  rw [hsplit] at hF
  rw [abs_le]
  constructor <;> nlinarith [hVz]

/-- The remainder integral of a unimodal weight with a decreasing phase slope on its rise lies in
`[-ω(c)/12 - (401/50000) V(a), ω(c)/24 + (401/50000) V(a)]`. -/
theorem integral_sawtoothPrimitive_comp_mul_mem_rise {ψ ψ' ω ω' V V' : ℝ → ℝ} {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hψ : StrictMono ψ) (hψc : Continuous ψ)
    (hψd : ∀ x ∈ Ioo a c, HasDerivAt ψ (ψ' x) x) (hψa : ψ a = 0)
    (hωc : ContinuousOn ω (Icc a b)) (hωd : ∀ x ∈ Ioo a b, HasDerivAt ω (ω' x) x)
    (hω' : IntervalIntegrable ω' volume a b) (hfall : ∀ x ∈ Ioo c b, ω' x ≤ 0)
    (hωa : ω a = 0) (hωb : ω b = 0) (hVc : ContinuousOn V (Icc a c))
    (hVd : ∀ x ∈ Ioo a c, HasDerivAt V (V' x) x) (hV' : ∀ x ∈ Ioo a c, V' x ≤ 0)
    (hVz : V c = 0) (hωV : ∀ x ∈ Ioo a c, V x * ψ' x = ω' x) :
    -(ω c / 12) - 401 / 50000 * V a ≤ ∫ x in a..b, sawtoothPrimitive (ψ x) * ω' x ∧
      ∫ x in a..b, sawtoothPrimitive (ψ x) * ω' x ≤ ω c / 24 + 401 / 50000 * V a := by
  have hab : a ≤ b := hac.trans hcb
  have hsub1 : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
  have hsub2 : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
  have hω1 : IntervalIntegrable ω' volume a c :=
    hω'.mono_set (by rw [uIcc_of_le hac, uIcc_of_le hab]; exact hsub1)
  have hω2 : IntervalIntegrable ω' volume c b :=
    hω'.mono_set (by rw [uIcc_of_le hcb, uIcc_of_le hab]; exact hsub2)
  have hJ1 : IntervalIntegrable (fun x => sawtoothPrimitive (ψ x) * ω' x) volume a c :=
    hω1.continuousOn_mul (continuous_sawtoothPrimitive.comp hψc).continuousOn
  have hJ2 : IntervalIntegrable (fun x => sawtoothPrimitive (ψ x) * ω' x) volume c b :=
    hω2.continuousOn_mul (continuous_sawtoothPrimitive.comp hψc).continuousOn
  have hrise := abs_le.1 (abs_integral_sawtoothPrimitive_comp_mul_add_le hac hψ hψc hψd hψa
    (hωc.mono hsub1) (fun x hx => hωd x ⟨hx.1, hx.2.trans_le hcb⟩) hω1 hVc hVd hV' hVz hωV)
  have hfl := integral_sawtoothPrimitive_comp_mul_mem_of_nonpos hcb hψc (hωc.mono hsub2)
    (fun x hx => hωd x ⟨hac.trans_lt hx.1, hx.2⟩) hω2 hfall
  rw [← intervalIntegral.integral_add_adjacent_intervals hJ1 hJ2]
  rw [hωa] at hrise
  rw [hωb] at hfl
  obtain ⟨h1, h2⟩ := hfl
  obtain ⟨h3, h4⟩ := hrise
  constructor <;> linarith

/-! ### The phase slopes of the three weights -/

/-- The slope `π ω₁' κ / (κ + 2)` of the weight `ω₁ = wellOmega t` in the phase variable,
`κ = √(t - k²)`. -/
noncomputable def wellOmegaPhaseSlope (t k : ℝ) : ℝ :=
  2 * π ^ 2 * (√(t - k ^ 2) ^ 3 + 4 * √(t - k ^ 2) ^ 2 - 2 * t) / (√(t - k ^ 2) + 2) ^ 3

/-- The derivative in `k` of `wellOmegaPhaseSlope t`. -/
noncomputable def wellOmegaPhaseSlopeDeriv (t k : ℝ) : ℝ :=
  -(2 * π ^ 2 * (2 * √(t - k ^ 2) ^ 2 + 16 * √(t - k ^ 2) + 6 * t) /
    (√(t - k ^ 2) + 2) ^ 4 * (k / √(t - k ^ 2)))

/-- The slope `π ω_{3/2}' κ / (κ + 2)` of the weight `wellOmegaThreeHalves t`. -/
noncomputable def wellOmegaThreeHalvesPhaseSlope (t k : ℝ) : ℝ :=
  3 * π ^ 2 * (2 * √(t - k ^ 2) ^ 4 + 6 * √(t - k ^ 2) ^ 3 - t * √(t - k ^ 2) ^ 2 -
    4 * t * √(t - k ^ 2)) / (√(t - k ^ 2) + 2) ^ 3

/-- The derivative in `k` of `wellOmegaThreeHalvesPhaseSlope t`. -/
noncomputable def wellOmegaThreeHalvesPhaseSlopeDeriv (t k : ℝ) : ℝ :=
  -(3 * π ^ 2 * (2 * √(t - k ^ 2) ^ 4 + 16 * √(t - k ^ 2) ^ 3 + 36 * √(t - k ^ 2) ^ 2 +
    t * √(t - k ^ 2) ^ 2 + 4 * t * √(t - k ^ 2) - 8 * t) / (√(t - k ^ 2) + 2) ^ 4 *
    (k / √(t - k ^ 2)))

/-- The slope `π ω₂' κ / (κ + 2)` of the weight `wellOmegaSq t`. -/
noncomputable def wellOmegaSqPhaseSlope (t k : ℝ) : ℝ :=
  4 * π ^ 2 * (3 * √(t - k ^ 2) ^ 5 + 8 * √(t - k ^ 2) ^ 4 - 2 * t * √(t - k ^ 2) ^ 3 -
    6 * t * √(t - k ^ 2) ^ 2) / (√(t - k ^ 2) + 2) ^ 3

/-- The derivative in `k` of `wellOmegaSqPhaseSlope t`. -/
noncomputable def wellOmegaSqPhaseSlopeDeriv (t k : ℝ) : ℝ :=
  -(4 * π ^ 2 * (6 * √(t - k ^ 2) ^ 4 + 38 * √(t - k ^ 2) ^ 3 + 64 * √(t - k ^ 2) ^ 2 -
    6 * t * √(t - k ^ 2) - 24 * t) / (√(t - k ^ 2) + 2) ^ 4 * k)

theorem continuous_wellOmegaPhaseSlope (t : ℝ) : Continuous (wellOmegaPhaseSlope t) := by
  have hκ : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact (continuous_const.mul (((hκ.pow 3).add (continuous_const.mul (hκ.pow 2))).sub
    continuous_const)).div ((hκ.add continuous_const).pow 3) fun k => by positivity

theorem continuous_wellOmegaThreeHalvesPhaseSlope (t : ℝ) :
    Continuous (wellOmegaThreeHalvesPhaseSlope t) := by
  have hκ : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact (continuous_const.mul ((((continuous_const.mul (hκ.pow 4)).add
    (continuous_const.mul (hκ.pow 3))).sub (continuous_const.mul (hκ.pow 2))).sub
    (continuous_const.mul hκ))).div ((hκ.add continuous_const).pow 3) fun k => by positivity

theorem continuous_wellOmegaSqPhaseSlope (t : ℝ) : Continuous (wellOmegaSqPhaseSlope t) := by
  have hκ : Continuous fun k : ℝ => √(t - k ^ 2) :=
    continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  exact (continuous_const.mul ((((continuous_const.mul (hκ.pow 5)).add
    (continuous_const.mul (hκ.pow 4))).sub (continuous_const.mul (hκ.pow 3))).sub
    (continuous_const.mul (hκ.pow 2)))).div ((hκ.add continuous_const).pow 3)
    fun k => by positivity

theorem hasDerivAt_wellOmegaPhaseSlope {t k : ℝ} (hk : k ^ 2 < t) :
    HasDerivAt (wellOmegaPhaseSlope t) (wellOmegaPhaseSlopeDeriv t k) k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  have hκ0 : √(t - k ^ 2) ≠ 0 := hκ.ne'
  have hκ2 : √(t - k ^ 2) + 2 ≠ 0 := by positivity
  have h4 : HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
    have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
    simpa using h
  have hnum := (((h4.pow 3).add ((h4.pow 2).const_mul 4)).sub_const (2 * t)).const_mul
    (2 * π ^ 2)
  have h := hnum.div ((h4.add_const 2).pow 3) (pow_ne_zero 3 hκ2)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  rw [wellOmegaPhaseSlopeDeriv]
  field_simp
  ring

theorem hasDerivAt_wellOmegaThreeHalvesPhaseSlope {t k : ℝ} (hk : k ^ 2 < t) :
    HasDerivAt (wellOmegaThreeHalvesPhaseSlope t) (wellOmegaThreeHalvesPhaseSlopeDeriv t k) k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  have hκ0 : √(t - k ^ 2) ≠ 0 := hκ.ne'
  have hκ2 : √(t - k ^ 2) + 2 ≠ 0 := by positivity
  have h4 : HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
    have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
    simpa using h
  have hnum := (((((h4.pow 4).const_mul 2).add ((h4.pow 3).const_mul 6)).sub
    ((h4.pow 2).const_mul t)).sub (h4.const_mul (4 * t))).const_mul (3 * π ^ 2)
  have h := hnum.div ((h4.add_const 2).pow 3) (pow_ne_zero 3 hκ2)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  rw [wellOmegaThreeHalvesPhaseSlopeDeriv]
  field_simp
  ring

theorem hasDerivAt_wellOmegaSqPhaseSlope {t k : ℝ} (hk : k ^ 2 < t) :
    HasDerivAt (wellOmegaSqPhaseSlope t) (wellOmegaSqPhaseSlopeDeriv t k) k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  have hκ0 : √(t - k ^ 2) ≠ 0 := hκ.ne'
  have hκ2 : √(t - k ^ 2) + 2 ≠ 0 := by positivity
  have h4 : HasDerivAt (fun k : ℝ => √(t - k ^ 2)) (-(2 * k) / (2 * √(t - k ^ 2))) k := by
    have h := ((hasDerivAt_pow 2 k).const_sub t).sqrt hpos.ne'
    simpa using h
  have hnum := (((((h4.pow 5).const_mul 3).add ((h4.pow 4).const_mul 8)).sub
    ((h4.pow 3).const_mul (2 * t))).sub ((h4.pow 2).const_mul (6 * t))).const_mul (4 * π ^ 2)
  have h := hnum.div ((h4.add_const 2).pow 3) (pow_ne_zero 3 hκ2)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
  rw [wellOmegaSqPhaseSlopeDeriv]
  field_simp
  ring

theorem wellOmegaPhaseSlope_mul {t k : ℝ} (hk : k ^ 2 < t) :
    wellOmegaPhaseSlope t k * ((1 + 2 * (1 / √(t - k ^ 2))) / π) = wellOmegaDeriv t k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt hpos.le
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  rw [wellOmegaPhaseSlope, wellOmegaDeriv]
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = √(t - k ^ 2) := ⟨_, rfl⟩
  rw [← hκdef] at hκsq hκ ⊢
  have ht : t = κ ^ 2 + k ^ 2 := by linarith
  have hπ : π ≠ 0 := pi_pos.ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hκ2 : κ + 2 ≠ 0 := (by linarith : (0 : ℝ) < κ + 2).ne'
  rw [ht]
  field_simp
  ring

theorem wellOmegaThreeHalvesPhaseSlope_mul {t k : ℝ} (hk : k ^ 2 < t) :
    wellOmegaThreeHalvesPhaseSlope t k * ((1 + 2 * (1 / √(t - k ^ 2))) / π) =
      wellOmegaThreeHalvesDeriv t k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt hpos.le
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  rw [wellOmegaThreeHalvesPhaseSlope, wellOmegaThreeHalvesDeriv]
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = √(t - k ^ 2) := ⟨_, rfl⟩
  rw [← hκdef] at hκsq hκ ⊢
  have ht : t = κ ^ 2 + k ^ 2 := by linarith
  have hπ : π ≠ 0 := pi_pos.ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hκ2 : κ + 2 ≠ 0 := (by linarith : (0 : ℝ) < κ + 2).ne'
  rw [ht]
  field_simp
  ring

theorem wellOmegaSqPhaseSlope_mul {t k : ℝ} (hk : k ^ 2 < t) :
    wellOmegaSqPhaseSlope t k * ((1 + 2 * (1 / √(t - k ^ 2))) / π) = wellOmegaSqDeriv t k := by
  have hpos : 0 < t - k ^ 2 := by linarith
  have hκsq : √(t - k ^ 2) ^ 2 = t - k ^ 2 := sq_sqrt hpos.le
  have hκ : 0 < √(t - k ^ 2) := sqrt_pos.2 hpos
  rw [wellOmegaSqPhaseSlope, wellOmegaSqDeriv]
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = √(t - k ^ 2) := ⟨_, rfl⟩
  rw [← hκdef] at hκsq hκ ⊢
  have ht : t = κ ^ 2 + k ^ 2 := by linarith
  have hπ : π ≠ 0 := pi_pos.ne'
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hκ2 : κ + 2 ≠ 0 := (by linarith : (0 : ℝ) < κ + 2).ne'
  rw [ht]
  field_simp
  ring

theorem wellOmegaPhaseSlope_zero_le {t : ℝ} (ht : 0 ≤ t) :
    wellOmegaPhaseSlope t 0 ≤ π ^ 2 / 4 * √t := by
  rw [wellOmegaPhaseSlope, show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero]
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ sqrt_nonneg t
  have hst : t = s ^ 2 := by rw [hs, sq_sqrt ht]
  rw [hst, div_le_iff₀ (pow_pos (by linarith) 3)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg π) hs0)
    (mul_nonneg (by linarith : (0 : ℝ) ≤ s + 2) (sq_nonneg (s - 2)))]

theorem wellOmegaThreeHalvesPhaseSlope_zero_le {t : ℝ} (ht : 0 ≤ t) :
    wellOmegaThreeHalvesPhaseSlope t 0 ≤ 3 * π ^ 2 / 8 * t := by
  rw [wellOmegaThreeHalvesPhaseSlope, show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero]
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ sqrt_nonneg t
  have hst : t = s ^ 2 := by rw [hs, sq_sqrt ht]
  rw [hst, div_le_iff₀ (pow_pos (by linarith) 3)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg π) (sq_nonneg s))
    (mul_nonneg (by linarith : (0 : ℝ) ≤ s + 2) (sq_nonneg (s - 2)))]

theorem wellOmegaSqPhaseSlope_zero_le {t : ℝ} (ht : 0 ≤ t) :
    wellOmegaSqPhaseSlope t 0 ≤ π ^ 2 / 2 * (t * √t) := by
  rw [wellOmegaSqPhaseSlope, show (0 : ℝ) ^ 2 = 0 by norm_num, sub_zero]
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ sqrt_nonneg t
  have hst : t = s ^ 2 := by rw [hs, sq_sqrt ht]
  rw [hst, div_le_iff₀ (pow_pos (by linarith) 3)]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg π) (pow_nonneg hs0 3))
    (mul_nonneg (by linarith : (0 : ℝ) ≤ s + 2) (sq_nonneg (s - 2)))]

theorem wellOmegaPhaseSlopeDeriv_nonpos {t k : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k) :
    wellOmegaPhaseSlopeDeriv t k ≤ 0 := by
  rw [wellOmegaPhaseSlopeDeriv, neg_nonpos]
  exact mul_nonneg (div_nonneg (by positivity) (by positivity))
    (div_nonneg hk (sqrt_nonneg _))

/-- Past the root `p` of the stationarity cubic `2κ³ + 6κ² - tκ - 4t` the numerator of the
derivative of `wellOmegaThreeHalvesPhaseSlope` is nonnegative. -/
theorem wellOmegaThreeHalvesPhaseSlope_num_nonneg {t p κ : ℝ} (hp : 0 < p) (hpκ : p ≤ κ)
    (hS : 2 * p ^ 3 + 6 * p ^ 2 - t * p - 4 * t = 0) (ht : 0 ≤ t) :
    0 ≤ 2 * κ ^ 4 + 16 * κ ^ 3 + 36 * κ ^ 2 + t * κ ^ 2 + 4 * t * κ - 8 * t := by
  have hκ : 0 ≤ κ := hp.le.trans hpκ
  have hY : 0 ≤ 2 * p ^ 2 + 6 * p - t := by nlinarith
  have hD : 0 ≤ (2 * κ ^ 2 + 6 * κ - t) - (2 * p ^ 2 + 6 * p - t) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hpκ) (by linarith : (0 : ℝ) ≤ 2 * κ + 2 * p + 6)]
  have hX : 0 ≤ 2 * κ ^ 2 + 6 * κ - t := by linarith
  have hSκ : 0 ≤ 2 * κ ^ 3 + 6 * κ ^ 2 - t * κ - 4 * t := by
    nlinarith [mul_nonneg (sub_nonneg.2 hpκ) hX, mul_nonneg hp.le hD]
  nlinarith [pow_nonneg hκ 4, pow_nonneg hκ 3, sq_nonneg κ, mul_nonneg ht (sq_nonneg κ),
    mul_nonneg ht hκ]

/-- Past the root `p` of the stationarity cubic `3κ³ + 8κ² - 2tκ - 6t` the numerator of the
derivative of `wellOmegaSqPhaseSlope` is nonnegative. -/
theorem wellOmegaSqPhaseSlope_num_nonneg {t p κ : ℝ} (hp : 0 < p) (hpκ : p ≤ κ)
    (hS : 3 * p ^ 3 + 8 * p ^ 2 - 2 * t * p - 6 * t = 0) (ht : 0 ≤ t) :
    0 ≤ 6 * κ ^ 4 + 38 * κ ^ 3 + 64 * κ ^ 2 - 6 * t * κ - 24 * t := by
  have hκ : 0 ≤ κ := hp.le.trans hpκ
  have hY : 0 ≤ 3 * p ^ 2 + 8 * p - 2 * t := by nlinarith
  have hD : 0 ≤ (3 * κ ^ 2 + 8 * κ - 2 * t) - (3 * p ^ 2 + 8 * p - 2 * t) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hpκ) (by linarith : (0 : ℝ) ≤ 3 * κ + 3 * p + 8)]
  have hX : 0 ≤ 3 * κ ^ 2 + 8 * κ - 2 * t := by linarith
  have hSκ : 0 ≤ 3 * κ ^ 3 + 8 * κ ^ 2 - 2 * t * κ - 6 * t := by
    nlinarith [mul_nonneg (sub_nonneg.2 hpκ) hX, mul_nonneg hp.le hD]
  nlinarith [pow_nonneg hκ 4, pow_nonneg hκ 3, sq_nonneg κ, mul_nonneg ht hκ]

/-! ### Level laws with the rise remainder -/

/-- The level law at exponent one with the rise remainder: `Σ d ≤ (2/(3π)) t√t + c' √t` with
`c' = c/3 + (401/50000)(p²/4)`, `c` an arc constant for the weight `ω₁`. -/
theorem sum_wellDepth_le_of_rise {t U c p : ℝ} (ht : 0 < t) (hU : √t ≤ U) (hc : 0 ≤ c)
    (hp : π ≤ p)
    (hpoly : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      2 ^ 2 * p ^ 2 * U ^ 2 * q ^ 2 * (1 - q ^ 2) ≤ (16 * c + 8 * c * U * q) ^ 2) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ≤
      2 / (3 * π) * (t * √t) + (c / 3 + 401 / 50000 * (p ^ 2 / 4)) * √t := by
  have hU0 : 0 ≤ U := (sqrt_nonneg t).trans hU
  have hs : 0 < √t := sqrt_pos.2 ht
  obtain ⟨c0, hc0, hrise, hfall⟩ := exists_wellOmega_peak ht
  have hωd : ∀ x ∈ Ioo 0 √t, HasDerivAt (wellOmega t) (wellOmegaDeriv t x) x :=
    fun x hx => hasDerivAt_wellOmega_of_mem ht hx
  have hmax := le_of_rise_fall hc0.1.le hc0.2.le (continuous_wellOmega t).continuousOn hωd
    hrise hfall
  have hloc : IsLocalMax (wellOmega t) c0 :=
    Filter.eventually_of_mem (Icc_mem_nhds hc0.1 hc0.2) hmax
  have hzero : wellOmegaDeriv t c0 = 0 := hloc.hasDerivAt_eq_zero (hωd c0 hc0)
  have hsq : ∀ x ∈ Ioo 0 √t, x ^ 2 < t := fun x hx =>
    sq_lt_of_mem_Ioo ht ⟨by linarith [hx.1], hx.2⟩
  have hVz : wellOmegaPhaseSlope t c0 = 0 := by
    have h := wellOmegaPhaseSlope_mul (hsq c0 hc0)
    rw [hzero] at h
    have hψ : 0 < (1 + 2 * (1 / √(t - c0 ^ 2))) / π := by positivity
    exact (mul_eq_zero.1 h).resolve_right hψ.ne'
  have hψ : StrictMono fun k => wellPhase t k / π :=
    fun a b h => div_lt_div_of_pos_right (wellPhase_strictMono t h) pi_pos
  have hmem := integral_sawtoothPrimitive_comp_mul_mem_rise (ψ := fun k => wellPhase t k / π)
    (ψ' := fun k => (1 + 2 * (1 / √(t - k ^ 2))) / π) (V' := wellOmegaPhaseSlopeDeriv t)
    hc0.1.le hc0.2.le hψ ((continuous_wellPhase t).div_const π)
    (fun x hx => (hasDerivAt_wellPhase ht ⟨by linarith [hx.1], hx.2.trans hc0.2⟩).div_const π)
    (by simp [wellPhase_zero]) (continuous_wellOmega t).continuousOn hωd
    (intervalIntegrable_wellOmegaDeriv ht) hfall (wellOmega_zero t) (wellOmega_sqrt ht.le)
    (continuous_wellOmegaPhaseSlope t).continuousOn
    (fun x hx => hasDerivAt_wellOmegaPhaseSlope (hsq x ⟨hx.1, hx.2.trans hc0.2⟩))
    (fun x hx => wellOmegaPhaseSlopeDeriv_nonpos ht.le hx.1.le) hVz
    (fun x hx => wellOmegaPhaseSlope_mul (hsq x ⟨hx.1, hx.2.trans hc0.2⟩))
  have hsum : ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n = 2 / (3 * π) * (t * √t) +
      ∫ k in (0 : ℝ)..√t, sawtoothPrimitive (wellPhase t k / π) * wellOmegaDeriv t k := by
    rw [sum_wellDepth_eq_sub_integral ht, integral_sawtooth_wellPhase_eq ht]
    ring
  have harc := arc_of_sq_le (K := 2) 0 (by norm_num) hU0 hc hp
    (fun q h0 h1 => by simpa using hpoly q h0 h1)
  have hw := levelWeight_le_of_arc 0 hc ht hU harc ⟨hc0.1.le, hc0.2.le⟩
  simp only [zero_add, pow_one] at hw
  have he : wellOmega t c0 = 2 * π * c0 * √(t - c0 ^ 2) / (√(t - c0 ^ 2) + 2) := rfl
  have hV0 := wellOmegaPhaseSlope_zero_le ht.le
  have hp2 : π ^ 2 * √t ≤ p ^ 2 * √t :=
    mul_le_mul_of_nonneg_right (by nlinarith [pi_pos]) (sqrt_nonneg t)
  rw [hsum]
  have hm := hmem.2
  try beta_reduce at hm
  linarith

/-- The level law at exponent three halves with the rise remainder, on both sides: the upper
constant is `c/3 + (401/50000)(3p²/8)`, the lower `2c/3 + (401/50000)(3p²/8)`. -/
theorem sum_rpow_wellDepth_mem_of_rise {t U c p : ℝ} (ht : 0 < t) (hU : √t ≤ U) (hc : 0 ≤ c)
    (hp : π ≤ p)
    (hpoly : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      3 ^ 2 * p ^ 2 * U ^ 2 * q ^ 4 * (1 - q ^ 2) ≤ (16 * c + 8 * c * U * q) ^ 2) :
    3 / 16 * t ^ 2 + (4 / (3 * π) - 1 / 2) * (t * √t) -
        (2 * c / 3 + 401 / 50000 * (3 * p ^ 2 / 8)) * t ≤
      ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ (3 / 2 : ℝ) ∧
    ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ (3 / 2 : ℝ) ≤
      3 / 16 * t ^ 2 + (4 / (3 * π) - 1 / 2) * (t * √t) +
        (c / 3 + 401 / 50000 * (3 * p ^ 2 / 8)) * t := by
  have hU0 : 0 ≤ U := (sqrt_nonneg t).trans hU
  have hs : 0 < √t := sqrt_pos.2 ht
  obtain ⟨c0, hc0, hrise, hfall⟩ := exists_wellOmegaThreeHalves_peak ht
  have hωd : ∀ x ∈ Ioo 0 √t,
      HasDerivAt (wellOmegaThreeHalves t) (wellOmegaThreeHalvesDeriv t x) x :=
    fun x hx => hasDerivAt_wellOmegaThreeHalves_of_mem ht hx
  have hmax := le_of_rise_fall hc0.1.le hc0.2.le
    (continuous_wellOmegaThreeHalves t).continuousOn hωd hrise hfall
  have hloc : IsLocalMax (wellOmegaThreeHalves t) c0 :=
    Filter.eventually_of_mem (Icc_mem_nhds hc0.1 hc0.2) hmax
  have hzero : wellOmegaThreeHalvesDeriv t c0 = 0 := hloc.hasDerivAt_eq_zero (hωd c0 hc0)
  have hsq : ∀ x ∈ Ioo 0 √t, x ^ 2 < t := fun x hx =>
    sq_lt_of_mem_Ioo ht ⟨by linarith [hx.1], hx.2⟩
  have hVz : wellOmegaThreeHalvesPhaseSlope t c0 = 0 := by
    have h := wellOmegaThreeHalvesPhaseSlope_mul (hsq c0 hc0)
    rw [hzero] at h
    have hψ : 0 < (1 + 2 * (1 / √(t - c0 ^ 2))) / π := by positivity
    exact (mul_eq_zero.1 h).resolve_right hψ.ne'
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = √(t - c0 ^ 2) := ⟨_, rfl⟩
  have hp0pos : 0 < p0 := hp0 ▸ sqrt_pos.2 (by linarith [hsq c0 hc0])
  have hS : 2 * p0 ^ 3 + 6 * p0 ^ 2 - t * p0 - 4 * t = 0 := by
    have h := hVz
    rw [wellOmegaThreeHalvesPhaseSlope, ← hp0, div_eq_zero_iff] at h
    rcases h with h | h
    · have h' : 2 * p0 ^ 4 + 6 * p0 ^ 3 - t * p0 ^ 2 - 4 * t * p0 = 0 :=
        (mul_eq_zero.1 h).resolve_left (by positivity : (3 : ℝ) * π ^ 2 ≠ 0)
      have h'' : p0 * (2 * p0 ^ 3 + 6 * p0 ^ 2 - t * p0 - 4 * t) = 0 := by
        linear_combination h'
      exact (mul_eq_zero.1 h'').resolve_left hp0pos.ne'
    · exact absurd h (pow_pos (by linarith) 3).ne'
  have hV' : ∀ x ∈ Ioo 0 c0, wellOmegaThreeHalvesPhaseSlopeDeriv t x ≤ 0 := by
    intro x hx
    have hκp : p0 ≤ √(t - x ^ 2) := by
      rw [hp0]
      exact sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
    have hN := wellOmegaThreeHalvesPhaseSlope_num_nonneg hp0pos hκp hS ht.le
    rw [wellOmegaThreeHalvesPhaseSlopeDeriv, neg_nonpos]
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) hN) (by positivity))
      (div_nonneg hx.1.le (sqrt_nonneg _))
  have hψ : StrictMono fun k => wellPhase t k / π :=
    fun a b h => div_lt_div_of_pos_right (wellPhase_strictMono t h) pi_pos
  have hmem := integral_sawtoothPrimitive_comp_mul_mem_rise (ψ := fun k => wellPhase t k / π)
    (ψ' := fun k => (1 + 2 * (1 / √(t - k ^ 2))) / π)
    (V' := wellOmegaThreeHalvesPhaseSlopeDeriv t)
    hc0.1.le hc0.2.le hψ ((continuous_wellPhase t).div_const π)
    (fun x hx => (hasDerivAt_wellPhase ht ⟨by linarith [hx.1], hx.2.trans hc0.2⟩).div_const π)
    (by simp [wellPhase_zero]) (continuous_wellOmegaThreeHalves t).continuousOn hωd
    ((continuous_wellOmegaThreeHalvesDeriv t).intervalIntegrable 0 √t) hfall
    (wellOmegaThreeHalves_zero t) (wellOmegaThreeHalves_sqrt ht.le)
    (continuous_wellOmegaThreeHalvesPhaseSlope t).continuousOn
    (fun x hx => hasDerivAt_wellOmegaThreeHalvesPhaseSlope (hsq x ⟨hx.1, hx.2.trans hc0.2⟩))
    hV' hVz
    (fun x hx => wellOmegaThreeHalvesPhaseSlope_mul (hsq x ⟨hx.1, hx.2.trans hc0.2⟩))
  have hsum : ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ (3 / 2 : ℝ) =
      3 / 16 * t ^ 2 + (4 / (3 * π) - 1 / 2) * (t * √t) +
        ∫ k in (0 : ℝ)..√t,
          sawtoothPrimitive (wellPhase t k / π) * wellOmegaThreeHalvesDeriv t k := by
    rw [sum_rpow_wellDepth_eq_sub_integral ht, integral_threeHalves_sawtooth_wellPhase_eq ht]
    ring
  have harc := arc_of_sq_le (K := 3) 1 (by norm_num) hU0 hc hp
    (fun q h0 h1 => by simpa using hpoly q h0 h1)
  have hw := levelWeight_le_of_arc 1 hc ht hU harc ⟨hc0.1.le, hc0.2.le⟩
  simp only [Nat.reduceAdd] at hw
  rw [sq_sqrt ht.le] at hw
  have he : wellOmegaThreeHalves t c0 =
      3 * π * c0 * √(t - c0 ^ 2) ^ 2 / (√(t - c0 ^ 2) + 2) := rfl
  have hV0 := wellOmegaThreeHalvesPhaseSlope_zero_le ht.le
  have hp2 : π ^ 2 * t ≤ p ^ 2 * t :=
    mul_le_mul_of_nonneg_right (by nlinarith [pi_pos]) ht.le
  rw [hsum]
  obtain ⟨hm1, hm2⟩ := hmem
  try beta_reduce at hm1 hm2
  constructor <;> linarith

/-- The level law at exponent two with the rise remainder: the constant is
`c/3 + (401/50000)(p²/2)`. -/
theorem sum_sq_wellDepth_le_of_rise {t U c p : ℝ} (ht : 0 < t) (hU : √t ≤ U) (hc : 0 ≤ c)
    (hp : π ≤ p)
    (hpoly : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      4 ^ 2 * p ^ 2 * U ^ 2 * q ^ 6 * (1 - q ^ 2) ≤ (16 * c + 8 * c * U * q) ^ 2) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ 2 ≤
      8 / (15 * π) * (t ^ 2 * √t) - t ^ 2 / 8 +
        (c / 3 + 401 / 50000 * (p ^ 2 / 2)) * (t * √t) := by
  have hU0 : 0 ≤ U := (sqrt_nonneg t).trans hU
  have hs : 0 < √t := sqrt_pos.2 ht
  obtain ⟨c0, hc0, hrise, hfall⟩ := exists_wellOmegaSq_peak ht
  have hωd : ∀ x ∈ Ioo 0 √t, HasDerivAt (wellOmegaSq t) (wellOmegaSqDeriv t x) x :=
    fun x hx => hasDerivAt_wellOmegaSq_of_mem ht hx
  have hmax := le_of_rise_fall hc0.1.le hc0.2.le (continuous_wellOmegaSq t).continuousOn hωd
    hrise hfall
  have hloc : IsLocalMax (wellOmegaSq t) c0 :=
    Filter.eventually_of_mem (Icc_mem_nhds hc0.1 hc0.2) hmax
  have hzero : wellOmegaSqDeriv t c0 = 0 := hloc.hasDerivAt_eq_zero (hωd c0 hc0)
  have hsq : ∀ x ∈ Ioo 0 √t, x ^ 2 < t := fun x hx =>
    sq_lt_of_mem_Ioo ht ⟨by linarith [hx.1], hx.2⟩
  have hVz : wellOmegaSqPhaseSlope t c0 = 0 := by
    have h := wellOmegaSqPhaseSlope_mul (hsq c0 hc0)
    rw [hzero] at h
    have hψ : 0 < (1 + 2 * (1 / √(t - c0 ^ 2))) / π := by positivity
    exact (mul_eq_zero.1 h).resolve_right hψ.ne'
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = √(t - c0 ^ 2) := ⟨_, rfl⟩
  have hp0pos : 0 < p0 := hp0 ▸ sqrt_pos.2 (by linarith [hsq c0 hc0])
  have hS : 3 * p0 ^ 3 + 8 * p0 ^ 2 - 2 * t * p0 - 6 * t = 0 := by
    have h := hVz
    rw [wellOmegaSqPhaseSlope, ← hp0, div_eq_zero_iff] at h
    rcases h with h | h
    · have h' : 3 * p0 ^ 5 + 8 * p0 ^ 4 - 2 * t * p0 ^ 3 - 6 * t * p0 ^ 2 = 0 :=
        (mul_eq_zero.1 h).resolve_left (by positivity : (4 : ℝ) * π ^ 2 ≠ 0)
      have h'' : p0 ^ 2 * (3 * p0 ^ 3 + 8 * p0 ^ 2 - 2 * t * p0 - 6 * t) = 0 := by
        linear_combination h'
      exact (mul_eq_zero.1 h'').resolve_left (pow_ne_zero 2 hp0pos.ne')
    · exact absurd h (pow_pos (by linarith) 3).ne'
  have hV' : ∀ x ∈ Ioo 0 c0, wellOmegaSqPhaseSlopeDeriv t x ≤ 0 := by
    intro x hx
    have hκp : p0 ≤ √(t - x ^ 2) := by
      rw [hp0]
      exact sqrt_le_sqrt (by nlinarith [hx.1, hx.2])
    have hM := wellOmegaSqPhaseSlope_num_nonneg hp0pos hκp hS ht.le
    rw [wellOmegaSqPhaseSlopeDeriv, neg_nonpos]
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) hM) (by positivity)) hx.1.le
  have hψ : StrictMono fun k => wellPhase t k / π :=
    fun a b h => div_lt_div_of_pos_right (wellPhase_strictMono t h) pi_pos
  have hmem := integral_sawtoothPrimitive_comp_mul_mem_rise (ψ := fun k => wellPhase t k / π)
    (ψ' := fun k => (1 + 2 * (1 / √(t - k ^ 2))) / π) (V' := wellOmegaSqPhaseSlopeDeriv t)
    hc0.1.le hc0.2.le hψ ((continuous_wellPhase t).div_const π)
    (fun x hx => (hasDerivAt_wellPhase ht ⟨by linarith [hx.1], hx.2.trans hc0.2⟩).div_const π)
    (by simp [wellPhase_zero]) (continuous_wellOmegaSq t).continuousOn hωd
    ((continuous_wellOmegaSqDeriv t).intervalIntegrable 0 √t) hfall
    (wellOmegaSq_zero t) (wellOmegaSq_sqrt ht.le)
    (continuous_wellOmegaSqPhaseSlope t).continuousOn
    (fun x hx => hasDerivAt_wellOmegaSqPhaseSlope (hsq x ⟨hx.1, hx.2.trans hc0.2⟩))
    hV' hVz
    (fun x hx => wellOmegaSqPhaseSlope_mul (hsq x ⟨hx.1, hx.2.trans hc0.2⟩))
  have hsum : ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n ^ 2 =
      8 / (15 * π) * (t ^ 2 * √t) - t ^ 2 / 8 +
        ∫ k in (0 : ℝ)..√t, sawtoothPrimitive (wellPhase t k / π) * wellOmegaSqDeriv t k := by
    rw [sum_sq_wellDepth_eq_sub_integral ht, integral_sq_sawtooth_wellPhase_eq ht]
    ring
  have harc := arc_of_sq_le (K := 4) 2 (by norm_num) hU0 hc hp
    (fun q h0 h1 => by simpa using hpoly q h0 h1)
  have hw := levelWeight_le_of_arc 2 hc ht hU harc ⟨hc0.1.le, hc0.2.le⟩
  simp only [Nat.reduceAdd] at hw
  have h3 : √t ^ 3 = t * √t := by rw [pow_succ, sq_sqrt ht.le]
  rw [h3] at hw
  have he : wellOmegaSq t c0 = 4 * π * c0 * √(t - c0 ^ 2) ^ 3 / (√(t - c0 ^ 2) + 2) := rfl
  have hV0 := wellOmegaSqPhaseSlope_zero_le ht.le
  have htt : 0 ≤ t * √t := mul_nonneg ht.le (sqrt_nonneg t)
  have hp2 : π ^ 2 * (t * √t) ≤ p ^ 2 * (t * √t) :=
    mul_le_mul_of_nonneg_right (by nlinarith [pi_pos]) htt
  rw [hsum]
  have hm := hmem.2
  try beta_reduce at hm
  linarith

/-! ### The cube chain with the rise remainders -/

/-- The cube chain with the rise remainders of the three level laws: arc constants
`c₁, c_{3/2}, c₂` at the radius `U ≥ √g` and the cubic condition on the chain coefficients give
`B(g) ≤ g^(5/2)/(15π²)`. -/
theorem cubeLevelSum_le_of_rise_arcs {g U c1 c32 c2 p : ℝ} (hg : 0 < g) (hgU : √g ≤ U)
    (hc1 : 0 ≤ c1) (hc32 : 0 ≤ c32) (hc2 : 0 ≤ c2) (hp : π ≤ p)
    (hq1 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      2 ^ 2 * p ^ 2 * U ^ 2 * q ^ 2 * (1 - q ^ 2) ≤ (16 * c1 + 8 * c1 * U * q) ^ 2)
    (hq32 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      3 ^ 2 * p ^ 2 * U ^ 2 * q ^ 4 * (1 - q ^ 2) ≤ (16 * c32 + 8 * c32 * U * q) ^ 2)
    (hq2 : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      4 ^ 2 * p ^ 2 * U ^ 2 * q ^ 6 * (1 - q ^ 2) ≤ (16 * c2 + 8 * c2 * U * q) ^ 2)
    (hcub : cubeChainC (c1 / 3 + 401 / 50000 * (p ^ 2 / 4))
        (c32 / 3 + 401 / 50000 * (3 * p ^ 2 / 8)) (c2 / 3 + 401 / 50000 * (p ^ 2 / 2)) *
          (g * √g) +
        cubeChainD (c1 / 3 + 401 / 50000 * (p ^ 2 / 4))
          (2 * c32 / 3 + 401 / 50000 * (3 * p ^ 2 / 8)) * g +
        cubeChainE (c1 / 3 + 401 / 50000 * (p ^ 2 / 4))
          (c32 / 3 + 401 / 50000 * (3 * p ^ 2 / 8)) * √g ≤
      (5 / (64 * π) - 1 / (6 * π ^ 2)) * g ^ 2) :
    cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hle : ∀ t, 0 < t → t ≤ g → √t ≤ U := fun t _ htg => (sqrt_le_sqrt htg).trans hgU
  have hk1 : 0 ≤ c1 / 3 + 401 / 50000 * (p ^ 2 / 4) := by positivity
  have hk32 : 0 ≤ c32 / 3 + 401 / 50000 * (3 * p ^ 2 / 8) := by positivity
  have h := cubeLevelSum_le_sub_of_laws (c1 := c1 / 3 + 401 / 50000 * (p ^ 2 / 4))
    (c32 := c32 / 3 + 401 / 50000 * (3 * p ^ 2 / 8))
    (c32l := 2 * c32 / 3 + 401 / 50000 * (3 * p ^ 2 / 8))
    (c2 := c2 / 3 + 401 / 50000 * (p ^ 2 / 2)) hg hk1 hk32
    (fun t ht htg => sum_wellDepth_le_of_rise ht (hle t ht htg) hc1 hp hq1)
    (fun t ht htg => (sum_rpow_wellDepth_mem_of_rise ht (hle t ht htg) hc32 hp hq32).2)
    (sum_rpow_wellDepth_mem_of_rise hg hgU hc32 hp hq32).1
    (sum_sq_wellDepth_le_of_rise hg hgU hc2 hp hq2)
  have hpow : g ^ ((5 : ℝ) / 2) = g ^ 2 * √g := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add hg]
    norm_num
  rw [hpow]
  linarith

theorem cubeLevelSum_le_of_mem_Icc_4189 {g : ℝ} (hg1 : (4189 / 1000 : ℝ) ^ 2 ≤ g)
    (hg2 : g ≤ (1142 / 125 : ℝ) ^ 2) : cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hg : 0 < g := lt_of_lt_of_le (by norm_num) hg1
  have hx1 : (4189 / 1000 : ℝ) ≤ √g := by
    have h := sqrt_le_sqrt hg1
    rwa [sqrt_sq (by norm_num)] at h
  have hgU : √g ≤ 1142 / 125 := by
    have h := sqrt_le_sqrt hg2
    rwa [sqrt_sq (by norm_num)] at h
  refine cubeLevelSum_le_of_rise_arcs (c1 := 1893 / 4000) (c32 := 45253 / 100000)
    (c2 := 47761 / 100000) hg hgU (by norm_num) (by norm_num) (by norm_num) pi_lt_d4_div.le
    ?_ ?_ ?_ ?_
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 121653 / 250000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 371183 / 500000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 82967 / 100000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 6)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 5)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 5) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 6) (pow_nonneg h1q 0))]
  · have h := quartic_le_of_taylor cubeChainA_ge
      ((cubeChainC_le (c1 := 1893 / 4000 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 4))
        (c32 := 45253 / 100000 / 3 + 401 / 50000 * (3 * (31416 / 10000) ^ 2 / 8))
        (c2 := 47761 / 100000 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 2))
        (by norm_num) (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (26670893 / 1000000000 : ℝ)))
      ((cubeChainD_le (c1 := 1893 / 4000 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 4))
        (c32 := 2 * (45253 / 100000) / 3 + 401 / 50000 * (3 * (31416 / 10000) ^ 2 / 8))
        (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (20095157 / 1000000000 : ℝ)))
      ((cubeChainE_le (c1 := 1893 / 4000 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 4))
        (c32 := 45253 / 100000 / 3 + 401 / 50000 * (3 * (31416 / 10000) ^ 2 / 8))
        (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (34367229 / 1000000000 : ℝ)))
      (by norm_num) hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [sq_sqrt hg.le] at h

theorem cubeLevelSum_le_of_mem_Icc_3536 {g : ℝ} (hg1 : (442 / 125 : ℝ) ^ 2 ≤ g)
    (hg2 : g ≤ (4189 / 1000 : ℝ) ^ 2) : cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hg : 0 < g := lt_of_lt_of_le (by norm_num) hg1
  have hx1 : (442 / 125 : ℝ) ≤ √g := by
    have h := sqrt_le_sqrt hg1
    rwa [sqrt_sq (by norm_num)] at h
  have hgU : √g ≤ 4189 / 1000 := by
    have h := sqrt_le_sqrt hg2
    rwa [sqrt_sq (by norm_num)] at h
  refine cubeLevelSum_le_of_rise_arcs (c1 := 281 / 800) (c32 := 35741 / 100000)
    (c2 := 19173 / 50000) hg hgU (by norm_num) (by norm_num) (by norm_num) pi_lt_d4_div.le
    ?_ ?_ ?_ ?_
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 56117 / 100000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 47629 / 62500)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 838233 / 1000000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 6)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 5)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 5) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 6) (pow_nonneg h1q 0))]
  · have h := quartic_le_of_taylor cubeChainA_ge
      ((cubeChainC_le (c1 := 281 / 800 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 4))
        (c32 := 35741 / 100000 / 3 + 401 / 50000 * (3 * (31416 / 10000) ^ 2 / 8))
        (c2 := 19173 / 50000 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 2))
        (by norm_num) (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (21836769 / 1000000000 : ℝ)))
      ((cubeChainD_le (c1 := 281 / 800 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 4))
        (c32 := 2 * (35741 / 100000) / 3 + 401 / 50000 * (3 * (31416 / 10000) ^ 2 / 8))
        (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (7846273 / 500000000 : ℝ)))
      ((cubeChainE_le (c1 := 281 / 800 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 4))
        (c32 := 35741 / 100000 / 3 + 401 / 50000 * (3 * (31416 / 10000) ^ 2 / 8))
        (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (24182653 / 1000000000 : ℝ)))
      (by norm_num) hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [sq_sqrt hg.le] at h

theorem cubeLevelSum_le_of_mem_Icc_3379 {g : ℝ} (hg1 : (3379 / 1000 : ℝ) ^ 2 ≤ g)
    (hg2 : g ≤ (442 / 125 : ℝ) ^ 2) : cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  have hg : 0 < g := lt_of_lt_of_le (by norm_num) hg1
  have hx1 : (3379 / 1000 : ℝ) ≤ √g := by
    have h := sqrt_le_sqrt hg1
    rwa [sqrt_sq (by norm_num)] at h
  have hgU : √g ≤ 442 / 125 := by
    have h := sqrt_le_sqrt hg2
    rwa [sqrt_sq (by norm_num)] at h
  refine cubeLevelSum_le_of_rise_arcs (c1 := 16197 / 50000) (c32 := 33371 / 100000)
    (c2 := 1797 / 5000) hg hgU (by norm_num) (by norm_num) (by norm_num) pi_lt_d4_div.le
    ?_ ?_ ?_ ?_
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 143911 / 250000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 766523 / 1000000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 0))]
  · intro q hq h1
    have h1q : 0 ≤ 1 - q := by linarith
    have hd := sq_nonneg (q - 168057 / 200000)
    linarith [mul_nonneg hd (mul_nonneg (pow_nonneg hq 0) (pow_nonneg h1q 6)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 1) (pow_nonneg h1q 5)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 2) (pow_nonneg h1q 4)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 3) (pow_nonneg h1q 3)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 4) (pow_nonneg h1q 2)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 5) (pow_nonneg h1q 1)),
      mul_nonneg hd (mul_nonneg (pow_nonneg hq 6) (pow_nonneg h1q 0))]
  · have h := quartic_le_of_taylor cubeChainA_ge
      ((cubeChainC_le (c1 := 16197 / 50000 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 4))
        (c32 := 33371 / 100000 / 3 + 401 / 50000 * (3 * (31416 / 10000) ^ 2 / 8))
        (c2 := 1797 / 5000 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 2))
        (by norm_num) (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (20678921 / 1000000000 : ℝ)))
      ((cubeChainD_le (c1 := 16197 / 50000 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 4))
        (c32 := 2 * (33371 / 100000) / 3 + 401 / 50000 * (3 * (31416 / 10000) ^ 2 / 8))
        (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (3670317 / 250000000 : ℝ)))
      ((cubeChainE_le (c1 := 16197 / 50000 / 3 + 401 / 50000 * ((31416 / 10000) ^ 2 / 4))
        (c32 := 33371 / 100000 / 3 + 401 / 50000 * (3 * (31416 / 10000) ^ 2 / 8))
        (by norm_num) (by norm_num)).trans
        (by norm_num : _ ≤ (22069287 / 1000000000 : ℝ)))
      (by norm_num) hx1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [sq_sqrt hg.le] at h

/-- The cube bound for `g ≥ (3379/1000)²`: three rise steps below the exact-peak range. -/
theorem cubeLevelSum_le_of_ge_3379 {g : ℝ} (hg : (3379 / 1000 : ℝ) ^ 2 ≤ g) :
    cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * π ^ 2) := by
  rcases le_or_gt g ((442 / 125 : ℝ) ^ 2) with h1 | h1
  · exact cubeLevelSum_le_of_mem_Icc_3379 hg h1
  rcases le_or_gt g ((4189 / 1000 : ℝ) ^ 2) with h2 | h2
  · exact cubeLevelSum_le_of_mem_Icc_3536 h1.le h2
  rcases le_or_gt g ((1142 / 125 : ℝ) ^ 2) with h3 | h3
  · exact cubeLevelSum_le_of_mem_Icc_4189 h2.le h3
  · exact cubeLevelSum_le_of_ge_9136 h3.le

end LiebThirringSum
