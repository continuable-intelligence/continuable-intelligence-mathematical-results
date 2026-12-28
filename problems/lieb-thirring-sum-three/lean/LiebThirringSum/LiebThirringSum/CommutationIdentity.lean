import Mathlib

set_option autoImplicit false

/-!
# The commutation identity of a one-dimensional ground state

Let `F` solve the Riccati equation `F' = V - κ² + F²`; for a solution `ψ` of
`-ψ'' - V ψ = -κ² ψ` with `ψ ≠ 0` this holds for `F = -ψ'/ψ`. The partner potential is
`Ṽ = V - 2 F'`, and the commutation identity reads
`∫ V² - ∫ Ṽ² = 4 (κ² [F] - [F³]/3)` between the ends of an interval, which is `(16/3) κ³`
when `F` runs from `-κ` to `κ`.

* `commutation_integrand`: `V² - Ṽ² = 4 (κ² - F²) F'` pointwise;
* `commutation_interval`: the identity on `[a, b]` with its boundary terms;
* `commutation_identity`: the value `(16/3) κ³` for the ends `F a = -κ`, `F b = κ`;
* `riccati_of_ground_state`: `F = -ψ'/ψ` solves the Riccati equation;
* `commutation_identity_ground_state`: the identity for a positive solution `ψ`;
* `commutation_identity_line`: the identity on the line for `F → ∓κ` at `∓∞`;
* `factorization_interval`: `∫ (u' + F u)² = ∫ (u'² - V u² + κ² u²) + [F u²]`;
* `form_lower_bound_of_riccati`: `∫ u'² - ∫ V u² ≥ -κ² ∫ u²` for `u` vanishing at the ends;
* `partner_riccati`, `partner_factorization_interval`: `-F` solves the Riccati equation of `Ṽ`,
  and `∫ (u' - F u)² = ∫ (u'² - Ṽ u² + κ² u²) - [F u²]`;
* `exists_commutation_class`: the hypotheses of `commutation_identity` hold for the cubic step;
* `sech_riccati`, `sech_partner_eq_zero`, `sech_commutation`: the soliton
  `V = 2κ²/cosh²(κx)`, `F = κ tanh(κx)` lies in the class and has `Ṽ = 0`.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace LiebThirringSum

/-- The pointwise commutation identity: `V² - (V - 2D)² = 4 (κ² - F²) D` for
`D = V - κ² + F²`. -/
theorem commutation_integrand (v f κ : ℝ) :
    v ^ 2 - (v - 2 * (v - κ ^ 2 + f ^ 2)) ^ 2 =
      4 * (κ ^ 2 - f ^ 2) * (v - κ ^ 2 + f ^ 2) := by
  ring

/-- The derivative of a square. -/
theorem hasDerivAt_square {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => f y ^ 2) (2 * f x * f') x :=
  (h.pow 2).congr_deriv (by norm_num)

/-- The derivative of a cube. -/
theorem hasDerivAt_cube {f : ℝ → ℝ} {f' x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun y => f y ^ 3) (3 * f x ^ 2 * f') x :=
  (h.pow 3).congr_deriv (by norm_num)

/-- The antiderivative `4 (κ² F - F³/3)` of `V² - Ṽ²` along a Riccati solution. -/
theorem hasDerivAt_commutation {V F : ℝ → ℝ} {κ x : ℝ}
    (hF : HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x) :
    HasDerivAt (fun y => 4 * (κ ^ 2 * F y - F y ^ 3 / 3))
      (V x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2) x := by
  have h := ((hF.const_mul (κ ^ 2)).sub ((hasDerivAt_cube hF).div_const 3)).const_mul 4
  exact h.congr_deriv (by ring)

/-- The commutation identity on `[a, b]` with its boundary terms. -/
theorem commutation_interval {V F : ℝ → ℝ} {κ a b : ℝ} (hV : ContinuousOn V (uIcc a b))
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x) :
    (∫ x in a..b, V x ^ 2) - ∫ x in a..b, (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2 =
      4 * (κ ^ 2 * (F b - F a) - (F b ^ 3 - F a ^ 3) / 3) := by
  have hFc : ContinuousOn F (uIcc a b) := fun x hx =>
    (hF x hx).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fun x => V x - κ ^ 2 + F x ^ 2) (uIcc a b) :=
    (hV.sub continuousOn_const).add (hFc.pow 2)
  have h1 : IntervalIntegrable (fun x => V x ^ 2) volume a b := (hV.pow 2).intervalIntegrable
  have h2 : IntervalIntegrable (fun x => (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2) volume a b :=
    ((hV.sub (continuousOn_const.mul hD)).pow 2).intervalIntegrable
  have e1 : ∫ x in a..b, (V x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2) =
      (∫ x in a..b, V x ^ 2) - ∫ x in a..b, (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2 :=
    intervalIntegral.integral_sub h1 h2
  have e2 : ∫ x in a..b, (V x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2) =
      4 * (κ ^ 2 * F b - F b ^ 3 / 3) - 4 * (κ ^ 2 * F a - F a ^ 3 / 3) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hasDerivAt_commutation (hF x hx))
      (h1.sub h2)
  rw [← e1, e2]
  ring

/-- The commutation identity: `∫ V² - ∫ Ṽ² = (16/3) κ³` when `F` runs from `-κ` to `κ`. -/
theorem commutation_identity {V F : ℝ → ℝ} {κ a b : ℝ} (hV : ContinuousOn V (uIcc a b))
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x) (ha : F a = -κ)
    (hb : F b = κ) :
    (∫ x in a..b, V x ^ 2) - ∫ x in a..b, (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2 =
      16 / 3 * κ ^ 3 := by
  rw [commutation_interval hV hF, ha, hb]
  ring

/-- For `ψ'' = (κ² - V) ψ` and `ψ x ≠ 0`, the function `F = -ψ'/ψ` has
`F' = V - κ² + F²` at `x`. -/
theorem riccati_of_ground_state {V ψ dψ : ℝ → ℝ} {κ x : ℝ} (hψ : ψ x ≠ 0)
    (h1 : HasDerivAt ψ (dψ x) x) (h2 : HasDerivAt dψ ((κ ^ 2 - V x) * ψ x) x) :
    HasDerivAt (fun y => -(dψ y / ψ y)) (V x - κ ^ 2 + (-(dψ x / ψ x)) ^ 2) x := by
  have hinv : ψ x ^ 2 / ψ x ^ 2 = 1 := div_self (pow_ne_zero 2 hψ)
  exact (h2.div h1 hψ).neg.congr_deriv (by linear_combination (V x - κ ^ 2) * hinv)

/-- The commutation identity for a positive solution `ψ` of `-ψ'' - V ψ = -κ² ψ` with
`ψ'/ψ = κ` at `a` and `ψ'/ψ = -κ` at `b`. -/
theorem commutation_identity_ground_state {V ψ dψ : ℝ → ℝ} {κ a b : ℝ}
    (hV : ContinuousOn V (uIcc a b)) (hψ : ∀ x ∈ uIcc a b, 0 < ψ x)
    (h1 : ∀ x ∈ uIcc a b, HasDerivAt ψ (dψ x) x)
    (h2 : ∀ x ∈ uIcc a b, HasDerivAt dψ ((κ ^ 2 - V x) * ψ x) x)
    (ha : dψ a / ψ a = κ) (hb : dψ b / ψ b = -κ) :
    (∫ x in a..b, V x ^ 2) -
        ∫ x in a..b, (V x - 2 * (V x - κ ^ 2 + (-(dψ x / ψ x)) ^ 2)) ^ 2 =
      16 / 3 * κ ^ 3 :=
  commutation_identity (F := fun y => -(dψ y / ψ y)) hV
    (fun x hx => riccati_of_ground_state (hψ x hx).ne' (h1 x hx) (h2 x hx))
    (by simp only [ha]) (by simp only [hb, neg_neg])

/-- The commutation identity on the line: `F → -κ` at `-∞` and `F → κ` at `+∞`. -/
theorem commutation_identity_line {V F : ℝ → ℝ} {κ : ℝ}
    (hF : ∀ x, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (hV2 : Integrable (fun x => V x ^ 2))
    (hW2 : Integrable (fun x => (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2))
    (hbot : Tendsto F atBot (𝓝 (-κ))) (htop : Tendsto F atTop (𝓝 κ)) :
    (∫ x, V x ^ 2) - ∫ x, (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2 = 16 / 3 * κ ^ 3 := by
  have hGb : Tendsto (fun y => 4 * (κ ^ 2 * F y - F y ^ 3 / 3)) atBot
      (𝓝 (4 * (κ ^ 2 * (-κ) - (-κ) ^ 3 / 3))) :=
    ((hbot.const_mul (κ ^ 2)).sub ((hbot.pow 3).div_const 3)).const_mul 4
  have hGt : Tendsto (fun y => 4 * (κ ^ 2 * F y - F y ^ 3 / 3)) atTop
      (𝓝 (4 * (κ ^ 2 * κ - κ ^ 3 / 3))) :=
    ((htop.const_mul (κ ^ 2)).sub ((htop.pow 3).div_const 3)).const_mul 4
  have e1 : ∫ x, (V x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2) =
      (∫ x, V x ^ 2) - ∫ x, (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2 :=
    integral_sub hV2 hW2
  have e2 : ∫ x, (V x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) ^ 2) =
      4 * (κ ^ 2 * κ - κ ^ 3 / 3) - 4 * (κ ^ 2 * (-κ) - (-κ) ^ 3 / 3) :=
    integral_of_hasDerivAt_of_tendsto (fun x => hasDerivAt_commutation (hF x)) (hV2.sub hW2)
      hGb hGt
  rw [← e1, e2]
  ring

/-- The factorization `A* A = -d² - V + κ²` with `A = d/dx + F` on `[a, b]`:
`∫ (u' + F u)² = ∫ (u'² - V u² + κ² u²) + F b u(b)² - F a u(a)²`. -/
theorem factorization_interval {V F u du : ℝ → ℝ} {κ a b : ℝ}
    (hV : ContinuousOn V (uIcc a b)) (hdu : ContinuousOn du (uIcc a b))
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (hu : ∀ x ∈ uIcc a b, HasDerivAt u (du x) x) :
    ∫ x in a..b, (du x + F x * u x) ^ 2 =
      (∫ x in a..b, (du x ^ 2 - V x * u x ^ 2 + κ ^ 2 * u x ^ 2)) +
        (F b * u b ^ 2 - F a * u a ^ 2) := by
  have hFc : ContinuousOn F (uIcc a b) := fun x hx =>
    (hF x hx).continuousAt.continuousWithinAt
  have huc : ContinuousOn u (uIcc a b) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  have hA : IntervalIntegrable (fun x => du x ^ 2 - V x * u x ^ 2 + κ ^ 2 * u x ^ 2)
      volume a b :=
    (((hdu.pow 2).sub (hV.mul (huc.pow 2))).add
      (continuousOn_const.mul (huc.pow 2))).intervalIntegrable
  have hB : IntervalIntegrable
      (fun x => (V x - κ ^ 2 + F x ^ 2) * u x ^ 2 + F x * (2 * u x * du x)) volume a b :=
    ((((hV.sub continuousOn_const).add (hFc.pow 2)).mul (huc.pow 2)).add
      (hFc.mul ((continuousOn_const.mul huc).mul hdu))).intervalIntegrable
  have hD : ∀ x ∈ uIcc a b, HasDerivAt (fun y => F y * u y ^ 2)
      ((V x - κ ^ 2 + F x ^ 2) * u x ^ 2 + F x * (2 * u x * du x)) x := fun x hx =>
    (hF x hx).mul (hasDerivAt_square (hu x hx))
  have e1 : ∫ x in a..b, (du x + F x * u x) ^ 2 = ∫ x in a..b,
      ((du x ^ 2 - V x * u x ^ 2 + κ ^ 2 * u x ^ 2) +
        ((V x - κ ^ 2 + F x ^ 2) * u x ^ 2 + F x * (2 * u x * du x))) :=
    intervalIntegral.integral_congr (fun x _ => by ring)
  rw [e1, intervalIntegral.integral_add hA hB,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hD hB]

/-- A Riccati solution on `[a, b]` bounds the form below: for `u` vanishing at the ends,
`∫ u'² - ∫ V u² ≥ -κ² ∫ u²`. -/
theorem form_lower_bound_of_riccati {V F u du : ℝ → ℝ} {κ a b : ℝ} (hab : a ≤ b)
    (hV : ContinuousOn V (uIcc a b)) (hdu : ContinuousOn du (uIcc a b))
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (hu : ∀ x ∈ uIcc a b, HasDerivAt u (du x) x) (hua : u a = 0) (hub : u b = 0) :
    -κ ^ 2 * ∫ x in a..b, u x ^ 2 ≤ ∫ x in a..b, (du x ^ 2 - V x * u x ^ 2) := by
  have huc : ContinuousOn u (uIcc a b) := fun x hx =>
    (hu x hx).continuousAt.continuousWithinAt
  have h := factorization_interval hV hdu hF hu
  have hz : F b * u b ^ 2 - F a * u a ^ 2 = 0 := by rw [hua, hub]; ring
  have h0 : 0 ≤ ∫ x in a..b, (du x + F x * u x) ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun x _ => sq_nonneg _)
  have i1 : IntervalIntegrable (fun x => du x ^ 2 - V x * u x ^ 2) volume a b :=
    ((hdu.pow 2).sub (hV.mul (huc.pow 2))).intervalIntegrable
  have i2 : IntervalIntegrable (fun x => κ ^ 2 * u x ^ 2) volume a b :=
    (continuousOn_const.mul (huc.pow 2)).intervalIntegrable
  have e : ∫ x in a..b, (du x ^ 2 - V x * u x ^ 2 + κ ^ 2 * u x ^ 2) =
      (∫ x in a..b, (du x ^ 2 - V x * u x ^ 2)) + κ ^ 2 * ∫ x in a..b, u x ^ 2 := by
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul]
  linarith

/-- The partner pair: if `F' = V - κ² + F²`, then `-F` solves the Riccati equation of the
partner potential `Ṽ = V - 2 F'` with the same `κ`. -/
theorem partner_riccati {V F : ℝ → ℝ} {κ x : ℝ} (hF : HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x) :
    HasDerivAt (fun y => -F y)
      ((V x - 2 * (V x - κ ^ 2 + F x ^ 2)) - κ ^ 2 + (-F x) ^ 2) x :=
  hF.neg.congr_deriv (by ring)

/-- The partner factorization `A A* = -d² - Ṽ + κ²` with `A* = -d/dx + F` on `[a, b]`:
`∫ (u' - F u)² = ∫ (u'² - Ṽ u² + κ² u²) - (F b u(b)² - F a u(a)²)`. -/
theorem partner_factorization_interval {V F u du : ℝ → ℝ} {κ a b : ℝ}
    (hV : ContinuousOn V (uIcc a b)) (hdu : ContinuousOn du (uIcc a b))
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x)
    (hu : ∀ x ∈ uIcc a b, HasDerivAt u (du x) x) :
    ∫ x in a..b, (du x - F x * u x) ^ 2 =
      (∫ x in a..b,
          (du x ^ 2 - (V x - 2 * (V x - κ ^ 2 + F x ^ 2)) * u x ^ 2 + κ ^ 2 * u x ^ 2)) -
        (F b * u b ^ 2 - F a * u a ^ 2) := by
  have hFc : ContinuousOn F (uIcc a b) := fun x hx =>
    (hF x hx).continuousAt.continuousWithinAt
  have hVt : ContinuousOn (fun x => V x - 2 * (V x - κ ^ 2 + F x ^ 2)) (uIcc a b) :=
    hV.sub (continuousOn_const.mul ((hV.sub continuousOn_const).add (hFc.pow 2)))
  have h := factorization_interval (F := fun y => -F y) hVt hdu
    (fun x hx => partner_riccati (hF x hx)) hu
  beta_reduce at h
  have e : ∫ x in a..b, (du x - F x * u x) ^ 2 = ∫ x in a..b, (du x + -F x * u x) ^ 2 :=
    intervalIntegral.integral_congr (fun x _ => by ring)
  rw [e, h]
  ring

/-- The class of `commutation_identity` is not empty: the cubic step
`F x = κ (3 (x/R) - (x/R)³)/2` with `V := F' + κ² - F²`. -/
theorem exists_commutation_class (κ R : ℝ) (hR : R ≠ 0) :
    ∃ V F : ℝ → ℝ, Continuous V ∧ (∀ x, HasDerivAt F (V x - κ ^ 2 + F x ^ 2) x) ∧
      F (-R) = -κ ∧ F R = κ := by
  refine ⟨fun y => κ * (3 * (1 / R) - 3 * (y / R) ^ 2 * (1 / R)) / 2 + κ ^ 2 -
      (κ * (3 * (y / R) - (y / R) ^ 3) / 2) ^ 2,
    fun y => κ * (3 * (y / R) - (y / R) ^ 3) / 2, by fun_prop, fun x => ?_, ?_, ?_⟩
  · have hl : HasDerivAt (fun y : ℝ => y / R) (1 / R) x := (hasDerivAt_id' x).div_const R
    have h := (((hl.const_mul 3).sub (hasDerivAt_cube hl)).const_mul κ).div_const 2
    exact h.congr_deriv (by ring)
  · simp only [neg_div, div_self hR]
    ring
  · simp only [div_self hR]
    ring

/-- A rational identity behind the soliton: with `s² = c² - 1`, the Riccati value of
`κ s/c` at `V = 2κ²/c²` is the derivative `κ (c κ c - s s κ)/c²`. -/
theorem sech_value {κ c s : ℝ} (hc : c ≠ 0) (e : s ^ 2 = c ^ 2 - 1) :
    2 * κ ^ 2 / c ^ 2 - κ ^ 2 + (κ * (s / c)) ^ 2 =
      κ * ((c * κ * c - s * (s * κ)) / c ^ 2) := by
  have hinv : c ^ 2 / c ^ 2 = 1 := div_self (pow_ne_zero 2 hc)
  linear_combination (2 * κ ^ 2 / c ^ 2) * e + κ ^ 2 * hinv

/-- The soliton lies in the Riccati class: `F = κ sinh(κx)/cosh(κx)` and
`V = 2κ²/cosh²(κx)` satisfy `F' = V - κ² + F²`. -/
theorem sech_riccati (κ x : ℝ) :
    HasDerivAt (fun y => κ * (Real.sinh (κ * y) / Real.cosh (κ * y)))
      (2 * κ ^ 2 / Real.cosh (κ * x) ^ 2 - κ ^ 2 +
        (κ * (Real.sinh (κ * x) / Real.cosh (κ * x))) ^ 2) x := by
  have hl : HasDerivAt (fun y : ℝ => κ * y) κ x := by
    simpa using (hasDerivAt_id' x).const_mul κ
  have hc : Real.cosh (κ * x) ≠ 0 := (Real.cosh_pos _).ne'
  have e : Real.sinh (κ * x) ^ 2 = Real.cosh (κ * x) ^ 2 - 1 := by rw [Real.cosh_sq]; ring
  exact (((hl.sinh).div (hl.cosh) hc).const_mul κ).congr_deriv (sech_value hc e).symm

/-- The partner potential of the soliton vanishes: `Ṽ = V - 2 (V - κ² + F²) = 0`. -/
theorem sech_partner_eq_zero (κ x : ℝ) :
    2 * κ ^ 2 / Real.cosh (κ * x) ^ 2 -
        2 * (2 * κ ^ 2 / Real.cosh (κ * x) ^ 2 - κ ^ 2 +
          (κ * (Real.sinh (κ * x) / Real.cosh (κ * x))) ^ 2) = 0 := by
  have hc : Real.cosh (κ * x) ≠ 0 := (Real.cosh_pos _).ne'
  have e : Real.sinh (κ * x) ^ 2 = Real.cosh (κ * x) ^ 2 - 1 := by rw [Real.cosh_sq]; ring
  have hinv : Real.cosh (κ * x) ^ 2 / Real.cosh (κ * x) ^ 2 = 1 := div_self (pow_ne_zero 2 hc)
  linear_combination (-2 * κ ^ 2 / Real.cosh (κ * x) ^ 2) * e - 2 * κ ^ 2 * hinv

/-- The commutation identity read on the soliton: since `Ṽ = 0`,
`∫_a^b (2κ²/cosh²(κx))² = 4 (κ² [F] - [F³]/3)` with `F = κ tanh(κx)`. -/
theorem sech_commutation (κ a b : ℝ) :
    ∫ x in a..b, (2 * κ ^ 2 / Real.cosh (κ * x) ^ 2) ^ 2 =
      4 * (κ ^ 2 * (κ * (Real.sinh (κ * b) / Real.cosh (κ * b)) -
          κ * (Real.sinh (κ * a) / Real.cosh (κ * a))) -
        ((κ * (Real.sinh (κ * b) / Real.cosh (κ * b))) ^ 3 -
          (κ * (Real.sinh (κ * a) / Real.cosh (κ * a))) ^ 3) / 3) := by
  have hV : ContinuousOn (fun x : ℝ => 2 * κ ^ 2 / Real.cosh (κ * x) ^ 2) (uIcc a b) := by
    apply Continuous.continuousOn
    exact continuous_const.div
      ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).pow 2)
      (fun x => pow_ne_zero _ (Real.cosh_pos _).ne')
  have h := commutation_interval (V := fun x : ℝ => 2 * κ ^ 2 / Real.cosh (κ * x) ^ 2)
    (F := fun y : ℝ => κ * (Real.sinh (κ * y) / Real.cosh (κ * y))) hV
    (fun x _ => sech_riccati κ x)
  have h0 : ∀ x : ℝ, (2 * κ ^ 2 / Real.cosh (κ * x) ^ 2 -
      2 * (2 * κ ^ 2 / Real.cosh (κ * x) ^ 2 - κ ^ 2 +
        (κ * (Real.sinh (κ * x) / Real.cosh (κ * x))) ^ 2)) ^ 2 = 0 := fun x => by
    rw [sech_partner_eq_zero]
    ring
  simp only [h0, intervalIntegral.integral_zero, sub_zero] at h
  exact h

end LiebThirringSum
