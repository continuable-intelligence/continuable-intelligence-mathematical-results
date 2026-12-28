import LiebThirringSum.TurnCeilingMoment

/-!
# The turn floor of the one-band problem and the moment problem

On the band class the window value obeys `A ≤ a + w`, so `r'' ≤ 4 r (a + w - β r^{2/3})`.
On a rising piece that starts with `r' = 0` the first integral gives
`r'² ≤ 8 Ψ_{a+w}(r(c), r)` (`sq_le_eight_turnPotential`,
`sq_le_eight_turnPotential_of_window`), so the dwell density is at least `2 / √(8 Ψ_{a+w})`,
singular at the bottom. When the bottom value
`4 (a + w) ρ² - 3 β ρ^{8/3}` is at least `w²/π²` this floor lies above the dwell floor
(`eight_turnPotential_le_bandSpeed`, `dwellFloor_of_turnFloor`).

In `s = r^{1/3}` and `y = s₀²`, `8 Ψ_{a'}(s₀³, s³) = (s² - y) Π(s²)` with the cubic
`Π(x) = 4a'(x² + x y + y²) - 3β (x + y)(x² + y²)` (`eight_turnPotential_eq_mul`); for
`a' ≤ 3 β y` it lies above its chord on `[y, ∞)` (`turnFloorPoly_ge_of_ends`), so two end
checks give the floor on a block (`four_le_turnFloor_of_ends`); the ceiling of one excursion
follows from one end check (`turnCeiling_of_end`).

A measure `m₂ δ_{r₂}` plus the image of `6 H(t) (s₀ + t²)² dt` on `[0, T]` under
`t ↦ r = (s₀ + t²)³`, whose density in `r` is `H(t)/t` since `dr/dt = 6 t (s₀ + t²)²`, with `H`
constant on two blocks, meets the dwell floor, the turn floor, the ceiling of one excursion on the
zone, its only atom a rest point of the band admissible set on the zone edge, moments
`∫ r = ∫ r² = 1`, the turning sign, the gap, the width bound, `Φ < 1`, the Bloch bound and
`K₃^cl P² X³ > π²`, and has `K₃^cl X³ > 9` (`exists_turnFloor_measure_nine_lt`).
-/

open Real Set

namespace LiebThirringSum

/-- `(s³)^{8/3} = s⁸` for `s ≥ 0`. -/
theorem cube_rpow_eight_thirds {s : ℝ} (hs : 0 ≤ s) : (s ^ 3) ^ (8 / 3 : ℝ) = s ^ 8 := by
  rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs]
  norm_num

/-- `(s³)^{2/3} = s²` for `s ≥ 0`. -/
theorem cube_rpow_two_thirds {s : ℝ} (hs : 0 ≤ s) : (s ^ 3) ^ (2 / 3 : ℝ) = s ^ 2 := by
  rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hs]
  norm_num

/-- The turn floor on a rising piece: if `r > 0`, `r'' ≤ 4 r (a - β r^{2/3})` and `r' ≥ 0` on
`[c, d]` and `r'(c) = 0`, then `r'(x)² ≤ 8 Ψ(r(c), r(x))` on `[c, d]`. -/
theorem sq_le_eight_turnPotential {r r' r'' : ℝ → ℝ} {β a c d : ℝ} (hcd : c ≤ d)
    (hpos : ∀ y ∈ Icc c d, 0 < r y)
    (hr : ∀ y ∈ Icc c d, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc c d, HasDerivAt r' (r'' y) y)
    (hconc : ∀ y ∈ Icc c d, r'' y ≤ 4 * (r y * (a - β * r y ^ (2 / 3 : ℝ))))
    (hrise : ∀ y ∈ Icc c d, 0 ≤ r' y) (h0 : r' c = 0) {x : ℝ} (hx : x ∈ Icc c d) :
    r' x ^ 2 ≤ 8 * turnPotential β a (r c) (r x) := by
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
  have hanti : AntitoneOn F (Icc c d) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc c d) ?_ ?_ ?_
    · exact fun y hy ↦ (hFd y hy).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun y hy ↦ (hFd y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have hy' := Ioo_subset_Icc_self hy
      rw [(hFd y hy').deriv]
      have e1 := hconc y hy'
      have e2 := hrise y hy'
      nlinarith
  have hle := hanti (left_mem_Icc.2 hcd) hx hx.1
  simp only [hF, h0] at hle
  unfold turnPotential
  linarith

/-- The turn floor of a member: `r'' = 4 r (A - β r^{2/3})` with `A ≤ a + w` gives
`r'(x)² ≤ 8 Ψ_{a+w}(r(c), r(x))` on a rising piece that starts with `r'(c) = 0`. -/
theorem sq_le_eight_turnPotential_of_window {r r' r'' A : ℝ → ℝ} {β a w c d : ℝ} (hcd : c ≤ d)
    (hpos : ∀ y ∈ Icc c d, 0 < r y)
    (hr : ∀ y ∈ Icc c d, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc c d, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc c d, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (hAw : ∀ y ∈ Icc c d, A y ≤ a + w)
    (hrise : ∀ y ∈ Icc c d, 0 ≤ r' y) (h0 : r' c = 0) {x : ℝ} (hx : x ∈ Icc c d) :
    r' x ^ 2 ≤ 8 * turnPotential β (a + w) (r c) (r x) := by
  refine sq_le_eight_turnPotential hcd hpos hr hr' (fun y hy ↦ ?_) hrise h0 hx
  rw [hA y hy]
  have e1 := hpos y hy
  have e2 := hAw y hy
  nlinarith

/-- The cubic `Π(x) = 4a'(x² + x y + y²) - 3β (x + y)(x² + y²)` of the turn floor. -/
def turnFloorPoly (β a' y x : ℝ) : ℝ :=
  4 * a' * (x ^ 2 + x * y + y ^ 2) - 3 * β * (x + y) * (x ^ 2 + y ^ 2)

/-- `8 Ψ_{a'}(s₀³, s³) = (s² - s₀²) Π(s²)` with `y = s₀²`. -/
theorem eight_turnPotential_eq_mul {β a' s₀ s : ℝ} (hs₀ : 0 ≤ s₀) (hs : 0 ≤ s) :
    8 * turnPotential β a' (s₀ ^ 3) (s ^ 3) =
      (s ^ 2 - s₀ ^ 2) * turnFloorPoly β a' (s₀ ^ 2) (s ^ 2) := by
  unfold turnPotential turnFloorPoly
  rw [cube_rpow_eight_thirds hs₀, cube_rpow_eight_thirds hs]
  ring

/-- On `[y, ∞)` with `a' ≤ 3 β y` the cubic `Π` lies above its chord, so on `[xa, xb]` it is at
least every common lower bound of its two end values. -/
theorem turnFloorPoly_ge_of_ends {β a' y xa xb x m : ℝ} (hβ : 0 ≤ β) (hya : y ≤ xa)
    (hax : xa ≤ x) (hxb : x ≤ xb) (hc : a' ≤ 3 * β * y)
    (ha : m ≤ turnFloorPoly β a' y xa) (hb : m ≤ turnFloorPoly β a' y xb) :
    m ≤ turnFloorPoly β a' y x := by
  have key : (xb - xa) * turnFloorPoly β a' y x - ((xb - x) * turnFloorPoly β a' y xa +
      (x - xa) * turnFloorPoly β a' y xb) =
      (xb - xa) * (x - xa) * (xb - x) * (3 * β * (x + xa + xb + y) - 4 * a') := by
    unfold turnFloorPoly
    ring
  have hf : 0 ≤ 3 * β * (x + xa + xb + y) - 4 * a' := by
    nlinarith [mul_nonneg hβ (by linarith : (0 : ℝ) ≤ x + xa + xb - 3 * y)]
  have h1 : (0 : ℝ) ≤ xb - xa := by linarith
  have h2 : (0 : ℝ) ≤ x - xa := by linarith
  have h3 : (0 : ℝ) ≤ xb - x := by linarith
  have hp : 0 ≤ (xb - xa) * (x - xa) * (xb - x) * (3 * β * (x + xa + xb + y) - 4 * a') :=
    mul_nonneg (mul_nonneg (mul_nonneg h1 h2) h3) hf
  rcases eq_or_lt_of_le (hax.trans hxb) with h | h
  · have hx : x = xa := le_antisymm (h ▸ hxb) hax
    rw [hx]
    exact ha
  · have g1 := mul_le_mul_of_nonneg_left ha h3
    have g2 := mul_le_mul_of_nonneg_left hb h2
    have h4 : (xb - xa) * m ≤ (xb - xa) * turnFloorPoly β a' y x := by nlinarith
    exact le_of_mul_le_mul_left h4 (by linarith)

/-- `2 ≤ d √b` from `d ≥ 0` and `4 ≤ d² b`. -/
theorem two_le_mul_sqrt {d b : ℝ} (hd : 0 ≤ d) (h : 4 ≤ d ^ 2 * b) : 2 ≤ d * Real.sqrt b := by
  have hb : 0 ≤ b := by nlinarith [sq_nonneg d]
  have e : d * Real.sqrt b = Real.sqrt (d ^ 2 * b) := by
    rw [Real.sqrt_mul (sq_nonneg d), Real.sqrt_sq hd]
  rw [e]
  calc (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (d ^ 2 * b) := Real.sqrt_le_sqrt h

/-- The turn floor on one block: the density `H/t` in `r = (s₀ + t²)³` meets
`(H/t)² 8 Ψ_{a'}(s₀³, r) ≥ 4` for `s_l ≤ s₀ + t² ≤ s_r` from the two end checks with the left
factor `s_l + s₀`. -/
theorem four_le_turnFloor_of_ends {β a' s₀ H sl sr t : ℝ} (hβ : 0 ≤ β) (hs₀ : 0 < s₀)
    (hsl : s₀ ≤ sl) (ht : 0 < t) (hl : sl ≤ s₀ + t ^ 2) (hr : s₀ + t ^ 2 ≤ sr)
    (hc : a' ≤ 3 * β * s₀ ^ 2)
    (el : 4 ≤ H ^ 2 * (sl + s₀) * turnFloorPoly β a' (s₀ ^ 2) (sl ^ 2))
    (er : 4 ≤ H ^ 2 * (sl + s₀) * turnFloorPoly β a' (s₀ ^ 2) (sr ^ 2)) :
    4 ≤ (H / t) ^ 2 * (8 * turnPotential β a' (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3)) := by
  have hs0 : 0 < s₀ + t ^ 2 := by positivity
  rw [eight_turnPotential_eq_mul hs₀.le hs0.le]
  have hHl : 0 ≤ H ^ 2 * (sl + s₀) := mul_nonneg (sq_nonneg H) (by linarith)
  have q1 : s₀ ^ 2 ≤ sl ^ 2 := by nlinarith
  have q2 : sl ^ 2 ≤ (s₀ + t ^ 2) ^ 2 := by nlinarith
  have q3 : (s₀ + t ^ 2) ^ 2 ≤ sr ^ 2 := by nlinarith
  set m := min (turnFloorPoly β a' (s₀ ^ 2) (sl ^ 2)) (turnFloorPoly β a' (s₀ ^ 2) (sr ^ 2))
    with hm
  have hPi : m ≤ turnFloorPoly β a' (s₀ ^ 2) ((s₀ + t ^ 2) ^ 2) :=
    turnFloorPoly_ge_of_ends hβ q1 q2 q3 hc (min_le_left _ _) (min_le_right _ _)
  have hm4 : 4 ≤ H ^ 2 * (sl + s₀) * m := by
    rcases min_cases (turnFloorPoly β a' (s₀ ^ 2) (sl ^ 2))
      (turnFloorPoly β a' (s₀ ^ 2) (sr ^ 2)) with h | h
    · rw [hm, h.1]
      exact el
    · rw [hm, h.1]
      exact er
  have hm0 : 0 < m := by nlinarith
  have e : (H / t) ^ 2 * (((s₀ + t ^ 2) ^ 2 - s₀ ^ 2) *
      turnFloorPoly β a' (s₀ ^ 2) ((s₀ + t ^ 2) ^ 2)) =
      H ^ 2 * ((s₀ + t ^ 2) + s₀) * turnFloorPoly β a' (s₀ ^ 2) ((s₀ + t ^ 2) ^ 2) := by
    have ht' : t ≠ 0 := ht.ne'
    field_simp
    ring
  rw [e]
  calc (4 : ℝ) ≤ H ^ 2 * (sl + s₀) * m := hm4
    _ ≤ H ^ 2 * (sl + s₀) * turnFloorPoly β a' (s₀ ^ 2) ((s₀ + t ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left hPi hHl
    _ ≤ H ^ 2 * ((s₀ + t ^ 2) + s₀) * turnFloorPoly β a' (s₀ ^ 2) ((s₀ + t ^ 2) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (hm0.le.trans hPi)
        exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg H)

/-- With the bottom value `4 (a + w) s₀⁶ - 3 β s₀⁸ ≥ w²/π²` the turn floor lies above the dwell
floor: `8 Ψ_{a+w}(s₀³, s³) ≤ s⁶ v_max(3 log s)²`. -/
theorem eight_turnPotential_le_bandSpeed {β a w s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s)
    (hP : w ^ 2 / π ^ 2 ≤ 4 * (a + w) * s₀ ^ 6 - 3 * β * s₀ ^ 8) :
    8 * turnPotential β (a + w) (s₀ ^ 3) (s ^ 3) ≤ s ^ 6 * bandSpeedSq β a w (3 * log s) := by
  have e2 : exp (2 * (3 * log s) / 3) = s ^ 2 :=
    exp_eq_pow_of_eq_natCast_mul_log hs (by push_cast; ring)
  have e6 : exp (-(2 * (3 * log s))) = (s ^ 6)⁻¹ := by
    rw [exp_neg, exp_eq_pow_of_eq_natCast_mul_log hs (n := 6) (by push_cast; ring)]
  unfold turnPotential bandSpeedSq
  rw [cube_rpow_eight_thirds hs₀.le, cube_rpow_eight_thirds hs.le, e2, e6]
  have h6 : s ^ 6 ≠ 0 := by positivity
  have key : s ^ 6 * (4 * (a + w) - 3 * β * s ^ 2 - w ^ 2 / π ^ 2 * (s ^ 6)⁻¹) -
      8 * ((a + w) * ((s ^ 3) ^ 2 - (s₀ ^ 3) ^ 2) / 2 - 3 * β * (s ^ 8 - s₀ ^ 8) / 8) =
      4 * (a + w) * s₀ ^ 6 - 3 * β * s₀ ^ 8 - w ^ 2 / π ^ 2 := by
    field_simp
    ring
  linarith

/-- The dwell floor from the turn floor: `4 ≤ d² 8 Ψ_{a+w}(s₀³, s³)` and the bottom value give
`v_max(u)² > 0` and `2 / v_max(u) ≤ s³ d` at `u = 3 log s`. -/
theorem dwellFloor_of_turnFloor {β a w s₀ s d : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s) (hd : 0 ≤ d)
    (hP : w ^ 2 / π ^ 2 ≤ 4 * (a + w) * s₀ ^ 6 - 3 * β * s₀ ^ 8)
    (h : 4 ≤ d ^ 2 * (8 * turnPotential β (a + w) (s₀ ^ 3) (s ^ 3))) :
    0 < bandSpeedSq β a w (3 * log s) ∧
      2 / Real.sqrt (bandSpeedSq β a w (3 * log s)) ≤ s ^ 3 * d := by
  have hdom := eight_turnPotential_le_bandSpeed (β := β) hs₀ hs hP
  have h4 : 4 ≤ (s ^ 3 * d) ^ 2 * bandSpeedSq β a w (3 * log s) := by
    calc (4 : ℝ) ≤ d ^ 2 * (8 * turnPotential β (a + w) (s₀ ^ 3) (s ^ 3)) := h
      _ ≤ d ^ 2 * (s ^ 6 * bandSpeedSq β a w (3 * log s)) :=
          mul_le_mul_of_nonneg_left hdom (sq_nonneg d)
      _ = (s ^ 3 * d) ^ 2 * bandSpeedSq β a w (3 * log s) := by ring
  have hB : 0 < bandSpeedSq β a w (3 * log s) := by nlinarith [sq_nonneg (s ^ 3 * d)]
  refine ⟨hB, ?_⟩
  rw [div_le_iff₀ (Real.sqrt_pos.2 hB)]
  exact two_le_mul_sqrt (by positivity) h4

/-- `(s⁶ - s₀⁶)(s_r - s₀) ≤ (s_r⁶ - s₀⁶)(s - s₀)` for `0 ≤ s₀ ≤ s ≤ s_r`. -/
theorem sixth_sub_mul_le {s₀ s sr : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ ≤ s) (h2 : s ≤ sr) :
    (s ^ 6 - s₀ ^ 6) * (sr - s₀) ≤ (sr ^ 6 - s₀ ^ 6) * (s - s₀) := by
  have hs : 0 ≤ s := h0.trans h1
  have p5 : s ^ 5 ≤ sr ^ 5 := pow_le_pow_left₀ hs h2 5
  have p4 : s ^ 4 ≤ sr ^ 4 := pow_le_pow_left₀ hs h2 4
  have p3 : s ^ 3 ≤ sr ^ 3 := pow_le_pow_left₀ hs h2 3
  have p2 : s ^ 2 ≤ sr ^ 2 := pow_le_pow_left₀ hs h2 2
  have hg : s ^ 5 + s ^ 4 * s₀ + s ^ 3 * s₀ ^ 2 + s ^ 2 * s₀ ^ 3 + s * s₀ ^ 4 + s₀ ^ 5 ≤
      sr ^ 5 + sr ^ 4 * s₀ + sr ^ 3 * s₀ ^ 2 + sr ^ 2 * s₀ ^ 3 + sr * s₀ ^ 4 + s₀ ^ 5 := by
    have a1 := mul_le_mul_of_nonneg_right p4 h0
    have a2 := mul_le_mul_of_nonneg_right p3 (pow_nonneg h0 2)
    have a3 := mul_le_mul_of_nonneg_right p2 (pow_nonneg h0 3)
    have a4 := mul_le_mul_of_nonneg_right h2 (pow_nonneg h0 4)
    linarith
  have hp : 0 ≤ (s - s₀) * (sr - s₀) := mul_nonneg (by linarith) (by linarith)
  calc (s ^ 6 - s₀ ^ 6) * (sr - s₀) = (s - s₀) * (sr - s₀) *
        (s ^ 5 + s ^ 4 * s₀ + s ^ 3 * s₀ ^ 2 + s ^ 2 * s₀ ^ 3 + s * s₀ ^ 4 + s₀ ^ 5) := by ring
    _ ≤ (s - s₀) * (sr - s₀) *
        (sr ^ 5 + sr ^ 4 * s₀ + sr ^ 3 * s₀ ^ 2 + sr ^ 2 * s₀ ^ 3 + sr * s₀ ^ 4 + s₀ ^ 5) :=
        mul_le_mul_of_nonneg_left hg hp
    _ = (sr ^ 6 - s₀ ^ 6) * (s - s₀) := by ring

/-- The ceiling of one excursion on one block: the density `H/t` in `r = (s₀ + t²)³` meets
`(H/t) √(8 Ψ_a(s₀³, r)) ≤ 2` for `s₀ + t² ≤ s_r` from one end check, by
`2 Ψ_a ≤ κ (r² - s₀⁶)`, `κ = a - β s₀²`. -/
theorem turnCeiling_of_end {β a s₀ H sr t : ℝ} (hβ : 0 ≤ β) (hs₀ : 0 < s₀) (ht : 0 < t)
    (hr : s₀ + t ^ 2 ≤ sr) (hκ : 0 ≤ a - β * s₀ ^ 2) (hH : 0 ≤ H)
    (e : H ^ 2 * (a - β * s₀ ^ 2) * (sr ^ 6 - s₀ ^ 6) ≤ sr - s₀) :
    H / t * Real.sqrt (8 * turnPotential β a (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3)) ≤ 2 := by
  have hs0 : 0 < s₀ + t ^ 2 := by positivity
  have h2 := two_turnPotential_le (a := a) hβ (pow_nonneg hs₀.le 3) (pow_nonneg hs0.le 3)
  rw [cube_rpow_two_thirds hs₀.le] at h2
  have hsr : 0 < sr - s₀ := by nlinarith
  have hmono := sixth_sub_mul_le hs₀.le (by nlinarith : s₀ ≤ s₀ + t ^ 2) hr
  have hHk : 0 ≤ H ^ 2 * (a - β * s₀ ^ 2) := mul_nonneg (sq_nonneg H) hκ
  have hk : H ^ 2 * (a - β * s₀ ^ 2) * ((s₀ + t ^ 2) ^ 6 - s₀ ^ 6) ≤ t ^ 2 := by
    have h1 : H ^ 2 * (a - β * s₀ ^ 2) * ((s₀ + t ^ 2) ^ 6 - s₀ ^ 6) * (sr - s₀) ≤
        t ^ 2 * (sr - s₀) := by
      calc H ^ 2 * (a - β * s₀ ^ 2) * ((s₀ + t ^ 2) ^ 6 - s₀ ^ 6) * (sr - s₀) =
            H ^ 2 * (a - β * s₀ ^ 2) * (((s₀ + t ^ 2) ^ 6 - s₀ ^ 6) * (sr - s₀)) := by ring
        _ ≤ H ^ 2 * (a - β * s₀ ^ 2) * ((sr ^ 6 - s₀ ^ 6) * ((s₀ + t ^ 2) - s₀)) :=
            mul_le_mul_of_nonneg_left hmono hHk
        _ = H ^ 2 * (a - β * s₀ ^ 2) * (sr ^ 6 - s₀ ^ 6) * t ^ 2 := by ring
        _ ≤ (sr - s₀) * t ^ 2 := mul_le_mul_of_nonneg_right e (sq_nonneg t)
        _ = t ^ 2 * (sr - s₀) := by ring
    exact le_of_mul_le_mul_right h1 hsr
  apply mul_sqrt_le_two (div_nonneg hH ht.le)
  have h8 : 8 * turnPotential β a (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3) ≤
      4 * ((a - β * s₀ ^ 2) * ((s₀ + t ^ 2) ^ 6 - s₀ ^ 6)) := by
    have e6 : ((s₀ + t ^ 2) ^ 3) ^ 2 - (s₀ ^ 3) ^ 2 = (s₀ + t ^ 2) ^ 6 - s₀ ^ 6 := by ring
    rw [e6] at h2
    linarith
  have ht2 : 0 < t ^ 2 := by positivity
  calc (H / t) ^ 2 * (8 * turnPotential β a (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3)) ≤
        (H / t) ^ 2 * (4 * ((a - β * s₀ ^ 2) * ((s₀ + t ^ 2) ^ 6 - s₀ ^ 6))) :=
        mul_le_mul_of_nonneg_left h8 (sq_nonneg _)
    _ = 4 * (H ^ 2 * (a - β * s₀ ^ 2) * ((s₀ + t ^ 2) ^ 6 - s₀ ^ 6)) / t ^ 2 := by
        rw [div_pow]
        ring
    _ ≤ 4 * t ^ 2 / t ^ 2 := by gcongr
    _ = 4 := by rw [mul_div_assoc, div_self ht2.ne', mul_one]

/-- `∫_p^q (c + t²)ⁿ dt` by the binomial expansion. -/
noncomputable def addSqPowIntegral (c p q : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℝ) * c ^ (n - k) * ((q ^ (2 * k + 1) - p ^ (2 * k + 1)) / (2 * k + 1))

/-- `∫_p^q (c + t²)ⁿ dt = addSqPowIntegral c p q n`. -/
theorem integral_add_sq_pow (c p q : ℝ) (n : ℕ) :
    ∫ t in p..q, (c + t ^ 2) ^ n = addSqPowIntegral c p q n := by
  have h : ∀ t : ℝ, (c + t ^ 2) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c ^ (n - k) * t ^ (2 * k) := by
    intro t
    rw [add_comm c, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← pow_mul]
    ring
  simp_rw [h]
  have hint : ∀ k ∈ Finset.range (n + 1), IntervalIntegrable
      (fun t : ℝ ↦ (n.choose k : ℝ) * c ^ (n - k) * t ^ (2 * k)) MeasureTheory.volume p q :=
    fun k _ ↦ (continuous_const.mul (continuous_pow _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_finsetSum hint]
  unfold addSqPowIntegral
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  push_cast
  ring

/-- Cramer's rule for two equations. -/
theorem cramer_two {a₁₁ a₁₂ a₂₁ a₂₂ b₁ b₂ : ℝ} (h : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) :
    (b₁ * a₂₂ - a₁₂ * b₂) / (a₁₁ * a₂₂ - a₁₂ * a₂₁) * a₁₁ +
        (a₁₁ * b₂ - a₂₁ * b₁) / (a₁₁ * a₂₂ - a₁₂ * a₂₁) * a₁₂ = b₁ ∧
      (b₁ * a₂₂ - a₁₂ * b₂) / (a₁₁ * a₂₂ - a₁₂ * a₂₁) * a₂₁ +
        (a₁₁ * b₂ - a₂₁ * b₁) / (a₁₁ * a₂₂ - a₁₂ * a₂₁) * a₂₂ = b₂ := by
  constructor
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring
  · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
    ring

/-- The determinant of the moment equations `∫ r = ∫ r² = 1` in the atom mass and the inner block
height of the two-block measure. -/
noncomputable def twoBlockDet (s₀ t₁ T : ℝ) : ℝ :=
  (s₀ + T ^ 2) ^ 3 * (6 * addSqPowIntegral s₀ 0 t₁ 8) -
    6 * addSqPowIntegral s₀ 0 t₁ 5 * (s₀ + T ^ 2) ^ 6

/-- The atom mass at `r = (s₀ + T²)³` solving the moment equations. -/
noncomputable def twoBlockAtomMass (s₀ t₁ T H₂ : ℝ) : ℝ :=
  ((1 - 6 * H₂ * addSqPowIntegral s₀ t₁ T 5) * (6 * addSqPowIntegral s₀ 0 t₁ 8) -
    6 * addSqPowIntegral s₀ 0 t₁ 5 * (1 - 6 * H₂ * addSqPowIntegral s₀ t₁ T 8)) /
    twoBlockDet s₀ t₁ T

/-- The inner block height solving the moment equations. -/
noncomputable def twoBlockInnerHeight (s₀ t₁ T H₂ : ℝ) : ℝ :=
  ((s₀ + T ^ 2) ^ 3 * (1 - 6 * H₂ * addSqPowIntegral s₀ t₁ T 8) -
    (s₀ + T ^ 2) ^ 6 * (1 - 6 * H₂ * addSqPowIntegral s₀ t₁ T 5)) / twoBlockDet s₀ t₁ T

/-- The moment `∫ s^k` of the two-block measure in `s = r^{1/3}`. -/
noncomputable def twoBlockMoment (s₀ t₁ T H₂ : ℝ) (k : ℕ) : ℝ :=
  twoBlockAtomMass s₀ t₁ T H₂ * (s₀ + T ^ 2) ^ k +
    6 * twoBlockInnerHeight s₀ t₁ T H₂ * addSqPowIntegral s₀ 0 t₁ (k + 2) +
    6 * H₂ * addSqPowIntegral s₀ t₁ T (k + 2)

/-- The moment `∫ s^k` of the two-block measure as an atom plus two integrals. -/
theorem twoBlockMoment_eq (s₀ t₁ T H₂ : ℝ) (k j : ℕ) (hj : j = k + 2) :
    twoBlockMoment s₀ t₁ T H₂ k = twoBlockAtomMass s₀ t₁ T H₂ * (s₀ + T ^ 2) ^ k +
      (∫ t in (0 : ℝ)..t₁, 6 * twoBlockInnerHeight s₀ t₁ T H₂ * (s₀ + t ^ 2) ^ j) +
      ∫ t in t₁..T, 6 * H₂ * (s₀ + t ^ 2) ^ j := by
  subst hj
  unfold twoBlockMoment
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_add_sq_pow, integral_add_sq_pow]

/-- The two-block measure has `∫ r = ∫ r² = 1` when its determinant is not zero. -/
theorem twoBlockMoment_three_six {s₀ t₁ T H₂ : ℝ} (h : twoBlockDet s₀ t₁ T ≠ 0) :
    twoBlockMoment s₀ t₁ T H₂ 3 = 1 ∧ twoBlockMoment s₀ t₁ T H₂ 6 = 1 := by
  have hc := cramer_two (a₁₁ := (s₀ + T ^ 2) ^ 3) (a₁₂ := 6 * addSqPowIntegral s₀ 0 t₁ 5)
    (a₂₁ := (s₀ + T ^ 2) ^ 6) (a₂₂ := 6 * addSqPowIntegral s₀ 0 t₁ 8)
    (b₁ := 1 - 6 * H₂ * addSqPowIntegral s₀ t₁ T 5)
    (b₂ := 1 - 6 * H₂ * addSqPowIntegral s₀ t₁ T 8) h
  unfold twoBlockMoment twoBlockAtomMass twoBlockInnerHeight twoBlockDet
  rw [show (3 : ℕ) + 2 = 5 from rfl, show (6 : ℕ) + 2 = 8 from rfl]
  constructor
  · linear_combination hc.1
  · linear_combination hc.2

/-- `s₀ + t² ≤ s₀ + u²` for `0 ≤ t ≤ u`. -/
theorem add_sq_le_add_sq {s₀ t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) : s₀ + t ^ 2 ≤ s₀ + u ^ 2 := by
  have h := pow_le_pow_left₀ ht htu 2
  linarith

/-- `(s₀ + t²)² < (s₀ + T²)²` for `0 < s₀` and `0 ≤ t < T`. -/
theorem add_sq_sq_lt {s₀ t T : ℝ} (hs₀ : 0 < s₀) (ht : 0 ≤ t) (htT : t < T) :
    (s₀ + t ^ 2) ^ 2 < (s₀ + T ^ 2) ^ 2 := by
  have h1 : t ^ 2 < T ^ 2 := by nlinarith
  have h0 : 0 < s₀ + t ^ 2 := by positivity
  nlinarith

/-- The two-block measure meets the turn floor, the dwell floor, the ceiling of one excursion
on the zone and has its atom at a rest point of the band admissible set, once the finitely many
end checks hold. -/
theorem turnFloor_measure_of_checks {β a w s₀ t₁ T H₁ H₂ : ℝ} (hβ : 0 < β) (hs₀ : 0 < s₀)
    (ht₁ : 0 < t₁) (hH₁ : 0 < H₁) (hH₂ : 0 < H₂) (hw : 0 ≤ w)
    (ha : β * (s₀ + T ^ 2) ^ 2 = a) (hconc : a + w ≤ 3 * β * s₀ ^ 2)
    (e11 : 4 ≤ H₁ ^ 2 * (s₀ + s₀) * turnFloorPoly β (a + w) (s₀ ^ 2) (s₀ ^ 2))
    (e12 : 4 ≤ H₁ ^ 2 * (s₀ + s₀) * turnFloorPoly β (a + w) (s₀ ^ 2) ((s₀ + t₁ ^ 2) ^ 2))
    (e21 : 4 ≤ H₂ ^ 2 * (s₀ + t₁ ^ 2 + s₀) *
      turnFloorPoly β (a + w) (s₀ ^ 2) ((s₀ + t₁ ^ 2) ^ 2))
    (e22 : 4 ≤ H₂ ^ 2 * (s₀ + t₁ ^ 2 + s₀) *
      turnFloorPoly β (a + w) (s₀ ^ 2) ((s₀ + T ^ 2) ^ 2))
    (ec1 : H₁ ^ 2 * (a - β * s₀ ^ 2) * ((s₀ + t₁ ^ 2) ^ 6 - s₀ ^ 6) ≤ t₁ ^ 2)
    (ec2 : H₂ ^ 2 * (a - β * s₀ ^ 2) * ((s₀ + T ^ 2) ^ 6 - s₀ ^ 6) ≤ T ^ 2)
    (hPl : w ^ 2 / π ^ 2 ≤ 4 * (a + w) * s₀ ^ 6 - 3 * β * s₀ ^ 8)
    (hfl : w ^ 2 / (4 * π ^ 2) ≤ β / 4 * (s₀ + T ^ 2) ^ 8) :
    (∀ t ∈ Ioc 0 t₁, 2 ≤ H₁ / t *
      Real.sqrt (8 * turnPotential β (a + w) (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3))) ∧
    (∀ t ∈ Icc t₁ T, 2 ≤ H₂ / t *
      Real.sqrt (8 * turnPotential β (a + w) (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3))) ∧
    (∀ t ∈ Ioc 0 t₁, 0 < bandSpeedSq β a w (3 * log (s₀ + t ^ 2)) ∧
      2 / Real.sqrt (bandSpeedSq β a w (3 * log (s₀ + t ^ 2))) ≤ (s₀ + t ^ 2) ^ 3 * (H₁ / t)) ∧
    (∀ t ∈ Icc t₁ T, 0 < bandSpeedSq β a w (3 * log (s₀ + t ^ 2)) ∧
      2 / Real.sqrt (bandSpeedSq β a w (3 * log (s₀ + t ^ 2))) ≤ (s₀ + t ^ 2) ^ 3 * (H₂ / t)) ∧
    (∀ t ∈ Ico 0 T, β * (s₀ + t ^ 2) ^ 2 < a) ∧
    (∀ t ∈ Ioc 0 t₁, H₁ / t *
      Real.sqrt (8 * turnPotential β a (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3)) ≤ 2) ∧
    (∀ t ∈ Icc t₁ T, H₂ / t *
      Real.sqrt (8 * turnPotential β a (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3)) ≤ 2) ∧
    BandAdmissible β a w (3 * log (s₀ + T ^ 2)) 0 (β * exp (2 * (3 * log (s₀ + T ^ 2)) / 3)) := by
  have hκ : 0 ≤ a - β * s₀ ^ 2 := by
    have h1 : s₀ ^ 2 ≤ (s₀ + T ^ 2) ^ 2 :=
      pow_le_pow_left₀ hs₀.le (le_add_of_nonneg_right (sq_nonneg T)) 2
    have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
    linarith
  have f1 : ∀ t ∈ Ioc 0 t₁,
      4 ≤ (H₁ / t) ^ 2 * (8 * turnPotential β (a + w) (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3)) :=
    fun t ht ↦ four_le_turnFloor_of_ends hβ.le hs₀ le_rfl ht.1
      (le_add_of_nonneg_right (sq_nonneg t)) (add_sq_le_add_sq ht.1.le ht.2) hconc e11 e12
  have f2 : ∀ t ∈ Icc t₁ T,
      4 ≤ (H₂ / t) ^ 2 * (8 * turnPotential β (a + w) (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3)) :=
    fun t ht ↦ four_le_turnFloor_of_ends hβ.le hs₀ (le_add_of_nonneg_right (sq_nonneg t₁))
      (ht₁.trans_le ht.1) (add_sq_le_add_sq ht₁.le ht.1)
      (add_sq_le_add_sq (ht₁.le.trans ht.1) ht.2) hconc e21 e22
  refine ⟨fun t ht ↦ two_le_mul_sqrt (div_nonneg hH₁.le ht.1.le) (f1 t ht),
    fun t ht ↦ two_le_mul_sqrt (div_nonneg hH₂.le (ht₁.trans_le ht.1).le) (f2 t ht),
    fun t ht ↦ dwellFloor_of_turnFloor hs₀ (by positivity) (div_nonneg hH₁.le ht.1.le) hPl
      (f1 t ht),
    fun t ht ↦ dwellFloor_of_turnFloor hs₀ (by positivity)
      (div_nonneg hH₂.le (ht₁.trans_le ht.1).le) hPl (f2 t ht), ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [← ha]
    exact mul_lt_mul_of_pos_left (add_sq_sq_lt hs₀ ht.1 ht.2) hβ
  · intro t ht
    exact turnCeiling_of_end hβ.le hs₀ ht.1 (add_sq_le_add_sq ht.1.le ht.2) hκ hH₁.le
      (le_of_le_of_eq ec1 (by ring))
  · intro t ht
    have ht0 : 0 < t := ht₁.trans_le ht.1
    exact turnCeiling_of_end hβ.le hs₀ ht0 (add_sq_le_add_sq ht0.le ht.2) hκ hH₂.le
      (le_of_le_of_eq ec2 (by ring))
  · exact restPoint_bandAdmissible (by positivity) ha.symm.le
      (by rw [ha]; exact le_add_of_nonneg_right hw) hfl

/-- The determinant of the moment equations at the fixed point is not zero. -/
theorem twoBlockDet_ne_zero_of_eq {s₀ t₁ T : ℝ} (hs₀ : s₀ = 80797 / 100000)
    (ht₁ : t₁ = 36193 / 100000) (hT : T = 47071 / 100000) : twoBlockDet s₀ t₁ T ≠ 0 := by
  subst hs₀ ht₁ hT
  norm_num [twoBlockDet, addSqPowIntegral, Finset.sum_range_succ, Nat.choose]

/-- The atom mass at the fixed point is positive. -/
theorem twoBlockAtomMass_pos_of_eq {s₀ t₁ T H₂ : ℝ} (hs₀ : s₀ = 80797 / 100000)
    (ht₁ : t₁ = 36193 / 100000) (hT : T = 47071 / 100000) (hH₂ : H₂ = 77511 / 500000) :
    0 < twoBlockAtomMass s₀ t₁ T H₂ := by
  subst hs₀ ht₁ hT hH₂
  norm_num [twoBlockAtomMass, twoBlockDet, addSqPowIntegral, Finset.sum_range_succ, Nat.choose]

/-- The inner block height at the fixed point is positive. -/
theorem twoBlockInnerHeight_pos_of_eq {s₀ t₁ T H₂ : ℝ} (hs₀ : s₀ = 80797 / 100000)
    (ht₁ : t₁ = 36193 / 100000) (hT : T = 47071 / 100000) (hH₂ : H₂ = 77511 / 500000) :
    0 < twoBlockInnerHeight s₀ t₁ T H₂ := by
  subst hs₀ ht₁ hT hH₂
  norm_num [twoBlockInnerHeight, twoBlockDet, addSqPowIntegral, Finset.sum_range_succ,
    Nat.choose]

/-- The concavity bound and the two end checks of the turn floor on the outer block at the fixed
point. -/
theorem turnFloor_outer_ends_of_eq {β w s₀ t₁ T H₂ : ℝ} (hβ : β = 12055041 / 1000000)
    (hw : w = 42019 / 4000) (hs₀ : s₀ = 80797 / 100000) (ht₁ : t₁ = 36193 / 100000)
    (hT : T = 47071 / 100000) (hH₂ : H₂ = 77511 / 500000) :
    β * (s₀ + T ^ 2) ^ 2 + w ≤ 3 * β * s₀ ^ 2 ∧
    4 ≤ H₂ ^ 2 * (s₀ + t₁ ^ 2 + s₀) *
      turnFloorPoly β (β * (s₀ + T ^ 2) ^ 2 + w) (s₀ ^ 2) ((s₀ + t₁ ^ 2) ^ 2) ∧
    4 ≤ H₂ ^ 2 * (s₀ + t₁ ^ 2 + s₀) *
      turnFloorPoly β (β * (s₀ + T ^ 2) ^ 2 + w) (s₀ ^ 2) ((s₀ + T ^ 2) ^ 2) := by
  subst hβ hw hs₀ ht₁ hT hH₂
  norm_num [turnFloorPoly]

/-- The two end checks of the turn floor on the inner block at the fixed point. -/
theorem turnFloor_inner_ends_of_eq {β w s₀ t₁ T H₂ : ℝ} (hβ : β = 12055041 / 1000000)
    (hw : w = 42019 / 4000) (hs₀ : s₀ = 80797 / 100000) (ht₁ : t₁ = 36193 / 100000)
    (hT : T = 47071 / 100000) (hH₂ : H₂ = 77511 / 500000) :
    4 ≤ twoBlockInnerHeight s₀ t₁ T H₂ ^ 2 * (s₀ + s₀) *
      turnFloorPoly β (β * (s₀ + T ^ 2) ^ 2 + w) (s₀ ^ 2) (s₀ ^ 2) ∧
    4 ≤ twoBlockInnerHeight s₀ t₁ T H₂ ^ 2 * (s₀ + s₀) *
      turnFloorPoly β (β * (s₀ + T ^ 2) ^ 2 + w) (s₀ ^ 2) ((s₀ + t₁ ^ 2) ^ 2) := by
  subst hβ hw hs₀ ht₁ hT hH₂
  norm_num [turnFloorPoly, twoBlockInnerHeight, twoBlockDet, addSqPowIntegral,
    Finset.sum_range_succ, Nat.choose]

/-- The end checks of the ceiling of one excursion on both blocks at the fixed point. -/
theorem turnCeiling_ends_of_eq {β s₀ t₁ T H₂ : ℝ} (hβ : β = 12055041 / 1000000)
    (hs₀ : s₀ = 80797 / 100000) (ht₁ : t₁ = 36193 / 100000) (hT : T = 47071 / 100000)
    (hH₂ : H₂ = 77511 / 500000) :
    twoBlockInnerHeight s₀ t₁ T H₂ ^ 2 * (β * (s₀ + T ^ 2) ^ 2 - β * s₀ ^ 2) *
      ((s₀ + t₁ ^ 2) ^ 6 - s₀ ^ 6) ≤ t₁ ^ 2 ∧
    H₂ ^ 2 * (β * (s₀ + T ^ 2) ^ 2 - β * s₀ ^ 2) * ((s₀ + T ^ 2) ^ 6 - s₀ ^ 6) ≤ T ^ 2 := by
  subst hβ hs₀ ht₁ hT hH₂
  norm_num [twoBlockInnerHeight, twoBlockDet, addSqPowIntegral, Finset.sum_range_succ,
    Nat.choose]

/-- The bottom value lies above `w²/π²` at the fixed point. -/
theorem bottomValue_gt_of_eq {β w s₀ T : ℝ} (hβ : β = 12055041 / 1000000)
    (hw : w = 42019 / 4000) (hs₀ : s₀ = 80797 / 100000) (hT : T = 47071 / 100000) :
    w ^ 2 / π ^ 2 < 4 * (β * (s₀ + T ^ 2) ^ 2 + w) * s₀ ^ 6 - 3 * β * s₀ ^ 8 := by
  have hlo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have h1 : w ^ 2 / π ^ 2 ≤ w ^ 2 / (3.14159265358979323846 : ℝ) ^ 2 := by gcongr
  have h2 : w ^ 2 / (3.14159265358979323846 : ℝ) ^ 2 <
      4 * (β * (s₀ + T ^ 2) ^ 2 + w) * s₀ ^ 6 - 3 * β * s₀ ^ 8 := by
    subst hβ hw hs₀ hT
    norm_num
  exact h1.trans_lt h2

/-- The rest point on the zone edge meets the Pauli bound at the fixed point. -/
theorem restPoint_floor_of_eq {β w s₀ T : ℝ} (hβ : β = 12055041 / 1000000)
    (hw : w = 42019 / 4000) (hs₀ : s₀ = 80797 / 100000) (hT : T = 47071 / 100000) :
    w ^ 2 / (4 * π ^ 2) ≤ β / 4 * (s₀ + T ^ 2) ^ 8 := by
  have hlo : (3.14159265358979323846 : ℝ) < π := Real.pi_gt_d20
  have h1 : w ^ 2 / (4 * π ^ 2) ≤ w ^ 2 / (4 * (3.14159265358979323846 : ℝ) ^ 2) := by gcongr
  have h2 : w ^ 2 / (4 * (3.14159265358979323846 : ℝ) ^ 2) ≤ β / 4 * (s₀ + T ^ 2) ^ 8 := by
    subst hβ hw hs₀ hT
    norm_num
  exact h1.trans h2

/-- The moment `X = ∫ r^{5/3}` at the fixed point meets the turning gap, the width bound,
`Φ < 1` and `K₃^cl X³ > 9` with the lower decimal bound of `K₃^cl`. -/
theorem twoBlockMoment_five_of_eq {β w s₀ t₁ T H₂ : ℝ} (hβ : β = 12055041 / 1000000)
    (hw : w = 42019 / 4000) (hs₀ : s₀ = 80797 / 100000) (ht₁ : t₁ = 36193 / 100000)
    (hT : T = 47071 / 100000) (hH₂ : H₂ = 77511 / 500000) :
    β * twoBlockMoment s₀ t₁ T H₂ 5 < 2 * (β * (s₀ + T ^ 2) ^ 2) ∧
    5 * β * twoBlockMoment s₀ t₁ T H₂ 5 / 4 - β * (s₀ + T ^ 2) ^ 2 ≤ w ∧
    3 * β < 4 * (911559974 / 100000000) * twoBlockMoment s₀ t₁ T H₂ 5 ^ 2 ∧
    9 < (911559974 / 100000000) * twoBlockMoment s₀ t₁ T H₂ 5 ^ 3 := by
  subst hβ hw hs₀ ht₁ hT hH₂
  norm_num [twoBlockMoment, twoBlockAtomMass, twoBlockInnerHeight, twoBlockDet,
    addSqPowIntegral, Finset.sum_range_succ, Nat.choose]

/-- The period `P = ∫ 1` and `X` at the fixed point meet the Bloch bound and
`K₃^cl P² X³ > π²` with the upper decimal bound of `π` and the lower one of `K₃^cl`. -/
theorem twoBlockMoment_zero_five_of_eq {β s₀ t₁ T H₂ : ℝ} (hβ : β = 12055041 / 1000000)
    (hs₀ : s₀ = 80797 / 100000) (ht₁ : t₁ = 36193 / 100000) (hT : T = 47071 / 100000)
    (hH₂ : H₂ = 77511 / 500000) :
    4 * (3.14159265358979323847 : ℝ) ^ 2 ≤
      3 * β * twoBlockMoment s₀ t₁ T H₂ 5 * twoBlockMoment s₀ t₁ T H₂ 0 ^ 2 ∧
    (3.14159265358979323847 : ℝ) ^ 2 < (911559974 / 100000000) *
      twoBlockMoment s₀ t₁ T H₂ 0 ^ 2 * twoBlockMoment s₀ t₁ T H₂ 5 ^ 3 := by
  subst hβ hs₀ ht₁ hT hH₂
  norm_num [twoBlockMoment, twoBlockAtomMass, twoBlockInnerHeight, twoBlockDet,
    addSqPowIntegral, Finset.sum_range_succ, Nat.choose]

/-- A measure `m₂ δ` at `r₂ = (s₀ + T²)³` plus the image of `6 H(t) (s₀ + t²)² dt` on `[0, T]`
under `t ↦ r = (s₀ + t²)³` (density `H(t)/t` in `r`, `H = H₁` on `(0, t₁]`, `H = H₂` on
`[t₁, T]`) meets the turn floor, the dwell floor, the ceiling of one excursion on the zone
`β r^{2/3} < a`, its only atom the rest point of the band admissible set on the zone edge, the
bottom value above `w²/π²`, moments `∫ r = ∫ r² = 1`, period `P = ∫ 1`, `X = ∫ r^{5/3}`, the
turning sign, the gap, the width bound, `Φ < 1`, the Bloch bound and `π² < K₃^cl P² X³`, and
has `K₃^cl X³ > 9`. -/
theorem exists_turnFloor_measure_nine_lt :
    ∃ β a w s₀ t₁ T H₁ H₂ m₂ P X : ℝ,
      0 < s₀ ∧ 0 < t₁ ∧ t₁ < T ∧ 0 < H₁ ∧ 0 < H₂ ∧ 0 < m₂ ∧
      (∀ t, HasDerivAt (fun τ ↦ (s₀ + τ ^ 2) ^ 3) (6 * t * (s₀ + t ^ 2) ^ 2) t) ∧
      (∀ t ∈ Ioc 0 t₁, 2 ≤ H₁ / t *
        Real.sqrt (8 * turnPotential β (a + w) (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3))) ∧
      (∀ t ∈ Icc t₁ T, 2 ≤ H₂ / t *
        Real.sqrt (8 * turnPotential β (a + w) (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3))) ∧
      (∀ t ∈ Ioc 0 t₁, 0 < bandSpeedSq β a w (3 * log (s₀ + t ^ 2)) ∧
        2 / Real.sqrt (bandSpeedSq β a w (3 * log (s₀ + t ^ 2))) ≤ (s₀ + t ^ 2) ^ 3 * (H₁ / t)) ∧
      (∀ t ∈ Icc t₁ T, 0 < bandSpeedSq β a w (3 * log (s₀ + t ^ 2)) ∧
        2 / Real.sqrt (bandSpeedSq β a w (3 * log (s₀ + t ^ 2))) ≤ (s₀ + t ^ 2) ^ 3 * (H₂ / t)) ∧
      (∀ t ∈ Ico 0 T, β * (s₀ + t ^ 2) ^ 2 < a) ∧
      (∀ t ∈ Ioc 0 t₁, H₁ / t *
        Real.sqrt (8 * turnPotential β a (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3)) ≤ 2) ∧
      (∀ t ∈ Icc t₁ T, H₂ / t *
        Real.sqrt (8 * turnPotential β a (s₀ ^ 3) ((s₀ + t ^ 2) ^ 3)) ≤ 2) ∧
      β * (s₀ + T ^ 2) ^ 2 = a ∧
      BandAdmissible β a w (3 * log (s₀ + T ^ 2)) 0 (β * exp (2 * (3 * log (s₀ + T ^ 2)) / 3)) ∧
      w ^ 2 / π ^ 2 < 4 * (a + w) * s₀ ^ 6 - 3 * β * s₀ ^ 8 ∧
      m₂ * (s₀ + T ^ 2) ^ 3 + (∫ t in (0 : ℝ)..t₁, 6 * H₁ * (s₀ + t ^ 2) ^ 5) +
        (∫ t in t₁..T, 6 * H₂ * (s₀ + t ^ 2) ^ 5) = 1 ∧
      m₂ * (s₀ + T ^ 2) ^ 6 + (∫ t in (0 : ℝ)..t₁, 6 * H₁ * (s₀ + t ^ 2) ^ 8) +
        (∫ t in t₁..T, 6 * H₂ * (s₀ + t ^ 2) ^ 8) = 1 ∧
      P = m₂ + (∫ t in (0 : ℝ)..t₁, 6 * H₁ * (s₀ + t ^ 2) ^ 2) +
        (∫ t in t₁..T, 6 * H₂ * (s₀ + t ^ 2) ^ 2) ∧
      X = m₂ * (s₀ + T ^ 2) ^ 5 + (∫ t in (0 : ℝ)..t₁, 6 * H₁ * (s₀ + t ^ 2) ^ 7) +
        (∫ t in t₁..T, 6 * H₂ * (s₀ + t ^ 2) ^ 7) ∧
      β * s₀ ^ 2 ≤ a + w ∧ β * X < 2 * a ∧ 5 * β * X / 4 - a ≤ w ∧
      3 * β < 4 * Kcl3 * X ^ 2 ∧ 4 * π ^ 2 ≤ 3 * β * X * P ^ 2 ∧
      π ^ 2 < Kcl3 * P ^ 2 * X ^ 3 ∧ 9 < Kcl3 * X ^ 3 := by
  obtain ⟨β, hβ⟩ : ∃ x : ℝ, x = 12055041 / 1000000 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x : ℝ, x = 42019 / 4000 := ⟨_, rfl⟩
  obtain ⟨s₀, hs₀⟩ : ∃ x : ℝ, x = 80797 / 100000 := ⟨_, rfl⟩
  obtain ⟨t₁, ht₁⟩ : ∃ x : ℝ, x = 36193 / 100000 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x : ℝ, x = 47071 / 100000 := ⟨_, rfl⟩
  obtain ⟨H₂, hH₂⟩ : ∃ x : ℝ, x = 77511 / 500000 := ⟨_, rfl⟩
  have hD := twoBlockDet_ne_zero_of_eq hs₀ ht₁ hT
  have hm₂ := twoBlockAtomMass_pos_of_eq hs₀ ht₁ hT hH₂
  have hH₁ := twoBlockInnerHeight_pos_of_eq hs₀ ht₁ hT hH₂
  obtain ⟨hconc, e21, e22⟩ := turnFloor_outer_ends_of_eq hβ hw hs₀ ht₁ hT hH₂
  obtain ⟨e11, e12⟩ := turnFloor_inner_ends_of_eq hβ hw hs₀ ht₁ hT hH₂
  obtain ⟨ec1, ec2⟩ := turnCeiling_ends_of_eq hβ hs₀ ht₁ hT hH₂
  have hPl := bottomValue_gt_of_eq hβ hw hs₀ hT
  have hfl := restPoint_floor_of_eq hβ hw hs₀ hT
  obtain ⟨x1, x2, x3, x4⟩ := twoBlockMoment_five_of_eq hβ hw hs₀ ht₁ hT hH₂
  obtain ⟨p1, p2⟩ := twoBlockMoment_zero_five_of_eq hβ hs₀ ht₁ hT hH₂
  have hs₀0 : 0 < s₀ := by rw [hs₀]; norm_num
  have ht₁0 : 0 < t₁ := by rw [ht₁]; norm_num
  have ht₁T : t₁ < T := by rw [ht₁, hT]; norm_num
  have hβ0 : 0 < β := by rw [hβ]; norm_num
  have hw0 : 0 ≤ w := by rw [hw]; norm_num
  have hH₂0 : 0 < H₂ := by rw [hH₂]; norm_num
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := turnFloor_measure_of_checks hβ0 hs₀0 ht₁0
    hH₁ hH₂0 hw0 rfl hconc e11 e12 e21 e22 ec1 ec2 hPl.le hfl
  obtain ⟨mo3, mo6⟩ := twoBlockMoment_three_six (H₂ := H₂) hD
  have hK := Kcl3_gt_eight_decimals
  have hX3 : 0 < twoBlockMoment s₀ t₁ T H₂ 5 ^ 3 := by linarith
  have hhi := Real.pi_lt_d20
  have hsq : π ^ 2 < (3.14159265358979323847 : ℝ) ^ 2 := by gcongr
  refine ⟨β, β * (s₀ + T ^ 2) ^ 2, w, s₀, t₁, T, twoBlockInnerHeight s₀ t₁ T H₂, H₂,
    twoBlockAtomMass s₀ t₁ T H₂, twoBlockMoment s₀ t₁ T H₂ 0, twoBlockMoment s₀ t₁ T H₂ 5,
    hs₀0, ht₁0, ht₁T, hH₁, hH₂0, hm₂, ?_, f1, f2, f3, f4, f5, f6, f7, rfl, f8, hPl, ?_, ?_,
    ?_, twoBlockMoment_eq s₀ t₁ T H₂ 5 7 rfl, ?_, x1, x2, ?_, ?_, ?_, ?_⟩
  · intro t
    have h1 : HasDerivAt (fun τ : ℝ ↦ s₀ + τ ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add s₀
    refine (h1.pow 3).congr_deriv ?_
    rw [show (3 : ℕ) - 1 = 2 from rfl]
    push_cast
    ring
  · have h := twoBlockMoment_eq s₀ t₁ T H₂ 3 5 rfl
    rw [mo3] at h
    exact h.symm
  · have h := twoBlockMoment_eq s₀ t₁ T H₂ 6 8 rfl
    rw [mo6] at h
    exact h.symm
  · have h := twoBlockMoment_eq s₀ t₁ T H₂ 0 2 rfl
    rw [pow_zero, mul_one] at h
    exact h
  · have h1 : s₀ ^ 2 ≤ (s₀ + T ^ 2) ^ 2 :=
      pow_le_pow_left₀ hs₀0.le (le_add_of_nonneg_right (sq_nonneg T)) 2
    have h2 := mul_le_mul_of_nonneg_left h1 hβ0.le
    linarith
  · have h := mul_le_mul_of_nonneg_right hK.le (sq_nonneg (twoBlockMoment s₀ t₁ T H₂ 5))
    linarith
  · linarith
  · have h := mul_le_mul_of_nonneg_right hK.le
      (mul_nonneg (sq_nonneg (twoBlockMoment s₀ t₁ T H₂ 0)) hX3.le)
    linarith
  · have h := mul_le_mul_of_nonneg_right hK.le hX3.le
    linarith

end LiebThirringSum
