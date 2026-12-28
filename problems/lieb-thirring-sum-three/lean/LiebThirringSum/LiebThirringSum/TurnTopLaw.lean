import LiebThirringSum.TurnFloorMoment

/-!
# The turn laws of an excursion from both ends

On the band class the window value obeys `a ≤ A ≤ a + w`. The turn energy
`r'²/2 - 4 (c r²/2 - 3β r^{8/3}/8)` has derivative `r' (r'' - 4 r (c - β r^{2/3}))`
(`turnEnergy_hasDerivAt`), so the sign of this product makes the energy monotone on a piece
(`turnEnergy_monotoneOn`, `turnEnergy_antitoneOn`) and bounds `r'²` by the turn potential
`Ψ_c(ρ, r) = c (r² - ρ²)/2 - 3β (r^{8/3} - ρ^{8/3})/8` from either end of the piece, from above
or from below (`sq_le_sq_add_eight_turnPotential_left`, `sq_le_sq_add_eight_turnPotential_right`,
`le_sq_add_eight_turnPotential_left`, `le_sq_add_eight_turnPotential_right`).

On a descent from a top `r(p)` with `r'(p) = 0` and `A ≥ a`,
`r'² ≤ 8 Θ_a(r, r(p))`, `Θ_a(r, ρ) = Ψ_a(ρ, r) = ∫_r^ρ s (β s^{2/3} - a) ds`
(`sq_le_eight_turnPotential_of_descent`), and the same bound holds on a rise into a top
(`sq_le_eight_turnPotential_of_rise_to_top`). With `sq_le_eight_turnPotential_of_window` and the
mirrored laws every leg of an excursion between a bottom `r_min` and a top `r_max` lies in the
band `max(8 Ψ_a(r_min, r), 8 Ψ_{a+w}(r_max, r)) ≤ r'² ≤ min(8 Ψ_{a+w}(r_min, r), 8 Ψ_a(r_max, r))`
(`turnBand_of_rise`, `turnBand_of_descent`), so `Ψ_a(r_min, r_max) ≤ 0 ≤ Ψ_{a+w}(r_min, r_max)`
(`turnPotential_band_of_rise`): the mean of `β s^{2/3}` for the weight `s ds` on
`[r_min, r_max]` lies in the window `[a, a + w]`.

`Θ_a(r, ρ) ≤ 0` for `0 ≤ r ≤ ρ` when `β ρ^{2/3} ≤ a` (`turnPotential_nonpos_of_edge`), so a
descent from a top with `β r_max^{2/3} ≤ a` stays at rest (`deriv_eq_zero_of_descent_of_edge`,
`eq_of_descent_of_edge`), and a descent that moves starts above the zone edge,
`a < β r_max^{2/3}` (`lt_mul_rpow_of_descent_of_deriv_ne_zero`).
-/

open Real Set

namespace LiebThirringSum

/-- The turn energy of `r` for the constant `c`. -/
noncomputable def turnEnergy (β c : ℝ) (r r' : ℝ → ℝ) (y : ℝ) : ℝ :=
  r' y ^ 2 / 2 - 4 * (c * r y ^ 2 / 2 - 3 * β * r y ^ (8 / 3 : ℝ) / 8)

/-- The turn energy `r'²/2 - 4 (c r²/2 - 3β r^{8/3}/8)` has derivative
`r' (r'' - 4 r (c - β r^{2/3}))` at a point where `r > 0`. -/
theorem turnEnergy_hasDerivAt {r r' r'' : ℝ → ℝ} {β c y : ℝ} (hpos : 0 < r y)
    (hr : HasDerivAt r (r' y) y) (hr' : HasDerivAt r' (r'' y) y) :
    HasDerivAt (turnEnergy β c r r')
      (r' y * (r'' y - 4 * (r y * (c - β * r y ^ (2 / 3 : ℝ))))) y := by
  unfold turnEnergy
  have h1 := (hr'.pow 2).div_const 2
  have h2 := ((hr.pow 2).const_mul c).div_const 2
  have h3 := ((hr.rpow_const (p := 8 / 3) (Or.inl hpos.ne')).const_mul (3 * β)).div_const 8
  refine (h1.sub ((h2.sub h3).const_mul 4)).congr_deriv ?_
  rw [rpow_eight_thirds_sub_one hpos]
  push_cast
  ring

/-- The turn energy does not fall on `[p, q]` where `r' (r'' - 4 r (c - β r^{2/3})) ≥ 0`. -/
theorem turnEnergy_monotoneOn {r r' r'' : ℝ → ℝ} {β c p q : ℝ}
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hsign : ∀ y ∈ Icc p q, 0 ≤ r' y * (r'' y - 4 * (r y * (c - β * r y ^ (2 / 3 : ℝ))))) :
    MonotoneOn (turnEnergy β c r r') (Icc p q) := by
  have hFd : ∀ y ∈ Icc p q, HasDerivAt (turnEnergy β c r r')
      (r' y * (r'' y - 4 * (r y * (c - β * r y ^ (2 / 3 : ℝ))))) y :=
    fun y hy ↦ turnEnergy_hasDerivAt (hpos y hy) (hr y hy) (hr' y hy)
  refine monotoneOn_of_deriv_nonneg (convex_Icc p q) ?_ ?_ ?_
  · exact fun y hy ↦ (hFd y hy).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun y hy ↦ (hFd y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro y hy
    rw [(hFd y (Ioo_subset_Icc_self hy)).deriv]
    exact hsign y (Ioo_subset_Icc_self hy)

/-- The turn energy does not grow on `[p, q]` where `r' (r'' - 4 r (c - β r^{2/3})) ≤ 0`. -/
theorem turnEnergy_antitoneOn {r r' r'' : ℝ → ℝ} {β c p q : ℝ}
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hsign : ∀ y ∈ Icc p q, r' y * (r'' y - 4 * (r y * (c - β * r y ^ (2 / 3 : ℝ)))) ≤ 0) :
    AntitoneOn (turnEnergy β c r r') (Icc p q) := by
  have hFd : ∀ y ∈ Icc p q, HasDerivAt (turnEnergy β c r r')
      (r' y * (r'' y - 4 * (r y * (c - β * r y ^ (2 / 3 : ℝ))))) y :=
    fun y hy ↦ turnEnergy_hasDerivAt (hpos y hy) (hr y hy) (hr' y hy)
  refine antitoneOn_of_deriv_nonpos (convex_Icc p q) ?_ ?_ ?_
  · exact fun y hy ↦ (hFd y hy).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun y hy ↦ (hFd y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro y hy
    rw [(hFd y (Ioo_subset_Icc_self hy)).deriv]
    exact hsign y (Ioo_subset_Icc_self hy)

/-- If `r' (r'' - 4 r (c - β r^{2/3})) ≤ 0` on `[p, q]`, then
`r'(x)² ≤ r'(p)² + 8 Ψ_c(r(p), r(x))` on `[p, q]`. -/
theorem sq_le_sq_add_eight_turnPotential_left {r r' r'' : ℝ → ℝ} {β c p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hsign : ∀ y ∈ Icc p q, r' y * (r'' y - 4 * (r y * (c - β * r y ^ (2 / 3 : ℝ)))) ≤ 0)
    {x : ℝ} (hx : x ∈ Icc p q) :
    r' x ^ 2 ≤ r' p ^ 2 + 8 * turnPotential β c (r p) (r x) := by
  have hle := turnEnergy_antitoneOn hpos hr hr' hsign (left_mem_Icc.2 hpq) hx hx.1
  unfold turnEnergy at hle
  unfold turnPotential
  linarith

/-- If `r' (r'' - 4 r (c - β r^{2/3})) ≥ 0` on `[p, q]`, then
`r'(x)² ≤ r'(q)² + 8 Ψ_c(r(q), r(x))` on `[p, q]`. -/
theorem sq_le_sq_add_eight_turnPotential_right {r r' r'' : ℝ → ℝ} {β c p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hsign : ∀ y ∈ Icc p q, 0 ≤ r' y * (r'' y - 4 * (r y * (c - β * r y ^ (2 / 3 : ℝ)))))
    {x : ℝ} (hx : x ∈ Icc p q) :
    r' x ^ 2 ≤ r' q ^ 2 + 8 * turnPotential β c (r q) (r x) := by
  have hle := turnEnergy_monotoneOn hpos hr hr' hsign hx (right_mem_Icc.2 hpq) hx.2
  unfold turnEnergy at hle
  unfold turnPotential
  linarith

/-- If `r' (r'' - 4 r (c - β r^{2/3})) ≥ 0` on `[p, q]`, then
`r'(p)² + 8 Ψ_c(r(p), r(x)) ≤ r'(x)²` on `[p, q]`. -/
theorem le_sq_add_eight_turnPotential_left {r r' r'' : ℝ → ℝ} {β c p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hsign : ∀ y ∈ Icc p q, 0 ≤ r' y * (r'' y - 4 * (r y * (c - β * r y ^ (2 / 3 : ℝ)))))
    {x : ℝ} (hx : x ∈ Icc p q) :
    r' p ^ 2 + 8 * turnPotential β c (r p) (r x) ≤ r' x ^ 2 := by
  have hle := turnEnergy_monotoneOn hpos hr hr' hsign (left_mem_Icc.2 hpq) hx hx.1
  unfold turnEnergy at hle
  unfold turnPotential
  linarith

/-- If `r' (r'' - 4 r (c - β r^{2/3})) ≤ 0` on `[p, q]`, then
`r'(q)² + 8 Ψ_c(r(q), r(x)) ≤ r'(x)²` on `[p, q]`. -/
theorem le_sq_add_eight_turnPotential_right {r r' r'' : ℝ → ℝ} {β c p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hsign : ∀ y ∈ Icc p q, r' y * (r'' y - 4 * (r y * (c - β * r y ^ (2 / 3 : ℝ)))) ≤ 0)
    {x : ℝ} (hx : x ∈ Icc p q) :
    r' q ^ 2 + 8 * turnPotential β c (r q) (r x) ≤ r' x ^ 2 := by
  have hle := turnEnergy_antitoneOn hpos hr hr' hsign hx (right_mem_Icc.2 hpq) hx.2
  unfold turnEnergy at hle
  unfold turnPotential
  linarith

/-- `r'' - 4 r (c - β r^{2/3}) = 4 r (A - c)` when `r'' = 4 r (A - β r^{2/3})`. -/
theorem turnDefect_eq {r'' r A β c : ℝ} (hA : r'' = 4 * r * (A - β * r ^ (2 / 3 : ℝ))) :
    r'' - 4 * (r * (c - β * r ^ (2 / 3 : ℝ))) = 4 * r * (A - c) := by
  rw [hA]
  ring

/-- The turn law from the top: on a descent `[p, q]` from a top (`r'(p) = 0`, `r' ≤ 0`) with
`r'' = 4 r (A - β r^{2/3})` and `a ≤ A`, `r'(x)² ≤ 8 Θ_a(r(x), r(p)) = 8 Ψ_a(r(p), r(x))`. -/
theorem sq_le_eight_turnPotential_of_descent {r r' r'' A : ℝ → ℝ} {β a p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y)
    (hdesc : ∀ y ∈ Icc p q, r' y ≤ 0) (h0 : r' p = 0) {x : ℝ} (hx : x ∈ Icc p q) :
    r' x ^ 2 ≤ 8 * turnPotential β a (r p) (r x) := by
  have hs : ∀ y ∈ Icc p q, r' y * (r'' y - 4 * (r y * (a - β * r y ^ (2 / 3 : ℝ)))) ≤ 0 := by
    intro y hy
    rw [turnDefect_eq (hA y hy)]
    exact mul_nonpos_of_nonpos_of_nonneg (hdesc y hy)
      (mul_nonneg (mul_nonneg (by norm_num) (hpos y hy).le) (sub_nonneg.2 (ha y hy)))
  have h := sq_le_sq_add_eight_turnPotential_left hpq hpos hr hr' hs hx
  rw [h0, zero_pow two_ne_zero, zero_add] at h
  exact h

/-- The turn law into the top: on a rise `[p, q]` into a top (`r' ≥ 0`, `r'(q) = 0`) with
`r'' = 4 r (A - β r^{2/3})` and `a ≤ A`, `r'(x)² ≤ 8 Θ_a(r(x), r(q))`. -/
theorem sq_le_eight_turnPotential_of_rise_to_top {r r' r'' A : ℝ → ℝ} {β a p q : ℝ}
    (hpq : p ≤ q) (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y)
    (hrise : ∀ y ∈ Icc p q, 0 ≤ r' y) (h0 : r' q = 0) {x : ℝ} (hx : x ∈ Icc p q) :
    r' x ^ 2 ≤ 8 * turnPotential β a (r q) (r x) := by
  have hs : ∀ y ∈ Icc p q, 0 ≤ r' y * (r'' y - 4 * (r y * (a - β * r y ^ (2 / 3 : ℝ)))) := by
    intro y hy
    rw [turnDefect_eq (hA y hy)]
    exact mul_nonneg (hrise y hy)
      (mul_nonneg (mul_nonneg (by norm_num) (hpos y hy).le) (sub_nonneg.2 (ha y hy)))
  have h := sq_le_sq_add_eight_turnPotential_right hpq hpos hr hr' hs hx
  rw [h0, zero_pow two_ne_zero, zero_add] at h
  exact h

/-- The turn law into the bottom: on a descent `[p, q]` into a bottom (`r' ≤ 0`, `r'(q) = 0`)
with `r'' = 4 r (A - β r^{2/3})` and `A ≤ a + w`, `r'(x)² ≤ 8 Ψ_{a+w}(r(q), r(x))`. -/
theorem sq_le_eight_turnPotential_of_descent_to_bottom {r r' r'' A : ℝ → ℝ} {β a w p q : ℝ}
    (hpq : p ≤ q) (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (hAw : ∀ y ∈ Icc p q, A y ≤ a + w)
    (hdesc : ∀ y ∈ Icc p q, r' y ≤ 0) (h0 : r' q = 0) {x : ℝ} (hx : x ∈ Icc p q) :
    r' x ^ 2 ≤ 8 * turnPotential β (a + w) (r q) (r x) := by
  have hs : ∀ y ∈ Icc p q,
      0 ≤ r' y * (r'' y - 4 * (r y * ((a + w) - β * r y ^ (2 / 3 : ℝ)))) := by
    intro y hy
    rw [turnDefect_eq (hA y hy)]
    exact mul_nonneg_of_nonpos_of_nonpos (hdesc y hy)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hpos y hy).le)
        (sub_nonpos.2 (hAw y hy)))
  have h := sq_le_sq_add_eight_turnPotential_right hpq hpos hr hr' hs hx
  rw [h0, zero_pow two_ne_zero, zero_add] at h
  exact h

/-- The floor from the bottom: on a rise `[p, q]` from a bottom (`r'(p) = 0`, `r' ≥ 0`) with
`a ≤ A`, `8 Ψ_a(r(p), r(x)) ≤ r'(x)²`. -/
theorem eight_turnPotential_le_sq_of_window {r r' r'' A : ℝ → ℝ} {β a p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y)
    (hrise : ∀ y ∈ Icc p q, 0 ≤ r' y) (h0 : r' p = 0) {x : ℝ} (hx : x ∈ Icc p q) :
    8 * turnPotential β a (r p) (r x) ≤ r' x ^ 2 := by
  have hs : ∀ y ∈ Icc p q, 0 ≤ r' y * (r'' y - 4 * (r y * (a - β * r y ^ (2 / 3 : ℝ)))) := by
    intro y hy
    rw [turnDefect_eq (hA y hy)]
    exact mul_nonneg (hrise y hy)
      (mul_nonneg (mul_nonneg (by norm_num) (hpos y hy).le) (sub_nonneg.2 (ha y hy)))
  have h := le_sq_add_eight_turnPotential_left hpq hpos hr hr' hs hx
  rw [h0, zero_pow two_ne_zero, zero_add] at h
  exact h

/-- The floor into the bottom: on a descent `[p, q]` into a bottom (`r' ≤ 0`, `r'(q) = 0`) with
`a ≤ A`, `8 Ψ_a(r(q), r(x)) ≤ r'(x)²`. -/
theorem eight_turnPotential_le_sq_of_descent_to_bottom {r r' r'' A : ℝ → ℝ} {β a p q : ℝ}
    (hpq : p ≤ q) (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y)
    (hdesc : ∀ y ∈ Icc p q, r' y ≤ 0) (h0 : r' q = 0) {x : ℝ} (hx : x ∈ Icc p q) :
    8 * turnPotential β a (r q) (r x) ≤ r' x ^ 2 := by
  have hs : ∀ y ∈ Icc p q, r' y * (r'' y - 4 * (r y * (a - β * r y ^ (2 / 3 : ℝ)))) ≤ 0 := by
    intro y hy
    rw [turnDefect_eq (hA y hy)]
    exact mul_nonpos_of_nonpos_of_nonneg (hdesc y hy)
      (mul_nonneg (mul_nonneg (by norm_num) (hpos y hy).le) (sub_nonneg.2 (ha y hy)))
  have h := le_sq_add_eight_turnPotential_right hpq hpos hr hr' hs hx
  rw [h0, zero_pow two_ne_zero, zero_add] at h
  exact h

/-- The floor from the top: on a descent `[p, q]` from a top (`r'(p) = 0`, `r' ≤ 0`) with
`A ≤ a + w`, `8 Ψ_{a+w}(r(p), r(x)) ≤ r'(x)²`. -/
theorem eight_turnPotential_le_sq_of_descent {r r' r'' A : ℝ → ℝ} {β a w p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (hAw : ∀ y ∈ Icc p q, A y ≤ a + w)
    (hdesc : ∀ y ∈ Icc p q, r' y ≤ 0) (h0 : r' p = 0) {x : ℝ} (hx : x ∈ Icc p q) :
    8 * turnPotential β (a + w) (r p) (r x) ≤ r' x ^ 2 := by
  have hs : ∀ y ∈ Icc p q,
      0 ≤ r' y * (r'' y - 4 * (r y * ((a + w) - β * r y ^ (2 / 3 : ℝ)))) := by
    intro y hy
    rw [turnDefect_eq (hA y hy)]
    exact mul_nonneg_of_nonpos_of_nonpos (hdesc y hy)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hpos y hy).le)
        (sub_nonpos.2 (hAw y hy)))
  have h := le_sq_add_eight_turnPotential_left hpq hpos hr hr' hs hx
  rw [h0, zero_pow two_ne_zero, zero_add] at h
  exact h

/-- The floor into the top: on a rise `[p, q]` into a top (`r' ≥ 0`, `r'(q) = 0`) with
`A ≤ a + w`, `8 Ψ_{a+w}(r(q), r(x)) ≤ r'(x)²`. -/
theorem eight_turnPotential_le_sq_of_rise_to_top {r r' r'' A : ℝ → ℝ} {β a w p q : ℝ}
    (hpq : p ≤ q) (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (hAw : ∀ y ∈ Icc p q, A y ≤ a + w)
    (hrise : ∀ y ∈ Icc p q, 0 ≤ r' y) (h0 : r' q = 0) {x : ℝ} (hx : x ∈ Icc p q) :
    8 * turnPotential β (a + w) (r q) (r x) ≤ r' x ^ 2 := by
  have hs : ∀ y ∈ Icc p q,
      r' y * (r'' y - 4 * (r y * ((a + w) - β * r y ^ (2 / 3 : ℝ)))) ≤ 0 := by
    intro y hy
    rw [turnDefect_eq (hA y hy)]
    exact mul_nonpos_of_nonneg_of_nonpos (hrise y hy)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (hpos y hy).le)
        (sub_nonpos.2 (hAw y hy)))
  have h := le_sq_add_eight_turnPotential_right hpq hpos hr hr' hs hx
  rw [h0, zero_pow two_ne_zero, zero_add] at h
  exact h

/-- The band of a rise from a bottom `r(p)` (`r'(p) = 0`) into a top `r(q)` (`r'(q) = 0`) with
`a ≤ A ≤ a + w`: `max(8 Ψ_a(r(p), r), 8 Ψ_{a+w}(r(q), r)) ≤ r'² ≤
min(8 Ψ_{a+w}(r(p), r), 8 Ψ_a(r(q), r))`. -/
theorem turnBand_of_rise {r r' r'' A : ℝ → ℝ} {β a w p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y) (hAw : ∀ y ∈ Icc p q, A y ≤ a + w)
    (hrise : ∀ y ∈ Icc p q, 0 ≤ r' y) (hp : r' p = 0) (hq : r' q = 0) {x : ℝ}
    (hx : x ∈ Icc p q) :
    max (8 * turnPotential β a (r p) (r x)) (8 * turnPotential β (a + w) (r q) (r x)) ≤
        r' x ^ 2 ∧
      r' x ^ 2 ≤
        min (8 * turnPotential β (a + w) (r p) (r x)) (8 * turnPotential β a (r q) (r x)) :=
  ⟨max_le (eight_turnPotential_le_sq_of_window hpq hpos hr hr' hA ha hrise hp hx)
      (eight_turnPotential_le_sq_of_rise_to_top hpq hpos hr hr' hA hAw hrise hq hx),
    le_min (sq_le_eight_turnPotential_of_window hpq hpos hr hr' hA hAw hrise hp hx)
      (sq_le_eight_turnPotential_of_rise_to_top hpq hpos hr hr' hA ha hrise hq hx)⟩

/-- The band of a descent from a top `r(p)` (`r'(p) = 0`) into a bottom `r(q)` (`r'(q) = 0`)
with `a ≤ A ≤ a + w`: `max(8 Ψ_a(r(q), r), 8 Ψ_{a+w}(r(p), r)) ≤ r'² ≤
min(8 Ψ_{a+w}(r(q), r), 8 Ψ_a(r(p), r))`. -/
theorem turnBand_of_descent {r r' r'' A : ℝ → ℝ} {β a w p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y) (hAw : ∀ y ∈ Icc p q, A y ≤ a + w)
    (hdesc : ∀ y ∈ Icc p q, r' y ≤ 0) (hp : r' p = 0) (hq : r' q = 0) {x : ℝ}
    (hx : x ∈ Icc p q) :
    max (8 * turnPotential β a (r q) (r x)) (8 * turnPotential β (a + w) (r p) (r x)) ≤
        r' x ^ 2 ∧
      r' x ^ 2 ≤
        min (8 * turnPotential β (a + w) (r q) (r x)) (8 * turnPotential β a (r p) (r x)) :=
  ⟨max_le (eight_turnPotential_le_sq_of_descent_to_bottom hpq hpos hr hr' hA ha hdesc hq hx)
      (eight_turnPotential_le_sq_of_descent hpq hpos hr hr' hA hAw hdesc hp hx),
    le_min (sq_le_eight_turnPotential_of_descent_to_bottom hpq hpos hr hr' hA hAw hdesc hq hx)
      (sq_le_eight_turnPotential_of_descent hpq hpos hr hr' hA ha hdesc hp hx)⟩

/-- A rise from a bottom `r(p)` into a top `r(q)` with `a ≤ A ≤ a + w` has
`Ψ_a(r(p), r(q)) ≤ 0 ≤ Ψ_{a+w}(r(p), r(q))`. -/
theorem turnPotential_band_of_rise {r r' r'' A : ℝ → ℝ} {β a w p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y) (hAw : ∀ y ∈ Icc p q, A y ≤ a + w)
    (hrise : ∀ y ∈ Icc p q, 0 ≤ r' y) (hp : r' p = 0) (hq : r' q = 0) :
    turnPotential β a (r p) (r q) ≤ 0 ∧ 0 ≤ turnPotential β (a + w) (r p) (r q) := by
  have h1 := eight_turnPotential_le_sq_of_window hpq hpos hr hr' hA ha hrise hp
    (right_mem_Icc.2 hpq)
  have h2 := sq_le_eight_turnPotential_of_window hpq hpos hr hr' hA hAw hrise hp
    (right_mem_Icc.2 hpq)
  rw [hq, zero_pow two_ne_zero] at h1
  have h3 := sq_nonneg (r' q)
  constructor
  · linarith
  · nlinarith

/-- `Ψ_c(ρ, r) = Ψ_c(ρ, m) + Ψ_c(m, r)`. -/
theorem turnPotential_add (β c ρ m r : ℝ) :
    turnPotential β c ρ r = turnPotential β c ρ m + turnPotential β c m r := by
  unfold turnPotential
  ring

/-- `Ψ_{a+w}(ρ, r) - Ψ_a(σ, r) = w (r² - ρ²)/2 - Ψ_a(σ, ρ)`. -/
theorem turnPotential_window_sub (β a w ρ σ r : ℝ) :
    turnPotential β (a + w) ρ r - turnPotential β a σ r =
      w * (r ^ 2 - ρ ^ 2) / 2 - turnPotential β a σ ρ := by
  unfold turnPotential
  ring

/-- A descent from a top only reaches levels with `Θ_a(r(x), r(p)) ≥ 0`. -/
theorem turnPotential_nonneg_of_descent {r r' r'' A : ℝ → ℝ} {β a p q : ℝ} (hpq : p ≤ q)
    (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y)
    (hdesc : ∀ y ∈ Icc p q, r' y ≤ 0) (h0 : r' p = 0) {x : ℝ} (hx : x ∈ Icc p q) :
    0 ≤ turnPotential β a (r p) (r x) := by
  have h := sq_le_eight_turnPotential_of_descent hpq hpos hr hr' hA ha hdesc h0 hx
  nlinarith [sq_nonneg (r' x)]

/-- `Θ_a(r, ρ) = Ψ_a(ρ, r) ≤ 0` for `0 ≤ r ≤ ρ` when `β ≥ 0` and `β ρ^{2/3} ≤ a`. -/
theorem turnPotential_nonpos_of_edge {β a ρ r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r) (hrρ : r ≤ ρ)
    (hedge : β * ρ ^ (2 / 3 : ℝ) ≤ a) : turnPotential β a ρ r ≤ 0 := by
  have hρ : 0 ≤ ρ := hr.trans hrρ
  have hxy : r ^ (2 / 3 : ℝ) ≤ ρ ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hr hrρ (by norm_num)
  have hx0 : 0 ≤ r ^ (2 / 3 : ℝ) := Real.rpow_nonneg hr _
  unfold turnPotential
  rw [← rpow_two_thirds_pow_three hρ, ← rpow_two_thirds_pow_three hr,
    ← rpow_two_thirds_pow_four hρ, ← rpow_two_thirds_pow_four hr]
  set x := r ^ (2 / 3 : ℝ)
  set y := ρ ^ (2 / 3 : ℝ)
  have hy0 : 0 ≤ y := hx0.trans hxy
  have key : a * (x ^ 3 - y ^ 3) / 2 - 3 * β * (x ^ 4 - y ^ 4) / 8 =
      (a - β * y) * (x ^ 3 - y ^ 3) / 2 -
        β / 8 * ((y - x) ^ 2 * (y ^ 2 + 2 * x * y + 3 * x ^ 2)) := by
    ring
  have h3 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx0 hxy 3
  have t1 : (a - β * y) * (x ^ 3 - y ^ 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have t2 : 0 ≤ β / 8 * ((y - x) ^ 2 * (y ^ 2 + 2 * x * y + 3 * x ^ 2)) :=
    mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _)
      (by nlinarith [sq_nonneg x, sq_nonneg y, mul_nonneg hx0 hy0]))
  linarith

/-- A descent from a top at or below the zone edge stays at rest: if `r'(p) = 0`, `r' ≤ 0`,
`r'' = 4 r (A - β r^{2/3})` and `a ≤ A` on `[p, q]` and `β r(p)^{2/3} ≤ a`, then `r' = 0` on
`[p, q]`. -/
theorem deriv_eq_zero_of_descent_of_edge {r r' r'' A : ℝ → ℝ} {β a p q : ℝ} (hβ : 0 ≤ β)
    (hpq : p ≤ q) (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y)
    (hdesc : ∀ y ∈ Icc p q, r' y ≤ 0) (h0 : r' p = 0) (hedge : β * r p ^ (2 / 3 : ℝ) ≤ a)
    {x : ℝ} (hx : x ∈ Icc p q) : r' x = 0 := by
  have hanti : AntitoneOn r (Icc p q) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc p q) ?_ ?_ ?_
    · exact fun y hy ↦ (hr y hy).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun y hy ↦ (hr y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hr y (Ioo_subset_Icc_self hy)).deriv]
      exact hdesc y (Ioo_subset_Icc_self hy)
  have hle : r x ≤ r p := hanti (left_mem_Icc.2 hpq) hx hx.1
  have h1 := sq_le_eight_turnPotential_of_descent hpq hpos hr hr' hA ha hdesc h0 hx
  have h2 := turnPotential_nonpos_of_edge hβ (hpos x hx).le hle hedge
  have h3 : r' x ^ 2 ≤ 0 := by linarith
  exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _))

/-- A plateau at or below the zone edge cannot be left downward: under the hypotheses of
`deriv_eq_zero_of_descent_of_edge`, `r` is constant on `[p, q]`. -/
theorem eq_of_descent_of_edge {r r' r'' A : ℝ → ℝ} {β a p q : ℝ} (hβ : 0 ≤ β)
    (hpq : p ≤ q) (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y)
    (hdesc : ∀ y ∈ Icc p q, r' y ≤ 0) (h0 : r' p = 0) (hedge : β * r p ^ (2 / 3 : ℝ) ≤ a)
    {x : ℝ} (hx : x ∈ Icc p q) : r x = r p := by
  have hz : ∀ y ∈ Icc p q, r' y = 0 := fun y hy ↦
    deriv_eq_zero_of_descent_of_edge hβ hpq hpos hr hr' hA ha hdesc h0 hedge hy
  have hmono : MonotoneOn r (Icc p q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc p q) ?_ ?_ ?_
    · exact fun y hy ↦ (hr y hy).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun y hy ↦ (hr y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hr y (Ioo_subset_Icc_self hy)).deriv, hz y (Ioo_subset_Icc_self hy)]
  have hanti : AntitoneOn r (Icc p q) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc p q) ?_ ?_ ?_
    · exact fun y hy ↦ (hr y hy).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun y hy ↦ (hr y (Ioo_subset_Icc_self hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [(hr y (Ioo_subset_Icc_self hy)).deriv, hz y (Ioo_subset_Icc_self hy)]
  exact le_antisymm (hanti (left_mem_Icc.2 hpq) hx hx.1) (hmono (left_mem_Icc.2 hpq) hx hx.1)

/-- A descent from a top that moves somewhere starts above the zone edge:
`a < β r(p)^{2/3}`. -/
theorem lt_mul_rpow_of_descent_of_deriv_ne_zero {r r' r'' A : ℝ → ℝ} {β a p q : ℝ}
    (hβ : 0 ≤ β) (hpq : p ≤ q) (hpos : ∀ y ∈ Icc p q, 0 < r y)
    (hr : ∀ y ∈ Icc p q, HasDerivAt r (r' y) y)
    (hr' : ∀ y ∈ Icc p q, HasDerivAt r' (r'' y) y)
    (hA : ∀ y ∈ Icc p q, r'' y = 4 * r y * (A y - β * r y ^ (2 / 3 : ℝ)))
    (ha : ∀ y ∈ Icc p q, a ≤ A y)
    (hdesc : ∀ y ∈ Icc p q, r' y ≤ 0) (h0 : r' p = 0) {x : ℝ} (hx : x ∈ Icc p q)
    (hmove : r' x ≠ 0) : a < β * r p ^ (2 / 3 : ℝ) :=
  not_le.1 fun hedge ↦
    hmove (deriv_eq_zero_of_descent_of_edge hβ hpq hpos hr hr' hA ha hdesc h0 hedge hx)

end LiebThirringSum
