import Mathlib
import HadwigerNelsonSeven.RealizedAnnulusArea

set_option autoImplicit false

/-!
# Covering of the unit annulus by the unit circles about centres near one direction

Second lemma of the realized annulus. Let `y0 = x + u(e0)`. A point `q` at distance `1 ± ρ` from
`y0`, at distance at least `δ` from `x` and from `x + 2 u(e0)`, lies on the unit circle about
`x + u(e)` for some `e` with `|e - e0| ≤ K ρ` (`exists_circleSum_near`); the constants `K`, `ρ1`
depend on `δ` only.

The law is exact. With `z = q - y0`, `a = ⟪z, u(e0)⟫`, `b = ⟪z, u(e0 + π/2)⟫` and `N = |z|² - 1`,
the defect of the circle equation along `e0 + h` is `N + 2 (a + 1) (1 - cos h) - 2 b sin h`
(`circle_defect_shift`), and the product of the squared distances from `q` to the two exceptional
points `x`, `x + 2 u(e0)` is `N² + 4 b²` (`dist_sq_mul_dist_sq`). Off the two discs `|b|` is
bounded below, so the defect changes sign between `e0 - h` and `e0 + h` with `h = K ρ`, and the
intermediate value theorem gives the root (`exists_root_circle_defect`).
-/

namespace HadwigerNelsonSeven

open Real Set

theorem add_unitVec_coord_zero (x : Plane) (t : ℝ) : (x + unitVec t) 0 = x 0 + cos t := by
  simp [unitVec]

theorem add_unitVec_coord_one (x : Plane) (t : ℝ) : (x + unitVec t) 1 = x 1 + sin t := by
  simp [unitVec]

theorem add_two_unitVec_coord_zero (x : Plane) (t : ℝ) :
    (x + (2 : ℝ) • unitVec t) 0 = x 0 + 2 * cos t := by
  simp [unitVec]

theorem add_two_unitVec_coord_one (x : Plane) (t : ℝ) :
    (x + (2 : ℝ) • unitVec t) 1 = x 1 + 2 * sin t := by
  simp [unitVec]

/-- **Exact form of the circle defect along a rotation of the first direction.** -/
theorem circle_defect_shift (q x : Plane) (e0 h : ℝ) :
    dist q (x + unitVec (e0 + h)) ^ 2 - 1 =
      (dist q (x + unitVec e0) ^ 2 - 1) +
        2 * ((q 0 - x 0 - cos e0) * cos e0 + (q 1 - x 1 - sin e0) * sin e0 + 1) * (1 - cos h) -
        2 * ((q 1 - x 1 - sin e0) * cos e0 - (q 0 - x 0 - cos e0) * sin e0) * sin h := by
  simp only [dist_sq, add_unitVec_coord_zero, add_unitVec_coord_one, cos_add, sin_add]
  linear_combination ((1 - cos h) ^ 2 + sin h ^ 2) * sin_sq_add_cos_sq e0 + sin_sq_add_cos_sq h

/-- **Product of the squared distances to the two exceptional points.** -/
theorem dist_sq_mul_dist_sq (q x : Plane) (e0 : ℝ) :
    dist q x ^ 2 * dist q (x + (2 : ℝ) • unitVec e0) ^ 2 =
      (dist q (x + unitVec e0) ^ 2 - 1) ^ 2 +
        4 * ((q 1 - x 1 - sin e0) * cos e0 - (q 0 - x 0 - cos e0) * sin e0) ^ 2 := by
  simp only [dist_sq, add_unitVec_coord_zero, add_unitVec_coord_one, add_two_unitVec_coord_zero,
    add_two_unitVec_coord_one]
  linear_combination (sin e0 ^ 2 + cos e0 ^ 2 + 1 -
    2 * ((q 0 - x 0 - cos e0) ^ 2 + (q 1 - x 1 - sin e0) ^ 2)) * sin_sq_add_cos_sq e0

/-- The coordinates of `z = q - y0` in the frame `u(e0)`, `u(e0 + π/2)` have the norm of `z`. -/
theorem frame_sq_add_sq (q x : Plane) (e0 : ℝ) :
    ((q 0 - x 0 - cos e0) * cos e0 + (q 1 - x 1 - sin e0) * sin e0) ^ 2 +
      ((q 1 - x 1 - sin e0) * cos e0 - (q 0 - x 0 - cos e0) * sin e0) ^ 2 =
      dist q (x + unitVec e0) ^ 2 := by
  simp only [dist_sq, add_unitVec_coord_zero, add_unitVec_coord_one]
  linear_combination ((q 0 - x 0 - cos e0) ^ 2 + (q 1 - x 1 - sin e0) ^ 2) * sin_sq_add_cos_sq e0

theorem abs_sq_sub_one_le {D ρ : ℝ} (hD0 : 0 ≤ D) (h : |D - 1| ≤ ρ) (hρ : ρ ≤ 1) :
    |D ^ 2 - 1| ≤ 3 * ρ := by
  have h1 := abs_le.1 h
  rw [abs_le]
  constructor <;> nlinarith

theorem abs_add_one_le_three {a b D ρ : ℝ} (h : a ^ 2 + b ^ 2 = D ^ 2) (hD0 : 0 ≤ D)
    (hD : D ≤ 1 + ρ) (hρ : ρ ≤ 1) : |a + 1| ≤ 3 := by
  have h4 : a ^ 2 ≤ 4 := by nlinarith [sq_nonneg b]
  rw [abs_le]
  constructor <;> nlinarith

theorem le_abs_of_dist_prod {P N b d ρ : ℝ} (hprod : P = N ^ 2 + 4 * b ^ 2) (hP : d ^ 2 * d ^ 2 ≤ P)
    (hN : |N| ≤ 3 * ρ) (hρ : 0 < ρ) (hρd : ρ ≤ (d ^ 2 / 4) ^ 2 / 36) (hd : 0 < d) (hd1 : d ≤ 1) :
    d ^ 2 / 4 ≤ |b| := by
  have hd2 : d ^ 2 ≤ 1 := by nlinarith
  have hρX : ρ ≤ d ^ 2 * d ^ 2 / 576 := by linarith
  have hρ1 : ρ ≤ 1 / 576 := by nlinarith
  have hN2 : N ^ 2 ≤ 9 * ρ ^ 2 := by
    have h1 := sq_abs N
    have h2 := abs_nonneg N
    nlinarith
  have hρ2 : ρ ^ 2 ≤ d ^ 2 * d ^ 2 / 576 * (1 / 576) := by
    have := mul_le_mul hρX hρ1 hρ.le (by positivity)
    nlinarith
  have hsq : (d ^ 2 / 4) ^ 2 ≤ b ^ 2 := by nlinarith
  have := sq_le_sq.1 hsq
  rwa [abs_of_pos (by positivity : (0 : ℝ) < d ^ 2 / 4)] at this

theorem eq_one_of_sq_eq_one {D : ℝ} (h0 : 0 ≤ D) (h : D ^ 2 = 1) : D = 1 := by
  nlinarith

/-- **Root of the circle defect.** If the odd coefficient `b` dominates, the defect
`N + 2 (a + 1) (1 - cos t) - 2 b sin t` has a root with `|t| ≤ (6 / m) ρ`. -/
theorem exists_root_circle_defect {N a b m ρ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hbm : m ≤ |b|)
    (hρ : 0 < ρ) (hρm : ρ ≤ m ^ 2 / 36) (hN : |N| ≤ 3 * ρ) (ha : |a + 1| ≤ 3) :
    ∃ t, |t| ≤ 6 / m * ρ ∧ N + 2 * (a + 1) * (1 - cos t) - 2 * b * sin t = 0 := by
  obtain ⟨h, hh⟩ : ∃ h, h = 6 / m * ρ := ⟨_, rfl⟩
  rw [← hh]
  have hhm : h * m = 6 * ρ := by rw [hh]; field_simp
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  have hhm6 : h ≤ m / 6 := by nlinarith
  have hh2 : h ^ 2 ≤ ρ := by nlinarith
  have hpi : h ≤ π / 2 := by nlinarith [pi_gt_three]
  have hsin : h / 2 ≤ sin h := by
    have h1 := mul_le_sin hh0 hpi
    have h2 : h / 2 ≤ 2 / π * h := by
      rw [div_mul_eq_mul_div, le_div_iff₀ pi_pos]
      nlinarith [pi_le_four]
    linarith
  have hcos : 1 - cos h ≤ h ^ 2 / 2 := by
    have := one_sub_sq_div_two_le_cos (x := h)
    linarith
  have hcos0 : 0 ≤ 1 - cos h := by linarith [cos_le_one h]
  set f : ℝ → ℝ := fun t => N + 2 * (a + 1) * (1 - cos t) - 2 * b * sin t with hf
  have hfc : Continuous f := by fun_prop
  have hE : |N + 2 * (a + 1) * (1 - cos h)| ≤ 6 * ρ := by
    have h1 : |2 * (a + 1) * (1 - cos h)| ≤ 3 * ρ := by
      rw [abs_mul, abs_mul, abs_of_nonneg hcos0, abs_two]
      nlinarith [abs_nonneg (a + 1)]
    calc |N + 2 * (a + 1) * (1 - cos h)| ≤ |N| + |2 * (a + 1) * (1 - cos h)| := abs_add_le _ _
      _ ≤ 6 * ρ := by linarith
  have hfp : f h = N + 2 * (a + 1) * (1 - cos h) - 2 * b * sin h := rfl
  have hfn : f (-h) = N + 2 * (a + 1) * (1 - cos h) + 2 * b * sin h := by
    simp only [hf, cos_neg, sin_neg]
    ring
  have hmem : (0 : ℝ) ∈ uIcc (f (-h)) (f h) := by
    rw [mem_uIcc, hfp, hfn]
    have hE' := abs_le.1 hE
    rcases le_or_gt 0 b with hb | hb
    · have hb' : m ≤ b := by rwa [abs_of_nonneg hb] at hbm
      have : m * (h / 2) ≤ b * sin h := mul_le_mul hb' hsin (by positivity) hb
      right
      constructor <;> nlinarith
    · have hb' : m ≤ -b := by rwa [abs_of_neg hb] at hbm
      have : m * (h / 2) ≤ -b * sin h := mul_le_mul hb' hsin (by positivity) (by linarith)
      left
      constructor <;> nlinarith
  obtain ⟨t, ht, hft⟩ := intermediate_value_uIcc hfc.continuousOn hmem
  rw [uIcc_of_le (by linarith)] at ht
  exact ⟨t, abs_le.2 ⟨ht.1, ht.2⟩, hft⟩

/-- **Covering of the annulus by circles about centres near `e0`**. For `δ > 0` there are
`K, ρ1 > 0` such that every `q` with `|dist q y0 - 1| ≤ ρ ≤ ρ1`, `y0 = x + u(e0)`, at distance at
least `δ` from `x` and from `x + 2 u(e0)`, is `circleSum x p` with `|p 0 - e0| ≤ K ρ` and
`p 1 ∈ (0, 2π]`. -/
theorem exists_circleSum_near {δ : ℝ} (hδ : 0 < δ) :
    ∃ K ρ1 : ℝ, 0 < K ∧ 0 < ρ1 ∧ ∀ (x : Plane) (e0 ρ : ℝ) (q : Plane), 0 < ρ → ρ ≤ ρ1 →
      |dist q (x + unitVec e0) - 1| ≤ ρ → δ ≤ dist q x →
      δ ≤ dist q (x + (2 : ℝ) • unitVec e0) →
      ∃ p : Fin 2 → ℝ, |p 0 - e0| ≤ K * ρ ∧ p 1 ∈ Ioc 0 (2 * π) ∧ circleSum x p = q := by
  obtain ⟨d, hd⟩ : ∃ d, d = min δ 1 := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact lt_min hδ one_pos
  have hd1 : d ≤ 1 := by rw [hd]; exact min_le_right _ _
  have hdδ : d ≤ δ := by rw [hd]; exact min_le_left _ _
  have hm : 0 < d ^ 2 / 4 := by positivity
  have hm1 : d ^ 2 / 4 ≤ 1 := by nlinarith
  refine ⟨6 / (d ^ 2 / 4), (d ^ 2 / 4) ^ 2 / 36, by positivity, by positivity, ?_⟩
  intro x e0 ρ q hρ hρ1 hann hx h2x
  have hD := abs_le.1 hann
  have hD0 : 0 ≤ dist q (x + unitVec e0) := dist_nonneg
  have hρ1' : ρ ≤ 1 := by
    have hd2 : d ^ 2 / 4 ≤ 1 / 4 := by nlinarith
    have : (d ^ 2 / 4) ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
    linarith
  have hN := abs_sq_sub_one_le hD0 hann hρ1'
  have ha := abs_add_one_le_three (frame_sq_add_sq q x e0) hD0 (by linarith) hρ1'
  have hp : d ^ 2 * d ^ 2 ≤ dist q x ^ 2 * dist q (x + (2 : ℝ) • unitVec e0) ^ 2 := by
    have hx' : d ≤ dist q x := hdδ.trans hx
    have h2x' : d ≤ dist q (x + (2 : ℝ) • unitVec e0) := hdδ.trans h2x
    gcongr
  have hb := le_abs_of_dist_prod (dist_sq_mul_dist_sq q x e0) hp hN hρ hρ1 hd0 hd1
  obtain ⟨t, ht, hroot⟩ := exists_root_circle_defect hm hm1 hb hρ hρ1 hN ha
  have hdist : dist q (x + unitVec (e0 + t)) = 1 := by
    have h1 : dist q (x + unitVec (e0 + t)) ^ 2 = 1 := by
      linear_combination circle_defect_shift q x e0 t + hroot
    exact eq_one_of_sq_eq_one dist_nonneg h1
  have hw : ‖q - (x + unitVec (e0 + t))‖ = 1 := by rwa [← dist_eq_norm]
  obtain ⟨θ, hθ, hθw⟩ := exists_unitVec_eq hw
  refine ⟨![e0 + t, θ], ?_, ?_, ?_⟩
  · simpa using ht
  · simpa using hθ
  · simp only [circleSum, Matrix.cons_val_zero, Matrix.cons_val_one, hθw]
    abel

end HadwigerNelsonSeven
