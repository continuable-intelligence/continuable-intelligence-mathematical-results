import RidgeDepthSeparation.Density
import RidgeDepthSeparation.Energy
import RidgeDepthSeparation.Counting
import RidgeDepthSeparation.Sanity

set_option autoImplicit false

/-!
# The lower bound for the oscillating radial function on the unit ball
-/

namespace RidgeDepthSeparation

open MeasureTheory

theorem energy_uniformBall {d : ℕ} (hd : 1 ≤ d) {m M : ℕ} (hm : 1 ≤ m) (hmM : m ≤ M)
    (q : Polynomial ℝ) (hq : q.degree < m) :
    ((M : ℝ) - m + 1) / (16 * M) ≤
      ∫ x : Space d, (1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * M * ‖x‖ ^ d) -
        q.eval (‖x‖ ^ 2)) ^ 2 ∂uniformBall d 1 := by
  have h := energy_bound hd hm hmM q hq
  have hV : 0 < volume.real (Metric.closedBall (0 : Space d) 1) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne'
      measure_closedBall_lt_top.ne
  have hcond : uniformBall d 1 = (volume (Metric.closedBall (0 : Space d) 1))⁻¹ •
      volume.restrict (Metric.closedBall 0 1) := rfl
  rw [hcond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, ← measureReal_def,
    ← div_eq_inv_mul, le_div_iff₀ hV]
  exact h

/-- Every sum of at most `A ^ d` ridge functions has squared error at least `225 / 4096` for the
oscillating radial function with `M = 256 A² d`, under the uniform law on the unit ball. -/
theorem unit_ball_ridge_bound (A d : ℕ) (hA : 1 ≤ A) (hd : 2 ≤ d) (r : ℕ) (hr : r ≤ A ^ d)
    (w : Fin r → Space d) (g : Fin r → ℝ → ℝ)
    (hg : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (uniformBall d 1)) :
    225 / 4096 ≤ ∫ x : Space d, (∑ j, g j (inner ℝ (w j) x) -
      (1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * (256 * A ^ 2 * d : ℕ) * ‖x‖ ^ d))) ^ 2
        ∂uniformBall d 1 := by
  set m := 16 * A ^ 2 * d with hm
  set M := 256 * A ^ 2 * d with hM
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hMm : M = 16 * m := by rw [hm, hM]; ring
  have hcount := sixteen_mul_pow_le_choose hA hd
  rw [← hm] at hcount
  set N := (m + d - 1).choose m
  have hR : RidgeStatement := ridge_uniform
  have h1 := hR.of_le (m := m) (r := r) (by omega : 1 ≤ d) (by omega)
    (φ := fun t => 1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * M * t ^ d)) (E := 15 / 256)
    (memLp_of_continuous 1 (by fun_prop)) (fun q hq => by
      refine le_trans ?_ (energy_uniformBall (by omega) hm1 (by omega : m ≤ M) q hq)
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      rw [hMm]
      push_cast
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith) w g hg
  have hN : (16 * r : ℝ) ≤ N := by exact_mod_cast (Nat.mul_le_mul_left 16 hr).trans hcount
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := Nat.choose_pos (by omega)
    exact_mod_cast this
  have h2 : (r / N : ℝ) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hN0 (by norm_num)]; linarith
  have h3 : ∀ x : Space d, (∑ j, g j (inner ℝ (w j) x) -
      (1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * M * ‖x‖ ^ d))) ^ 2 =
      (1 / 2 + 1 / 2 * Real.sin (2 * Real.pi * M * ‖x‖ ^ d) - ∑ j, g j (inner ℝ (w j) x)) ^ 2 :=
    fun x => by ring
  simp only [h3]
  refine le_trans ?_ h1
  linarith

end RidgeDepthSeparation
