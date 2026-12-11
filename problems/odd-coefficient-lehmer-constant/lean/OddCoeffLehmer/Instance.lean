import OddCoeffLehmer.Bound
import OddCoeffLehmer.Factor

set_option autoImplicit false

/-!
The method with `F = φ_T` for one integer polynomial `T` whose roots are all real in `[0, 1/4]`:
a bound `|T| ≤ B_T` on `[0, 1/4]` gives `log M(f) ≥ c n/(n+1)` whenever `4 c deg T ≤ -log B_T`
and `c ≤ log 2` (Proposition 7 of the note). Proposition 8 (credit: Borwein, Dobrowolski and
Mossinghoff, Ann. of Math. 166 (2007), Corollary 3.4): `T = t ^ 4 (1 - 4t)` gives the constant
`(log 5)/4`.
-/

open Polynomial Real

namespace OddCoeffLehmer

/-- Proposition 7: Proposition 6 for `F = φ_T`. -/
theorem logMahler_ge_of_sup (T : ℤ[X]) (hT : 0 < T.natDegree) (BT c : ℝ) (hBT : 0 < BT)
    (hroots : ∀ t : ℂ, (T.map (Int.castRingHom ℂ)).eval t = 0 →
      ∃ r : ℝ, t = r ∧ 0 ≤ r ∧ r ≤ 1 / 4)
    (hsup : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → |(T.map (Int.castRingHom ℝ)).eval t| ≤ BT)
    (hc : c * (4 * T.natDegree) ≤ -log BT) (hc2 : c ≤ log 2) :
    ∀ f : ℤ[X], OddCoeffs f → NoCyclotomicFactor f →
      c * ((f.natDegree : ℝ) / ((f.natDegree : ℝ) + 1)) ≤ logMahler f := by
  have hT0 : T ≠ 0 := by rintro rfl; simp at hT
  have hdeg := natDegree_phi T hT0
  set m := T.natDegree
  have hcircle : ∀ z : ℂ, ‖z‖ = 1 →
      ‖((phi T).map (Int.castRingHom ℂ)).eval z‖ ≤ 16 ^ m * BT := by
    intro z hz
    rw [norm_eval_map_phi_circle T z hz]
    have hre := Complex.abs_re_le_norm z
    rw [hz] at hre
    have h1 := (abs_le.mp hre).1
    have h2 := (abs_le.mp hre).2
    exact mul_le_mul_of_nonneg_left (hsup _ (by linarith) (by linarith)) (by positivity)
  refine logMahler_ge_of_aux (phi T) (4 * m) (16 ^ m * BT) c (by omega) (by positivity)
    (norm_eq_one_of_phi_root T hT0 hroots)
    (norm_eval_le_of_circle _ _ hcircle) (fun z hz => by rw [hdeg]; exact eval_map_phi_inv T z hz)
    (fun f hf => ?_) ?_ hc2
  · obtain ⟨H, hH⟩ := phi_expand_congr f hf T
    refine ⟨H, ?_⟩
    rwa [show (2 : ℤ) ^ (4 * m) = 16 ^ m by rw [pow_mul]; norm_num]
  · rw [hdeg, log_mul (by positivity) hBT.ne', log_pow,
      show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    push_cast
    nlinarith

/-- `t ^ 4 (1 - 4t)` as an integer polynomial. -/
noncomputable def bdmT : ℤ[X] := X ^ 4 * (1 - C 4 * X)

theorem natDegree_bdmT : bdmT.natDegree = 5 := by
  unfold bdmT
  compute_degree!

/-- Proposition 8 (BDM 2007, Corollary 3.4, reproved, with credit):
`log M(f) ≥ (log 5 / 4) n/(n+1)`. -/
theorem bdm_route_check : ∀ f : ℤ[X], OddCoeffs f → NoCyclotomicFactor f →
    log 5 / 4 * ((f.natDegree : ℝ) / ((f.natDegree : ℝ) + 1)) ≤ logMahler f := by
  refine logMahler_ge_of_sup bdmT (by rw [natDegree_bdmT]; norm_num) (1 / 3125) _
    (by norm_num) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [bdmT, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_sub,
      Polynomial.map_one, map_C, eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C] at ht
    rcases mul_eq_zero.mp ht with h | h
    · exact ⟨0, by simpa using pow_eq_zero_iff (n := 4) (by norm_num) |>.mp h, le_rfl,
        by norm_num⟩
    · refine ⟨1 / 4, ?_, by norm_num, le_rfl⟩
      have : ((Int.castRingHom ℂ) 4 : ℂ) = 4 := by simp
      rw [this] at h
      push_cast
      linear_combination (-1 / 4 : ℂ) * h
  · intro t h0 h1
    simp only [bdmT, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_sub,
      Polynomial.map_one, map_C, eval_mul, eval_pow, eval_X, eval_sub, eval_one, eval_C]
    have h4 : ((Int.castRingHom ℝ) 4 : ℝ) = 4 := by simp
    rw [h4, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
    nlinarith [mul_nonneg (sq_nonneg (t - 1 / 5))
      (show (0 : ℝ) ≤ 4 * t ^ 3 + 3 / 5 * t ^ 2 + 2 / 25 * t + 1 / 125 by positivity)]
  · rw [natDegree_bdmT, show (1 / 3125 : ℝ) = (5 ^ 5)⁻¹ by norm_num, log_inv, log_pow]
    push_cast
    linarith
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), mul_comm, ← log_rpow (by norm_num)]
    exact log_le_log (by norm_num) (by norm_num)

end OddCoeffLehmer
