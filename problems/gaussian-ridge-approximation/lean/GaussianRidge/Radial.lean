import GaussianRidge.Polar
import GaussianRidge.Moments
import GaussianRidge.Cond

set_option autoImplicit false

/-!
# Radial functions against powers of a direction
-/

namespace GaussianRidge

open MeasureTheory Polynomial

variable {d : ℕ}

/-- Odd functions have integral zero. -/
theorem integral_odd {f : Space d → ℝ} (hf : ∀ x, f (-x) = -f x) : ∫ x, f x ∂gauss d = 0 := by
  have h : (gauss d).map (LinearIsometryEquiv.neg ℝ : Space d ≃ₗᵢ[ℝ] Space d) = gauss d :=
    ProbabilityTheory.stdGaussian_map _
  have h1 : ∫ x, f x ∂gauss d = ∫ x, f (-x) ∂gauss d := by
    conv_lhs => rw [← h]
    exact integral_map_equiv (LinearIsometryEquiv.neg ℝ :
      Space d ≃ₗᵢ[ℝ] Space d).toHomeomorph.toMeasurableEquiv f
  simp only [hf, integral_neg] at h1
  linarith

theorem integral_inner_pow_succ {v : Space d} (hv : ‖v‖ = 1) (k : ℕ) :
    ∫ x, inner ℝ v x ^ (2 * (k + 1)) ∂gauss d =
      (2 * k + 1) * ∫ x, inner ℝ v x ^ (2 * k) ∂gauss d := by
  have h1 := integral_inner hv (X ^ (2 * (k + 1)) : ℝ[X])
  have h2 := integral_inner hv (X ^ (2 * k) : ℝ[X])
  have h3 := stein (X ^ (2 * k + 1))
  simp only [eval_pow, eval_X] at h1 h2 h3
  rw [h1, h2]
  calc ∫ s, s ^ (2 * (k + 1)) ∂γ = ∫ s, s * s ^ (2 * k + 1) ∂γ := by congr 1 with s; ring
    _ = _ := by
      rw [h3, ← integral_const_mul]
      congr 1 with s
      simp

theorem integral_inner_pow (hd : 1 ≤ d) {v : Space d} (hv : ‖v‖ = 1) (k : ℕ) :
    ∫ x, inner ℝ v x ^ (2 * k) ∂gauss d =
      sphereMoment d k * ∫ x : Space d, ‖x‖ ^ (2 * k) ∂gauss d := by
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  induction k with
  | zero => simp [sphereMoment_zero]
  | succ k ih =>
    rw [integral_inner_pow_succ hv, integral_norm_pow_succ hd, sphereMoment_succ, ih]
    field_simp

theorem sphMean_inner_pow (hd : 1 ≤ d) {v : Space d} (hv : ‖v‖ = 1) (k : ℕ) :
    sphMean (fun x : Space d => inner ℝ v x ^ (2 * k)) = sphereMoment d k := by
  have h := integral_radial_mul hd (fun _ => 1) (P := fun x : Space d => inner ℝ v x ^ (2 * k))
    (k := 2 * k) fun r x _ => by rw [real_inner_smul_right, mul_pow]
  simp only [one_mul] at h
  rw [integral_inner_pow hd hv] at h
  exact (mul_right_cancel₀ (integral_norm_pow_pos hd k).ne' h).symm

/-- `E[F ⟨v, x⟩^(2k)] = K_(2k) E[F ‖x‖^(2k)]` for a radial function `F`. -/
theorem integral_radial_inner_pow (hd : 1 ≤ d) (φ : ℝ → ℝ) {v : Space d} (hv : ‖v‖ = 1) (k : ℕ) :
    ∫ x, φ ‖x‖ * inner ℝ v x ^ (2 * k) ∂gauss d =
      sphereMoment d k * ∫ x, φ ‖x‖ * ‖x‖ ^ (2 * k) ∂gauss d := by
  rw [integral_radial_mul hd φ (P := fun x : Space d => inner ℝ v x ^ (2 * k)) (k := 2 * k)
    fun r x _ => by rw [real_inner_smul_right, mul_pow], sphMean_inner_pow hd hv]

/-- The radial part of `H_{2m}(⟨v, x⟩)`, as a polynomial in `‖x‖²`. -/
noncomputable def rad (d m : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (m + 1), C ((her (2 * m)).coeff (2 * k) * sphereMoment d k) * X ^ k

theorem natDegree_rad_le (d m : ℕ) : (rad d m).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hk)

theorem coeff_rad (d m : ℕ) : (rad d m).coeff m = sphereMoment d m := by
  rw [rad, finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add, coeff_C_mul,
    coeff_X_pow, if_pos rfl, coeff_her_self]
  · ring
  · intro k hk
    rw [coeff_C_mul, coeff_X_pow, if_neg (by simp at hk; omega), mul_zero]

theorem her_even_eval (m : ℕ) (s : ℝ) :
    (her (2 * m)).eval s = ∑ k ∈ Finset.range (m + 1), (her (2 * m)).coeff (2 * k) * s ^
      (2 * k) := by
  rw [eval_eq_sum_range, natDegree_her]
  have h : ∀ n : ℕ, (∑ k ∈ Finset.range (2 * n + 1), (her (2 * m)).coeff k * s ^ k) =
      ∑ k ∈ Finset.range (n + 1), (her (2 * m)).coeff (2 * k) * s ^ (2 * k) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ _ (n + 1), coeff_her_odd
          (n := 2 * m) (k := 2 * n + 1) (by exact ⟨m + n, by ring⟩)]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
      ring
  exact h m

/-- A radial function pairs with `H_{2m}(⟨v, x⟩)` as with its radial part. -/
theorem integral_radial_her (hd : 1 ≤ d) {φ : ℝ → ℝ}
    (hφ : MemLp (fun x : Space d => φ ‖x‖) 2 (gauss d)) {v : Space d} (hv : ‖v‖ = 1) (m : ℕ) :
    ∫ x, φ ‖x‖ * (her (2 * m)).eval (inner ℝ v x) ∂gauss d =
      ∫ x, φ ‖x‖ * (rad d m).eval (‖x‖ ^ 2) ∂gauss d := by
  simp only [her_even_eval, rad, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X,
    Finset.mul_sum, ← pow_mul]
  rw [integral_finsetSum _ fun k _ => int_mul hφ ((memLp_ridge_pow v _).const_mul _),
    integral_finsetSum _ fun k _ => int_mul hφ ((memLp_norm_pow _).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := integral_radial_inner_pow hd φ hv k
  calc ∫ x, φ ‖x‖ * ((her (2 * m)).coeff (2 * k) * inner ℝ v x ^ (2 * k)) ∂gauss d
      = (her (2 * m)).coeff (2 * k) * ∫ x, φ ‖x‖ * inner ℝ v x ^ (2 * k) ∂gauss d := by
        rw [← integral_const_mul]; congr 1 with x; ring
    _ = _ := by
        rw [h, ← mul_assoc, ← integral_const_mul]; congr 1 with x; ring

/-- The radial part is orthogonal to the radial polynomials of smaller degree. -/
theorem integral_poly_rad (hd : 1 ≤ d) {m : ℕ} {q : ℝ[X]} (hq : q.degree < m) :
    ∫ x : Space d, q.eval (‖x‖ ^ 2) * (rad d m).eval (‖x‖ ^ 2) ∂gauss d = 0 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  set v : Space d := EuclideanSpace.single ⟨0, hd⟩ 1 with hvd
  have hv : ‖v‖ = 1 := by simp [hvd]
  have h := integral_radial_her hd (φ := fun r => q.eval (r ^ 2)) (memLp_radial_poly q) hv m
  rw [← h]
  obtain ⟨P, hP1, -, hP⟩ := cond_radial hv (le_refl q.natDegree)
  have h1 := hP.2 (fun s => (her (2 * m)).eval s) (memLp_ridge_poly v _)
  have h2 := integral_inner hv (her (2 * m) * P)
  simp only [eval_mul] at h2
  have h3 : P.degree < (2 * m : ℕ) := by
    refine (degree_le_of_natDegree_le hP1).trans_lt ?_
    rw [degree_eq_natDegree hq0] at hq
    have : q.natDegree < m := by exact_mod_cast hq
    exact_mod_cast (by omega : 2 * q.natDegree < 2 * m)
  rw [← integral_her_mul_of_lt h3, ← h2, ← h1]
  congr 1 with x; ring

/-- A ridge function pairs with the radial part of order `2m` through its Hermite coefficient. -/
theorem integral_ridge_rad (hd : 1 ≤ d) {v : Space d} (hv : ‖v‖ = 1) (m : ℕ) {g : ℝ → ℝ}
    (hg : MemLp (fun x => g (inner ℝ v x)) 2 (gauss d)) :
    ∫ x, g (inner ℝ v x) * (rad d m).eval (‖x‖ ^ 2) ∂gauss d =
      sphereMoment d m * ∫ x, g (inner ℝ v x) * (her (2 * m)).eval (inner ℝ v x) ∂gauss d := by
  obtain ⟨Q, hQ1, hQ2, hQ⟩ := cond_radial hv (natDegree_rad_le d m)
  rw [hQ.eq_her hv hQ1 ?_ hg, hQ2, coeff_rad]
  intro p hp
  have hmem : MemLp (fun x : Space d => (rad d m).eval (‖x‖ ^ 2)) 2 (gauss d) :=
    memLp_radial_poly _
  have key : ∀ j < 2 * m, ∫ x, inner ℝ v x ^ j * (rad d m).eval (‖x‖ ^ 2) ∂gauss d = 0 := by
    intro j hj
    rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
    · have h1 := integral_radial_inner_pow hd (fun r => (rad d m).eval (r ^ 2)) hv k
      have h2 := integral_poly_rad hd (m := m) (q := X ^ k) (by
        rw [degree_X_pow]; exact_mod_cast (by omega : k < m))
      simp only [eval_pow, eval_X, ← pow_mul] at h2
      rw [show (fun x => inner ℝ v x ^ (2 * k) * (rad d m).eval (‖x‖ ^ 2)) = fun x =>
        (rad d m).eval (‖x‖ ^ 2) * inner ℝ v x ^ (2 * k) from funext fun x => mul_comm _ _, h1,
        ← mul_zero (sphereMoment d k), ← h2]
      congr 2 with x
      ring
    · refine integral_odd fun x => ?_
      rw [inner_neg_right, norm_neg, Odd.neg_pow ⟨k, rfl⟩]
      ring
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hp1 : p.natDegree < 2 * m := by
    rw [degree_eq_natDegree hp0] at hp
    exact_mod_cast hp
  simp only [eval_eq_sum_range' hp1, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => int_mul ((memLp_ridge_pow v j).const_mul _) hmem]
  refine Finset.sum_eq_zero fun j hj => ?_
  simp only [mul_assoc]
  rw [integral_const_mul, key j (by simpa using hj), mul_zero]

end GaussianRidge
