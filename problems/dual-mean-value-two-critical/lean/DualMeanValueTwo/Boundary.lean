import DualMeanValueTwo.Ode

set_option autoImplicit false

/-!
# The mode bound from its boundary circle

`ModeBound K M` asks `|q(x)| ≥ 1`, `q = 1 + S_{M,K}`, on the closed disk with diameter
`[0, D]`, `D = (K+M)/K`. With `z = x/D` the coefficients of `q` become
`e_j = c_j D^j`, which decrease in `j` (`e_{j+1}/e_j = (K-j)(K+M)/((K+M-j)K) ≤ 1`), so by the
Eneström–Kakeya argument (`ek_ne_zero`) `q` has no zero in the open disk (where `|z| < 1`).
Then `1/q` is analytic on a neighbourhood of the closed disk as soon as `q ≠ 0` on the circle,
and the maximum modulus principle reduces `ModeBound K M` to the boundary circle
(`modeBound_of_sphere`): one real parameter instead of two.
-/

namespace DualMeanValueTwo

open Finset Metric

/-- The telescoped form of `(1 - z) ∑_{j ≤ N} e_j z^j`. -/
lemma ek_identity (e : ℕ → ℝ) (z : ℂ) (N : ℕ) :
    (1 - z) * ∑ j ∈ range (N + 1), (e j : ℂ) * z ^ j
      = (e 0 : ℂ) - ∑ j ∈ range N, ((e j - e (j + 1) : ℝ) : ℂ) * z ^ (j + 1)
        - (e N : ℂ) * z ^ (N + 1) := by
  induction N with
  | zero => simp; ring
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ]
    push_cast
    ring

/-- Eneström–Kakeya: a polynomial with real coefficients `e_0 ≥ e_1 ≥ ... ≥ e_N > 0` has no
zero in the open unit disk. -/
lemma ek_ne_zero (e : ℕ → ℝ) (N : ℕ) (hN : 0 < e N) (hmono : ∀ j < N, e (j + 1) ≤ e j)
    (z : ℂ) (hz : ‖z‖ < 1) : ∑ j ∈ range (N + 1), (e j : ℂ) * z ^ j ≠ 0 := by
  intro hS
  have hid := ek_identity e z N
  rw [hS, mul_zero] at hid
  have h1 : ((e 0 : ℝ) : ℂ) = ∑ j ∈ range N, ((e j - e (j + 1) : ℝ) : ℂ) * z ^ (j + 1)
      + (e N : ℂ) * z ^ (N + 1) := by linear_combination -hid
  have hnorm : ‖((e 0 : ℝ) : ℂ)‖
      ≤ ∑ j ∈ range N, (e j - e (j + 1)) * ‖z‖ ^ (j + 1) + e N * ‖z‖ ^ (N + 1) := by
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j hj => ?_))
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (hmono j (Finset.mem_range.mp hj)))]
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have hsum : ∑ j ∈ range N, (e j - e (j + 1)) * ‖z‖ ^ (j + 1)
      ≤ ∑ j ∈ range N, (e j - e (j + 1)) := by
    apply Finset.sum_le_sum
    intro j hj
    have h0 := sub_nonneg.mpr (hmono j (Finset.mem_range.mp hj))
    have hp : ‖z‖ ^ (j + 1) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
    nlinarith
  have htel : ∑ j ∈ range N, (e j - e (j + 1)) = e 0 - e N := Finset.sum_range_sub' e N
  have hlast : e N * ‖z‖ ^ (N + 1) < e N := by
    have : ‖z‖ ^ (N + 1) < 1 := pow_lt_one₀ (norm_nonneg _) hz (by omega)
    nlinarith
  have he0 : e 0 ≤ ‖((e 0 : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
  linarith

/-- The real coefficient ratio: `(M+K-j) c_{j+1} = (K-j) c_j`, `c_j = C(K,j)/C(M+K,j)`. -/
lemma rc_succ (K M j : ℕ) (hj : j < K) :
    ((M : ℝ) + K - j) * ((K.choose (j + 1) : ℝ) / ((M + K).choose (j + 1) : ℝ))
      = ((K : ℝ) - j) * ((K.choose j : ℝ) / ((M + K).choose j : ℝ)) := by
  have h := qc_succ K M j hj
  unfold qc at h
  have e : ((((M : ℝ) + K - j) * ((K.choose (j + 1) : ℝ) / ((M + K).choose (j + 1) : ℝ)) : ℝ) : ℂ)
      = ((((K : ℝ) - j) * ((K.choose j : ℝ) / ((M + K).choose j : ℝ)) : ℝ) : ℂ) := by
    push_cast; exact h
  exact_mod_cast e

/-- The scaled coefficients `e_j = c_j D^j`, `D = (K+M)/K`. -/
noncomputable def ec (K M j : ℕ) : ℝ :=
  (K.choose j : ℝ) / ((M + K).choose j : ℝ) * (((K : ℝ) + M) / K) ^ j

lemma ec_pos (K M : ℕ) (hK : 1 ≤ K) : 0 < ec K M K := by
  unfold ec
  have h1 : (0 : ℝ) < ((M + K).choose K : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h2 : (0 : ℝ) < ((K : ℝ) + M) / K := by positivity
  rw [Nat.choose_self, Nat.cast_one]
  positivity

lemma ec_succ_le (K M j : ℕ) (hK : 1 ≤ K) (hj : j < K) : ec K M (j + 1) ≤ ec K M j := by
  unfold ec
  set r0 := (K.choose j : ℝ) / ((M + K).choose j : ℝ)
  set r1 := (K.choose (j + 1) : ℝ) / ((M + K).choose (j + 1) : ℝ)
  set D := ((K : ℝ) + M) / K
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hjK : (j : ℝ) < K := by exact_mod_cast hj
  have hr0 : 0 ≤ r0 := by positivity
  have hr1 : 0 ≤ r1 := by positivity
  have hD : 0 < D := by positivity
  have hrec := rc_succ K M j hj
  have hnj : (0 : ℝ) < (M : ℝ) + K - j := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  -- (K - j) D ≤ M + K - j
  have hKD : ((K : ℝ) - j) * D ≤ (M : ℝ) + K - j := by
    have e : ((K : ℝ) - j) * D = ((K : ℝ) - j) * (K + M) / K := by
      simp only [D]; ring
    rw [e, div_le_iff₀ hK0]
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith
  -- r1 D ≤ r0
  have key : r1 * D ≤ r0 := by
    have h2 : ((M : ℝ) + K - j) * (r1 * D) ≤ ((M : ℝ) + K - j) * r0 := by
      calc ((M : ℝ) + K - j) * (r1 * D) = (((M : ℝ) + K - j) * r1) * D := by ring
        _ = (((K : ℝ) - j) * r0) * D := by rw [hrec]
        _ = r0 * (((K : ℝ) - j) * D) := by ring
        _ ≤ r0 * ((M : ℝ) + K - j) := mul_le_mul_of_nonneg_left hKD hr0
        _ = ((M : ℝ) + K - j) * r0 := by ring
    exact le_of_mul_le_mul_left h2 hnj
  have hDj : 0 ≤ D ^ j := by positivity
  calc r1 * D ^ (j + 1) = (r1 * D) * D ^ j := by ring
    _ ≤ r0 * D ^ j := mul_le_mul_of_nonneg_right key hDj

/-- `q` has no zero in the open disk with diameter `[0, (K+M)/K]`. -/
lemma q_ne_zero_of_mem_ball (K M : ℕ) (hK : 1 ≤ K) (x : ℂ)
    (hx : x ∈ ball (((((K : ℝ) + M) / K) / 2 : ℝ) : ℂ) ((((K : ℝ) + M) / K) / 2)) :
    1 + shiftedS M K x ≠ 0 := by
  set D := ((K : ℝ) + M) / K with hDdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hD : 0 < D := by positivity
  have hxD : ‖x‖ < D := by
    rw [mem_ball, dist_eq_norm] at hx
    have h1 : ‖x‖ ≤ ‖x - ((D / 2 : ℝ) : ℂ)‖ + ‖((D / 2 : ℝ) : ℂ)‖ := by
      have := norm_add_le (x - ((D / 2 : ℝ) : ℂ)) ((D / 2 : ℝ) : ℂ)
      simpa using this
    have h2 : ‖((D / 2 : ℝ) : ℂ)‖ = D / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  set z := x / (D : ℂ) with hz
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hzn : ‖z‖ < 1 := by
    rw [hz, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD, div_lt_one hD]
    exact hxD
  have hxz : x = (D : ℂ) * z := by rw [hz]; field_simp
  have heq : 1 + shiftedS M K x = ∑ j ∈ range (K + 1), (ec K M j : ℂ) * z ^ j := by
    rw [one_add_shiftedS_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hxz, mul_pow]
    unfold qc ec
    rw [hDdef]
    push_cast
    ring
  rw [heq]
  exact ek_ne_zero (ec K M) K (ec_pos K M hK) (fun j hj => ec_succ_le K M j hK hj) z hzn

/-- The mode bound follows from its boundary circle. -/
theorem modeBound_of_sphere (K M : ℕ) (hK : 1 ≤ K)
    (h : ∀ x : ℂ, Complex.normSq x = (((K : ℝ) + M) / K) * x.re → 1 ≤ ‖1 + shiftedS M K x‖) :
    ModeBound K M := by
  intro x hx
  set D := ((K : ℝ) + M) / K with hDdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hD : 0 < D := by positivity
  have hr : D / 2 ≠ 0 := by positivity
  set c : ℂ := ((D / 2 : ℝ) : ℂ)
  have hsph : ∀ y ∈ sphere c (D / 2), 1 ≤ ‖1 + shiftedS M K y‖ :=
    fun y hy => h y ((mem_sphere_iff D hD y).mp hy)
  have hne : ∀ y ∈ closedBall c (D / 2), 1 + shiftedS M K y ≠ 0 := by
    intro y hy
    by_cases hs : y ∈ sphere c (D / 2)
    · intro h0
      have := hsph y hs
      rw [h0, norm_zero] at this
      linarith
    · have hb : y ∈ ball c (D / 2) := by
        rw [mem_closedBall] at hy
        rw [mem_sphere] at hs
        exact mem_ball.mpr (lt_of_le_of_ne hy hs)
      exact q_ne_zero_of_mem_ball K M hK y hb
  have hd : DifferentiableOn ℂ (fun y : ℂ => (1 + shiftedS M K y)⁻¹)
      (closure (ball c (D / 2))) := by
    rw [closure_ball c hr]
    intro y hy
    apply DifferentiableAt.differentiableWithinAt
    have hq : DifferentiableAt ℂ (fun y : ℂ => 1 + shiftedS M K y) y := by
      have : Differentiable ℂ (shiftedS M K) := by unfold shiftedS; fun_prop
      exact (differentiableAt_const _).add (this y)
    exact hq.inv (hne y hy)
  have hxB : x ∈ closure (ball c (D / 2)) := by
    rw [closure_ball c hr]
    exact (mem_closedBall_iff D hD x).mpr hx
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl
    (C := 1) (by
      intro y hy
      rw [frontier_ball c hr] at hy
      have h1 := hsph y hy
      have hpos : 0 < ‖1 + shiftedS M K y‖ := by linarith
      rw [norm_inv]
      exact (inv_le_one₀ hpos).mpr h1) hxB
  have hpos : 0 < ‖1 + shiftedS M K x‖ := by
    rw [closure_ball c hr] at hxB
    exact norm_pos_iff.mpr (hne x hxB)
  rw [norm_inv] at key
  exact (inv_le_one₀ hpos).mp key

end DualMeanValueTwo
