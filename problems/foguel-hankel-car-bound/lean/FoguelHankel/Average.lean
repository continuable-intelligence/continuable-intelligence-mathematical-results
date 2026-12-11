import FoguelHankel.Statement

set_option autoImplicit false

/-!
# Averages over roots of unity

The Hankel form with entries `β_{i+j} C_{i+j}` and the Toeplitz form with matrix coefficients are
averages of their symbols.
-/

namespace FoguelHankel

open Finset ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A primitive root of unity of order `N > 0`. -/
noncomputable def root (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

theorem root_primitive {N : ℕ} (hN : 0 < N) : IsPrimitiveRoot (root N) N :=
  Complex.isPrimitiveRoot_exp N hN.ne'

theorem norm_root {N : ℕ} (hN : 0 < N) : ‖root N‖ = 1 :=
  (root_primitive hN).norm'_eq_one hN.ne'

theorem norm_root_pow {N : ℕ} (hN : 0 < N) (q : ℕ) : ‖root N ^ q‖ = 1 := by
  rw [norm_pow, norm_root hN, one_pow]

/-- Orthogonality of the characters of the cyclic group of order `N`. -/
theorem sum_root {N : ℕ} (hN : 0 < N) {a b : ℕ} (hab : a < b + N) (hba : b < a + N) :
    ∑ q ∈ range N, (root N ^ q) ^ a * conj ((root N ^ q) ^ b) = if a = b then (N : ℂ) else 0 := by
  have hζ := root_primitive hN
  have hn := norm_root hN
  have h0 : root N ≠ 0 := hζ.ne_zero hN.ne'
  have hc : conj (root N) = (root N)⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hn]; simp
  have hterm : ∀ q, (root N ^ q) ^ a * conj ((root N ^ q) ^ b) =
      (root N ^ a * (root N)⁻¹ ^ b) ^ q := fun q => by
    rw [map_pow, map_pow, hc, mul_pow]
    ring
  simp_rw [hterm]
  split_ifs with h
  · subst h
    have : root N ^ a * (root N)⁻¹ ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
    simp_rw [this, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  · have hne : root N ^ a * (root N)⁻¹ ^ b ≠ 1 := fun h1 => by
      have h2 : root N ^ a = root N ^ b := by
        have h3 : (root N)⁻¹ ^ b * root N ^ b = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
        calc root N ^ a = root N ^ a * ((root N)⁻¹ ^ b * root N ^ b) := by rw [h3, mul_one]
          _ = root N ^ b := by rw [← mul_assoc, h1, one_mul]
      rcases lt_or_gt_of_ne h with hlt | hlt
      · have := hζ.pow_inj (i := b - a) (j := 0) (by omega) hN (by
          have h3 : root N ^ a * root N ^ (b - a) = root N ^ a * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le, h2, mul_one]
          simpa using mul_left_cancel₀ (pow_ne_zero _ h0) h3)
        omega
      · have := hζ.pow_inj (i := a - b) (j := 0) (by omega) hN (by
          have h3 : root N ^ b * root N ^ (a - b) = root N ^ b * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' hlt.le, h2, mul_one]
          simpa using mul_left_cancel₀ (pow_ne_zero _ h0) h3)
        omega
    rw [geom_sum_eq hne]
    have h1 : (root N ^ a * (root N)⁻¹ ^ b) ^ N = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul, inv_pow,
        hζ.pow_eq_one]
      simp
    rw [h1, sub_self, zero_div]

/-- The polynomial with coefficients `x` at the point `w`. -/
noncomputable def hat (n : ℕ) (x : ℕ → H) (w : ℂ) : H := ∑ j ∈ range n, w ^ j • x j

theorem inner_hat (n m : ℕ) (x y : ℕ → H) (v w : ℂ) : inner ℂ (hat m y v) (hat n x w) =
    ∑ i ∈ range m, ∑ j ∈ range n, conj (v ^ i) * w ^ j * inner ℂ (y i) (x j) := by
  simp_rw [hat, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The mean of `‖hat x‖²` over the roots of unity. -/
theorem sum_norm_hat {N n : ℕ} (hN : 0 < N) (hn : n ≤ N) (x : ℕ → H) :
    ∑ q ∈ range N, ‖hat n x (root N ^ q)‖ ^ 2 = N * ∑ j ∈ range n, ‖x j‖ ^ 2 := by
  have h : (∑ q ∈ range N, inner ℂ (hat n x (root N ^ q)) (hat n x (root N ^ q)) : ℂ) =
      N * ∑ j ∈ range n, inner ℂ (x j) (x j) := by
    simp_rw [inner_hat]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    have : ∀ j ∈ range n, ∑ q ∈ range N, conj ((root N ^ q) ^ i) * (root N ^ q) ^ j *
        inner ℂ (x i) (x j) = if j = i then N * inner ℂ (x i) (x i) else 0 := fun j hj => by
      rw [← sum_mul]
      simp_rw [mul_comm (conj _)]
      rw [mem_range] at hi hj
      rw [sum_root hN (by omega) (by omega)]
      split_ifs with hji <;> simp [hji]
    rw [sum_congr rfl this, sum_ite_eq' (range n) i, if_pos hi]
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h

theorem sum_norm_hat_conj {N n : ℕ} (hN : 0 < N) (hn : n ≤ N) (x : ℕ → H) :
    ∑ q ∈ range N, ‖hat n x (conj (root N ^ q))‖ ^ 2 = N * ∑ j ∈ range n, ‖x j‖ ^ 2 := by
  have h : (∑ q ∈ range N, inner ℂ (hat n x (conj (root N ^ q))) (hat n x (conj (root N ^ q))) : ℂ)
      = N * ∑ j ∈ range n, inner ℂ (x j) (x j) := by
    simp_rw [inner_hat]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    have : ∀ j ∈ range n, ∑ q ∈ range N, conj (conj (root N ^ q) ^ i) * conj (root N ^ q) ^ j *
        inner ℂ (x i) (x j) = if j = i then N * inner ℂ (x i) (x i) else 0 := fun j hj => by
      rw [← sum_mul]
      have h1 : ∀ q, conj (conj (root N ^ q) ^ i) * conj (root N ^ q) ^ j =
          (root N ^ q) ^ i * conj ((root N ^ q) ^ j) := fun q => by simp
      simp_rw [h1]
      rw [mem_range] at hi hj
      rw [sum_root hN (by omega) (by omega)]
      by_cases hji : j = i
      · simp [hji]
      · simp [hji, Ne.symm hji]
    rw [sum_congr rfl this, sum_ite_eq' (range n) i, if_pos hi]
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h

/-- **Hankel forms.** -/
theorem hankel_form {C : ℕ → H →L[ℂ] H} (hC : IsRow C) (n : ℕ) (β : ℕ → ℂ) (x y : ℕ → H) :
    ‖∑ i ∈ range n, ∑ j ∈ range n, inner ℂ (y i) (β (i + j) • C (i + j) (x j))‖ ≤
      √(∑ k ∈ range (2 * n), ‖β k‖ ^ 2) * (√(∑ j ∈ range n, ‖x j‖ ^ 2) *
        √(∑ i ∈ range n, ‖y i‖ ^ 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set N := 2 * n with hNdef
  have hN : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set F : ℂ → H →L[ℂ] H := fun w => ∑ k ∈ range N, (w ^ k * β k) • C k with hF
  set b := √(∑ k ∈ range N, ‖β k‖ ^ 2) with hb
  have hFn : ∀ q, ‖F (root N ^ q)‖ ≤ b := fun q => by
    refine Real.le_sqrt_of_sq_le ((hC (range N) fun k => (root N ^ q) ^ k * β k).trans_eq ?_)
    refine sum_congr rfl fun k _ => ?_
    rw [norm_mul, norm_pow, norm_root_pow hN, one_pow, one_mul]
  have key : ∑ q ∈ range N, inner ℂ (hat n y (root N ^ q))
      (F (root N ^ q) (hat n x (conj (root N ^ q)))) =
      N * ∑ i ∈ range n, ∑ j ∈ range n, inner ℂ (y i) (β (i + j) • C (i + j) (x j)) := by
    have h1 : ∀ q, inner ℂ (hat n y (root N ^ q))
        (F (root N ^ q) (hat n x (conj (root N ^ q)))) =
        ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range N, (root N ^ q) ^ k *
          conj ((root N ^ q) ^ (i + j)) * (β k * inner ℂ (y i) (C k (x j))) := fun q => by
      simp_rw [hF, hat, sum_inner, _root_.map_sum, inner_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [_root_.sum_apply, inner_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [_root_.smul_apply, map_smul, inner_smul_left, inner_smul_right,
        inner_smul_right, pow_add, map_mul, map_pow (starRingEnd ℂ) (root N ^ q) j]
      ring
    simp_rw [h1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [sum_comm]
    rw [mem_range] at hi hj
    have h2 : ∀ k ∈ range N, ∑ q ∈ range N, (root N ^ q) ^ k * conj ((root N ^ q) ^ (i + j)) *
        (β k * inner ℂ (y i) (C k (x j))) =
        if k = i + j then N * (β (i + j) * inner ℂ (y i) (C (i + j) (x j))) else 0 :=
      fun k hk => by
        rw [mem_range] at hk
        rw [← sum_mul, sum_root hN (by omega) (by omega)]
        split_ifs with h <;> simp [h]
    rw [sum_congr rfl h2, sum_ite_eq' (range N) (i + j),
      if_pos (mem_range.2 (by omega)), inner_smul_right]
  set X := √(∑ j ∈ range n, ‖x j‖ ^ 2) with hX
  set Y := √(∑ i ∈ range n, ‖y i‖ ^ 2) with hY
  have hX2 : X ^ 2 = ∑ j ∈ range n, ‖x j‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)
  have hY2 : Y ^ 2 = ∑ j ∈ range n, ‖y j‖ ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have bound : ‖∑ q ∈ range N, inner ℂ (hat n y (root N ^ q))
      (F (root N ^ q) (hat n x (conj (root N ^ q))))‖ ≤ N * (b * (X * Y)) := by
    calc _ ≤ ∑ q ∈ range N, b * (‖hat n x (conj (root N ^ q))‖ * ‖hat n y (root N ^ q)‖) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
          refine (norm_inner_le_norm _ _).trans ?_
          have h1 := (F (root N ^ q)).le_of_opNorm_le (hFn q) (hat n x (conj (root N ^ q)))
          have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (hat n y (root N ^ q)))
          linarith
      _ ≤ b * (√(N * X ^ 2) * √(N * Y ^ 2)) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hb0
          refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
          rw [sum_norm_hat_conj hN (by omega) x, sum_norm_hat hN (by omega) y, hX2, hY2]
      _ = N * (b * (X * Y)) := by
          rw [Real.sqrt_mul hN'.le, Real.sqrt_mul hN'.le, Real.sqrt_sq (Real.sqrt_nonneg _),
            Real.sqrt_sq (Real.sqrt_nonneg _)]
          have := Real.mul_self_sqrt hN'.le
          linear_combination (b * X * Y) * this
  rw [key, norm_mul, Complex.norm_natCast] at bound
  exact le_of_mul_le_mul_left bound hN'

/-- **Hankel operators**: `‖[β_{i+j} C_{i+j}]‖ ≤ ‖β‖₂`. -/
theorem hankel_le {C : ℕ → H →L[ℂ] H} (hC : IsRow C) (n : ℕ) (β : ℕ → ℂ) (x : ℕ → H) :
    ∑ i ∈ range n, ‖∑ j ∈ range n, β (i + j) • C (i + j) (x j)‖ ^ 2 ≤
      (∑ k ∈ range (2 * n), ‖β k‖ ^ 2) * ∑ j ∈ range n, ‖x j‖ ^ 2 := by
  set y : ℕ → H := fun i => ∑ j ∈ range n, β (i + j) • C (i + j) (x j) with hy
  have h := hankel_form hC n β x y
  have h1 : ∑ i ∈ range n, ∑ j ∈ range n, inner ℂ (y i) (β (i + j) • C (i + j) (x j)) =
      ((∑ i ∈ range n, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine sum_congr rfl fun i _ => ?_
    rw [← inner_sum, inner_self_eq_norm_sq_to_K]
    rfl
  set P := ∑ k ∈ range (2 * n), ‖β k‖ ^ 2
  set Q := ∑ j ∈ range n, ‖x j‖ ^ 2
  set S := ∑ i ∈ range n, ‖y i‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ => by positivity
  have hP0 : 0 ≤ P := sum_nonneg fun _ _ => by positivity
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => by positivity
  rw [h1, Complex.norm_real, Real.norm_of_nonneg hS0] at h
  rcases hS0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h2 : √S ≤ √P * √Q := by
      have h3 : √S * √S ≤ (√P * √Q) * √S := by rw [Real.mul_self_sqrt hS0]; linarith
      exact le_of_mul_le_mul_right h3 (Real.sqrt_pos.2 h0)
    rw [← Real.sqrt_mul hP0] at h2
    exact (Real.sqrt_le_sqrt_iff (by positivity)).1 h2

end FoguelHankel
