import OddCoeffLehmer.Congruence

set_option autoImplicit false

/-!
Properties of the auxiliary factor `φ_S` over `ℂ`: degree, the substitution
`φ_S(z) = (-16 z) ^ m S(τ)` with `τ = (z - 1) ^ 2 / (-16 z)`, reciprocal symmetry, unimodular roots
when every root of `S` is real in `[0, 1/4]`, the value on the unit circle, and the maximum modulus
bound on the closed unit disc.
-/

open Polynomial

namespace OddCoeffLehmer

theorem eval_map_phi (S : ℤ[X]) (z : ℂ) :
    ((phi S).map (Int.castRingHom ℂ)).eval z = ∑ i ∈ Finset.range (S.natDegree + 1),
      (S.coeff i : ℂ) * (z - 1) ^ (2 * i) * (-16 * z) ^ (S.natDegree - i) := by
  rw [← aeval_phi, aeval_def, eval_map, algebraMap_int_eq]

theorem natDegree_phi (S : ℤ[X]) (hS : S ≠ 0) : (phi S).natDegree = 2 * S.natDegree := by
  set m := S.natDegree
  have hX1 : (X - 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ℤ)
  unfold phi
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  have hlead : (C (S.coeff m) * (X - 1 : ℤ[X]) ^ (2 * m)).natDegree = 2 * m := by
    rw [natDegree_C_mul (show S.coeff m ≠ 0 from leadingCoeff_ne_zero.mpr hS), natDegree_pow, hX1,
      mul_one]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hm' : S.natDegree = 0 := hm
    rw [hm] at hlead
    rw [hm', Finset.sum_range_zero, zero_add, hm]
    exact hlead
  rw [natDegree_add_eq_right_of_natDegree_lt, hlead]
  rw [hlead]
  refine lt_of_le_of_lt
    (natDegree_sum_le_of_forall_le _ _ (n := 2 * m - 1) fun i hi => ?_) (by omega)
  have hi' := Finset.mem_range.mp hi
  calc (C (S.coeff i) * (X - 1 : ℤ[X]) ^ (2 * i) * (C (-16) * X) ^ (m - i)).natDegree
      ≤ (C (S.coeff i) * (X - 1 : ℤ[X]) ^ (2 * i)).natDegree +
          ((C (-16) * X) ^ (m - i)).natDegree :=
        natDegree_mul_le
    _ ≤ 2 * i + (m - i) := by
        gcongr
        · exact natDegree_C_mul_le _ _ |>.trans (by rw [natDegree_pow, hX1, mul_one])
        · exact natDegree_pow_le.trans (by rw [natDegree_C_mul_X _ (by norm_num), mul_one])
    _ ≤ 2 * m - 1 := by omega

theorem eval_map_phi_zero (S : ℤ[X]) :
    ((phi S).map (Int.castRingHom ℂ)).eval 0 = (S.leadingCoeff : ℂ) := by
  rw [eval_map_phi, Finset.sum_eq_single S.natDegree]
  · simp only [Nat.sub_self, pow_zero, mul_one, zero_sub, pow_mul, neg_one_sq, one_pow]
    rfl
  · intro i hi hne
    have : 0 < S.natDegree - i := by have := Finset.mem_range.mp hi; omega
    simp [zero_pow this.ne']
  · intro h; exact absurd (Finset.self_mem_range_succ _) h

/-- `φ_S(z) = (-16 z) ^ m S(τ)` with `τ = (z - 1) ^ 2 / (-16 z)`. -/
theorem eval_map_phi_eq (S : ℤ[X]) (z : ℂ) (hz : z ≠ 0) :
    ((phi S).map (Int.castRingHom ℂ)).eval z =
      (-16 * z) ^ S.natDegree * (S.map (Int.castRingHom ℂ)).eval ((z - 1) ^ 2 / (-16 * z)) := by
  rw [eval_map_phi, eval_eq_sum_range, natDegree_map_eq_of_injective
    (Int.castRingHom ℂ).injective_int, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ S.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h16 : (-16 * z) ≠ 0 := mul_ne_zero (by norm_num) hz
  rw [coeff_map, eq_intCast, div_pow, ← Nat.sub_add_cancel him, pow_add]
  field_simp
  rw [Nat.sub_add_cancel him, ← pow_mul]
  ring

/-- Reciprocal symmetry `φ_S(z) = z ^ (2m) φ_S(1/z)`. -/
theorem eval_map_phi_inv (S : ℤ[X]) (z : ℂ) (hz : z ≠ 0) :
    ((phi S).map (Int.castRingHom ℂ)).eval z =
      z ^ (2 * S.natDegree) * ((phi S).map (Int.castRingHom ℂ)).eval z⁻¹ := by
  rw [eval_map_phi_eq S z hz, eval_map_phi_eq S z⁻¹ (inv_ne_zero hz)]
  have hτ : (z⁻¹ - 1) ^ 2 / (-16 * z⁻¹) = (z - 1) ^ 2 / (-16 * z) := by
    field_simp
    ring
  rw [hτ, pow_mul, ← mul_assoc, ← mul_pow]
  congr 2
  field_simp

/-- A root of `(z - 1) ^ 2 = -16 r z` with `0 ≤ r ≤ 1/4` is unimodular. -/
theorem norm_eq_one_of_quadratic (z : ℂ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 4)
    (h : (z - 1) ^ 2 = -16 * (r : ℂ) * z) : ‖z‖ = 1 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  norm_num at hre him
  set x := z.re
  set y := z.im
  have hsq : x ^ 2 + y ^ 2 = 1 := by
    have hy : y * (2 * x - 2 + 16 * r) = 0 := by linarith
    rcases mul_eq_zero.mp hy with hy0 | hx
    · rw [hy0] at hre
      have h4 : 0 ≤ r * (1 - 4 * r) := mul_nonneg hr0 (by linarith)
      have hA : (x - 1 + 8 * r) ^ 2 = 0 := by nlinarith [sq_nonneg (x - 1 + 8 * r)]
      have hB : r * (1 - 4 * r) = 0 := by nlinarith [sq_nonneg (x - 1 + 8 * r)]
      have hx : x = 1 - 8 * r := by nlinarith [sq_nonneg (x - 1 + 8 * r)]
      rcases mul_eq_zero.mp hB with h0 | h0
      · rw [hy0, hx, h0]; ring
      · have : r = 1 / 4 := by linarith
        rw [hy0, hx, this]; ring
    · have hx' : x = 1 - 8 * r := by linarith
      rw [hx'] at hre ⊢
      nlinarith
  have hn : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have := norm_nonneg z
  nlinarith

/-- Lemma 5(c): if every complex root of `S` is real in `[0, 1/4]`, every root of `φ_S` is
unimodular. -/
theorem norm_eq_one_of_phi_root (S : ℤ[X]) (hS : S ≠ 0)
    (hroots : ∀ t : ℂ, (S.map (Int.castRingHom ℂ)).eval t = 0 →
      ∃ r : ℝ, t = r ∧ 0 ≤ r ∧ r ≤ 1 / 4)
    (z : ℂ) (hz : ((phi S).map (Int.castRingHom ℂ)).eval z = 0) : ‖z‖ = 1 := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [eval_map_phi_zero] at hz
    exact leadingCoeff_ne_zero.mpr hS (by exact_mod_cast hz)
  rw [eval_map_phi_eq S z hz0] at hz
  have h16 : (-16 * z) ^ S.natDegree ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hz0)
  obtain ⟨r, hr, hr0, hr1⟩ := hroots _ ((mul_eq_zero.mp hz).resolve_left h16)
  apply norm_eq_one_of_quadratic z r hr0 hr1
  have h16' : (-16 * z) ≠ 0 := mul_ne_zero (by norm_num) hz0
  rw [← hr]
  field_simp

/-- On the unit circle, `τ = (1 - Re z)/8` and `‖φ_S(z)‖ = 16 ^ m |S((1 - Re z)/8)|`. -/
theorem norm_eval_map_phi_circle (S : ℤ[X]) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖((phi S).map (Int.castRingHom ℂ)).eval z‖ =
      16 ^ S.natDegree * |(S.map (Int.castRingHom ℝ)).eval ((1 - z.re) / 8)| := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hconj : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have hτ : (z - 1) ^ 2 / (-16 * z) = (((1 - z.re) / 8 : ℝ) : ℂ) := by
    have hre : ((z.re : ℝ) : ℂ) = (z + (starRingEnd ℂ) z) / 2 := Complex.re_eq_add_conj z
    push_cast
    rw [hre]
    field_simp
    linear_combination 16 * hconj
  rw [eval_map_phi_eq S z hz0, hτ, norm_mul, norm_pow, norm_mul, hz, mul_one]
  have hmap : S.map (Int.castRingHom ℂ) = (S.map (Int.castRingHom ℝ)).map Complex.ofRealHom := by
    rw [Polynomial.map_map]; congr 1
  rw [hmap, eval_map, ← Complex.ofRealHom_eq_coe ((1 - z.re) / 8), eval₂_hom,
    Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  norm_num

/-- Maximum modulus on the closed unit disc for a polynomial. -/
theorem norm_eval_le_of_circle (P : ℂ[X]) (B : ℝ) (h : ∀ z : ℂ, ‖z‖ = 1 → ‖P.eval z‖ ≤ B)
    (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖P.eval z‖ ≤ B := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
    Metric.isBounded_ball (P.differentiable.diffContOnCl) (fun w hw => ?_) ?_
  · rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    exact h w (by simpa using hw)
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    simpa using hz

end OddCoeffLehmer
