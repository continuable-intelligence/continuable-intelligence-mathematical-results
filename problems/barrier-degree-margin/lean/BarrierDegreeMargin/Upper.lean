import BarrierDegreeMargin.Statement

set_option autoImplicit false

/-!
# An exponential barrier of degree `O(log (1/δ))`

`taylor lam n x` is the Taylor polynomial of `x ^ lam` at `x = 1`. The polynomial
`y - taylor lam n x` satisfies `L B + lam * B = -(n + 1) * w n * (1 - x) ^ n ≤ 0`.
-/

namespace BarrierDegreeMargin

open Real MvPolynomial

/-- `w lam k` is the modulus of the binomial coefficient of `lam` over `k + 1`. -/
noncomputable def w (lam : ℝ) : ℕ → ℝ
  | 0 => lam
  | k + 1 => (k + 1 - lam) / (k + 2) * w lam k

theorem w_succ (lam : ℝ) (k : ℕ) : (k + 2 : ℝ) * w lam (k + 1) = (k + 1 - lam) * w lam k := by
  rw [w]; field_simp

theorem w_nonneg {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (k : ℕ) : 0 ≤ w lam k := by
  induction k with
  | zero => exact h0.le
  | succ k ih =>
    rw [w]
    have : (0 : ℝ) ≤ k + 1 - lam := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    positivity

theorem mul_w_le {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (k : ℕ) : (k + 1 : ℝ) * w lam k ≤ 1 := by
  induction k with
  | zero => simp [w, h1.le]
  | succ k ih =>
    have h := w_succ lam k
    have hw := w_nonneg h0 h1 k
    push_cast
    nlinarith

/-- The Taylor polynomial of `x ^ lam` at `1`. -/
noncomputable def taylor (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  1 - ∑ k ∈ Finset.range n, w lam k * (1 - x) ^ (k + 1)

/-- The derivative of `taylor`. -/
noncomputable def taylor' (lam : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, w lam k * ((k + 1) * (1 - x) ^ k)

theorem hasDerivAt_taylor (lam : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (taylor lam n) (taylor' lam n x) x := by
  have h : ∀ k ∈ Finset.range n, HasDerivAt (fun x => w lam k * (1 - x) ^ (k + 1))
      (w lam k * (-((k + 1) * (1 - x) ^ k))) x := by
    intro k _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have h2 := (h1.fun_pow (k + 1)).const_mul (w lam k)
    refine h2.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  have h3 : HasDerivAt (taylor lam n) _ x := (HasDerivAt.fun_sum h).const_sub 1
  refine h3.congr_deriv ?_
  rw [taylor', ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem taylor_ode (lam : ℝ) (n : ℕ) (x : ℝ) :
    x * taylor' lam n x - lam * taylor lam n x = -((n + 1) * w lam n * (1 - x) ^ n) := by
  induction n with
  | zero => simp [taylor, taylor', w]
  | succ n ih =>
    have e1 : taylor' lam (n + 1) x = taylor' lam n x + w lam n * ((n + 1) * (1 - x) ^ n) := by
      rw [taylor', Finset.sum_range_succ, taylor']
    have e2 : taylor lam (n + 1) x = taylor lam n x - w lam n * (1 - x) ^ (n + 1) := by
      rw [taylor, Finset.sum_range_succ, taylor]; ring
    have e3 := w_succ lam n
    rw [e1, e2]
    push_cast
    have e4 : (n + 1 + 1 : ℝ) * w lam (n + 1) = (n + 1 - lam) * w lam n := by
      rw [← e3]; ring
    rw [e4]
    linear_combination ih

/-- The barrier `y - taylor lam n x`. -/
noncomputable def taylorBarrier (lam : ℝ) (n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  X 1 - 1 + ∑ k ∈ Finset.range n, C (w lam k) * (1 - X 0) ^ (k + 1)

theorem polyFun_taylorBarrier (lam : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    polyFun (taylorBarrier lam n) p = p.2 - taylor lam n p.1 := by
  simp only [polyFun, taylorBarrier, taylor, map_add, map_sub, map_sum, map_mul, map_pow, map_one,
    eval_X, eval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem polyFun_pderiv_zero (lam : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    polyFun (pderiv 0 (taylorBarrier lam n)) p = -taylor' lam n p.1 := by
  have h : ∀ k, polyFun (pderiv 0 (C (w lam k) * (1 - X 0) ^ (k + 1))) p =
      -(w lam k * ((k + 1) * (1 - p.1) ^ k)) := by
    intro k
    simp [polyFun, Derivation.leibniz_pow]
  have h0 : polyFun (pderiv 0 (X 1 - 1 : MvPolynomial (Fin 2) ℝ)) p = 0 := by
    simp [polyFun]
  unfold polyFun at h h0 ⊢
  rw [taylorBarrier, map_add, map_add, h0, map_sum, map_sum, zero_add, taylor',
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => h k

theorem polyFun_pderiv_one (lam : ℝ) (n : ℕ) (p : ℝ × ℝ) :
    polyFun (pderiv 1 (taylorBarrier lam n)) p = 1 := by
  have h : ∀ k, polyFun (pderiv 1 (C (w lam k) * (1 - X 0) ^ (k + 1))) p = 0 := by
    intro k
    simp [polyFun, Derivation.leibniz_pow]
  have h0 : polyFun (pderiv 1 (X 1 - 1 : MvPolynomial (Fin 2) ℝ)) p = 1 := by
    simp [polyFun]
  unfold polyFun at h h0 ⊢
  rw [taylorBarrier, map_add, map_add, h0, map_sum, map_sum]
  rw [Finset.sum_eq_zero fun k _ => h k, add_zero]

theorem totalDegree_taylorBarrier_le (lam : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (taylorBarrier lam n).totalDegree ≤ n := by
  rw [taylorBarrier]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]; exact hn
    · rw [totalDegree_one]; omega
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_pow _ _).trans ?_
    have : (1 - X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    have hk' := Finset.mem_range.1 hk
    calc (k + 1) * (1 - X 0 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ (k + 1) * 1 :=
          Nat.mul_le_mul_left _ this
      _ ≤ n := by omega

/-- The margin reached by the Taylor polynomial. -/
theorem taylor_lt {lam a x : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (ha : 0 < a) (hx : a ≤ x)
    (hx1 : x ≤ 1) (n : ℕ) : taylor lam n x ≤ (1 + (1 - a) ^ n / a ^ 2) * x ^ lam := by
  have ha1 : a ≤ 1 := hx.trans hx1
  have hder : ∀ s ∈ Set.Icc a 1, HasDerivWithinAt (fun s => taylor lam n s * s ^ (-lam))
      (-((n + 1) * w lam n * (1 - s) ^ n) * s ^ (-lam - 1)) (Set.Icc a 1) s := by
    intro s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have h := (hasDerivAt_taylor lam n s).mul (hasDerivAt_rpow_const (p := -lam) (Or.inl hs0.ne'))
    refine (h.congr_deriv ?_).hasDerivWithinAt
    rw [← taylor_ode]
    have : s ^ (-lam) = s * s ^ (-lam - 1) := by
      rw [← rpow_one_add' hs0.le (by linarith)]
      congr 1; ring
    rw [this]; ring
  have hbd : ∀ s ∈ Set.Icc a 1,
      ‖-((n + 1) * w lam n * (1 - s) ^ n) * s ^ (-lam - 1)‖ ≤ (1 - a) ^ n / a ^ 2 := by
    intro s hs
    have hs0 : 0 < s := ha.trans_le hs.1
    have q1 := mul_w_le h0 h1 n
    have q2 : 0 ≤ (n + 1 : ℝ) * w lam n := mul_nonneg (by positivity) (w_nonneg h0 h1 n)
    have q3 : (1 - s) ^ n ≤ (1 - a) ^ n :=
      pow_le_pow_left₀ (by linarith [hs.2]) (by linarith [hs.1]) n
    have q4 : 0 ≤ (1 - s) ^ n := pow_nonneg (by linarith [hs.2]) n
    have q5 : s ^ (-lam - 1) ≤ 1 / a ^ 2 := by
      calc s ^ (-lam - 1) ≤ a ^ (-lam - 1) :=
            rpow_le_rpow_of_nonpos ha hs.1 (by linarith)
        _ ≤ a ^ (-2 : ℝ) := rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)
        _ = 1 / a ^ 2 := by
          rw [rpow_neg ha.le, one_div]; norm_cast
    rw [norm_mul, norm_neg, norm_of_nonneg (mul_nonneg q2 q4),
      norm_of_nonneg (rpow_nonneg hs0.le _)]
    calc (n + 1) * w lam n * (1 - s) ^ n * s ^ (-lam - 1)
        ≤ 1 * (1 - a) ^ n * (1 / a ^ 2) := by
          refine mul_le_mul (mul_le_mul q1 q3 q4 zero_le_one) q5 (rpow_nonneg hs0.le _) ?_
          exact mul_nonneg zero_le_one (pow_nonneg (by linarith) n)
      _ = _ := by ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd (convex_Icc a 1)
    (Set.right_mem_Icc.2 ha1) ⟨hx, hx1⟩
  have ht1 : taylor lam n 1 = 1 := by
    simp [taylor]
  have hx0 : 0 < x := ha.trans_le hx
  have hK : 0 ≤ (1 - a) ^ n / a ^ 2 := by
    have : 0 ≤ (1 - a) ^ n := pow_nonneg (by linarith) n
    positivity
  have hnx : ‖x - 1‖ ≤ 1 := by
    rw [norm_eq_abs, abs_le]; constructor <;> linarith
  rw [ht1, one_rpow, one_mul] at h
  have h2 : taylor lam n x * x ^ (-lam) - 1 ≤ (1 - a) ^ n / a ^ 2 :=
    (le_norm_self _).trans (h.trans (by nlinarith))
  have hxl : 0 < x ^ lam := rpow_pos_of_pos hx0 _
  rw [rpow_neg hx0.le, ← div_eq_mul_inv] at h2
  rw [← div_le_iff₀ hxl]
  linarith

theorem taylorBarrier_isBarrier {lam a δ : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (ha : 0 < a) (n : ℕ)
    (hn : (1 - a) ^ n / a ^ 2 < δ) : IsBarrier lam a δ lam (taylorBarrier lam n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [polyFun_taylorBarrier]; simp [taylor]
  · rintro ⟨x, y⟩ ⟨hx, hx1, hy⟩
    simp only at hx hx1 hy
    rw [polyFun_taylorBarrier]
    have h := taylor_lt h0 h1 ha hx hx1 n
    have hxl : 0 < x ^ lam := rpow_pos_of_pos (ha.trans_le hx) _
    simp only [hy]
    have := mul_lt_mul_of_pos_right hn hxl
    nlinarith
  · rintro ⟨x, y⟩ ⟨hx, _⟩
    rw [lieDerivative, polyFun_pderiv_zero, polyFun_pderiv_one, polyFun_taylorBarrier]
    have e := taylor_ode lam n x
    have q : 0 ≤ (n + 1 : ℝ) * w lam n * (1 - x) ^ n :=
      mul_nonneg (mul_nonneg (by positivity) (w_nonneg h0 h1 n))
        (pow_nonneg (by linarith [hx.2]) n)
    simp only
    linarith

/-- For every margin `δ ≤ 1 / 3` there is an exponential barrier of degree `O(log (1/δ))`. -/
theorem upper_bound {lam a : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (ha : 0 < a) (ha1 : a < 1) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 → ∃ B : MvPolynomial (Fin 2) ℝ,
      IsBarrier lam a δ lam B ∧ (B.totalDegree : ℝ) ≤ Cu * log (1 / δ) := by
  set r := log (1 / (1 - a)) with hr
  have hrpos : 0 < r := log_pos (by rw [lt_div_iff₀ (by linarith)]; linarith)
  set s := log (1 / a) with hs
  have hspos : 0 < s := log_pos (by rw [lt_div_iff₀ ha]; linarith)
  refine ⟨(1 + 2 * s) / r + 2, by positivity, fun δ hδ hδ3 => ?_⟩
  set L := log (1 / δ) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, le_log_iff_exp_le (by positivity)]
    have : (3 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith [exp_one_lt_d9]
  set n := ⌊(L + 2 * s) / r⌋₊ + 1 with hn
  refine ⟨taylorBarrier lam n, taylorBarrier_isBarrier h0 h1 ha n ?_, ?_⟩
  · have h3 : (L + 2 * s) / r < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hrpos] at h3
    have e1 : (1 - a) ^ n = exp (-(n * r)) := by
      rw [hr, one_div, log_inv, mul_neg, neg_neg, exp_nat_mul, exp_log (by linarith)]
    have e2 : a ^ 2 = exp (-(2 * s)) := by
      have : (2 * s : ℝ) = ((2 : ℕ) : ℝ) * s := by norm_num
      rw [this, hs, one_div, log_inv, mul_neg, neg_neg, exp_nat_mul, exp_log ha]
    have e3 : δ = exp (-L) := by rw [hL, one_div, log_inv, neg_neg, exp_log hδ]
    rw [e1, e2, ← exp_sub, e3]
    exact exp_lt_exp.2 (by linarith)
  · have hdeg : ((taylorBarrier lam n).totalDegree : ℝ) ≤ n := by
      exact_mod_cast totalDegree_taylorBarrier_le lam n (by omega)
    have h4 : (n : ℝ) ≤ (L + 2 * s) / r + 1 := by
      rw [hn]; push_cast
      linarith [Nat.floor_le (show 0 ≤ (L + 2 * s) / r by positivity)]
    have h5 : (L + 2 * s) / r ≤ (1 + 2 * s) / r * L := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hrpos]
      nlinarith
    nlinarith

end BarrierDegreeMargin
