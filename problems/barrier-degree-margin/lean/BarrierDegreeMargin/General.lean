import BarrierDegreeMargin.Extras

set_option autoImplicit false

/-!
# The two-sided bound for every `lam > 0`

For `lam = m + b` with `0 < b < 1` the polynomial `y - x ^ m * p(x)`, where `p` is the Taylor
polynomial of `x ^ b` at `1`, is an exponential barrier of rate `lam`. The lower bound does not use
`lam < 1`.
-/

namespace BarrierDegreeMargin

open Real Set MvPolynomial

/-- The barrier `y - x ^ m * taylor b n x`. -/
noncomputable def shiftedBarrier (b : ℝ) (m n : ℕ) : MvPolynomial (Fin 2) ℝ :=
  X 1 - X 0 ^ m * (X 1 - taylorBarrier b n)

theorem polyFun_shiftedBarrier (b : ℝ) (m n : ℕ) (p : ℝ × ℝ) :
    polyFun (shiftedBarrier b m n) p = p.2 - p.1 ^ m * taylor b n p.1 := by
  have h := polyFun_taylorBarrier b n p
  unfold polyFun shiftedBarrier at *
  simp [h]

theorem lieDerivative_shiftedBarrier (b : ℝ) (m n : ℕ) (p : ℝ × ℝ) :
    lieDerivative (b + m) (shiftedBarrier b m n) p +
      (b + m) * polyFun (shiftedBarrier b m n) p =
        p.1 ^ m * (p.1 * taylor' b n p.1 - b * taylor b n p.1) := by
  obtain ⟨x, y⟩ := p
  have d0 := polyFun_pderiv_zero b n (x, y)
  have d1 := polyFun_pderiv_one b n (x, y)
  have v := polyFun_taylorBarrier b n (x, y)
  have p1 : polyFun (pderiv 1 (shiftedBarrier b m n)) (x, y) = 1 := by
    unfold polyFun shiftedBarrier at *
    simp [Derivation.leibniz, Derivation.leibniz_pow, d1]
  have p0 : polyFun (pderiv 0 (shiftedBarrier b m n)) (x, y) * x =
      -(m * x ^ m * taylor b n x + x ^ m * (taylor' b n x * x)) := by
    unfold polyFun shiftedBarrier at *
    simp only at d0 v
    rcases m with _ | m
    · simp [d0]
    · simp [Derivation.leibniz, Derivation.leibniz_pow, d0, v]
      ring
  rw [lieDerivative, p1, polyFun_shiftedBarrier]
  simp only
  linear_combination -p0

theorem shiftedBarrier_isBarrier {b a δ : ℝ} (h0 : 0 < b) (h1 : b < 1) (ha : 0 < a) (m n : ℕ)
    (hn : (1 - a) ^ n / a ^ 2 < δ) :
    IsBarrier (b + m) a δ (b + m) (shiftedBarrier b m n) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [polyFun_shiftedBarrier]; simp [taylor]
  · rintro ⟨x, y⟩ ⟨hx, hx1, hy⟩
    simp only at hx hx1 hy
    have hx0 : 0 < x := ha.trans_le hx
    rw [polyFun_shiftedBarrier]
    simp only [hy]
    rw [rpow_add hx0, rpow_natCast]
    have h := taylor_lt h0 h1 ha hx hx1 n
    have h2 := mul_lt_mul_of_pos_right hn (rpow_pos_of_pos hx0 b)
    have h3 : taylor b n x < (1 + δ) * x ^ b := by linarith
    have h4 := mul_lt_mul_of_pos_left h3 (pow_pos hx0 m)
    linarith
  · rintro ⟨x, y⟩ ⟨hx, _⟩
    have e := lieDerivative_shiftedBarrier b m n (x, y)
    simp only at e
    rw [taylor_ode] at e
    have q : 0 ≤ x ^ m * ((n + 1 : ℝ) * w b n * (1 - x) ^ n) :=
      mul_nonneg (pow_nonneg hx.1 m) (mul_nonneg (mul_nonneg (by positivity) (w_nonneg h0 h1 n))
        (pow_nonneg (by linarith [hx.2]) n))
    linarith

theorem totalDegree_shiftedBarrier_le (b : ℝ) (m n : ℕ) (hn : 1 ≤ n) :
    (shiftedBarrier b m n).totalDegree ≤ m + n := by
  have hT : (X 1 - taylorBarrier b n : MvPolynomial (Fin 2) ℝ).totalDegree ≤ n := by
    refine (totalDegree_sub _ _).trans (max_le ?_ (totalDegree_taylorBarrier_le b n hn))
    rw [totalDegree_X]; exact hn
  refine (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; omega) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X_pow]; omega

/-- The Taylor degree `n = O(log (1/δ))` that reaches the margin `δ`. -/
theorem exists_degree {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ Cu : ℝ, 0 < Cu ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 → ∃ n : ℕ, 1 ≤ n ∧
      (1 - a) ^ n / a ^ 2 < δ ∧ (n : ℝ) ≤ Cu * log (1 / δ) := by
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
  refine ⟨n, by omega, ?_, ?_⟩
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
  · have h4 : (n : ℝ) ≤ (L + 2 * s) / r + 1 := by
      rw [hn]; push_cast
      linarith [Nat.floor_le (show 0 ≤ (L + 2 * s) / r by positivity)]
    have h5 : (L + 2 * s) / r ≤ (1 + 2 * s) / r * L := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hrpos]
      nlinarith
    nlinarith

/-- The upper bound for every `lam > 0` that is not an integer. -/
theorem upper_bound_all {lam a : ℝ} (hl : 0 < lam) (hi : ∀ m : ℕ, lam ≠ m) (ha : 0 < a)
    (ha1 : a < 1) : ∃ Cu : ℝ, 0 < Cu ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 →
      ∃ B : MvPolynomial (Fin 2) ℝ, IsBarrier lam a δ lam B ∧
        (B.totalDegree : ℝ) ≤ Cu * log (1 / δ) := by
  obtain ⟨Cu, hCu, h⟩ := exists_degree ha ha1
  set m := ⌊lam⌋₊ with hm
  have f0 : (m : ℝ) ≤ lam := Nat.floor_le hl.le
  have f1 : lam < m + 1 := Nat.lt_floor_add_one lam
  have hb0 : 0 < lam - m := sub_pos.2 (lt_of_le_of_ne f0 (hi m).symm)
  refine ⟨m + Cu, by positivity, fun δ hδ hδ3 => ?_⟩
  obtain ⟨n, hn1, hn, hnC⟩ := h δ hδ hδ3
  have hB := shiftedBarrier_isBarrier hb0 (by linarith) ha m n hn
  rw [sub_add_cancel] at hB
  refine ⟨_, hB, ?_⟩
  have hL1 : 1 ≤ log (1 / δ) := by
    rw [le_log_iff_exp_le (by positivity)]
    have : (3 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    linarith [exp_one_lt_d9]
  have hdeg : ((shiftedBarrier (lam - m) m n).totalDegree : ℝ) ≤ m + n := by
    exact_mod_cast totalDegree_shiftedBarrier_le (lam - m) m n hn1
  have hm1 : (m : ℝ) ≤ m * log (1 / δ) := le_mul_of_one_le_right (Nat.cast_nonneg m) hL1
  linarith

/-- The two-sided bound for every `lam > 0` that is irrational and not a Liouville number. -/
theorem bounds_all : ∀ lam a : ℝ, 0 < lam → 0 < a → a < 1 → Irrational lam → ¬ Liouville lam →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 →
      (∃ B : MvPolynomial (Fin 2) ℝ, IsBarrier lam a δ lam B ∧
        (B.totalDegree : ℝ) ≤ C * log (1 / δ)) ∧
      ∀ B : MvPolynomial (Fin 2) ℝ, Separates lam a δ (polyFun B) →
        c * √(log (1 / δ) / log (log (1 / δ))) ≤ (B.totalDegree : ℝ) := by
  intro lam a hl ha ha1 hirr hL
  obtain ⟨Cu, hCu, hup⟩ := upper_bound_all hl (fun m => hirr.ne_nat m) ha ha1
  obtain ⟨κ, hκ, hκ1, ν, hdio⟩ := exists_diophantine hirr hL
  obtain ⟨Cl, hCl, hlow⟩ := log_margin_le hl ha ha1 hκ hκ1 hdio
  have h3 : 1 < log 3 := by
    rw [lt_log_iff_exp_lt (by norm_num)]; linarith [exp_one_lt_d9]
  have hLL : 0 < log (log 3) := log_pos h3
  refine ⟨min (1 / √(4 * Cl)) (1 / √(3 / log (log 3))), Cu, by positivity, hCu,
    fun δ hδ hδ3 => ⟨hup δ hδ hδ3, fun B hB => ?_⟩⟩
  obtain ⟨hd, hlog⟩ := hlow δ hδ B hB
  refine sqrt_le_of_log_le hCl (log_le_log (by norm_num) ?_) hd hlog
  rw [le_div_iff₀ hδ]
  linarith

/-- The case of a one-point arc, `a = 1`: the linear polynomial `y - 1` is an exponential barrier of
rate `lam` at every margin. This is why `a < 1`. -/
theorem linear_isBarrier_of_one {lam δ : ℝ} (hl : 0 ≤ lam) (hδ : 0 < δ) :
    IsBarrier lam 1 δ lam (X 1 - 1) := by
  refine ⟨by simp [polyFun], ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨hx, hx1, hy⟩
    simp only at hx hx1 hy
    have hx' : x = 1 := le_antisymm hx1 hx
    subst hx'
    simp [polyFun, hy, hδ]
  · rintro ⟨x, y⟩ _
    simp only [lieDerivative, polyFun]
    simp
    linarith

/-- `polyFun` as a linear map. -/
noncomputable def polyLinear : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] (ℝ × ℝ → ℝ) where
  toFun := polyFun
  map_add' P Q := by funext p; simp [polyFun]
  map_smul' c P := by funext p; simp [polyFun]

/-- The functions of polynomials of degree at most `d`. -/
noncomputable def polyClass (d : ℕ) : Submodule ℝ (ℝ × ℝ → ℝ) :=
  (restrictTotalDegree (Fin 2) ℝ d).map polyLinear

/-- For irrational `lam` the polynomials of degree at most `d` form a class that satisfies all
conditions of `StatementClass`. -/
theorem polyClass_conditions {lam a : ℝ} (hl : 0 < lam) (ha : 0 < a) (ha1 : a < 1)
    (hirr : Irrational lam) (d : ℕ) : FiniteDimensional ℝ (polyClass d) ∧
      (∀ B ∈ polyClass d, ContinuousOn B stateSet) ∧
      ∀ B ∈ polyClass d, (∀ x : ℝ, a ≤ x → x ≤ 1 → B (x, x ^ lam) = 0) → EqOn B 0 stateSet := by
  refine ⟨?_, ?_, ?_⟩
  · exact Module.Finite.map _ _
  · rintro _ ⟨P, _, rfl⟩
    refine Continuous.continuousOn ?_
    change Continuous fun p : ℝ × ℝ => MvPolynomial.eval ![p.1, p.2] P
    refine (MvPolynomial.continuous_eval P).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
  · rintro _ ⟨P, _, rfl⟩ h p _
    have h0 : P = 0 := eq_zero_of_arc hl ha ha1 hirr P h
    rw [h0, map_zero]

end BarrierDegreeMargin
