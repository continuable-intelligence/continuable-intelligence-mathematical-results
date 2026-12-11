import TernaryCones.Triangle

set_option autoImplicit false

/-!
# The chart `x₀ = 1`

A form becomes a polynomial in `t` with coefficients in `ℝ[y]`.
-/

namespace TernaryCones

open Polynomial Filter Topology

variable {d : ℕ}

/-- The form in the chart `x₀ = 1`, with `x₁ = y` and `x₂ = t`. -/
noncomputable def chart : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] ℝ[X][X] :=
  MvPolynomial.aeval ![1, C X, X]

theorem chart_monomial (α : Fin 3 →₀ ℕ) (c : ℝ) :
    chart (MvPolynomial.monomial α c) = C (C c * X ^ α 1) * X ^ α 2 := by
  rw [chart, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
    Fin.prod_univ_three]
  have : algebraMap ℝ ℝ[X][X] c = C (C c) := rfl
  rw [this]
  simp [mul_assoc]

theorem coeff_chart_monomial (α : Fin 3 →₀ ℕ) (c : ℝ) (a b : ℕ) :
    ((chart (MvPolynomial.monomial α c)).coeff b).coeff a =
      if α 1 = a ∧ α 2 = b then c else 0 := by
  rw [chart_monomial, coeff_C_mul_X_pow]
  by_cases hb : b = α 2
  · rw [if_pos hb, coeff_C_mul_X_pow]
    by_cases ha : a = α 1
    · rw [if_pos ha, if_pos ⟨ha.symm, hb.symm⟩]
    · rw [if_neg ha, if_neg fun h => ha h.1.symm]
  · rw [if_neg hb, if_neg fun h => hb h.2.symm, coeff_zero]

theorem coeff_chart_sum (g : MvPolynomial (Fin 3) ℝ) (a b : ℕ) :
    ((chart g).coeff b).coeff a =
      ∑ α ∈ g.support, if α 1 = a ∧ α 2 = b then g.coeff α else 0 := by
  conv_lhs => rw [g.as_sum]
  rw [map_sum, finsetSum_coeff, finsetSum_coeff]
  exact Finset.sum_congr rfl fun α _ => coeff_chart_monomial α _ a b

theorem coeff_chart {D : ℕ} {g : MvPolynomial (Fin 3) ℝ} (hg : g.IsHomogeneous D) {a b : ℕ}
    (h : a + b ≤ D) : ((chart g).coeff b).coeff a = g.coeff (mon (D - a - b) a b) := by
  classical
  rw [coeff_chart_sum]
  have hiff : ∀ α ∈ g.support, (α 1 = a ∧ α 2 = b) ↔ α = mon (D - a - b) a b := by
    intro α hα
    have hdeg : α.degree = D := by
      by_contra hne
      exact MvPolynomial.mem_support_iff.1 hα (hg.coeff_eq_zero hne)
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hdeg
    rw [eq_mon α, mon_inj]
    simp only [mon_one, mon_two]
    omega
  rw [Finset.sum_congr rfl fun α hα => by rw [if_congr (hiff α hα) rfl rfl], Finset.sum_ite_eq']
  split_ifs with hs
  · rfl
  · exact (MvPolynomial.notMem_support_iff.1 hs).symm

theorem coeff_chart_eq_zero {D : ℕ} {g : MvPolynomial (Fin 3) ℝ} (hg : g.IsHomogeneous D) {a b : ℕ}
    (h : D < a + b) : ((chart g).coeff b).coeff a = 0 := by
  rw [coeff_chart_sum]
  refine Finset.sum_eq_zero fun α hα => ?_
  have hdeg : α.degree = D := by
    by_contra hne
    exact MvPolynomial.mem_support_iff.1 hα (hg.coeff_eq_zero hne)
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hdeg
  rw [if_neg]
  omega

theorem chart_injective {D : ℕ} {g h : MvPolynomial (Fin 3) ℝ} (hg : g.IsHomogeneous D)
    (hh : h.IsHomogeneous D) (e : chart g = chart h) : g = h := by
  ext α
  by_cases hα : α.degree = D
  · rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hα
    have h1 : α = mon (D - α 1 - α 2) (α 1) (α 2) := by
      conv_lhs => rw [eq_mon α]
      rw [mon_inj]
      exact ⟨by omega, rfl, rfl⟩
    rw [h1, ← coeff_chart hg (by omega), ← coeff_chart hh (by omega), e]
  · rw [hg.coeff_eq_zero hα, hh.coeff_eq_zero hα]

theorem evalEval_chart (g : MvPolynomial (Fin 3) ℝ) (y t : ℝ) :
    (chart g).evalEval y t = MvPolynomial.eval ![1, y, t] g := by
  rw [g.as_sum, map_sum, map_sum, evalEval_finsetSum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [chart_monomial, eval_monomial_value, value, Fin.prod_univ_three]
  simp [evalEval, mul_assoc]

theorem value_ex {a b : ℕ} (h : a + b ≤ d) (y t : ℝ) :
    value ![1, y, t] (ex d a b h).1 = y ^ a * t ^ b := by
  rw [ex_val, value_mon]
  simp

/-- The criterion in the chart. -/
theorem notMem_cone_chart {M : Set (Exponent d)} {f : MvPolynomial (Fin 3) ℝ} {a b : ℕ}
    (h : a + b ≤ d)
    (hM : ∀ α ∈ M, ∀ β ∈ M, α.1 + β.1 ≠ (ex d a b h).1 + (ex d a b h).1)
    (hf : f.coeff ((ex d a b h).1 + (ex d a b h).1) ≠ 0)
    (hN : ∀ H : ℝ[X][X], (∀ y t, H.evalEval y t ^ 2 ≤ MvPolynomial.eval ![1, y, t] f) →
      ((H ^ 2).coeff (b + b)).coeff (a + a) = 0) : f ∉ cone M := by
  refine notMem_cone hM hf fun p hp hle => ?_
  have h1 := hN (chart p) fun y t => by
    rw [evalEval_chart]
    exact hle _
  rw [← map_pow, coeff_chart (hp.pow 2) (by omega)] at h1
  rw [ex_add, ← h1, mul_comm d 2]

/-! ### Growth -/

theorem fiber_coeff (P : ℝ[X]) {w : ℤ} (hw : w ≠ 0) (n : ℕ) :
    fiber (fun i : Fin (P.natDegree + 1) => P.coeff i) (fun i => w * ((i : ℕ) : ℤ)) (w * n) =
      P.coeff n := by
  have hiff : ∀ i : Fin (P.natDegree + 1), (w * ((i : ℕ) : ℤ) = w * n) ↔ (i : ℕ) = n := by
    intro i
    rw [mul_right_inj' hw]
    norm_cast
  rw [fiber, Finset.sum_congr rfl fun i _ => by rw [if_congr (hiff i) rfl rfl]]
  by_cases hn : n < P.natDegree + 1
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro i _ hi
      exact if_neg fun h => hi (Fin.ext h)
    · exact fun h => absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (by omega)]
    intro i _
    exact if_neg fun h => by omega

theorem eval_eq_fiber_sum (P : ℝ[X]) (w : ℤ) (τ : ℝ) :
    P.eval (τ ^ w) = ∑ i : Fin (P.natDegree + 1), P.coeff i * τ ^ (w * ((i : ℕ) : ℤ)) := by
  rw [eval_eq_sum_range, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zpow_mul, zpow_natCast]

theorem fiber_coeff_eq_zero (P : ℝ[X]) {w : ℤ} (hw : w ≠ 0) {N : ℤ}
    (h : ∀ n : ℕ, N < w * n → P.coeff n = 0) (k : ℤ) (hk : N < k) :
    fiber (fun i : Fin (P.natDegree + 1) => P.coeff i) (fun i => w * ((i : ℕ) : ℤ)) k = 0 := by
  by_cases hmem : ∃ n : ℕ, w * n = k
  · obtain ⟨n, rfl⟩ := hmem
    rw [fiber_coeff P hw, h n hk]
  · exact Finset.sum_eq_zero fun i _ => if_neg fun hi => hmem ⟨i, hi⟩

theorem coeff_of_sq_le_weight {P Q : ℝ[X]} {w : ℤ} (hw : w ≠ 0)
    (h : ∀ τ : ℝ, 0 < τ → P.eval τ ^ 2 ≤ Q.eval τ) (E : ℕ)
    (hQ : ∀ n : ℕ, w * (2 * E : ℕ) < w * n → Q.coeff n = 0) :
    (∀ n : ℕ, w * E < w * n → P.coeff n = 0) ∧ P.coeff E ^ 2 ≤ Q.coeff (2 * E) := by
  have h1 := tendsto_fiber (c := fun i : Fin (Q.natDegree + 1) => Q.coeff i)
    (e := fun i => w * ((i : ℕ) : ℤ)) (N := w * (2 * E : ℕ))
    fun k hk => fiber_coeff_eq_zero Q hw hQ k hk
  rw [fiber_coeff Q hw] at h1
  have h2 := laurent_growth (c := fun i : Fin (P.natDegree + 1) => P.coeff i)
    (e := fun i => w * ((i : ℕ) : ℤ))
    (g := fun τ => ∑ i : Fin (Q.natDegree + 1), Q.coeff i * τ ^ (w * ((i : ℕ) : ℤ)))
    (E := w * E) (K := Q.coeff (2 * E)) (fun τ hτ => by
      rw [← eval_eq_fiber_sum, ← eval_eq_fiber_sum]
      exact h _ (zpow_pos hτ w)) (by
      refine h1.congr fun τ => ?_
      congr 2
      push_cast
      ring)
  rw [fiber_coeff P hw] at h2
  refine ⟨fun n hn => ?_, h2.2⟩
  have := h2.1 _ hn
  rwa [fiber_coeff P hw] at this

theorem coeff_of_sq_le {P Q : ℝ[X]} (h : ∀ τ : ℝ, 0 < τ → P.eval τ ^ 2 ≤ Q.eval τ) (E : ℕ)
    (hQ : ∀ n, 2 * E < n → Q.coeff n = 0) :
    (∀ n, E < n → P.coeff n = 0) ∧ P.coeff E ^ 2 ≤ Q.coeff (2 * E) := by
  have := coeff_of_sq_le_weight (w := 1) one_ne_zero h E fun n hn => hQ n (by omega)
  exact ⟨fun n hn => this.1 n (by omega), this.2⟩

theorem coeff_of_sq_le_low {P Q : ℝ[X]} (h : ∀ τ : ℝ, 0 < τ → P.eval τ ^ 2 ≤ Q.eval τ) (E : ℕ)
    (hQ : ∀ n, n < 2 * E → Q.coeff n = 0) : ∀ n, n < E → P.coeff n = 0 := by
  have := coeff_of_sq_le_weight (w := -1) (by norm_num) h E fun n hn => hQ n (by omega)
  exact fun n hn => this.1 n (by omega)

/-! ### Polynomials below a polynomial of degree four in `t` -/

theorem rows {H : ℝ[X][X]} {P3 P2 P1 P0 : ℝ → ℝ}
    (h : ∀ y t : ℝ, H.evalEval y t ^ 2 ≤ t ^ 4 + P3 y * t ^ 3 + P2 y * t ^ 2 + P1 y * t + P0 y) :
    ∃ (e : ℝ) (P R : ℝ[X]), H = C (C e) * X ^ 2 + C P * X + C R ∧
      (∀ y t, H.evalEval y t = e * t ^ 2 + P.eval y * t + R.eval y) ∧
      (∀ y t, (P.eval y * t) ^ 2 ≤ t ^ 4 + P2 y * t ^ 2 + P0 y) ∧
      ∀ y, R.eval y ^ 2 ≤ P0 y := by
  have hy : ∀ y : ℝ, (∀ n, 2 < n → (H.coeff n).eval y = 0) ∧ (H.coeff 2).eval y ^ 2 ≤ 1 := by
    intro y
    have h1 := coeff_of_sq_le (P := H.map (evalRingHom y))
      (Q := X ^ 4 + C (P3 y) * X ^ 3 + C (P2 y) * X ^ 2 + C (P1 y) * X + C (P0 y))
      (fun τ _ => by
        have := h y τ
        rw [← eval₂_evalRingHom] at this
        rw [eval_map]
        simpa using this) 2 (fun n hn => by
        refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hn)
        compute_degree)
    simp only [coeff_map, coe_evalRingHom] at h1
    refine ⟨h1.1, h1.2.trans (le_of_eq ?_)⟩
    simp
  have hn : ∀ n, 2 < n → H.coeff n = 0 := fun n hn =>
    Polynomial.funext fun y => by rw [(hy y).1 n hn, eval_zero]
  have h2 : H.coeff 2 = C ((H.coeff 2).coeff 0) := by
    have h1 := (coeff_of_sq_le (P := H.coeff 2) (Q := 1) (fun τ _ => by
      rw [eval_one]
      exact (hy τ).2) 0 (fun n hn => by rw [coeff_one, if_neg (by omega)])).1
    exact eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.2
      ((degree_le_iff_coeff_zero _ _).2 fun n hn => h1 n (by exact_mod_cast hn)))
  have hH : H = C (C ((H.coeff 2).coeff 0)) * X ^ 2 + C (H.coeff 1) * X + C (H.coeff 0) := by
    rw [← h2]
    ext1 n
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · simp
    · rw [hn _ (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  have hev : ∀ y t, H.evalEval y t =
      (H.coeff 2).coeff 0 * t ^ 2 + (H.coeff 1).eval y * t + (H.coeff 0).eval y := by
    intro y t
    conv_lhs => rw [hH]
    simp [evalEval]
  refine ⟨(H.coeff 2).coeff 0, H.coeff 1, H.coeff 0, hH, hev, fun y t => ?_, fun y => ?_⟩
  · have h1 := h y t
    have h3 := h y (-t)
    rw [hev] at h1 h3
    nlinarith [sq_nonneg ((H.coeff 2).coeff 0 * t ^ 2 + (H.coeff 0).eval y)]
  · have h1 := h y 0
    rw [hev] at h1
    simpa using h1

theorem sq_coeff_two (e P R : ℝ[X]) :
    ((C e * X ^ 2 + C P * X + C R) ^ 2).coeff 2 = P ^ 2 + 2 * e * R := by
  have : (C e * X ^ 2 + C P * X + C R) ^ 2 = C (e ^ 2) * X ^ 4 + C (2 * e * P) * X ^ 3 +
      C (P ^ 2 + 2 * e * R) * X ^ 2 + C (2 * P * R) * X + C (R ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [this]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

theorem sq_coeff_zero (e P R : ℝ[X]) :
    ((C e * X ^ 2 + C P * X + C R) ^ 2).coeff 0 = R ^ 2 := by
  rw [coeff_zero_eq_eval_zero]
  simp

end TernaryCones
