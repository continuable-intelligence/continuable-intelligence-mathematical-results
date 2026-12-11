import WeylDivisible.Steps
import WeylDivisible.Cov

/-! # The witness -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

/-- `τ = √2 - 1`. -/
noncomputable def tau : ℝ := Real.sqrt 2 - 1

theorem tau_sq : tau ^ 2 = 1 - 2 * tau := by
  have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold tau
  linear_combination this

theorem tau_pos : 0 < tau := by
  have : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt] <;> norm_num
  unfold tau; linarith

theorem two_tau_lt : 2 * tau < 1 := by
  have h := tau_sq
  have := pow_pos tau_pos 2
  linarith

/-- The probabilities of the mixture: `p_{k,l}` is one third of `τ³, τ, τ²` for `k = 0, 1, 2`, and
`p_{0,0}` has the additional mass `2τ²`. -/
noncomputable def weight (k l : Fin 3) : ℝ :=
  ![tau ^ 3, tau, tau ^ 2] k / 3 + if k = 0 ∧ l = 0 then 2 * tau ^ 2 else 0

theorem weight_nonneg (k l : Fin 3) : 0 ≤ weight k l := by
  have := tau_pos
  unfold weight
  fin_cases k <;> fin_cases l <;> simp <;> positivity

theorem weight_sum : ∑ k, ∑ l, weight k l = 1 := by
  simp [weight, Fin.sum_univ_three, show (2 : Fin 3) ≠ 0 by decide]
  linear_combination (tau + 1) * tau_sq

/-- The witness channel, a mixture of Weyl conjugations. -/
noncomputable def witness : Superop := ∑ k, ∑ l, (weight k l : ℂ) • ad (weyl k l)

theorem isWeylDiagonal_witness : IsWeylDiagonal witness :=
  ⟨weight, weight_nonneg, weight_sum, rfl⟩

/-- A uniform mixture over the clock powers is the shifted diagonal part. -/
theorem sum_ad_weyl (k : Fin 3) (ρ : M3) : ∑ l, ad (weyl k l) ρ =
    (3 : ℂ) • Matrix.diagonal fun i => ρ (i - k) (i - k) := by
  have h : ∀ l i j, ad (weyl k l) ρ i j =
      ω ^ ((l : ℕ) * ((i - k : Fin 3) : ℕ)) * (ω ^ 2) ^ ((l : ℕ) * ((j - k : Fin 3) : ℕ)) *
        ρ (i - k) (j - k) := by
    intro l i j
    rw [ad_apply, Matrix.mul_apply]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, weyl_entry, ← sub_eq_iff_eq_add]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, apply_ite star,
      star_zero, mul_ite, mul_zero, star_pow, star_ω]
    ring
  ext i j
  rw [Matrix.sum_apply, Fin.sum_univ_three, h, h, h, Matrix.smul_apply, Matrix.diagonal_apply]
  have hij : i = j ↔ i - k = j - k := by simp
  simp only [hij]
  generalize i - k = a
  generalize j - k = b
  have h3 := ω_cube
  have h1 := ω_sum
  fin_cases a <;> fin_cases b <;> simp
  · ring
  · linear_combination ρ 0 1 * (h1 + ω * h3)
  · linear_combination ρ 0 2 * (h1 + (ω + ω ^ 2 * (ω ^ 3 + 1)) * h3)
  · linear_combination ρ 1 0 * h1
  · linear_combination ρ 1 1 * (ω ^ 3 + 2) * h3
  · linear_combination ρ 1 2 * (h1 + (ω ^ 2 + ω * (ω ^ 6 + ω ^ 3 + 1)) * h3)
  · linear_combination ρ 2 0 * (h1 + ω * h3)
  · linear_combination ρ 2 1 * (h1 + (ω + ω ^ 2 * (ω ^ 3 + 1)) * h3)
  · linear_combination ρ 2 2 * (ω ^ 3 + 1 + (ω ^ 9 + ω ^ 6 + ω ^ 3 + 1)) * h3

/-- The explicit formula of the witness. -/
theorem witness_apply (ρ : M3) : witness ρ = (2 * tau ^ 2 : ℂ) • ρ +
    ((tau ^ 3 : ℂ) • (Matrix.diagonal fun i => ρ i i) +
      (tau : ℂ) • (Matrix.diagonal fun i => ρ (i - 1) (i - 1)) +
      (tau ^ 2 : ℂ) • (Matrix.diagonal fun i => ρ (i - 2) (i - 2))) := by
  have hw : ∀ k l, (weight k l : ℂ) • ad (weyl k l) ρ =
      (((![tau ^ 3, tau, tau ^ 2] k / 3 : ℝ) : ℂ)) • ad (weyl k l) ρ +
        if k = 0 ∧ l = 0 then (2 * tau ^ 2 : ℂ) • ρ else 0 := by
    intro k l
    rw [weight]
    by_cases h : k = 0 ∧ l = 0
    · rw [if_pos h, if_pos h, h.1, h.2, weyl_zero, ad_one, one_app]
      push_cast
      rw [add_smul]
    · rw [if_neg h, if_neg h, add_zero, add_zero]
  rw [witness, sum_app]
  simp only [sum_app, smul_app, hw, Finset.sum_add_distrib, ← Finset.smul_sum, sum_ad_weyl]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp [show (2 : Fin 3) ≠ 0 by decide]
  module

/-! ### The witness as a product of five steps -/

theorem step_one_two (x y : ℝ) (ρ : M3) : step 1 2 x y ρ =
    !![ρ 0 0, y * ρ 0 1, ρ 0 2; y * ρ 1 0, x * ρ 1 1, y * ρ 1 2;
      ρ 2 0, y * ρ 2 1, ρ 2 2 + (1 - x) * ρ 1 1] := by
  rw [step_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [unit, Matrix.single_apply, Matrix.mul_apply] <;> ring

theorem step_zero_one (x y : ℝ) (ρ : M3) : step 0 1 x y ρ =
    !![x * ρ 0 0, y * ρ 0 1, y * ρ 0 2; y * ρ 1 0, ρ 1 1 + (1 - x) * ρ 0 0, ρ 1 2;
      y * ρ 2 0, ρ 2 1, ρ 2 2] := by
  rw [step_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [unit, Matrix.single_apply, Matrix.mul_apply] <;> ring

theorem step_two_zero (x y : ℝ) (ρ : M3) : step 2 0 x y ρ =
    !![ρ 0 0 + (1 - x) * ρ 2 2, ρ 0 1, y * ρ 0 2; ρ 1 0, ρ 1 1, y * ρ 1 2;
      y * ρ 2 0, y * ρ 2 1, x * ρ 2 2] := by
  rw [step_apply]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [unit, Matrix.single_apply, Matrix.mul_apply] <;> ring

/-- `q = √(1 - τ)`, the coherence factor of four of the steps. -/
noncomputable def qfac : ℝ := Real.sqrt (1 - tau)

theorem qfac_sq : qfac ^ 2 = 1 - tau :=
  Real.sq_sqrt (by linarith [two_tau_lt, tau_pos])

theorem qfac_pos : 0 < qfac := Real.sqrt_pos.mpr (by linarith [two_tau_lt, tau_pos])

/-- Five steps `1 → 2`, `0 → 1`, `2 → 0`, `1 → 2`, `0 → 1`, the first one applied first, compose to
the witness. -/
theorem witness_eq_product :
    step 0 1 ((1 + tau) / 2) qfac * (step 1 2 (1 - tau) qfac * (step 2 0 tau (qfac ^ 2) *
      (step 0 1 (1 - tau) qfac * step 1 2 (1 - tau) qfac))) = witness := by
  have ht : (tau : ℂ) ^ 2 = 1 - 2 * tau := by
    have := tau_sq
    exact_mod_cast this
  have hq : (qfac : ℂ) ^ 2 = 1 - tau := by
    have := qfac_sq
    exact_mod_cast this
  ext1 ρ
  rw [witness_apply]
  simp only [mul_app, step_one_two, step_zero_one, step_two_zero]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [show (-1 : Fin 3) = 2 from rfl, show (-2 : Fin 3) = 1 from rfl]
  · linear_combination (-(1 / 2 + tau) * ρ 0 0 - 1 / 2 * ρ 2 2 - tau / 2 * ρ 1 1) * ht
  · linear_combination ρ 0 1 * ((qfac ^ 2 + 1 - tau) * hq - ht)
  · linear_combination ρ 0 2 * ((qfac ^ 2 + 1 - tau) * hq - ht)
  · linear_combination ρ 1 0 * ((qfac ^ 2 + 1 - tau) * hq - ht)
  · linear_combination (-(1 + tau / 2) * ρ 1 1 - 1 / 2 * ρ 0 0 - 1 / 2 * ρ 2 2) * ht
  · linear_combination ρ 1 2 * ((qfac ^ 2 + 1 - tau) * hq - ht)
  · linear_combination ρ 2 0 * ((qfac ^ 2 + 1 - tau) * hq - ht)
  · linear_combination ρ 2 1 * ((qfac ^ 2 + 1 - tau) * hq - ht)
  · linear_combination (-tau * ρ 2 2) * ht

theorem witness_mem_divisible : witness ∈ divisible := by
  have h1 := tau_pos
  have h2 := two_tau_lt
  have hq := qfac_sq
  have hq0 := qfac_pos
  have ht := tau_sq
  obtain ⟨L1, g1, e1⟩ := step_eq_exp (i := 1) (j := 2) (by decide) (x := 1 - tau) (y := qfac)
    (by linarith) (by linarith) hq0 hq.le
  obtain ⟨L2, g2, e2⟩ := step_eq_exp (i := 0) (j := 1) (by decide) (x := 1 - tau) (y := qfac)
    (by linarith) (by linarith) hq0 hq.le
  obtain ⟨L3, g3, e3⟩ := step_eq_exp (i := 2) (j := 0) (by decide) (x := tau) (y := qfac ^ 2)
    (by linarith) (by linarith) (by positivity) (by rw [hq]; nlinarith)
  obtain ⟨L5, g5, e5⟩ := step_eq_exp (i := 0) (j := 1) (by decide) (x := (1 + tau) / 2)
    (y := qfac) (by linarith) (by linarith) hq0 (by rw [hq]; nlinarith)
  refine ⟨[L5, L1, L3, L2, L1], ?_, ?_⟩
  · intro L hL
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl | rfl
    exacts [g5, g1, g3, g2, g1]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, e1, e2, e3, e5,
      witness_eq_product]

/-- The five factors are exponentials of GKSL generators and their product is the witness. -/
theorem witness_factors : ∃ L₁ L₂ L₃ L₄ L₅ : Superop,
    (IsGKSL L₁ ∧ IsGKSL L₂ ∧ IsGKSL L₃ ∧ IsGKSL L₄ ∧ IsGKSL L₅) ∧
    NormedSpace.exp L₁ = step 0 1 ((1 + tau) / 2) qfac ∧
    NormedSpace.exp L₂ = step 1 2 (1 - tau) qfac ∧
    NormedSpace.exp L₃ = step 2 0 tau (qfac ^ 2) ∧
    NormedSpace.exp L₄ = step 0 1 (1 - tau) qfac ∧
    NormedSpace.exp L₅ = step 1 2 (1 - tau) qfac ∧
    witness = NormedSpace.exp L₁ * NormedSpace.exp L₂ * NormedSpace.exp L₃ *
      NormedSpace.exp L₄ * NormedSpace.exp L₅ := by
  have h1 := tau_pos
  have h2 := two_tau_lt
  have hq := qfac_sq
  have hq0 := qfac_pos
  have ht := tau_sq
  obtain ⟨L1, g1, e1⟩ := step_eq_exp (i := 1) (j := 2) (by decide) (x := 1 - tau) (y := qfac)
    (by linarith) (by linarith) hq0 hq.le
  obtain ⟨L2, g2, e2⟩ := step_eq_exp (i := 0) (j := 1) (by decide) (x := 1 - tau) (y := qfac)
    (by linarith) (by linarith) hq0 hq.le
  obtain ⟨L3, g3, e3⟩ := step_eq_exp (i := 2) (j := 0) (by decide) (x := tau) (y := qfac ^ 2)
    (by linarith) (by linarith) (by positivity) (by rw [hq]; nlinarith)
  obtain ⟨L5, g5, e5⟩ := step_eq_exp (i := 0) (j := 1) (by decide) (x := (1 + tau) / 2)
    (y := qfac) (by linarith) (by linarith) hq0 (by rw [hq]; nlinarith)
  refine ⟨L5, L1, L3, L2, L1, ⟨g5, g1, g3, g2, g1⟩, e5, e1, e3, e2, e1, ?_⟩
  rw [e1, e2, e3, e5, ← witness_eq_product]
  simp only [mul_assoc]

end WeylDivisible
