import DualMeanValueTwo.Reduction

set_option autoImplicit false

namespace DualMeanValueTwo

open Polynomial Finset Filter Metric

/-- The polynomial `1 + S_{a,b}(X)`. -/
noncomputable def shiftedPoly (a b : ℕ) : ℂ[X] :=
  1 + ∑ j ∈ Icc 1 b, C ((b.choose j : ℂ) / ((a + b).choose j : ℂ)) * X ^ j

lemma eval_shiftedPoly (a b : ℕ) (ζ : ℂ) :
    (shiftedPoly a b).eval ζ = 1 + shiftedS a b ζ := by
  simp [shiftedPoly, shiftedS, eval_finsetSum]

lemma degree_shiftedPoly_pos (a b : ℕ) (hb : 1 ≤ b) : 0 < (shiftedPoly a b).degree := by
  have hc : (shiftedPoly a b).coeff b = (b.choose b : ℂ) / ((a + b).choose b : ℂ) := by
    rw [shiftedPoly, coeff_add, Polynomial.coeff_one, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    have hb0 : b ≠ 0 := by omega
    simp [hb0, hb]
  have hne : (shiftedPoly a b).coeff b ≠ 0 := by
    rw [hc, Nat.choose_self]
    have : ((a + b).choose b : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    simpa using this
  have h := le_degree_of_ne_zero hne
  exact lt_of_lt_of_le (by exact_mod_cast hb) h

lemma continuous_shiftedS (a b : ℕ) : Continuous (shiftedS a b) := by
  unfold shiftedS; fun_prop

lemma differentiable_shiftedS (a b : ℕ) : Differentiable ℂ (shiftedS a b) := by
  unfold shiftedS; fun_prop

/-- The sublevel set `{v : |q(v)| < 1}` is bounded (`q` is a polynomial of degree `k ≥ 1`). -/
lemma isBounded_norm_lt_one (m k : ℕ) (hk : 1 ≤ k) :
    Bornology.IsBounded {v : ℂ | ‖1 + shiftedS m k (1 - v)‖ < 1} := by
  have hz : Tendsto (fun v : ℂ => ‖1 - v‖) (cocompact ℂ) atTop := by
    have h1 : Tendsto (fun v : ℂ => ‖v‖ - 1) (cocompact ℂ) atTop :=
      tendsto_atTop_add_const_right _ (-1) tendsto_norm_cocompact_atTop
    refine tendsto_atTop_mono (fun v => ?_) h1
    have := norm_sub_norm_le v 1
    rw [norm_one, norm_sub_rev] at this
    exact this
  have ht := Polynomial.tendsto_norm_atTop (shiftedPoly m k) (degree_shiftedPoly_pos m k hk) hz
  have hev := ht.eventually (eventually_ge_atTop 1)
  obtain ⟨t, htc, hts⟩ := (Filter.mem_cocompact).mp hev
  refine htc.isBounded.subset (fun v hv => ?_)
  by_contra hvt
  have h1 : 1 ≤ ‖(shiftedPoly m k).eval (1 - v)‖ := hts hvt
  rw [eval_shiftedPoly] at h1
  exact absurd hv (not_lt.mpr h1)

/-- `q(0) = 1 + S_{m,k}(1)` has modulus `> 1`. -/
lemma one_lt_norm_q_zero (m k : ℕ) (hk : 1 ≤ k) : 1 < ‖1 + shiftedS m k (1 - 0)‖ := by
  have e : shiftedS m k (1 - 0)
      = ((∑ j ∈ Icc 1 k, ((k.choose j : ℝ) / ((m + k).choose j : ℝ)) : ℝ) : ℂ) := by
    simp [shiftedS]
  have hpos : 0 < ∑ j ∈ Icc 1 k, ((k.choose j : ℝ) / ((m + k).choose j : ℝ)) := by
    apply Finset.sum_pos'
    · intro j _; positivity
    · refine ⟨1, by simp [hk], ?_⟩
      have h1 : 0 < k.choose 1 := Nat.choose_pos hk
      have h2 : 0 < (m + k).choose 1 := Nat.choose_pos (by omega)
      positivity
  rw [e]
  have e2 : (1 : ℂ) + ((∑ j ∈ Icc 1 k, ((k.choose j : ℝ) / ((m + k).choose j : ℝ)) : ℝ) : ℂ)
      = (((1 : ℝ) + ∑ j ∈ Icc 1 k, ((k.choose j : ℝ) / ((m + k).choose j : ℝ)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  linarith

/-- The minimum principle for `Re p` on the bounded set `{|q| < 1}`. If `Re p ≥ 1` on the
arc `|q| = 1, Re v < 1` of its boundary, then `Re p ≥ 1` on all of `{|q| ≤ 1}`; the rest of the
boundary (`Re v ≥ 1`) is settled by the general Fejér step. Here `p = 1 + S_{k,m}(1 - 1/v)`,
`q = 1 + S_{m,k}(1 - v)`. -/
theorem one_le_re_of_norm_q_le (k m : ℕ) (hk : 1 ≤ k)
    (hB : ∀ v : ℂ, v.re < 1 → ‖1 + shiftedS m k (1 - v)‖ = 1 →
      1 ≤ (1 + shiftedS k m (1 - v⁻¹)).re)
    (v : ℂ) (hv : ‖1 + shiftedS m k (1 - v)‖ ≤ 1) :
    1 ≤ (1 + shiftedS k m (1 - v⁻¹)).re := by
  set U : Set ℂ := {v : ℂ | ‖1 + shiftedS m k (1 - v)‖ < 1} with hU
  have hqc : Continuous fun v : ℂ => ‖1 + shiftedS m k (1 - v)‖ :=
    continuous_norm.comp (continuous_const.add
      ((continuous_shiftedS m k).comp (continuous_const.sub continuous_id)))
  have hUo : IsOpen U := isOpen_lt hqc continuous_const
  have hcl : closure U ⊆ {v : ℂ | ‖1 + shiftedS m k (1 - v)‖ ≤ 1} :=
    closure_minimal (fun v (hv : ‖1 + shiftedS m k (1 - v)‖ < 1) =>
      (le_of_lt hv : ‖1 + shiftedS m k (1 - v)‖ ≤ 1)) (isClosed_le hqc continuous_const)
  have h0 : ∀ z ∈ closure U, z ≠ 0 := by
    intro z hz h
    have := hcl hz
    rw [Set.mem_ofPred_eq, h] at this
    exact absurd this (not_le.mpr (one_lt_norm_q_zero m k hk))
  have hbd : ∀ z : ℂ, ‖1 + shiftedS m k (1 - z)‖ = 1 → 1 ≤ (1 + shiftedS k m (1 - z⁻¹)).re := by
    intro z h1
    by_cases hre : 1 ≤ z.re
    · exact one_le_re_of_one_le_re k hk m z hre
    · exact hB z (not_le.mp hre) h1
  rcases lt_or_eq_of_le hv with hlt | heq
  · have hd : DifferentiableOn ℂ (fun z : ℂ => Complex.exp (-shiftedS k m (1 - z⁻¹)))
        (closure U) := by
      intro z hz
      have hz0 := h0 z hz
      apply DifferentiableAt.differentiableWithinAt
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - z⁻¹) z :=
        (differentiableAt_const _).sub (differentiableAt_inv hz0)
      exact (((differentiable_shiftedS k m).differentiableAt.comp z h1).neg).cexp
    have key := Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_norm_lt_one m k hk) hd.diffContOnCl (C := 1) (by
        intro z hz
        rw [hUo.frontier_eq] at hz
        have h1 : ‖1 + shiftedS m k (1 - z)‖ = 1 := le_antisymm (hcl hz.1) (not_lt.mp hz.2)
        have := hbd z h1
        rw [Complex.add_re, Complex.one_re] at this
        rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
        linarith)
      (subset_closure hlt)
    rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff] at key
    rw [Complex.add_re, Complex.one_re]
    linarith
  · exact hbd v heq

/-- The crescent from the boundary law. -/
theorem crescent_of_boundary (k m : ℕ) (hk : 1 ≤ k)
    (hB : ∀ v : ℂ, v.re < 1 → ‖1 + shiftedS m k (1 - v)‖ = 1 →
      1 ≤ (1 + shiftedS k m (1 - v⁻¹)).re)
    (v : ℂ) (hq : ‖1 + shiftedS m k (1 - v)‖ < 1) : 1 ≤ ‖1 + shiftedS k m (1 - v⁻¹)‖ :=
  (one_le_re_of_norm_q_le k m hk hB v hq.le).trans (Complex.re_le_norm _)

/-- The key inequality at `(k, m)` from the boundary law at `(k, m)`. -/
theorem key_of_boundary (k m : ℕ) (hk : 1 ≤ k)
    (hB : ∀ v : ℂ, v.re < 1 → ‖1 + shiftedS m k (1 - v)‖ = 1 →
      1 ≤ (1 + shiftedS k m (1 - v⁻¹)).re)
    (v : ℂ) : KeyAt k m v :=
  key_of_crescent k m hk v fun _ hq => crescent_of_boundary k m hk hB v hq

end DualMeanValueTwo
