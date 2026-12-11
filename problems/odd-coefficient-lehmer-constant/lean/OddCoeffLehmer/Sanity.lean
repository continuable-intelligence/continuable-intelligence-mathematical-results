import OddCoeffLehmer.Statement

set_option autoImplicit false

/-!
Sanity.lean: satisfiability witnesses for the hypotheses of `Statement`, degenerate objects, and
a negative witness at the essential boundary (the hypothesis `NoCyclotomicFactor` cannot be
dropped). -/

open Polynomial

namespace OddCoeffLehmer

/-- A polynomial without unimodular complex roots has no cyclotomic factor: every `Φ_k` (`k ≥ 1`)
vanishes at a primitive `k`-th root of unity, which has norm one. -/
theorem noCyclotomicFactor_of_no_unimodular_root (f : ℤ[X])
    (h : ∀ z : ℂ, ‖z‖ = 1 → (f.map (Int.castRingHom ℂ)).eval z ≠ 0) : NoCyclotomicFactor f := by
  intro k hk hdvd
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  have hprim := Complex.isPrimitiveRoot_exp k hk0
  have hroot : (cyclotomic k ℂ).IsRoot (Complex.exp (2 * Real.pi * Complex.I / k)) :=
    (isRoot_cyclotomic_iff_charZero hk).mpr hprim
  have hmap : (cyclotomic k ℤ).map (Int.castRingHom ℂ) ∣ f.map (Int.castRingHom ℂ) :=
    Polynomial.map_dvd _ hdvd
  rw [map_cyclotomic_int] at hmap
  obtain ⟨q, hq⟩ := hmap
  apply h _ (hprim.norm'_eq_one hk0)
  rw [hq, eval_mul, hroot.eq_zero, zero_mul]

/-- Degenerate object: the constant `1` has odd coefficients. -/
theorem oddCoeffs_one : OddCoeffs 1 := by
  intro i hi
  simp only [natDegree_one, Nat.le_zero] at hi
  subst hi
  simp

/-- Degenerate object: the constant `1` has no cyclotomic factor (each `Φ_k`, `k ≥ 1`, has positive
degree). -/
theorem noCyclotomicFactor_one : NoCyclotomicFactor 1 := by
  intro k hk hdvd
  have hle := natDegree_le_of_dvd hdvd one_ne_zero
  rw [natDegree_cyclotomic, natDegree_one] at hle
  exact (Nat.totient_pos.mpr hk).ne' (Nat.le_zero.mp hle)

/-- Witness of both hypotheses with positive degree: `X - 3` (coefficients `-3`, `1`). -/
theorem oddCoeffs_X_sub_three : OddCoeffs (X - C 3) := by
  intro i hi
  rw [natDegree_X_sub_C] at hi
  interval_cases i
  · rw [coeff_sub, coeff_X_zero, coeff_C_zero]
    exact ⟨-2, by norm_num⟩
  · rw [coeff_sub, coeff_X_one, coeff_C_succ]
    exact ⟨0, by norm_num⟩

theorem noCyclotomicFactor_X_sub_three : NoCyclotomicFactor (X - C 3) := by
  apply noCyclotomicFactor_of_no_unimodular_root
  intro z hz hzero
  rw [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hzero
  have h3 : z = (Int.castRingHom ℂ) 3 := sub_eq_zero.mp hzero
  rw [h3] at hz
  norm_num at hz

/-- The witness `X - 3` has `log M = log 3`. -/
theorem logMahler_X_sub_three : logMahler (X - C 3) = Real.log 3 := by
  unfold logMahler
  rw [Polynomial.map_sub, map_X, map_C, logMahlerMeasure_X_sub_C]
  have h : ‖(Int.castRingHom ℂ) 3‖ = 3 := by norm_num
  rw [h, Real.posLog_eq_log (by norm_num)]

/-- Any constant admitted by `Statement` is at most `2 log 3` (from `X - 3`): the statement is not
vacuous on the upper side. (The sharper upper bound `log((1+√5)/2)` of Garza et al., Theorem
1.2, is cited, not proved here.) -/
theorem statement_constant_le (c : ℝ)
    (hc : ∀ f : ℤ[X], OddCoeffs f → NoCyclotomicFactor f →
      c * ((f.natDegree : ℝ) / ((f.natDegree : ℝ) + 1)) ≤ logMahler f) :
    c ≤ 2 * Real.log 3 := by
  have h := hc _ oddCoeffs_X_sub_three noCyclotomicFactor_X_sub_three
  rw [logMahler_X_sub_three, natDegree_X_sub_C] at h
  norm_num at h
  linarith

/-- `X + 1` has odd coefficients. -/
theorem oddCoeffs_X_add_one : OddCoeffs (X + C 1) := by
  intro i hi
  rw [natDegree_X_add_C] at hi
  interval_cases i
  · rw [coeff_add, coeff_X_zero, coeff_C_zero]
    exact ⟨0, by norm_num⟩
  · rw [coeff_add, coeff_X_one, coeff_C_succ]
    exact ⟨0, by norm_num⟩

/-- `X + 1 = Φ_2` has `log M = 0`. -/
theorem logMahler_X_add_one : logMahler (X + C 1) = 0 := by
  unfold logMahler
  rw [Polynomial.map_add, map_X, map_C, logMahlerMeasure_X_add_C]
  simp

/-- Negative witness at the essential boundary: without `NoCyclotomicFactor` no positive constant
works, because `X + 1` has odd coefficients and `log M(X + 1) = 0`. -/
theorem noCyclotomicFactor_essential (c : ℝ) (hc : 0 < c) :
    ¬ ∀ f : ℤ[X], OddCoeffs f →
      c * ((f.natDegree : ℝ) / ((f.natDegree : ℝ) + 1)) ≤ logMahler f := by
  intro h
  have h1 := h _ oddCoeffs_X_add_one
  rw [logMahler_X_add_one, natDegree_X_add_C] at h1
  norm_num at h1
  linarith

/-- The degenerate constant `1` satisfies the conclusion for every `c` (both sides are `0`). -/
theorem conclusion_one (c : ℝ) :
    c * (((1 : ℤ[X]).natDegree : ℝ) / (((1 : ℤ[X]).natDegree : ℝ) + 1)) ≤ logMahler 1 := by
  unfold logMahler
  simp

/-- `Statement` begins with an existential quantifier, so the telescope of hypotheses in front of
it is empty (the gate's satisfiability formula is `True`). The hypotheses inside it are inhabited by
`oddCoeffs_X_sub_three` with `noCyclotomicFactor_X_sub_three`, and by the degenerate constant `1`
(`oddCoeffs_one`, `noCyclotomicFactor_one`, `conclusion_one`). -/
theorem statement_witness : True := trivial

end OddCoeffLehmer
