import HarmonicValenceTwo.RealLine

set_option autoImplicit false

/-!
# Real roots of `e u^n + a u² + b u + c` for even `n ≥ 4`

By Rolle's theorem (`Polynomial.card_roots_toFinset_le_derivative`) a real polynomial has at most
one root more than its derivative.

* `card_roots_linePoly_le_four`: the third derivative `e n(n−1)(n−2) u^{n−3}` vanishes only at `0`,
  so the line polynomial has at most `4` distinct real roots.
* `card_roots_linePoly_le_two`: when `0 ≤ e a`, the function `e · g'(u) = e² n u^{n−1} + 2ea u + eb`
  is strictly increasing (`n − 1` odd), so `g'` has at most one root and `g` at most `2`.
-/

namespace LundbergFamilyCap

open Polynomial HarmonicValenceTwo

theorem linePoly_ne_zero_of_lead (n : ℕ) (hn : 3 ≤ n) (e a b c : ℝ) (he : e ≠ 0) :
    linePoly n e a b c ≠ 0 := by
  intro h
  have h1 := congrArg (fun p : ℝ[X] => p.coeff n) h
  have hn2 : n ≠ 2 := by omega
  have hn1 : 1 ≠ n := by omega
  have hn0 : n ≠ 0 := by omega
  exact he (by simpa [linePoly, coeff_X, coeff_C, hn2, hn1, hn0] using h1)

theorem eval_derivative_linePoly (n : ℕ) (e a b c u : ℝ) :
    (derivative (linePoly n e a b c)).eval u = e * n * u ^ (n - 1) + 2 * a * u + b := by
  simp [linePoly, derivative_X_pow]
  ring

theorem eval_derivative_two_linePoly (n : ℕ) (e a b c u : ℝ) :
    (derivative (derivative (linePoly n e a b c))).eval u =
      e * n * (n - 1 : ℕ) * u ^ (n - 1 - 1) + 2 * a := by
  simp [linePoly, derivative_X_pow]
  ring

theorem eval_derivative_three_linePoly (n : ℕ) (e a b c u : ℝ) :
    (derivative (derivative (derivative (linePoly n e a b c)))).eval u =
      e * n * (n - 1 : ℕ) * (n - 1 - 1 : ℕ) * u ^ (n - 1 - 1 - 1) := by
  simp [linePoly, derivative_X_pow]
  ring

theorem eval_eq_zero_of_mem_roots_toFinset {p : ℝ[X]} {u : ℝ} (h : u ∈ p.roots.toFinset) :
    p.eval u = 0 :=
  ((mem_roots'.mp (Multiset.mem_toFinset.mp h)).2)

/-- At most four distinct real roots for even `n ≥ 4`
(every `n ≥ 4` in fact; the third derivative vanishes only at `0`). -/
theorem card_roots_linePoly_le_four (n : ℕ) (hn : 4 ≤ n) (e a b c : ℝ) (he : e ≠ 0) :
    (linePoly n e a b c).roots.toFinset.card ≤ 4 := by
  set g := linePoly n e a b c
  have h3 : (derivative (derivative (derivative g))).roots.toFinset.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hz : ∀ u, u ∈ (derivative (derivative (derivative g))).roots.toFinset → u = 0 := by
      intro u hu
      have h0 := eval_eq_zero_of_mem_roots_toFinset hu
      rw [eval_derivative_three_linePoly] at h0
      have hc : e * n * (n - 1 : ℕ) * (n - 1 - 1 : ℕ) ≠ 0 := by
        have h1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2 : ((n - 1 - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero he h0') h1) h2
      exact pow_eq_zero_iff (by omega) |>.mp ((mul_eq_zero.mp h0).resolve_left hc)
    rw [hz x hx, hz y hy]
  have r1 := card_roots_toFinset_le_derivative g
  have r2 := card_roots_toFinset_le_derivative (derivative g)
  have r3 := card_roots_toFinset_le_derivative (derivative (derivative g))
  omega

/-- When `0 ≤ e a` and `n` is even, at most two distinct real roots. -/
theorem card_roots_linePoly_le_two (n : ℕ) (hn : 4 ≤ n) (hev : Even n) (e a b c : ℝ)
    (he : e ≠ 0) (hea : 0 ≤ e * a) :
    (linePoly n e a b c).roots.toFinset.card ≤ 2 := by
  set g := linePoly n e a b c
  have hodd : Odd (n - 1) := Nat.Even.sub_odd (by omega) hev odd_one
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hmono : StrictMono (fun u : ℝ => e * (e * n * u ^ (n - 1) + 2 * a * u + b)) := by
    intro x y hxy
    have hp : x ^ (n - 1) < y ^ (n - 1) := hodd.strictMono_pow hxy
    have he2 : 0 < e ^ 2 * n := by positivity
    have h1 : e ^ 2 * n * x ^ (n - 1) < e ^ 2 * n * y ^ (n - 1) :=
      mul_lt_mul_of_pos_left hp he2
    have h2 : 2 * (e * a) * x ≤ 2 * (e * a) * y :=
      mul_le_mul_of_nonneg_left hxy.le (by positivity)
    simp only
    nlinarith
  have h1 : (derivative g).roots.toFinset.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hx0 := eval_eq_zero_of_mem_roots_toFinset hx
    have hy0 := eval_eq_zero_of_mem_roots_toFinset hy
    rw [eval_derivative_linePoly] at hx0 hy0
    apply hmono.injective
    simp only [hx0, hy0]
  have r1 := card_roots_toFinset_le_derivative g
  omega

end LundbergFamilyCap
