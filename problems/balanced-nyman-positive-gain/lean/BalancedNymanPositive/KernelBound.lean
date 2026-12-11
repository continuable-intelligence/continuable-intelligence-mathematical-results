import BalancedNymanPositive.AH.Endpoint

/-!
# The uniform bound of the endpoint kernel

`Endpoint.kernel n` is the reproducing kernel of the point `0` for polynomials of degree at
most `n` in `L^2(0,1)`, with `int_0^1 kernel^2 = kernel 0 = (n+1)^2`. Here:

* `sq_eval_zero_le`: `p(0)^2 <= (n+1)^2 int_0^1 p^2` for every polynomial of degree `<= n`
  (the squared distance from `p` to `lambda * kernel`, `lambda = p(0)/(n+1)^2`, is nonnegative);
* `sq_eval_le`: the same at every point `x in [0,1]`: one of the two affine reparametrizations
  `y -> x - x y` (onto `[0,x]`) and `y -> x + (1-x) y` (onto `[x,1]`) sends `0` to `x` and does
  not increase the mean square, because `I_L <= x I` or `I_R <= (1-x) I` with
  `I_L + I_R = I`;
* `abs_kernel_le`: `|kernel n x| <= (n+1)^2` on `[0,1]` (apply the previous bound to the kernel).
-/

set_option autoImplicit false

namespace BalancedNymanPositive
open Polynomial MeasureTheory intervalIntegral
open ArithmeticHeight.Endpoint
noncomputable section

private theorem eval_range {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (x : ℝ) :
    p.eval x = ∑ j ∈ Finset.range (n + 1), p.coeff j * x ^ j :=
  eval_eq_sum_range' (Nat.lt_succ_of_le hp) x

private theorem ii {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

/-- The evaluation at the endpoint is bounded by the mean square. -/
theorem sq_eval_zero_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    (p.eval 0) ^ 2 ≤ (n + 1 : ℝ) ^ 2 * ∫ x in (0:ℝ)..1, (p.eval x) ^ 2 := by
  have hK := kernel_continuous n
  have hP : Continuous fun x => p.eval x := p.continuous
  have hrep : (∫ x in (0:ℝ)..1, kernel n x * p.eval x) = p.eval 0 := by
    rw [show (fun x => kernel n x * p.eval x) =
        fun x => kernel n x * ∑ j ∈ Finset.range (n + 1), p.coeff j * x ^ j from
      funext fun x => by rw [eval_range hp]]
    rw [reproduces n (fun j => p.coeff j)]
    exact coeff_zero_eq_eval_zero p
  have hE := kernel_energy n
  set c : ℝ := (n + 1 : ℝ) ^ 2
  have hc : 0 < c := by positivity
  set l : ℝ := p.eval 0 / c
  have hnn : 0 ≤ ∫ x in (0:ℝ)..1, (p.eval x - l * kernel n x) ^ 2 :=
    integral_nonneg zero_le_one (fun _ _ => sq_nonneg _)
  have hexp : (∫ x in (0:ℝ)..1, (p.eval x - l * kernel n x) ^ 2) =
      (∫ x in (0:ℝ)..1, (p.eval x) ^ 2) - 2 * l * (∫ x in (0:ℝ)..1, kernel n x * p.eval x)
        + l ^ 2 * ∫ x in (0:ℝ)..1, (kernel n x) ^ 2 := by
    have e : (fun x => (p.eval x - l * kernel n x) ^ 2) =
        fun x => ((p.eval x) ^ 2 - (2 * l) * (kernel n x * p.eval x)) + l ^ 2 * (kernel n x) ^ 2
          := by
      funext x; ring
    rw [e, integral_add (ii (by fun_prop) _ _) (ii (by fun_prop) _ _),
      integral_sub (ii (by fun_prop) _ _) (ii (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [hexp, hrep, hE] at hnn
  have hl : l * c = p.eval 0 := div_mul_cancel₀ _ hc.ne'
  have key : (p.eval 0) ^ 2 / c ≤ ∫ x in (0:ℝ)..1, (p.eval x) ^ 2 := by
    have : 2 * l * p.eval 0 - l ^ 2 * c = (p.eval 0) ^ 2 / c := by
      rw [← hl]; field_simp; ring
    linarith
  calc (p.eval 0) ^ 2 = c * ((p.eval 0) ^ 2 / c) := by field_simp
    _ ≤ c * ∫ x in (0:ℝ)..1, (p.eval x) ^ 2 := mul_le_mul_of_nonneg_left key hc.le

private theorem natDegree_comp_affine {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) (a c : ℝ) :
    (p.comp (C a + C c * X)).natDegree ≤ n := by
  refine natDegree_comp_le.trans ?_
  have h1 : (C a + C c * X : ℝ[X]).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  calc p.natDegree * (C a + C c * X : ℝ[X]).natDegree ≤ n * 1 := Nat.mul_le_mul hp h1
    _ = n := mul_one n

/-- The evaluation at any point of the unit interval is bounded by the mean square. -/
theorem sq_eval_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) {x : ℝ} (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    (p.eval x) ^ 2 ≤ (n + 1 : ℝ) ^ 2 * ∫ y in (0:ℝ)..1, (p.eval y) ^ 2 := by
  set c : ℝ := (n + 1 : ℝ) ^ 2
  have hc : 0 < c := by positivity
  set f : ℝ → ℝ := fun y => (p.eval y) ^ 2
  have hf : Continuous f := by fun_prop
  set IL := ∫ y in (0:ℝ)..x, f y
  set IR := ∫ y in x..1, f y
  have hI : (∫ y in (0:ℝ)..1, f y) = IL + IR :=
    (integral_add_adjacent_intervals (ii hf _ _) (ii hf _ _)).symm
  have hIL : 0 ≤ IL := integral_nonneg hx0 (fun _ _ => sq_nonneg _)
  have hIR : 0 ≤ IR := integral_nonneg hx1 (fun _ _ => sq_nonneg _)
  change f x ≤ c * ∫ y in (0:ℝ)..1, f y
  rw [hI]
  rcases hx0.eq_or_lt with h0 | h0
  · subst h0
    have h := sq_eval_zero_le hp
    change f 0 ≤ c * ∫ y in (0:ℝ)..1, f y at h
    rwa [hI] at h
  by_cases hcase : IL ≤ x * (IL + IR)
  · -- reflect `[0,x]` onto `[0,1]`
    set q := p.comp (C x + C (-x) * X)
    have hq := sq_eval_zero_le (natDegree_comp_affine hp x (-x) : q.natDegree ≤ n)
    have hq0 : q.eval 0 = p.eval x := by simp [q]
    have hqi : (∫ y in (0:ℝ)..1, (q.eval y) ^ 2) = x⁻¹ * IL := by
      have e : (fun y => (q.eval y) ^ 2) = fun y => f (x - x * y) := by
        funext y; simp [q, f]; ring_nf
      rw [e, intervalIntegral.integral_comp_sub_mul f h0.ne' x]
      simp [IL]
    rw [hq0, hqi] at hq
    calc f x = (p.eval x) ^ 2 := rfl
      _ ≤ c * (x⁻¹ * IL) := hq
      _ ≤ c * (IL + IR) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        rw [inv_mul_le_iff₀ h0]; linarith
  · push Not at hcase
    have hx1' : x < 1 := by
      rcases hx1.lt_or_eq with h | h
      · exact h
      · exfalso; rw [h] at hcase; linarith
    have h1x : 0 < 1 - x := by linarith
    set q := p.comp (C x + C (1 - x) * X)
    have hq := sq_eval_zero_le (natDegree_comp_affine hp x (1 - x) : q.natDegree ≤ n)
    have hq0 : q.eval 0 = p.eval x := by simp [q]
    have hqi : (∫ y in (0:ℝ)..1, (q.eval y) ^ 2) = (1 - x)⁻¹ * IR := by
      have e : (fun y => (q.eval y) ^ 2) = fun y => f ((1 - x) * y + x) := by
        funext y; simp [q, f]; ring_nf
      rw [e, intervalIntegral.integral_comp_mul_add f h1x.ne' x]
      simp [IR]
    rw [hq0, hqi] at hq
    calc f x = (p.eval x) ^ 2 := rfl
      _ ≤ c * ((1 - x)⁻¹ * IR) := hq
      _ ≤ c * (IL + IR) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        rw [inv_mul_le_iff₀ h1x]; nlinarith

/-- The kernel as a polynomial. -/
def kernelPoly (n : ℕ) : ℝ[X] := ∑ k : Fin (n + 1), C (polynomialCoeff n k) * X ^ (k : ℕ)

theorem kernelPoly_eval (n : ℕ) (x : ℝ) : (kernelPoly n).eval x = kernel n x := by
  rw [← kernel_polynomial n x, kernelPoly, eval_finsetSum]
  simp

theorem kernelPoly_natDegree (n : ℕ) : (kernelPoly n).natDegree ≤ n := by
  rw [kernelPoly]
  refine natDegree_sum_le_of_forall_le _ _ (fun k _ => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.lt_succ_iff.mp k.isLt

/-- `|kernel n x| <= (n+1)^2` on the unit interval. -/
theorem abs_kernel_le (n : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |kernel n x| ≤ (n + 1 : ℝ) ^ 2 := by
  have h := sq_eval_le (kernelPoly_natDegree n) hx0 hx1
  simp_rw [kernelPoly_eval] at h
  rw [kernel_energy] at h
  have h' : |kernel n x| ^ 2 ≤ ((n + 1 : ℝ) ^ 2) ^ 2 := by
    rw [sq_abs]; nlinarith
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h'

end
end BalancedNymanPositive
