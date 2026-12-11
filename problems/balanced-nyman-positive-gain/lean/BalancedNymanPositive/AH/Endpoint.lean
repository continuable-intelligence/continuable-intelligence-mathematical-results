import BalancedNymanPositive.AH.Cauchy

/-! Endpoint evaluation on monomials on the unit interval. -/
noncomputable section
namespace ArithmeticHeight.Endpoint
open Finset MeasureTheory
open ArithmeticHeight.Cauchy

private def node (i : ℕ) : ℝ := i + 3/2

private theorem product_at_half (n : ℕ) : blaschke node n (1/2) = 1 / (n + 1 : ℝ) := by
  induction n with
  | zero => norm_num [blaschke]
  | succ n ih =>
    rw [blaschke_succ, ih]
    unfold node
    push_cast
    have hn : 0 ≤ (n : ℝ) := by positivity
    field_simp
    nlinarith

private def weight (n i : ℕ) : ℝ := coef node n (1/2) i

/-- A concrete polynomial function of degree at most n, for multiplicity n+1. -/
def kernel (n : ℕ) (x : ℝ) : ℝ :=
  (n + 1 : ℝ)^2 * (1 - ∑ i ∈ range n, weight n i * x^(i+1))

theorem kernel_continuous (n : ℕ) : Continuous (kernel n) := by
  unfold kernel
  fun_prop

theorem kernel_at_zero (n : ℕ) : kernel n 0 = (n + 1 : ℝ)^2 := by simp [kernel]

private theorem moment_formula (n j : ℕ) :
    (∫ x in (0:ℝ)..1, kernel n x * x^j) =
      (n + 1 : ℝ)^2 * (blaschke node n ((j:ℝ) + 1/2) * blaschke node n (1/2) / (j+1)) := by
  have hf := partial_fractions (a := node) n (fun i _ => by unfold node; positivity)
    (fun i _ k _ h => by unfold node at h; exact_mod_cast (add_right_cancel h))
    (1/2) (by norm_num) (fun i _ => by unfold node; have := Nat.cast_nonneg (α := ℝ) i; linarith)
    ((j:ℝ)+1/2) (by positivity)
  have normden (i : ℕ) : node i + (j + 1/2) = ((i+1+j:ℕ):ℝ) + 1 := by
    unfold node
    push_cast
    ring
  simp_rw [normden] at hf
  rw [show ((j:ℝ)+1/2)+(1/2) = j+1 by ring] at hf
  have e (x : ℝ) : kernel n x * x^j =
      (n+1:ℝ)^2 * (x^j - ∑ i ∈ range n, weight n i * x^(i+1+j)) := by
    simp only [kernel, pow_add, ← mul_assoc, ← sum_mul]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun x : ℝ => x^j)
    ((continuous_id.pow j).intervalIntegrable _ _) ((by fun_prop : Continuous
      (fun x : ℝ => ∑ i ∈ range n, weight n i * x^(i+1+j))).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun i (x:ℝ) => weight n i * x^(i+1+j)) (fun _ _ =>
        (continuous_const.mul
      (continuous_id.pow _)).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow
      (Nat.succ_ne_zero _),
    sub_zero, mul_one_div, weight]
  rw [hf]
  have hj : (j:ℝ)+1 ≠ 0 := by positivity
  field_simp
  ring

/-- The full moment vector of the endpoint reproducing kernel. -/
theorem kernel_moment (n j : ℕ) (hj : j ≤ n) :
    (∫ x in (0:ℝ)..1, kernel n x * x^j) = if j = 0 then 1 else 0 := by
  rw [moment_formula, product_at_half]
  cases j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, if_true, div_one, product_at_half]
    have h : (n:ℝ)+1 ≠ 0 := by positivity
    field_simp
  | succ j =>
    have e : ((j+1:ℕ):ℝ) + 1/2 = node j := by unfold node; push_cast; ring
    rw [e, blaschke_node (by omega : j < n)]
    simp

/-- Reproduction of every polynomial in coefficient coordinates. -/
theorem reproduces (n : ℕ) (a : ℕ → ℝ) :
    (∫ x in (0:ℝ)..1, kernel n x * ∑ j ∈ range (n+1), a j * x^j) = a 0 := by
  have e (x : ℝ) : kernel n x * ∑ j ∈ range (n+1), a j * x^j =
      ∑ j ∈ range (n+1), a j * (kernel n x * x^j) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum (f := fun j (x:ℝ) => a j * (kernel n x * x^j)) (fun j _ =>
    (continuous_const.mul ((kernel_continuous n).mul (continuous_id.pow j))).intervalIntegrable _
        _)]
  simp_rw [intervalIntegral.integral_const_mul]
  calc
    _ = ∑ j ∈ range (n+1), a j * (if j = 0 then 1 else 0) :=
      sum_congr rfl fun j hj => by rw [kernel_moment n j (by have := mem_range.mp hj; omega)]
    _ = a 0 := by simp [mul_ite]

/-- The exact squared norm for a zero of multiplicity n+1. -/
theorem kernel_energy (n : ℕ) :
    (∫ x in (0:ℝ)..1, (kernel n x)^2) = (n+1:ℝ)^2 := by
  have e (x : ℝ) : (kernel n x)^2 = (n+1:ℝ)^2 *
      (kernel n x * x^0 - ∑ i ∈ range n, weight n i * (kernel n x * x^(i+1))) := by
    simp only [pow_zero, mul_one, mul_left_comm (weight n _) (kernel n x), ← mul_sum]
    conv_lhs => rw [pow_two]; lhs; unfold kernel
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (f := fun x : ℝ =>
      kernel n x * x^0)
    (g := fun x : ℝ => ∑ i ∈ range n, weight n i * (kernel n x * x^(i+1)))
    (((kernel_continuous n).mul (continuous_id.pow 0)).intervalIntegrable _ _)
    ((continuous_finsetSum _ fun i _ => continuous_const.mul
      ((kernel_continuous n).mul (continuous_id.pow (i+1)))).intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := fun i (x:ℝ) => weight n i * (kernel n x * x^(i+1)))
        (fun i _ => (continuous_const.mul
      ((kernel_continuous n).mul (continuous_id.pow (i+1)))).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [kernel_moment n 0 (Nat.zero_le n)]
  have hz : (∑ i ∈ range n, weight n i * (∫ x in (0:ℝ)..1, kernel n x * x^(i+1))) = 0 :=
    sum_eq_zero fun i hi => by rw [kernel_moment n (i+1) (mem_range.mp hi)]; simp
  simp [hz]

/-- Monomial coefficients of the concrete endpoint kernel. -/
def polynomialCoeff (n : ℕ) : Fin (n+1) → ℝ :=
  Fin.cons ((n+1:ℝ)^2) (fun i : Fin n => -(n+1:ℝ)^2 * weight n i)

theorem polynomialCoeff_zero (n : ℕ) : polynomialCoeff n 0 = (n+1:ℝ)^2 := rfl

theorem kernel_polynomial (n : ℕ) (x : ℝ) :
    ∑ k : Fin (n+1), polynomialCoeff n k * x^(k:ℕ) = kernel n x := by
  rw [Fin.sum_univ_succ]
  simp only [polynomialCoeff, Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, Fin.cons_succ,
    Fin.val_succ, mul_assoc, ← Finset.mul_sum, kernel]
  rw [show (∑ i : Fin n, weight n i * x^(i.val+1)) = ∑ i ∈ range n, weight n i * x^(i+1) from
      Fin.sum_univ_eq_sum_range (fun i => weight n i * x^(i+1)) n]
  ring

end ArithmeticHeight.Endpoint
