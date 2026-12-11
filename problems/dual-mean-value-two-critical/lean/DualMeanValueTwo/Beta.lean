import DualMeanValueTwo.Shifted

set_option autoImplicit false

/-!
# The shift identity and the value identity, as polynomial identities

No integral is used. The Bernstein polynomials give a primitive of `X^j (1 - X)^r` vanishing at `0`:
`betaPrim j r = (∑_{i=j+1}^{j+r+1} b_{j+r+1,i}) / ((j+r+1) C(j+r,j))`, with value
`1/((j+r+1) C(j+r,j))` at `1` (the Beta integral of the monomial). Two polynomials with equal
derivatives have equal increments on `[0, 1]` (characteristic zero).

* `value_eq` (shift identity): if `(f').comp(u X) = (1 - X)^k (1 - w X)^m` and `f(0) = 0`, then
  `(k+m+1) f(u)/u = 1 + S_{k,m}(1 - w)`.
* `value_identity` (the key identity): with `ν = v - 1`, `η = 1 - 1/v`,
  `1 + S_{k,m}(η) = v (1 + S_{m,k}(1 - v)) - (-1)^k ν^{k+1} η^m / C(k+m, k)`.
-/

namespace DualMeanValueTwo

open Finset Polynomial

/-- A primitive of `X^j (1 - X)^r` vanishing at `0`. -/
noncomputable def betaPrim (j r : ℕ) : ℂ[X] :=
  C (1 / (((j + r + 1 : ℕ) : ℂ) * ((j + r).choose j : ℂ))) *
    ∑ t ∈ range (r + 1), bernsteinPolynomial ℂ (j + r + 1) (j + 1 + t)

lemma betaPrim_den_ne (j r : ℕ) : (((j + r + 1 : ℕ) : ℂ) * ((j + r).choose j : ℂ)) ≠ 0 := by
  have h1 : ((j + r + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j + r)
  have h2 : ((j + r).choose j : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  exact mul_ne_zero h1 h2

lemma derivative_betaPrim (j r : ℕ) : derivative (betaPrim j r) = X ^ j * (1 - X) ^ r := by
  unfold betaPrim
  rw [derivative_C_mul, derivative_sum]
  have hs : ∀ t ∈ range (r + 1),
      derivative (bernsteinPolynomial ℂ (j + r + 1) (j + 1 + t))
        = ((j + r + 1 : ℕ) : ℂ[X]) * (bernsteinPolynomial ℂ (j + r) (j + t)
          - bernsteinPolynomial ℂ (j + r) (j + (t + 1))) := by
    intro t _
    rw [show j + 1 + t = (j + t) + 1 by omega, bernsteinPolynomial.derivative_succ]
    simp only [Nat.add_sub_cancel]
    congr 2
  rw [Finset.sum_congr rfl hs, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun t => bernsteinPolynomial ℂ (j + r) (j + t)) (r + 1)]
  rw [bernsteinPolynomial.eq_zero_of_lt ℂ (show j + r < j + (r + 1) by omega), sub_zero,
    add_zero]
  unfold bernsteinPolynomial
  rw [show j + r - j = r by omega, ← map_natCast C (j + r + 1), ← map_natCast C ((j + r).choose j)]
  have e : C (1 / (((j + r + 1 : ℕ) : ℂ) * ((j + r).choose j : ℂ))) * (C ((j + r + 1 : ℕ) : ℂ)
      * (C ((j + r).choose j : ℂ) * X ^ j * (1 - X) ^ r))
      = C (1 / (((j + r + 1 : ℕ) : ℂ) * ((j + r).choose j : ℂ)) * ((j + r + 1 : ℕ) : ℂ)
          * ((j + r).choose j : ℂ)) * (X ^ j * (1 - X) ^ r) := by
    simp only [C_mul]; ring
  rw [e]
  have e1 : 1 / (((j + r + 1 : ℕ) : ℂ) * ((j + r).choose j : ℂ)) * ((j + r + 1 : ℕ) : ℂ)
      * ((j + r).choose j : ℂ) = 1 := by
    rw [mul_assoc, one_div_mul_cancel (betaPrim_den_ne j r)]
  rw [e1, C_1, one_mul]

lemma betaPrim_eval_zero (j r : ℕ) : (betaPrim j r).eval 0 = 0 := by
  unfold betaPrim
  rw [eval_mul, eval_finsetSum]
  simp [bernsteinPolynomial.eval_at_0]

lemma betaPrim_eval_one (j r : ℕ) :
    (betaPrim j r).eval 1 = 1 / (((j + r + 1 : ℕ) : ℂ) * ((j + r).choose j : ℂ)) := by
  unfold betaPrim
  rw [eval_mul, eval_finsetSum, Finset.sum_range_succ]
  simp only [bernsteinPolynomial.eval_at_1, eval_C]
  have h0 : ∑ x ∈ range r, (if j + 1 + x = j + r + 1 then (1 : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun x hx => by
      rw [Finset.mem_range] at hx; rw [if_neg (by omega)]
  rw [h0, if_pos (by omega), zero_add, mul_one]

/-- Equal derivatives give equal increments on `[0, 1]`. -/
lemma increment_eq (g Q : ℂ[X]) (h : derivative g = derivative Q) :
    g.eval 1 - g.eval 0 = Q.eval 1 - Q.eval 0 := by
  have hz : derivative (g - Q) = 0 := by rw [derivative_sub, h, sub_self]
  have hc := eq_C_of_derivative_eq_zero hz
  have e1 := congrArg (eval 1) hc
  have e0 := congrArg (eval 0) hc
  simp only [eval_sub, eval_C] at e1 e0
  linear_combination e1 - e0

/-- The Beta value of a combination of monomials `X^j (1 - X)^{N-j}`, `j ≤ M ≤ N`. -/
theorem increment_of_derivative (g : ℂ[X]) (M N : ℕ) (hMN : M ≤ N) (a : ℕ → ℂ)
    (h : derivative g = ∑ j ∈ range (M + 1), C (a j) * (X ^ j * (1 - X) ^ (N - j))) :
    ((N : ℂ) + 1) * (g.eval 1 - g.eval 0) = ∑ j ∈ range (M + 1), a j / (N.choose j : ℂ) := by
  set Q : ℂ[X] := ∑ j ∈ range (M + 1), C (a j) * betaPrim j (N - j) with hQ
  have hd : derivative g = derivative Q := by
    rw [h, hQ, derivative_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivative_C_mul, derivative_betaPrim]
  rw [increment_eq g Q hd, hQ, eval_finsetSum, eval_finsetSum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [eval_mul, eval_mul, eval_C, betaPrim_eval_one, betaPrim_eval_zero,
    show j + (N - j) = N by omega]
  have hN : (((N + 1 : ℕ) : ℂ)) = (N : ℂ) + 1 := by push_cast; ring
  rw [hN]
  have h1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero N)
  have h2 : (N.choose j : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  field_simp
  ring

/-- `(1 - X)^k (1 - w X)^m = ∑_{j ≤ m} C(m,j) (1 - w)^j X^j (1 - X)^{k+m-j}`. -/
lemma expand_factor (k m : ℕ) (w : ℂ) :
    (1 - X) ^ k * (1 - C w * X) ^ m
      = ∑ j ∈ range (m + 1),
          C ((1 - w) ^ j * (m.choose j : ℂ)) * (X ^ j * (1 - X) ^ (k + m - j)) := by
  have e : (1 : ℂ[X]) - C w * X = C (1 - w) * X + (1 - X) := by
    rw [C_sub, C_1]; ring
  rw [e, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show k + m - j = k + (m - j) by omega, pow_add, C_mul, C_pow, mul_pow,
    ← map_natCast C (m.choose j)]
  ring

/-- The shift identity, polynomial form. -/
theorem value_eq (f : ℂ[X]) (k m : ℕ) (u w : ℂ) (hu : u ≠ 0) (hf0 : f.eval 0 = 0)
    (hd : (derivative f).comp (C u * X) = (1 - X) ^ k * (1 - C w * X) ^ m) :
    ((k + m + 1 : ℕ) : ℂ) * (f.eval u / u) = 1 + shiftedS k m (1 - w) := by
  set g := f.comp (C u * X) with hg
  have hgd : derivative g = ∑ j ∈ range (m + 1),
      C (u * ((1 - w) ^ j * (m.choose j : ℂ))) * (X ^ j * (1 - X) ^ (k + m - j)) := by
    rw [hg, derivative_comp, hd, expand_factor, derivative_C_mul, derivative_X, mul_one,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [C_mul]; ring
  have hinc := increment_of_derivative g m (k + m) (by omega) _ hgd
  have hg1 : g.eval 1 = f.eval u := by rw [hg, eval_comp]; simp
  have hg0 : g.eval 0 = 0 := by rw [hg, eval_comp]; simpa using hf0
  rw [hg1, hg0, sub_zero] at hinc
  -- the right side is `u (1 + S)`
  have hS : ∑ j ∈ range (m + 1), u * ((1 - w) ^ j * (m.choose j : ℂ)) / ((k + m).choose j : ℂ)
      = u * (1 + shiftedS k m (1 - w)) := by
    have hI : Icc 1 m = Ico 1 (m + 1) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [shiftedS, hI, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1), mul_add, Finset.mul_sum]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, div_one, mul_one]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hS] at hinc
  have hk : ((k + m + 1 : ℕ) : ℂ) = ((k + m : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [hk, mul_div_assoc', hinc]
  field_simp

/-- A primitive of `(1 - X)^k (1 - w X)^m` vanishing at `0`. -/
noncomputable def primOf (k m : ℕ) (w : ℂ) : ℂ[X] :=
  ∑ j ∈ range (m + 1), C ((1 - w) ^ j * (m.choose j : ℂ)) * betaPrim j (k + m - j)

lemma derivative_primOf (k m : ℕ) (w : ℂ) :
    derivative (primOf k m w) = (1 - X) ^ k * (1 - C w * X) ^ m := by
  rw [primOf, derivative_sum, expand_factor]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivative_C_mul, derivative_betaPrim]

lemma primOf_eval_zero (k m : ℕ) (w : ℂ) : (primOf k m w).eval 0 = 0 := by
  simp [primOf, eval_finsetSum, betaPrim_eval_zero]

/-- The key identity: with `ν = v - 1` and `η = 1 - 1/v`,
`1 + S_{k,m}(η) = v (1 + S_{m,k}(1 - v)) - (-1)^k ν^{k+1} η^m / C(k+m, k)`. -/
theorem value_identity (k m : ℕ) (v : ℂ) (hv : v ≠ 0) :
    1 + shiftedS k m (1 - v⁻¹)
      = v * (1 + shiftedS m k (1 - v))
        - (-1) ^ k * (v - 1) ^ (k + 1) * (1 - v⁻¹) ^ m / ((k + m).choose k : ℂ) := by
  set f := primOf k m v⁻¹ with hf
  have hf0 : f.eval 0 = 0 := primOf_eval_zero k m v⁻¹
  have hdf : derivative f = (1 - X) ^ k * (1 - C v⁻¹ * X) ^ m := derivative_primOf k m v⁻¹
  -- the value at `1`
  have h1 : ((k + m + 1 : ℕ) : ℂ) * (f.eval 1 / 1) = 1 + shiftedS k m (1 - v⁻¹) := by
    refine value_eq f k m 1 v⁻¹ one_ne_zero hf0 ?_
    rw [hdf, C_1, one_mul]; simp
  -- the value at `v`
  have h2 : ((m + k + 1 : ℕ) : ℂ) * (f.eval v / v) = 1 + shiftedS m k (1 - v) := by
    refine value_eq f m k v v hv hf0 ?_
    rw [hdf]
    simp only [mul_comp, pow_comp, sub_comp, one_comp, X_comp, C_comp]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hv, C_1, one_mul]
    ring
  -- the increment from `1` to `v`
  set g := f.comp (C (v - 1) * X + 1) with hg
  have hgd : derivative g = ∑ j ∈ range (k + 1),
      C (if j = k then (v - 1) * (-(v - 1)) ^ k * (1 - v⁻¹) ^ m else 0)
        * (X ^ j * (1 - X) ^ (k + m - j)) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by
      rw [Finset.mem_range] at hj; rw [if_neg (by omega), C_0, zero_mul]), zero_add, if_pos rfl,
      hg, derivative_comp, hdf]
    simp only [derivative_add, derivative_C_mul, derivative_X, derivative_one, mul_one, add_zero,
      mul_comp, pow_comp, sub_comp, one_comp, X_comp, C_comp]
    rw [show k + m - k = m by omega]
    have e : (1 : ℂ[X]) - C v⁻¹ * (C (v - 1) * X + 1) = C (1 - v⁻¹) * (1 - X) := by
      have hw : v⁻¹ * (v - 1) = 1 - v⁻¹ := by field_simp
      rw [mul_add, ← mul_assoc, ← C_mul, hw, mul_one, C_sub, C_1]; ring
    rw [e]
    simp only [C_mul, C_pow, C_neg, mul_pow]
    ring
  have hinc := increment_of_derivative g k (k + m) (by omega) _ hgd
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun j hj => by
    rw [Finset.mem_range] at hj; rw [if_neg (by omega), zero_div]), zero_add, if_pos rfl] at hinc
  have hg1 : g.eval 1 = f.eval v := by rw [hg, eval_comp]; simp
  have hg0 : g.eval 0 = f.eval 1 := by rw [hg, eval_comp]; simp
  rw [hg1, hg0] at hinc
  rw [← h1, ← h2]
  have hk1 : ((k + m + 1 : ℕ) : ℂ) = ((k + m : ℕ) : ℂ) + 1 := by push_cast; ring
  have hk2 : ((m + k + 1 : ℕ) : ℂ) = ((k + m : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [hk1, hk2]
  have hc : ((k + m).choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  rw [neg_pow] at hinc
  have hv2 : v * ((((k + m : ℕ) : ℂ) + 1) * (f.eval v / v))
      = (((k + m : ℕ) : ℂ) + 1) * f.eval v := by
    field_simp
  rw [div_one, hv2]
  linear_combination (-1 : ℂ) * hinc
end DualMeanValueTwo
