import ZarembaSeven.EigenlineLift

set_option autoImplicit false

namespace ZarembaSeven

open scoped MatrixGroups Matrix

/-! Powers of an element of the first congruence kernel fill the line of its traceless part.

For a 2 × 2 matrix M write T(M) = tr M and V(M) = 2 M - T(M) 1, twice the traceless part. On
SL(2, R) the Cayley–Hamilton identity g ^ 2 = T(g) g - 1 (sq_coe_eq_trace_smul_sub_one) gives
g ^ n = A g + B 1, so V(g ^ n) is a multiple of V(g) (exists_tracelessPart_pow_eq_smul). For any
2 × 2 matrices, 4 V(M N) = 2 T(M) V(N) + 2 T(N) V(M) + [V(M), V(N)] and
4 T(M N) = 2 T(M) T(N) + tr(V(M) V(N)) (four_smul_tracelessPart_mul, four_mul_trace_mul).

Over ℤ / 7 ^ (a + 1), an element x of the congruence kernel of level 1 has T(x) = 2 modulo 7, a
unit, and its traceless coordinate is l(x) = T(x)⁻¹ V(x) (tracelessCoord). The coordinate is
injective on the kernel: V(x) ^ 2 = (T(x) ^ 2 - 4) 1, so l(x) = l(y) forces
4 (T(x) - T(y)) (T(x) + T(y)) = 0 with T(x) + T(y) a unit (eq_of_tracelessCoord_eq).

If g lies in the kernel of level r with a nonzero digit of level r, then g ^ (7 ^ i) has the same
digit at level r + i, so g has order 7 ^ (a + 1 - r) (orderOf_eq_of_levelDigit_ne_zero). Since
g - 1 = 7 ^ r X, the line of l(g) has at most 7 ^ (a + 1 - r) points (smul_eq_natCast_mod_smul).
The map n ↦ l(g ^ n) on the first 7 ^ (a + 1 - r) exponents is injective into that line, hence
onto: for every e there is a natural n with l(g ^ n) = e l(g)
(exists_pow_tracelessCoord_eq_smul), and the same holds for every g in the kernel of level 1
(exists_pow_tracelessCoord_eq_smul_of_mem_one). -/

section TracelessPowerLine

section CommRing

variable {R : Type*} [CommRing R]

/-- Cayley–Hamilton on SL(2): g ^ 2 = (tr g) g - 1. -/
theorem sq_coe_eq_trace_smul_sub_one (g : SL(2, R)) :
    ((g ^ 2 : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      (g : Matrix (Fin 2) (Fin 2) R).trace • (g : Matrix (Fin 2) (Fin 2) R) - 1 := by
  have hd := Matrix.SpecialLinearGroup.det_coe g
  rw [Matrix.det_fin_two] at hd
  rw [Matrix.SpecialLinearGroup.coe_pow, sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Fin.zero_eta, Fin.isValue,
      Fin.mk_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, sub_zero] <;>
    first | ring1 | linear_combination -hd

/-- Every power of g in SL(2) is a combination A g + B 1. -/
theorem exists_coe_pow_eq_smul_add_smul_one (g : SL(2, R)) (n : ℕ) :
    ∃ A B : R, ((g ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) =
      A • (g : Matrix (Fin 2) (Fin 2) R) + B • 1 := by
  induction n with
  | zero => exact ⟨0, 1, by simp⟩
  | succ n ih =>
    obtain ⟨A, B, hAB⟩ := ih
    have hsq := sq_coe_eq_trace_smul_sub_one g
    rw [Matrix.SpecialLinearGroup.coe_pow, sq] at hsq
    refine ⟨A * (g : Matrix (Fin 2) (Fin 2) R).trace + B, -A, ?_⟩
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, hAB, add_mul, smul_mul_assoc,
      smul_mul_assoc, one_mul, hsq, smul_sub, smul_smul, add_smul, neg_smul]
    abel

/-- The traceless part of a power lies on the line of the traceless part:
2 g ^ n - (tr g ^ n) 1 = c (2 g - (tr g) 1). -/
theorem exists_tracelessPart_pow_eq_smul (g : SL(2, R)) (n : ℕ) :
    ∃ c : R, (2 : R) • ((g ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) -
        ((g ^ n : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).trace • 1 =
      c • ((2 : R) • (g : Matrix (Fin 2) (Fin 2) R) -
        (g : Matrix (Fin 2) (Fin 2) R).trace • 1) := by
  obtain ⟨A, B, hAB⟩ := exists_coe_pow_eq_smul_add_smul_one g n
  refine ⟨A, ?_⟩
  rw [hAB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two] <;> ring

/-- Product law of traceless parts: 4 V(M N) = 2 T(M) V(N) + 2 T(N) V(M) + [V(M), V(N)]. -/
theorem four_smul_tracelessPart_mul (M N : Matrix (Fin 2) (Fin 2) R) :
    (4 : R) • ((2 : R) • (M * N) - (M * N).trace • 1) =
      (2 * M.trace) • ((2 : R) • N - N.trace • 1) +
        (2 * N.trace) • ((2 : R) • M - M.trace • 1) +
          (((2 : R) • M - M.trace • 1) * ((2 : R) • N - N.trace • 1) -
            ((2 : R) • N - N.trace • 1) * ((2 : R) • M - M.trace • 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> ring

/-- Product law of traces: 4 T(M N) = 2 T(M) T(N) + tr(V(M) V(N)). -/
theorem four_mul_trace_mul (M N : Matrix (Fin 2) (Fin 2) R) :
    4 * (M * N).trace = 2 * M.trace * N.trace +
      (((2 : R) • M - M.trace • 1) * ((2 : R) • N - N.trace • 1)).trace := by
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

end CommRing

/-- The traceless coordinate (tr x)⁻¹ (2 x - (tr x) 1) of x in SL(2, ℤ / 7 ^ (a + 1)); on the
congruence kernel of level 1 the trace is a unit and the inverse is the inverse in the ring. -/
def tracelessCoord (a : ℕ) (x : SL(2, ZMod (7 ^ (a + 1)))) :
    Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1))) :=
  ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace)⁻¹ •
    ((2 : ZMod (7 ^ (a + 1))) • (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) -
      (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace • 1)

/-- The congruence kernel of level r ≥ 1 lies in the kernel of level 1. -/
theorem mem_congruenceKernel_one_of_le (a r : ℕ) (hr : 1 ≤ r) (hra : r ≤ a + 1)
    (x : SL(2, ZMod (7 ^ (a + 1)))) (hx : x ∈ congruenceKernel a r hra) :
    x ∈ congruenceKernel a 1 (by omega) := by
  obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a r hra x).mp hx
  refine (mem_congruenceKernel_iff a 1 (by omega) x).mpr
    ⟨(7 : ZMod (7 ^ (a + 1))) ^ (r - 1) • X, ?_⟩
  rw [hX, smul_smul, ← pow_add, show 1 + (r - 1) = r by omega]

/-- The trace of an element of the congruence kernel of level 1 is 2 modulo 7. -/
theorem residueSeven_trace_of_mem_one (a : ℕ) (x : SL(2, ZMod (7 ^ (a + 1))))
    (hx : x ∈ congruenceKernel a 1 (by omega)) :
    residueSeven a (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace = 2 := by
  obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a 1 (by omega) x).mp hx
  have ht : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace =
      2 + (7 : ZMod (7 ^ (a + 1))) ^ 1 * X.trace := by
    have h := congrArg Matrix.trace hX
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Matrix.trace_smul,
      smul_eq_mul] at h
    push_cast at h
    linear_combination h
  rw [ht, map_add, map_mul, residueSeven_seven_pow a 1 le_rfl, zero_mul, add_zero, map_ofNat]

/-- The trace of an element of the congruence kernel of level 1 is a unit. -/
theorem isUnit_trace_of_mem_one (a : ℕ) (x : SL(2, ZMod (7 ^ (a + 1))))
    (hx : x ∈ congruenceKernel a 1 (by omega)) :
    IsUnit (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace := by
  apply isUnit_of_residueSeven_ne_zero
  rw [residueSeven_trace_of_mem_one a x hx]
  intro h
  have h' : ((2 : ℕ) : ZMod 7) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  norm_num at h'

/-- Two elements x, y of the congruence kernel of level 1 with
tr y (2 x - (tr x) 1) = tr x (2 y - (tr y) 1) are equal. -/
theorem eq_of_trace_smul_tracelessPart_eq (a : ℕ) (x y : SL(2, ZMod (7 ^ (a + 1))))
    (hx : x ∈ congruenceKernel a 1 (by omega)) (hy : y ∈ congruenceKernel a 1 (by omega))
    (h : (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace •
        ((2 : ZMod (7 ^ (a + 1))) • (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) -
          (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace • 1) =
      (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace •
        ((2 : ZMod (7 ^ (a + 1))) • (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) -
          (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace • 1)) : x = y := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h4 : (4 : ZMod 7) ≠ 0 := by
    intro h0
    have h' : ((4 : ℕ) : ZMod 7) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h'
    norm_num at h'
  have hTx := residueSeven_trace_of_mem_one a x hx
  have hTy := residueSeven_trace_of_mem_one a y hy
  have hux := isUnit_trace_of_mem_one a x hx
  have hdx := Matrix.SpecialLinearGroup.det_coe x
  have hdy := Matrix.SpecialLinearGroup.det_coe y
  rw [Matrix.det_fin_two] at hdx hdy
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Matrix.one_apply_eq,
    Matrix.one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0), mul_one, mul_zero, sub_zero]
    at e00 e01 e10
  simp only [Matrix.trace_fin_two] at hTx hTy hux e00 e01 e10
  have key : (4 : ZMod (7 ^ (a + 1))) *
      ((((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) +
        ((y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1)) *
      (((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) -
        ((y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1))) = 0 := by
    linear_combination
      (((y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) *
        (2 * (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 -
          ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
            (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1)) +
        ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) *
        (2 * (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 -
          ((y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
            (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1))) * e00 +
      (2 * ((y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) *
        (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0) * e01 +
      (2 * ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) *
        (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1) * e10 +
      (4 * ((y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) ^ 2) * hdx -
      (4 * ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) ^ 2) * hdy
  have hu4 : IsUnit ((4 : ZMod (7 ^ (a + 1))) *
      ((((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1) +
        ((y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
          (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1)))) := by
    apply isUnit_of_residueSeven_ne_zero
    rw [map_mul, map_add, hTx, hTy, map_ofNat, show (4 : ZMod 7) * (2 + 2) = 4 * 4 by norm_num]
    exact mul_ne_zero h4 h4
  have hT : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
      (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 =
      (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
        (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 := by
    rw [← sub_eq_zero]
    rw [← mul_assoc] at key
    exact (hu4.mul_right_eq_zero).mp key
  have hu2 : IsUnit (2 * ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 +
      (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1)) := by
    apply isUnit_of_residueSeven_ne_zero
    rw [map_mul, hTx, map_ofNat, show (2 : ZMod 7) * 2 = 4 by norm_num]
    exact h4
  have h00 : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 =
      (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0 := by
    rw [← sub_eq_zero]
    apply (hu2.mul_right_eq_zero).mp
    linear_combination e00 + (2 * (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 0) * hT
  have h01 : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1 =
      (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1 := by
    rw [← sub_eq_zero]
    apply (hu2.mul_right_eq_zero).mp
    linear_combination e01 + (2 * (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 0 1) * hT
  have h10 : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 =
      (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0 := by
    rw [← sub_eq_zero]
    apply (hu2.mul_right_eq_zero).mp
    linear_combination e10 + (2 * (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 0) * hT
  have h11 : (x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 =
      (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) 1 1 := by
    linear_combination hT - h00
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- The traceless coordinate is injective on the congruence kernel of level 1. -/
theorem eq_of_tracelessCoord_eq (a : ℕ) (x y : SL(2, ZMod (7 ^ (a + 1))))
    (hx : x ∈ congruenceKernel a 1 (by omega)) (hy : y ∈ congruenceKernel a 1 (by omega))
    (h : tracelessCoord a x = tracelessCoord a y) : x = y := by
  have hux := ZMod.mul_inv_of_unit _ (isUnit_trace_of_mem_one a x hx)
  have huy := ZMod.mul_inv_of_unit _ (isUnit_trace_of_mem_one a y hy)
  apply eq_of_trace_smul_tracelessPart_eq a x y hx hy
  have h1 := congrArg (fun M => ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace *
    (y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace) • M) h
  simp only [tracelessCoord, smul_smul] at h1
  rw [mul_comm ((x : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace)
      ((y : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace) ] at h1
  rw [mul_assoc, hux, mul_one, mul_assoc, mul_comm ((x : Matrix (Fin 2) (Fin 2)
      (ZMod (7 ^ (a + 1)))).trace), ← mul_assoc, huy, one_mul] at h1
  exact h1

/-- The traceless coordinate of a power is a multiple of the traceless coordinate. -/
theorem exists_tracelessCoord_pow_eq_smul (a : ℕ) (g : SL(2, ZMod (7 ^ (a + 1))))
    (hg : g ∈ congruenceKernel a 1 (by omega)) (n : ℕ) :
    ∃ c : ZMod (7 ^ (a + 1)), tracelessCoord a (g ^ n) = c • tracelessCoord a g := by
  obtain ⟨c, hc⟩ := exists_tracelessPart_pow_eq_smul g n
  have hu := ZMod.mul_inv_of_unit _ (isUnit_trace_of_mem_one a g hg)
  refine ⟨((g ^ n : SL(2, ZMod (7 ^ (a + 1)))) :
      Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace⁻¹ * c *
    (g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace, ?_⟩
  rw [tracelessCoord, tracelessCoord, hc, smul_smul, smul_smul, mul_assoc _
    ((g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace), hu, mul_one]

/-- The powers g ^ (7 ^ i) of g in the congruence kernel of level r lie in the kernel of level
r + i and keep the digit of level r. -/
theorem pow_seven_pow_mem_congruenceKernel (a r : ℕ) (hr : 1 ≤ r) (x : SL(2, ZMod (7 ^ (a + 1))))
    (i : ℕ) (hi : r + i < a + 1) (hx : x ∈ congruenceKernel a r (by omega)) :
    x ^ (7 ^ i) ∈ congruenceKernel a (r + i) hi.le ∧
      levelDigit a (r + i) (x ^ (7 ^ i)) = levelDigit a r x := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    obtain ⟨hK, hD⟩ := ih (by omega) hx
    have hpow : x ^ (7 ^ (i + 1)) = (x ^ (7 ^ i)) ^ 7 := by
      rw [show 7 ^ (i + 1) = 7 ^ i * 7 from pow_succ 7 i, pow_mul]
    rw [hpow]
    exact ⟨pow_seven_mem_congruenceKernel a (r + i) (by omega) (by omega) _ hK,
      (levelDigit_pow_seven a (r + i) (by omega) (by omega) _ hK).trans hD⟩

/-- An element of the congruence kernel of level r, 1 ≤ r ≤ a, with a nonzero digit of level r
has order 7 ^ (a - r + 1). -/
theorem orderOf_eq_of_levelDigit_ne_zero (a r : ℕ) (hr : 1 ≤ r) (hra : r < a + 1)
    (g : SL(2, ZMod (7 ^ (a + 1)))) (hg : g ∈ congruenceKernel a r hra.le)
    (hd : levelDigit a r g ≠ 0) : orderOf g = 7 ^ (a - r + 1) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨hK, hD⟩ := pow_seven_pow_mem_congruenceKernel a r hr g (a - r) (by omega) hg
  apply orderOf_eq_prime_pow
  · intro h1
    apply hd
    rw [← hD, h1, levelDigit_one]
  · have hK' := pow_seven_mem_congruenceKernel a (r + (a - r)) (by omega) (by omega) _ hK
    obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a _ _ _).mp hK'
    have h0 : (7 : ZMod (7 ^ (a + 1))) ^ (r + (a - r) + 1) = 0 := by
      rw [show r + (a - r) + 1 = a + 1 by omega]
      exact_mod_cast ZMod.natCast_self (7 ^ (a + 1))
    rw [h0, zero_smul] at hX
    rw [show 7 ^ (a - r + 1) = 7 ^ (a - r) * 7 from pow_succ 7 (a - r), pow_mul]
    exact Subtype.ext (by rw [Matrix.SpecialLinearGroup.coe_one]; exact sub_eq_zero.mp hX)

/-- A multiple c (7 ^ r W) depends only on c modulo 7 ^ (a + 1 - r). -/
theorem smul_eq_natCast_mod_smul (a r : ℕ) (hra : r ≤ a + 1)
    (W : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) (c : ZMod (7 ^ (a + 1))) :
    c • (7 : ZMod (7 ^ (a + 1))) ^ r • W =
      ((c.val % 7 ^ (a + 1 - r) : ℕ) : ZMod (7 ^ (a + 1))) • (7 : ZMod (7 ^ (a + 1))) ^ r • W := by
  have hz : (7 : ZMod (7 ^ (a + 1))) ^ (a + 1 - r) * 7 ^ r = 0 := by
    rw [← pow_add, show a + 1 - r + r = a + 1 by omega]
    exact_mod_cast ZMod.natCast_self (7 ^ (a + 1))
  have hc : c = ((c.val % 7 ^ (a + 1 - r) : ℕ) : ZMod (7 ^ (a + 1))) +
      (7 : ZMod (7 ^ (a + 1))) ^ (a + 1 - r) * ((c.val / 7 ^ (a + 1 - r) : ℕ) :
        ZMod (7 ^ (a + 1))) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val c, ← Nat.mod_add_div c.val (7 ^ (a + 1 - r))]
    push_cast
    ring
  rw [smul_smul, smul_smul]
  congr 1
  linear_combination (7 : ZMod (7 ^ (a + 1))) ^ r * hc +
    ((c.val / 7 ^ (a + 1 - r) : ℕ) : ZMod (7 ^ (a + 1))) * hz

/-- Powers fill the line of the traceless coordinate: if g lies in the congruence kernel of
level r, 1 ≤ r ≤ a, with a nonzero digit of level r, then for every e there is a natural n with
tracelessCoord (g ^ n) = e tracelessCoord g. -/
theorem exists_pow_tracelessCoord_eq_smul (a r : ℕ) (hr : 1 ≤ r) (hra : r < a + 1)
    (g : SL(2, ZMod (7 ^ (a + 1)))) (hg : g ∈ congruenceKernel a r hra.le)
    (hd : levelDigit a r g ≠ 0) (e : ZMod (7 ^ (a + 1))) :
    ∃ n : ℕ, tracelessCoord a (g ^ n) = e • tracelessCoord a g := by
  classical
  have hg1 := mem_congruenceKernel_one_of_le a r hr hra.le g hg
  obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a r hra.le g).mp hg
  have hV : (2 : ZMod (7 ^ (a + 1))) • (g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))) -
      (g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace • 1 =
      (7 : ZMod (7 ^ (a + 1))) ^ r • ((2 : ZMod (7 ^ (a + 1))) • X - X.trace • 1) := by
    rw [eq_add_of_sub_eq' hX]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.trace_fin_two] <;> ring
  have hW : tracelessCoord a g = (7 : ZMod (7 ^ (a + 1))) ^ r •
      (((g : Matrix (Fin 2) (Fin 2) (ZMod (7 ^ (a + 1)))).trace)⁻¹ •
        ((2 : ZMod (7 ^ (a + 1))) • X - X.trace • 1)) := by
    rw [tracelessCoord, hV, smul_comm]
  have hline : ∀ c : ZMod (7 ^ (a + 1)), c • tracelessCoord a g ∈
      (Finset.range (7 ^ (a + 1 - r))).image
        (fun k : ℕ => (k : ZMod (7 ^ (a + 1))) • tracelessCoord a g) := by
    intro c
    refine Finset.mem_image.mpr ⟨c.val % 7 ^ (a + 1 - r),
      Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_⟩
    simp only [hW]
    exact (smul_eq_natCast_mod_smul a r hra.le _ c).symm
  have hPS : (Finset.range (orderOf g)).image (fun n : ℕ => tracelessCoord a (g ^ n)) ⊆
      (Finset.range (7 ^ (a + 1 - r))).image
        (fun k : ℕ => (k : ZMod (7 ^ (a + 1))) • tracelessCoord a g) := by
    intro m hm
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨c, hc⟩ := exists_tracelessCoord_pow_eq_smul a g hg1 n
    rw [hc]
    exact hline c
  have hinj : Set.InjOn (fun n : ℕ => tracelessCoord a (g ^ n))
      (Finset.range (orderOf g) : Set ℕ) := by
    intro n hn m hm hnm
    have h := eq_of_tracelessCoord_eq a (g ^ n) (g ^ m) (Subgroup.pow_mem _ hg1 n)
      (Subgroup.pow_mem _ hg1 m) hnm
    exact pow_injOn_Iio_orderOf (by simpa using hn) (by simpa using hm) h
  have hord : orderOf g = 7 ^ (a + 1 - r) := by
    rw [orderOf_eq_of_levelDigit_ne_zero a r hr hra g hg hd, show a - r + 1 = a + 1 - r by omega]
  have hP : (Finset.range (orderOf g)).image (fun n : ℕ => tracelessCoord a (g ^ n)) =
      (Finset.range (7 ^ (a + 1 - r))).image
        (fun k : ℕ => (k : ZMod (7 ^ (a + 1))) • tracelessCoord a g) := by
    apply Finset.eq_of_subset_of_card_le hPS
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, hord]
    exact Finset.card_image_le.trans (Finset.card_range _).le
  have he := hline e
  rw [← hP] at he
  obtain ⟨n, -, hn⟩ := Finset.mem_image.mp he
  exact ⟨n, hn⟩

/-- Powers fill the line of the traceless coordinate on the whole congruence kernel of level 1:
for g in the kernel and every e there is a natural n with tracelessCoord (g ^ n) =
e tracelessCoord g. -/
theorem exists_pow_tracelessCoord_eq_smul_of_mem_one (a : ℕ) (g : SL(2, ZMod (7 ^ (a + 1))))
    (hg : g ∈ congruenceKernel a 1 (by omega)) (e : ZMod (7 ^ (a + 1))) :
    ∃ n : ℕ, tracelessCoord a (g ^ n) = e • tracelessCoord a g := by
  suffices H : ∀ d j : ℕ, j + d = a + 1 → 1 ≤ j → ∀ hj : j ≤ a + 1,
      g ∈ congruenceKernel a j hj → ∃ n : ℕ, tracelessCoord a (g ^ n) = e • tracelessCoord a g by
    exact H a 1 (by omega) le_rfl (by omega) hg
  intro d
  induction d with
  | zero =>
    intro j hjd _ hj hgj
    obtain ⟨X, hX⟩ := (mem_congruenceKernel_iff a j hj g).mp hgj
    have h0 : (7 : ZMod (7 ^ (a + 1))) ^ j = 0 := by
      rw [show j = a + 1 by omega]
      exact_mod_cast ZMod.natCast_self (7 ^ (a + 1))
    rw [h0, zero_smul, sub_eq_zero] at hX
    have hg1 : g = 1 := Subtype.ext (by rw [hX, Matrix.SpecialLinearGroup.coe_one])
    refine ⟨0, ?_⟩
    simp [hg1, tracelessCoord]
  | succ d ih =>
    intro j hjd hj1 hj hgj
    by_cases hd : levelDigit a j g = 0
    · exact ih (j + 1) (by omega) (by omega) (by omega)
        ((levelDigit_eq_zero_iff a j (by omega) g hgj).mp hd)
    · exact exists_pow_tracelessCoord_eq_smul a j hj1 (by omega) g hgj hd e

end TracelessPowerLine

end ZarembaSeven
