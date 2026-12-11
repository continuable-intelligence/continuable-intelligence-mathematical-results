import WeylDivisible.Basic

/-! # The Weyl basis and covariant superoperators -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

theorem X_unitary' : Xᴴ * X = 1 := mul_eq_one_comm.mp X_unitary

theorem Z_unitary' : Zᴴ * Z = 1 := mul_eq_one_comm.mp Z_unitary

theorem Zpow_mul_X (l : ℕ) : Z ^ l * X = ω ^ l • (X * Z ^ l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [pow_succ, mul_assoc, Z_mul_X, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, pow_succ, mul_comm]

theorem Z_mul_Xpow (k : ℕ) : Z * X ^ k = ω ^ k • (X ^ k * Z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, Z_mul_X, mul_smul_comm, smul_smul,
      mul_assoc, pow_succ]

theorem weyl_mul_X (k l : Fin 3) : weyl k l * X = ω ^ (l : ℕ) • (X * weyl k l) := by
  rw [weyl, mul_assoc, Zpow_mul_X, mul_smul_comm, ← mul_assoc, ← pow_succ, pow_succ', mul_assoc]

theorem Z_mul_weyl (k l : Fin 3) : Z * weyl k l = ω ^ (k : ℕ) • (weyl k l * Z) := by
  rw [weyl, ← mul_assoc, Z_mul_Xpow, smul_mul_assoc, mul_assoc, ← pow_succ', pow_succ, mul_assoc]

theorem pow_unitary {A : M3} (h : A * Aᴴ = 1) (n : ℕ) : A ^ n * (A ^ n)ᴴ = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc A, h, one_mul, ih]

theorem weyl_unitary (k l : Fin 3) : weyl k l * (weyl k l)ᴴ = 1 := by
  rw [weyl, Matrix.conjTranspose_mul, mul_assoc, ← mul_assoc (Z ^ _),
    pow_unitary Z_unitary, one_mul, pow_unitary X_unitary]

theorem weyl_unitary' (k l : Fin 3) : (weyl k l)ᴴ * weyl k l = 1 :=
  mul_eq_one_comm.mp (weyl_unitary k l)

/-- A matrix commuting with the shift and the clock is scalar. -/
theorem scalar_of_commute {M : M3} (hX : M * X = X * M) (hZ : M * Z = Z * M) :
    M = M 0 0 • (1 : M3) := by
  have h1 := ω_primitive.pow_ne_one_of_pos_of_lt (l := 1) (by norm_num) (by norm_num)
  have h2 := ω_primitive.pow_ne_one_of_pos_of_lt (l := 2) (by norm_num) (by norm_num)
  rw [pow_one] at h1
  have h0 : ω ≠ 0 := ω_primitive.ne_zero (by norm_num)
  have h3 : ω ≠ ω ^ 2 := by
    intro h
    exact h1 (mul_left_cancel₀ h0 (by rw [mul_one, ← pow_two, ← h]))
  have z : ∀ i j : Fin 3, M i j * ω ^ (j : ℕ) = ω ^ (i : ℕ) * M i j := by
    intro i j
    have := congrFun (congrFun hZ i) j
    simpa [Z, Matrix.mul_diagonal, Matrix.diagonal_mul] using this
  have z' : ∀ i j : Fin 3, ω ^ (j : ℕ) ≠ ω ^ (i : ℕ) → M i j = 0 := by
    intro i j hij
    have h : M i j * (ω ^ (j : ℕ) - ω ^ (i : ℕ)) = 0 := by linear_combination z i j
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hij)
  have x : ∀ i j : Fin 3, M (i + 1) (j + 1) = M i j := by
    intro i j
    have := congrFun (congrFun hX (i + 1)) j
    simpa [X, Matrix.mul_apply, Finset.sum_ite_eq, add_left_inj] using this
  have x1 := x 0 0
  have x2 := x 1 1
  have e12 : (1 + 1 : Fin 3) = 2 := rfl
  rw [zero_add] at x1
  rw [e12] at x2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [z' 0 1, z' 0 2, z' 1 0, z' 1 2, z' 2 0, z' 2 1, h1, h2, h3, h1.symm, h2.symm, h3.symm,
      x1, x2]

/-- A Weyl-covariant superoperator is diagonal in the Weyl basis. -/
theorem IsWeylCovariant.eigen {T : Superop} (hT : IsWeylCovariant T) (k l : Fin 3) :
    ∃ c : ℂ, T (weyl k l) = c • weyl k l := by
  set W := weyl k l with hW
  have hX : T (ad X W) = ad X (T W) := congrArg (fun S : Superop => S W) hT.1.eq
  have hZ : T (ad Z W) = ad Z (T W) := congrArg (fun S : Superop => S W) hT.2.eq
  have n0 : ∀ n : ℕ, ω ^ n ≠ 0 := fun n => pow_ne_zero _ (ω_primitive.ne_zero (by norm_num))
  have wx := weyl_mul_X k l
  have wz := Z_mul_weyl k l
  rw [← hW] at wx wz
  have aX : ω ^ (l : ℕ) • ad X W = W := by
    rw [ad_apply, ← smul_mul_assoc, ← wx, mul_assoc, X_unitary, mul_one]
  have aZ : ad Z W = ω ^ (k : ℕ) • W := by
    rw [ad_apply, wz, smul_mul_assoc, mul_assoc, Z_unitary, mul_one]
  have tX : T W * X = ω ^ (l : ℕ) • (X * T W) := by
    have : T W = ω ^ (l : ℕ) • ad X (T W) := by rw [← hX, ← map_smul, aX]
    conv_lhs => rw [this]
    rw [ad_apply, smul_mul_assoc, mul_assoc, X_unitary', mul_one]
  have tZ : Z * T W = ω ^ (k : ℕ) • (T W * Z) := by
    have : ad Z (T W) = ω ^ (k : ℕ) • T W := by rw [← hZ, aZ, map_smul]
    rw [← smul_mul_assoc, ← this, ad_apply, mul_assoc, Z_unitary', mul_one]
  have u1 : W * Wᴴ = 1 := weyl_unitary k l
  have u2 : Wᴴ * W = 1 := weyl_unitary' k l
  have mX : (Wᴴ * T W) * X = X * (Wᴴ * T W) := by
    have : X * Wᴴ = ω ^ (l : ℕ) • (Wᴴ * X) := by
      calc X * Wᴴ = Wᴴ * (W * X) * Wᴴ := by rw [← mul_assoc, u2, one_mul]
        _ = ω ^ (l : ℕ) • (Wᴴ * X * (W * Wᴴ)) := by
          rw [wx]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = _ := by rw [u1, mul_one]
    rw [mul_assoc, tX, mul_smul_comm, ← mul_assoc, ← smul_mul_assoc, ← this, mul_assoc]
  have mZ : (Wᴴ * T W) * Z = Z * (Wᴴ * T W) := by
    have : Wᴴ * Z = ω ^ (k : ℕ) • (Z * Wᴴ) := by
      calc Wᴴ * Z = Wᴴ * (Z * W) * Wᴴ := by rw [mul_assoc, mul_assoc, u1, mul_one]
        _ = ω ^ (k : ℕ) • (Wᴴ * W * Z * Wᴴ) := by
          rw [wz]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
        _ = _ := by rw [u2, one_mul]
    apply smul_right_injective _ (n0 k)
    change ω ^ (k : ℕ) • _ = ω ^ (k : ℕ) • _
    rw [mul_assoc, ← mul_smul_comm, ← tZ, ← mul_assoc, this, smul_mul_assoc, mul_assoc]
  refine ⟨(Wᴴ * T W) 0 0, ?_⟩
  · calc T W = W * (Wᴴ * T W) := by rw [← mul_assoc, u1, one_mul]
      _ = _ := by
        conv_lhs => rw [scalar_of_commute mX mZ]
        rw [mul_smul_comm, mul_one]

/-! ### The Weyl basis -/

theorem weyl_entry (k l i j : Fin 3) :
    weyl k l i j = if i = j + k then ω ^ ((l : ℕ) * (j : ℕ)) else 0 := by
  have hX : (X ^ (k : ℕ)) i j = if i = j + k then 1 else 0 := by
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [X, pow_succ, Matrix.mul_apply, Matrix.one_apply]
  rw [weyl, Z, Matrix.diagonal_pow, Matrix.mul_diagonal, hX]
  simp [← pow_mul, mul_comm]

theorem ω_pow_four : ω ^ 4 = ω := by linear_combination ω * ω_cube

/-- Orthogonality of the Weyl matrices. -/
theorem inner_weyl (k l k' l' : Fin 3) : ((weyl k l)ᴴ * weyl k' l').trace =
    if k = k' ∧ l = l' then 3 else 0 := by
  have e : ((weyl k l)ᴴ * weyl k' l').trace =
      if k = k' then ∑ j : Fin 3, star (ω ^ ((l : ℕ) * j)) * ω ^ ((l' : ℕ) * j) else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, weyl_entry]
    fin_cases k <;> fin_cases k' <;> simp [Fin.sum_univ_three]
  rw [e]
  by_cases hk : k = k'
  · simp only [hk, if_true, true_and, star_pow, star_ω, Fin.sum_univ_three]
    fin_cases l <;> fin_cases l' <;> simp [← pow_mul, ← pow_add] <;> norm_num
    · exact ω_sum
    · linear_combination ω_sum + ω * ω_cube
    · linear_combination ω_sum + ω * ω_cube
    · linear_combination (ω ^ 3 + 2) * ω_cube
    · linear_combination ω_sum + (ω + ω ^ 2 * (ω ^ 3 + 1)) * ω_cube
    · linear_combination ω_sum + (ω + ω ^ 2 * (ω ^ 3 + 1)) * ω_cube
    · linear_combination ω_sum + (ω ^ 2 + ω * (ω ^ 6 + ω ^ 3 + 1)) * ω_cube
    · linear_combination (ω ^ 3 + 1 + (ω ^ 9 + ω ^ 6 + ω ^ 3 + 1)) * ω_cube
  · simp [hk]

/-- A matrix orthogonal to all Weyl matrices is zero. -/
theorem eq_zero_of_orthogonal {A : M3} (h : ∀ k l, ((weyl k l)ᴴ * A).trace = 0) : A = 0 := by
  have h' : ∀ k l : Fin 3, ∑ j : Fin 3, star (ω ^ ((l : ℕ) * j)) * A (j + k) j = 0 := by
    intro k l
    rw [← h k l]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, weyl_entry]
    fin_cases k <;> simp [Fin.sum_univ_three]
  have key : ∀ k j : Fin 3, A (j + k) j = 0 := by
    intro k j
    have a := h' k 0
    have b := h' k 1
    have c := h' k 2
    simp [Fin.sum_univ_three, star_ω] at a b c
    have b' : A k 0 + ω ^ 2 * A (1 + k) 1 + ω * A (2 + k) 2 = 0 := by
      linear_combination b - A (2 + k) 2 * ω * ω_cube
    have c' : A k 0 + ω * A (1 + k) 1 + ω ^ 2 * A (2 + k) 2 = 0 := by
      linear_combination c - (A (1 + k) 1 * ω + A (2 + k) 2 * ω ^ 2 * (ω ^ 3 + 1)) * ω_cube
    fin_cases j
    · simp only [Fin.zero_eta, zero_add]
      linear_combination (1 / 3) * (a + b' + c') - (1 / 3) * (A (1 + k) 1 + A (2 + k) 2) * ω_sum
    · change A (1 + k) 1 = 0
      linear_combination (1 / 3) * (a + ω * b' + ω ^ 2 * c') -
        (1 / 3) * (A k 0 + A (2 + k) 2) * ω_sum -
        (1 / 3) * (2 * A (1 + k) 1 + ω * A (2 + k) 2) * ω_cube
    · change A (2 + k) 2 = 0
      linear_combination (1 / 3) * (a + ω ^ 2 * b' + ω * c') -
        (1 / 3) * (A k 0 + A (1 + k) 1) * ω_sum -
        (1 / 3) * (2 * A (2 + k) 2 + ω * A (1 + k) 1) * ω_cube
  ext i j
  have := key (i - j) j
  simpa using this

end WeylDivisible
