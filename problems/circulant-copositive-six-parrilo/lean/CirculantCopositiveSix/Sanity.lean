import CirculantCopositiveSix.Statement

/-!
# Sanity of `Statement`

* `eq_family`: a symmetric circulant `6 × 6` matrix with an all-ones diagonal is
  `circ(1, a, b, c, b, a)`; the hypotheses of `Statement` describe a three-parameter family.
* `statement_witness`: the hypotheses hold jointly (the identity matrix), and the conclusion
  holds for it.
* Degenerate objects: the all-ones matrix `J` (nonnegative) and the rank-one alternating
  matrix `vvᵀ`, `v = (1, -1, 1, -1, 1, -1)`, which is copositive with a zero on the simplex
  (so not strictly copositive) and lies in `K_6^{(0)}`.
* Negative witnesses: `circ(1, -2, 0, 0, 0, -2)` satisfies every hypothesis except copositivity and
  is not copositive; a nonnegative unit-diagonal matrix that is not circulant shows that the
  circulant hypothesis restricts Question 5.1.
-/

set_option autoImplicit false

namespace CirculantCopositiveSix

open MvPolynomial Matrix

/-- The three-parameter family `circ(1, a, b, c, b, a)`. -/
def circ6 (a b c : ℝ) : Matrix (Fin 6) (Fin 6) ℝ := Matrix.circulant ![1, a, b, c, b, a]

/-- The family written out (`Matrix.circulant v i j = v (i - j)`). -/
theorem circ6_eq (a b c : ℝ) : circ6 a b c =
    !![1, a, b, c, b, a; a, 1, a, b, c, b; b, a, 1, a, b, c;
       c, b, a, 1, a, b; b, c, b, a, 1, a; a, b, c, b, a, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- A symmetric circulant matrix with an all-ones diagonal is `circ(1, a, b, c, b, a)`. -/
theorem eq_family (v : Fin 6 → ℝ) (hs : (Matrix.circulant v).IsSymm)
    (hd : ∀ i, Matrix.circulant v i i = 1) : Matrix.circulant v = circ6 (v 1) (v 2) (v 3) := by
  have h0 : v 0 = 1 := by simpa [circulant_apply] using hd 0
  have h5 : v 5 = v 1 := by
    have := hs.apply 0 1
    simp only [circulant_apply] at this
    have e1 : (1 : Fin 6) - 0 = 1 := by decide
    have e2 : (0 : Fin 6) - 1 = 5 := by decide
    rw [e1, e2] at this
    first | exact this | exact this.symm
  have h4 : v 4 = v 2 := by
    have := hs.apply 0 2
    simp only [circulant_apply] at this
    have e1 : (2 : Fin 6) - 0 = 2 := by decide
    have e2 : (0 : Fin 6) - 2 = 4 := by decide
    rw [e1, e2] at this
    first | exact this | exact this.symm
  have hv : v = ![1, v 1, v 2, v 3, v 2, v 1] := by
    funext k
    fin_cases k
    · simpa using h0
    · rfl
    · rfl
    · rfl
    · simpa using h4
    · simpa using h5
  unfold circ6
  conv_lhs => rw [hv]

/-- A symmetric matrix with nonnegative entries is copositive. -/
theorem copositive_of_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hs : M.IsSymm)
    (hM : ∀ i j, 0 ≤ M i j) : M ∈ copositive n := by
  refine ⟨hs, fun x hx => ?_⟩
  simp only [dotProduct, mulVec]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (hx i) (Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hx j))

theorem isSymm_circ6 (a b c : ℝ) : (circ6 a b c).IsSymm := by
  refine IsSymm.ext fun i j => ?_
  simp only [circ6, circulant_apply]
  fin_cases i <;> fin_cases j <;> rfl

theorem circ6_diag (a b c : ℝ) (i : Fin 6) : circ6 a b c i i = 1 := by
  simp [circ6, circulant_apply]

/-- The identity matrix is `circ(1, 0, 0, 0, 0, 0)`. -/
theorem one_eq_circ6 : (1 : Matrix (Fin 6) (Fin 6) ℝ) = circ6 0 0 0 := by
  ext i j
  simp only [circ6, circulant_apply, one_apply]
  fin_cases i <;> fin_cases j <;> simp

theorem one_mem_copositive : (1 : Matrix (Fin 6) (Fin 6) ℝ) ∈ copositive 6 := by
  refine copositive_of_nonneg _ isSymm_one fun i j => ?_
  rw [one_apply]
  split_ifs <;> norm_num

/-- The identity matrix lies in `K_6^{(0)}`. -/
theorem one_mem_parrilo : (1 : Matrix (Fin 6) (Fin 6) ℝ) ∈ parrilo 6 0 := by
  refine ⟨isSymm_one, ?_⟩
  have h : sqNorm 6 ^ 0 * biquadratic (1 : Matrix (Fin 6) (Fin 6) ℝ) = ∑ i, (X i ^ 2) ^ 2 := by
    simp only [pow_zero, one_mul, biquadratic, one_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i (by intro j _ h; simp [h.symm]) (by simp)]
    simp [pow_two]
  rw [h]
  exact IsSumSq.sum_sq _ _

/-- The hypotheses of `Statement` hold jointly, and so does its conclusion, at the identity. -/
theorem statement_witness :
    ∃ M : Matrix (Fin 6) (Fin 6) ℝ, (∃ v : Fin 6 → ℝ, M = Matrix.circulant v) ∧
      M ∈ copositive 6 ∧ (∀ i, M i i = 1) ∧ ∃ r : ℕ, M ∈ parrilo 6 r :=
  ⟨1, ⟨_, one_eq_circ6⟩, one_mem_copositive, fun i => one_apply_eq i, 0, one_mem_parrilo⟩

/-- The all-ones matrix `J = circ(1, 1, 1, 1, 1, 1)` satisfies the hypotheses. -/
theorem ones_hyp : (∃ v : Fin 6 → ℝ, circ6 1 1 1 = Matrix.circulant v) ∧
    circ6 1 1 1 ∈ copositive 6 ∧ ∀ i, circ6 1 1 1 i i = 1 := by
  refine ⟨⟨_, rfl⟩, copositive_of_nonneg _ (isSymm_circ6 1 1 1) fun i j => ?_, circ6_diag 1 1 1⟩
  simp only [circ6, circulant_apply]
  generalize i - j = k
  fin_cases k <;> norm_num

/-- The alternating sign vector. -/
def alt : Fin 6 → ℝ := ![1, -1, 1, -1, 1, -1]

/-- `circ(1, -1, 1, -1, 1, -1) = vvᵀ` with `v` alternating. -/
theorem altMatrix_apply (i j : Fin 6) : circ6 (-1) 1 (-1) i j = alt i * alt j := by
  rw [circ6_eq]
  fin_cases i <;> fin_cases j <;> simp [alt]

theorem altMatrix_form (x : Fin 6 → ℝ) : x ⬝ᵥ circ6 (-1) 1 (-1) *ᵥ x = (alt ⬝ᵥ x) ^ 2 := by
  simp only [dotProduct, mulVec, altMatrix_apply, Fin.sum_univ_six]
  ring

/-- The alternating matrix is copositive (indeed positive semidefinite). -/
theorem altMatrix_mem_copositive : circ6 (-1) 1 (-1) ∈ copositive 6 :=
  ⟨isSymm_circ6 _ _ _, fun x _ => by rw [altMatrix_form]; exact sq_nonneg _⟩

/-- The alternating matrix has a zero on the simplex: copositive, not strictly copositive. -/
theorem altMatrix_zero :
    (![1/2, 1/2, 0, 0, 0, 0] : Fin 6 → ℝ) ⬝ᵥ circ6 (-1) 1 (-1) *ᵥ ![1/2, 1/2, 0, 0, 0, 0] = 0 := by
  rw [altMatrix_form]
  simp [alt, dotProduct, Fin.sum_univ_six]

/-- The alternating matrix lies in `K_6^{(0)}`: its biquadratic form is a square. -/
theorem altMatrix_mem_parrilo : circ6 (-1) 1 (-1) ∈ parrilo 6 0 := by
  refine ⟨isSymm_circ6 _ _ _, ?_⟩
  have h : sqNorm 6 ^ 0 * biquadratic (circ6 (-1) 1 (-1)) =
      (∑ i, C (alt i) * X i ^ 2) * (∑ i, C (alt i) * X i ^ 2) := by
    simp only [pow_zero, one_mul, biquadratic, altMatrix_apply, Fin.sum_univ_six, C_mul]
    ring
  rw [h]
  exact IsSumSq.mul_self _

/-- Negative witness: `circ(1, -2, 0, 0, 0, -2)` is a symmetric circulant matrix with an all-ones
diagonal that is not copositive, so the copositivity hypothesis is not implied by the others. -/
theorem neg_not_copositive : circ6 (-2) 0 0 ∉ copositive 6 := by
  intro h
  have := h.2 ![1, 1, 0, 0, 0, 0] (fun i => by fin_cases i <;> norm_num)
  have e : (![1, 1, 0, 0, 0, 0] : Fin 6 → ℝ) ⬝ᵥ circ6 (-2) 0 0 *ᵥ ![1, 1, 0, 0, 0, 0] = -2 := by
    rw [circ6_eq]
    simp [dotProduct, mulVec, Fin.sum_univ_six]
    norm_num
  linarith

/-- A nonnegative unit-diagonal matrix that is not circulant. -/
def pairMatrix : Matrix (Fin 6) (Fin 6) ℝ := fun i j => if i = j ∨ (i.val + j.val = 1) then 1 else 0

theorem pairMatrix_hyp : pairMatrix ∈ copositive 6 ∧ (∀ i, pairMatrix i i = 1) := by
  refine ⟨copositive_of_nonneg _ (IsSymm.ext fun i j => ?_) fun i j => ?_, fun i => ?_⟩
  · simp only [pairMatrix, eq_comm, add_comm]
  · simp only [pairMatrix]; split_ifs <;> norm_num
  · simp [pairMatrix]

/-- The circulant hypothesis is a genuine restriction of Question 5.1. -/
theorem pairMatrix_not_circulant : ¬ ∃ v : Fin 6 → ℝ, pairMatrix = Matrix.circulant v := by
  rintro ⟨v, hv⟩
  have h1 := congrFun (congrFun hv 1) 0
  have h2 := congrFun (congrFun hv 2) 1
  have e1 : (1 : Fin 6) - 0 = 1 := by decide
  have e2 : (2 : Fin 6) - 1 = 1 := by decide
  have p10 : pairMatrix 1 0 = 1 := by unfold pairMatrix; rw [if_pos (by decide)]
  have p21 : pairMatrix 2 1 = 0 := by unfold pairMatrix; rw [if_neg (by decide)]
  rw [circulant_apply, e1, p10] at h1
  rw [circulant_apply, e2, p21] at h2
  linarith

end CirculantCopositiveSix
