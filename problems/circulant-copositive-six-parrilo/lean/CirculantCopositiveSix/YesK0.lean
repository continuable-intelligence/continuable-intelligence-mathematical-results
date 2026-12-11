import CirculantCopositiveSix.Sanity

/-!
# The doubly nonnegative part of the family lies in `K_6^{(0)}`

For `circ(1, a, b, c, b, a)` the eigenvalues are
`λ₀ = 1 + 2a + 2b + c`, `λ₁ = 1 + a - b - c`, `λ₂ = 1 - a - b + c`, `λ₃ = 1 - 2a + 2b - c`.
If some `n ≥ 0` (entrywise, one value per cyclic distance) makes the eigenvalues of
`circ(1, a - n₁, b - n₂, c - n₃, b - n₂, a - n₁)` nonnegative, then the biquadratic form of
`circ6 a b c` is an explicit sum of squares: the real discrete Fourier decomposition of the
positive semidefinite part, plus the nonnegative part written as squares of monomials
`xᵢ xⱼ`. This is the "if" direction of the circulant linear program of Gulati, Nechita and Park
(arXiv:2509.15201v4, proof of Proposition 7.11), written out for the family; the certificate
below is ours.

* `biquadratic_circ6_eq`: the identity, with coefficients `λₖ(a - n₁, b - n₂, c - n₃)` divided by
  6, 12 or 4.
* `circ6_mem_parrilo_zero`: membership in `K_6^{(0)}` under the eigenvalue conditions.
* `circ6_mem_parrilo`: the same for every level `r`.
-/

set_option autoImplicit false

namespace CirculantCopositiveSix

open MvPolynomial Matrix

namespace YesK0

/-- A square is a sum of squares (`CopositiveHierarchy.isSumSq_sq` of
the package `copositive-hierarchy-strictness`). -/
theorem isSumSq_sq {R : Type*} [CommSemiring R] (a : R) : IsSumSq (a ^ 2) := by
  rw [pow_two]; exact IsSumSq.mul_self a

/-- A nonnegative constant is a sum of squares (`CopositiveHierarchy.isSumSq_C` of
the package `copositive-hierarchy-strictness`). -/
theorem isSumSq_C {σ : Type*} {c : ℝ} (hc : 0 ≤ c) : IsSumSq (C c : MvPolynomial σ ℝ) := by
  have h : (C c : MvPolynomial σ ℝ) = C (Real.sqrt c) * C (Real.sqrt c) := by
    rw [← C_mul, Real.mul_self_sqrt hc]
  rw [h]; exact IsSumSq.mul_self _

theorem isSumSq_C_mul_sq {σ : Type*} {c : ℝ} (hc : 0 ≤ c) (p : MvPolynomial σ ℝ) :
    IsSumSq (C c * p ^ 2) :=
  (isSumSq_C hc).mul (isSumSq_sq p)

theorem isSumSq_sqNorm (n : ℕ) : IsSumSq (sqNorm n) := IsSumSq.sum_sq _ _

/-- `K_n^{(r)} ⊆ K_n^{(r+1)}` (`CopositiveHierarchy.parrilo_subset_succ` of
the package `copositive-hierarchy-strictness`). -/
theorem parrilo_subset_succ (n r : ℕ) : parrilo n r ⊆ parrilo n (r + 1) := by
  rintro M ⟨hs, hM⟩
  refine ⟨hs, ?_⟩
  rw [pow_succ', mul_assoc]
  exact (isSumSq_sqNorm n).mul hM

theorem parrilo_zero_subset (n r : ℕ) : parrilo n 0 ⊆ parrilo n r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans (parrilo_subset_succ n r)

/-- The four eigenvalues of `circ(1, a, b, c, b, a)`. -/
def lam0 (a b c : ℝ) : ℝ := 1 + 2 * a + 2 * b + c
def lam1 (a b c : ℝ) : ℝ := 1 + a - b - c
def lam2 (a b c : ℝ) : ℝ := 1 - a - b + c
def lam3 (a b c : ℝ) : ℝ := 1 - 2 * a + 2 * b - c

/-- The squared variables. -/
noncomputable abbrev y (i : Fin 6) : MvPolynomial (Fin 6) ℝ := X i ^ 2

/-- The real Fourier forms of the cyclic group of order six, scaled to integer coefficients. -/
noncomputable def fSum : MvPolynomial (Fin 6) ℝ := y 0 + y 1 + y 2 + y 3 + y 4 + y 5
noncomputable def fAlt : MvPolynomial (Fin 6) ℝ := y 0 - y 1 + y 2 - y 3 + y 4 - y 5
noncomputable def f1c : MvPolynomial (Fin 6) ℝ := 2 * y 0 + y 1 - y 2 - 2 * y 3 - y 4 + y 5
noncomputable def f1s : MvPolynomial (Fin 6) ℝ := y 1 + y 2 - y 4 - y 5
noncomputable def f2c : MvPolynomial (Fin 6) ℝ := 2 * y 0 - y 1 - y 2 + 2 * y 3 - y 4 - y 5
noncomputable def f2s : MvPolynomial (Fin 6) ℝ := y 1 - y 2 + y 4 - y 5

/-- The certificate identity for the doubly nonnegative part. -/
theorem biquadratic_circ6_eq (a b c n₁ n₂ n₃ : ℝ) :
    biquadratic (circ6 a b c) =
      C (lam0 (a - n₁) (b - n₂) (c - n₃) / 6) * fSum ^ 2 +
      C (lam3 (a - n₁) (b - n₂) (c - n₃) / 6) * fAlt ^ 2 +
      C (lam1 (a - n₁) (b - n₂) (c - n₃) / 12) * f1c ^ 2 +
      C (lam1 (a - n₁) (b - n₂) (c - n₃) / 4) * f1s ^ 2 +
      C (lam2 (a - n₁) (b - n₂) (c - n₃) / 12) * f2c ^ 2 +
      C (lam2 (a - n₁) (b - n₂) (c - n₃) / 4) * f2s ^ 2 +
      (C (2 * n₁) * (X 0 * X 1) ^ 2 + C (2 * n₁) * (X 1 * X 2) ^ 2 +
        C (2 * n₁) * (X 2 * X 3) ^ 2 + C (2 * n₁) * (X 3 * X 4) ^ 2 +
        C (2 * n₁) * (X 4 * X 5) ^ 2 + C (2 * n₁) * (X 5 * X 0) ^ 2) +
      (C (2 * n₂) * (X 0 * X 2) ^ 2 + C (2 * n₂) * (X 1 * X 3) ^ 2 +
        C (2 * n₂) * (X 2 * X 4) ^ 2 + C (2 * n₂) * (X 3 * X 5) ^ 2 +
        C (2 * n₂) * (X 4 * X 0) ^ 2 + C (2 * n₂) * (X 5 * X 1) ^ 2) +
      (C (2 * n₃) * (X 0 * X 3) ^ 2 + C (2 * n₃) * (X 1 * X 4) ^ 2 +
        C (2 * n₃) * (X 2 * X 5) ^ 2) := by
  apply MvPolynomial.funext
  intro x
  simp only [biquadratic, circ6_eq, Fin.sum_univ_six, fSum, fAlt, f1c, f1s, f2c, f2s, y,
    lam0, lam1, lam2, lam3, map_add, map_mul, map_sub, map_pow, eval_C, eval_X, map_ofNat,
    of_apply, cons_val', cons_val, cons_val_fin_one, cons_val_zero, cons_val_one, empty_val']
  ring

/-- **The doubly nonnegative lemma.** If `λₖ(a - n₁, b - n₂, c - n₃) ≥ 0` for `k = 0, 1, 2, 3`
with `n ≥ 0`, then `circ(1, a, b, c, b, a) ∈ K_6^{(0)}`. -/
theorem circ6_mem_parrilo_zero (a b c n₁ n₂ n₃ : ℝ) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (h₃ : 0 ≤ n₃)
    (l₀ : 0 ≤ lam0 (a - n₁) (b - n₂) (c - n₃)) (l₁ : 0 ≤ lam1 (a - n₁) (b - n₂) (c - n₃))
    (l₂ : 0 ≤ lam2 (a - n₁) (b - n₂) (c - n₃)) (l₃ : 0 ≤ lam3 (a - n₁) (b - n₂) (c - n₃)) :
    circ6 a b c ∈ parrilo 6 0 := by
  refine ⟨isSymm_circ6 a b c, ?_⟩
  rw [pow_zero, one_mul, biquadratic_circ6_eq a b c n₁ n₂ n₃]
  have e₁ : 0 ≤ 2 * n₁ := by linarith
  have e₂ : 0 ≤ 2 * n₂ := by linarith
  have e₃ : 0 ≤ 2 * n₃ := by linarith
  refine IsSumSq.add (IsSumSq.add (IsSumSq.add (IsSumSq.add (IsSumSq.add (IsSumSq.add
    (IsSumSq.add (IsSumSq.add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact isSumSq_C_mul_sq (by linarith) _
  · exact isSumSq_C_mul_sq (by linarith) _
  · exact isSumSq_C_mul_sq (by linarith) _
  · exact isSumSq_C_mul_sq (by linarith) _
  · exact isSumSq_C_mul_sq (by linarith) _
  · exact isSumSq_C_mul_sq (by linarith) _
  · exact ((((((isSumSq_C_mul_sq e₁ _).add (isSumSq_C_mul_sq e₁ _)).add
      (isSumSq_C_mul_sq e₁ _)).add (isSumSq_C_mul_sq e₁ _)).add (isSumSq_C_mul_sq e₁ _)).add
      (isSumSq_C_mul_sq e₁ _))
  · exact ((((((isSumSq_C_mul_sq e₂ _).add (isSumSq_C_mul_sq e₂ _)).add
      (isSumSq_C_mul_sq e₂ _)).add (isSumSq_C_mul_sq e₂ _)).add (isSumSq_C_mul_sq e₂ _)).add
      (isSumSq_C_mul_sq e₂ _))
  · exact (((isSumSq_C_mul_sq e₃ _).add (isSumSq_C_mul_sq e₃ _)).add (isSumSq_C_mul_sq e₃ _))

/-- The doubly nonnegative lemma at every level of the hierarchy. -/
theorem circ6_mem_parrilo (r : ℕ) (a b c n₁ n₂ n₃ : ℝ) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂)
    (h₃ : 0 ≤ n₃) (l₀ : 0 ≤ lam0 (a - n₁) (b - n₂) (c - n₃))
    (l₁ : 0 ≤ lam1 (a - n₁) (b - n₂) (c - n₃)) (l₂ : 0 ≤ lam2 (a - n₁) (b - n₂) (c - n₃))
    (l₃ : 0 ≤ lam3 (a - n₁) (b - n₂) (c - n₃)) : circ6 a b c ∈ parrilo 6 r :=
  parrilo_zero_subset 6 r (circ6_mem_parrilo_zero a b c n₁ n₂ n₃ h₁ h₂ h₃ l₀ l₁ l₂ l₃)

end YesK0

end CirculantCopositiveSix
