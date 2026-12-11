import OutputFeedbackGap.Sanity

set_option autoImplicit false

/-!
# Companion matrices

The companion matrix of `z ^ n + ∑ j, q j * z ^ j`, its eigenvectors, and its behaviour under
feedback from the last input.
-/

namespace OutputFeedbackGap

open Matrix

variable {n : ℕ}

/-- The companion matrix of the monic polynomial with lower coefficients `q`. -/
def companion {R : Type*} [Ring R] (q : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  of fun i j => (if (i : ℕ) + 1 = j then 1 else 0) - if (i : ℕ) + 1 = n then q j else 0

/-- The last unit vector, as an input matrix. -/
def lastInput (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin 1) R :=
  of fun i _ => if (i : ℕ) + 1 = n then 1 else 0

theorem toComplex_companion (q : Fin n → ℝ) :
    toComplex (companion q) = companion fun j => (q j : ℂ) := by
  ext i j
  simp only [companion, Matrix.map_apply, of_apply]
  split_ifs <;> simp

theorem toComplex_lastInput : toComplex (lastInput ℝ n) = lastInput ℂ n := by
  ext i j
  simp only [lastInput, Matrix.map_apply, of_apply]
  split_ifs <;> simp

/-- Feedback through the last input keeps the companion form. -/
theorem companion_add_feedback {R : Type*} [CommRing R] (q r : Fin n → R)
    (K : Matrix (Fin 1) (Fin 1) R) :
    companion q + lastInput R n * K * replicateRow (Fin 1) (-r) =
      companion fun j => q j + K 0 0 * r j := by
  ext i j
  simp only [companion, lastInput, Matrix.add_apply, Matrix.mul_apply, of_apply,
    Finset.univ_unique, Finset.sum_singleton, replicateRow_apply, Pi.neg_apply, Fin.default_eq_zero]
  split_ifs <;> ring

theorem companion_mulVec_of_lt (q v : Fin n → ℂ) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    (companion q *ᵥ v) i = v ⟨i + 1, hi⟩ := by
  have h1 : ∀ j : Fin n, ((i : ℕ) + 1 = j) = ((⟨i + 1, hi⟩ : Fin n) = j) := fun j => by
    rw [Fin.ext_iff]
  simp only [companion, mulVec, dotProduct, of_apply, if_neg hi.ne, sub_zero, h1, ite_mul,
    one_mul, zero_mul]
  simp

theorem companion_mulVec_last (q v : Fin n → ℂ) (i : Fin n) (hi : (i : ℕ) + 1 = n) :
    (companion q *ᵥ v) i = -∑ j, q j * v j := by
  have h1 : ∀ j : Fin n, ¬ (i : ℕ) + 1 = j := fun j => by omega
  simp only [companion, mulVec, dotProduct, of_apply, if_pos hi, if_neg (h1 _), zero_sub, neg_mul,
    Finset.sum_neg_distrib]

/-- The entries of an eigenvector of a companion matrix are powers of the eigenvalue. -/
theorem companion_eigenvector {q v : Fin n → ℂ} {z : ℂ} (hn : 0 < n)
    (h : companion q *ᵥ v = z • v) (j : Fin n) : v j = z ^ (j : ℕ) * v ⟨0, hn⟩ := by
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := congrFun h ⟨j, by omega⟩
    rw [companion_mulVec_of_lt q v _ hj, Pi.smul_apply, smul_eq_mul, ih] at h1
    rw [h1]
    ring

/-- An eigenvalue of a companion matrix is a root of the polynomial. -/
theorem companion_root {q v : Fin n → ℂ} {z : ℂ} (hn : 0 < n)
    (h : companion q *ᵥ v = z • v) (hv : v ≠ 0) : z ^ n + ∑ j, q j * z ^ (j : ℕ) = 0 := by
  have hp := companion_eigenvector hn h
  have h0 : v ⟨0, hn⟩ ≠ 0 := fun h0 => hv (by ext j; rw [hp j, h0, mul_zero]; rfl)
  have h1 := congrFun h ⟨n - 1, by omega⟩
  rw [companion_mulVec_last q v _ (by simp; omega), Pi.smul_apply, smul_eq_mul, hp ⟨n - 1, _⟩,
    ← mul_assoc, ← pow_succ', show n - 1 + 1 = n by omega] at h1
  have h2 : ∑ j, q j * v j = (∑ j, q j * z ^ (j : ℕ)) * v ⟨0, hn⟩ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hp j, mul_assoc]
  rw [h2] at h1
  refine (mul_eq_zero.1 (?_ : _ * v ⟨0, hn⟩ = 0)).resolve_right h0
  rw [add_mul, ← h1]
  ring

/-- A root of the polynomial is an eigenvalue of the companion matrix. -/
theorem companion_mulVec_pow {q : Fin n → ℂ} {z : ℂ}
    (h : z ^ n + ∑ j, q j * z ^ (j : ℕ) = 0) :
    companion q *ᵥ (fun j => z ^ (j : ℕ)) = z • fun j : Fin n => z ^ (j : ℕ) := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ']
  rcases Nat.lt_or_ge (i + 1) n with hi | hi
  · rw [companion_mulVec_of_lt q _ i hi]
  · have hi' : (i : ℕ) + 1 = n := by omega
    rw [companion_mulVec_last q _ i hi', hi']
    linear_combination -h

/-- A left eigenvector of a companion matrix whose last entry vanishes is zero. -/
theorem companion_transpose_eigenvector {q v : Fin n → ℂ} {z : ℂ}
    (h : (companion q)ᵀ *ᵥ v = z • v) (hl : (lastInput ℂ n)ᵀ *ᵥ v = 0) : v = 0 := by
  have hlast : ∀ i : Fin n, (i : ℕ) + 1 = n → v i = 0 := fun i hi => by
    have h1 := congrFun hl 0
    have h2 : ∀ j : Fin n, ((j : ℕ) + 1 = n) = (i = j) := fun j => by
      rw [Fin.ext_iff]; exact propext ⟨fun _ => by omega, fun _ => by omega⟩
    simpa [mulVec, dotProduct, lastInput, h2] using h1
  -- every coefficient at the last row disappears, so the entries shift
  have hshift : ∀ j : Fin n, ∀ i : Fin n, (i : ℕ) + 1 = j → v i = z * v j := fun j i hij => by
    have h1 := congrFun h j
    have h2 : ∀ l : Fin n, (companion q)ᵀ j l * v l = if i = l then v l else 0 := fun l => by
      simp only [transpose_apply, companion, of_apply]
      have h3 : ((l : ℕ) + 1 = j) = (i = l) := by
        rw [Fin.ext_iff]; exact propext ⟨fun _ => by omega, fun _ => by omega⟩
      simp only [h3]
      by_cases hl' : (l : ℕ) + 1 = n
      · rw [hlast l hl']; simp
      · rw [if_neg hl', sub_zero, ite_mul, one_mul, zero_mul]
    rw [mulVec, dotProduct, Finset.sum_congr rfl fun l _ => h2 l] at h1
    simpa using h1
  have key : ∀ m : ℕ, ∀ i : Fin n, (i : ℕ) + 1 + m = n → v i = 0 := fun m => by
    induction m with
    | zero => exact fun i hi => hlast i hi
    | succ m ih =>
      intro i hi
      rw [hshift ⟨i + 1, by omega⟩ i rfl, ih ⟨i + 1, by omega⟩ (by simp; omega), mul_zero]
  ext i
  exact key (n - (i + 1)) i (by omega)

end OutputFeedbackGap
