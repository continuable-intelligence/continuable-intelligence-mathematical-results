import SeidelVolumeSampling.Spectra

/-!
# Simple spectra by the Krylov determinant

For `M = Vᵀ diag(mu) V` with `V` orthogonal, `V K(M, v) = diag(V v) · vandermonde(mu)`, where
`K(M, v)` has the columns `M^k v`. Hence `det K(M, v) ≠ 0` forces `mu` to be injective, and for
injective `mu` the vector `v = Vᵀ 1` gives `det K(M, v) ≠ 0`. The determinant is continuous in `M`,
so a simple spectrum persists near a matrix with a simple spectrum.
-/

set_option autoImplicit false

namespace TwoColumnEquality

open Matrix Finset SeidelVolumeSampling

variable {n : ℕ}

/-- The Krylov matrix with the columns `M^k v`, `k < n`. -/
def krylov (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => (M ^ (k : ℕ) *ᵥ v) i

theorem conj_mul_conj {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (a b : Fin n → ℝ) :
    SeidelVolumeSampling.conj V a * SeidelVolumeSampling.conj V b =
      SeidelVolumeSampling.conj V (a * b) := by
  simp only [SeidelVolumeSampling.conj]
  rw [show Vᵀ * diagonal a * V * (Vᵀ * diagonal b * V) =
      Vᵀ * diagonal a * (V * Vᵀ) * diagonal b * V by simp only [Matrix.mul_assoc],
    mul_transpose_of_mem hV, Matrix.mul_one, Matrix.mul_assoc Vᵀ, diagonal_mul_diagonal]
  rfl

theorem conj_pow {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (mu : Fin n → ℝ) (k : ℕ) :
    SeidelVolumeSampling.conj V mu ^ k = SeidelVolumeSampling.conj V (mu ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, SeidelVolumeSampling.conj, show (1 : Fin n → ℝ) = fun _ => 1 from rfl,
      diagonal_one, Matrix.mul_one, transpose_mul_of_mem hV]
  | succ k ih => rw [pow_succ, ih, conj_mul_conj hV, pow_succ]

theorem mul_krylov {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    (mu : Fin n → ℝ) (v : Fin n → ℝ) :
    V * krylov (SeidelVolumeSampling.conj V mu) v = diagonal (V *ᵥ v) * vandermonde mu := by
  ext i k
  have h : V * SeidelVolumeSampling.conj V mu ^ (k : ℕ) = diagonal (mu ^ (k : ℕ)) * V := by
    rw [conj_pow hV, SeidelVolumeSampling.conj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_transpose_of_mem hV, Matrix.one_mul]
  have h2 : (V * krylov (SeidelVolumeSampling.conj V mu) v) i k =
      ((V * SeidelVolumeSampling.conj V mu ^ (k : ℕ)) *ᵥ v) i := by
    rw [← mulVec_mulVec, Matrix.mul_apply, mulVec, dotProduct]
    rfl
  rw [h2, h, ← mulVec_mulVec, mulVec_diagonal, diagonal_mul, vandermonde_apply, Pi.pow_apply,
    mul_comm]

theorem det_ne_zero_of_mem {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    V.det ≠ 0 := by
  intro h
  have := congrArg det (mul_transpose_of_mem hV)
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this

/-- A nonzero Krylov determinant forces a simple spectrum. -/
theorem injective_of_krylov {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    {mu : Fin n → ℝ} {v : Fin n → ℝ} (h : (krylov (SeidelVolumeSampling.conj V mu) v).det ≠ 0) :
    Function.Injective mu := by
  have hd := congrArg det (mul_krylov hV mu v)
  rw [det_mul, det_mul] at hd
  refine det_vandermonde_ne_zero_iff.mp fun h0 => ?_
  rw [h0, mul_zero] at hd
  exact mul_ne_zero (det_ne_zero_of_mem hV) h hd

/-- For a simple spectrum the vector `Vᵀ 1` has a nonzero Krylov determinant. -/
theorem krylov_ne_zero {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ)
    {mu : Fin n → ℝ} (h : Function.Injective mu) :
    (krylov (SeidelVolumeSampling.conj V mu) (Vᵀ *ᵥ fun _ => 1)).det ≠ 0 := by
  have hd := congrArg det (mul_krylov hV mu (Vᵀ *ᵥ fun _ => 1))
  rw [mulVec_mulVec, mul_transpose_of_mem hV, one_mulVec, det_mul, det_mul, det_diagonal,
    Finset.prod_const_one, one_mul] at hd
  intro h0
  rw [h0, mul_zero] at hd
  exact det_vandermonde_ne_zero_iff.mpr h hd.symm

theorem continuous_det_krylov (v : Fin n → ℝ) :
    Continuous fun M : Matrix (Fin n) (Fin n) ℝ => (krylov M v).det := by
  refine Continuous.matrix_det ?_
  refine continuous_pi fun i => continuous_pi fun k => ?_
  simp only [krylov, of_apply, mulVec, dotProduct]
  have hp : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M ^ (k : ℕ) := continuous_pow _
  fun_prop

end TwoColumnEquality
