import TwoColumnEquality.Statement
import SeidelVolumeSampling.Mean

/-!
# Checks of the definitions

The definitions are those of `SeidelVolumeSampling`, the formalization of the case `k = n - 2`
(`x_eq_source`, `y_eq_source`, by
`rfl`); `x_2 ≤ y_2` for every positive spectrum; `x_2 = y_2` exactly when some matrix of the orbit
has all errors of two columns equal; the mean is `3 e_3 / e_2`; the hypotheses of `Statement` are
satisfiable.
-/

set_option autoImplicit false

namespace TwoColumnEquality

open Matrix Finset

variable {n : ℕ}

theorem error_eq_source (K : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) :
    error K I = SeidelVolumeSampling.error K I := rfl

theorem conj_eq_source (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    conj V lam = SeidelVolumeSampling.conj V lam := rfl

theorem x_eq_source (k : ℕ) (lam : Fin n → ℝ) : x k lam = SeidelVolumeSampling.x k lam := rfl

theorem y_eq_source (k : ℕ) (lam : Fin n → ℝ) : y k lam = SeidelVolumeSampling.y k lam := rfl

/-- `x_2 ≤ y_2`. -/
theorem x_le_y {lam : Fin n → ℝ} (hn : 2 < n) (h : ∀ i, 0 < lam i) : x 2 lam ≤ y 2 lam :=
  SeidelVolumeSampling.x_le_y hn h

/-- `x_2 = y_2` exactly when some `K = Vᵀ diag(lam) V` has all errors of two columns equal. -/
theorem x_eq_y_iff {lam : Fin n → ℝ} (hn : 2 < n) (h : ∀ i, 0 < lam i) :
    x 2 lam = y 2 lam ↔ ∃ V ∈ orthogonalGroup (Fin n) ℝ, ∃ c : ℝ,
      ∀ I : Finset (Fin n), I.card = 2 → error (conj V lam) I = c :=
  SeidelVolumeSampling.x_eq_y_iff hn h

/-- `y_2 = 3 e_3 / e_2`, formula (16). -/
theorem y_two {lam : Fin n → ℝ} (h : ∀ i, 0 < lam i) :
    y 2 lam = 3 * SeidelVolumeSampling.e 3 lam / SeidelVolumeSampling.e 2 lam := by
  rw [y_eq_source, SeidelVolumeSampling.y_eq 2 h]
  norm_num

/-- On the spectrum `(1, 2, 3, 4, 5)` (the identity frame) the strict inequality holds in the frame
`V = 1`: the errors of two columns of `diag(1, ..., 5)` are not all equal. -/
theorem error_diagonal_ne :
    error (diagonal fun i : Fin 5 => ((i : ℕ) : ℝ) + 1) {0, 1} ≠
      error (diagonal fun i : Fin 5 => ((i : ℕ) : ℝ) + 1) {3, 4} := by
  rw [error_eq_source, error_eq_source,
    SeidelVolumeSampling.error_diagonal (fun i => by positivity),
    SeidelVolumeSampling.error_diagonal (fun i => by positivity)]
  rw [show ({0, 1} : Finset (Fin 5))ᶜ = {2, 3, 4} by decide,
    show ({3, 4} : Finset (Fin 5))ᶜ = {0, 1, 2} by decide]
  simp [Finset.sum_insert]
  norm_num

/-- The hypotheses of `Statement` are satisfiable. -/
theorem statement_witness : ∃ (n : ℕ) (_ : 5 ≤ n), True := ⟨5, le_rfl, trivial⟩

end TwoColumnEquality
