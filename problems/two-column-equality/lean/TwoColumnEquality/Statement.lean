import Mathlib

/-!
# Equality of the two quantities of Problem 4.7 for two columns and simple spectra

The definitions follow Amsel et al., *Linear Systems and Eigenvalue Problems: Open Questions from a
Simons Workshop*, arXiv:2602.05394v3, Section 4.2, Problem 4.7, formulas (15) and (16), word
for word as in `SeidelVolumeSampling`, the formalization of the case `k = n - 2`.

`x k lam` is (15) and `y k lam` is (16). `Statement`: for every `n ≥ 5` there are `n` distinct
positive numbers with `x_2 = y_2`.
-/

set_option autoImplicit false

namespace TwoColumnEquality

open Matrix Finset

section Definitions

variable {n : ℕ}

/-- The principal block `K_{I,I}`. -/
def block (K : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) : Matrix I I ℝ :=
  K.submatrix Subtype.val Subtype.val

/-- The trace error of the columns `I`: `Tr[K - K_{:,I} K_{I,I}⁻¹ K_{I,:}]`. -/
noncomputable def error (K : Matrix (Fin n) (Fin n) ℝ) (I : Finset (Fin n)) : ℝ :=
  (K - K.submatrix id (Subtype.val : I → Fin n) * (block K I)⁻¹ *
    K.submatrix (Subtype.val : I → Fin n) id).trace

/-- The error of the best `k` columns: `min_{I ⊆ [n], |I| = k}`. -/
noncomputable def bestError (k : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨅ I : {I : Finset (Fin n) // I.card = k}, error K I.1

/-- `Vᵀ diag(lam) V`. -/
def conj (V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Vᵀ * diagonal lam * V

/-- The values `min_{|I| = k} Tr[K - K_{:,I} K_{I,I}⁻¹ K_{I,:}]`, where `K = Vᵀ diag(lam) V` and `V`
runs over the real orthogonal matrices. -/
def bestErrors (k : ℕ) (lam : Fin n → ℝ) : Set ℝ :=
  {r | ∃ V ∈ orthogonalGroup (Fin n) ℝ, bestError k (conj V lam) = r}

/-- `x_k(lam)`, formula (15). -/
noncomputable def x (k : ℕ) (lam : Fin n → ℝ) : ℝ :=
  sSup (bestErrors k lam)

/-- The mean of the trace error over the `k`-DPP of `K`, in which the probability of `I` is
proportional to `det K_{I,I}`. -/
noncomputable def samplingMean (k : ℕ) (K : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ I ∈ powersetCard k univ, (block K I).det * error K I) /
    ∑ I ∈ powersetCard k univ, (block K I).det

/-- `y_k(lam)`, formula (16): the mean at `K = diag(lam)`. -/
noncomputable def y (k : ℕ) (lam : Fin n → ℝ) : ℝ :=
  samplingMean k (diagonal lam)

end Definitions

/-- For every `n ≥ 5` there are `n` distinct positive numbers `lam` with `x_2(lam) = y_2(lam)`:
the strict inequality `x_k < y_k` fails at `k = 2` on simple spectra of every size `n ≥ 5`. -/
def Statement : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ lam : Fin n → ℝ, (∀ i, 0 < lam i) ∧ Function.Injective lam ∧
    x 2 lam = y 2 lam

end TwoColumnEquality
