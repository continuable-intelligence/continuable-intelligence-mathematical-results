import DepolarizingThreshold.Bracket

/-! The zero side of the threshold, conjunct (B) of `Statement`: the capacity vanishes for every
`p ∈ [1/4, 1]`. On `[1/4, 3/4]` every tensor power of `D_p` obeys the symmetrized Schwarz test
(`schwarzTest_of_quarter_le`). At `p = 1` (`η = -1/3`) the map followed by the transpose is again a
channel, `Φ_1(X) = Φ_F(Xᵀ)` with `F = D_{1/2}` after the conjugation by `Y`
(`Y Xᵀ Y = (tr X) 1 - X`), so every tensor power of `D_1` obeys the test (PPT case). In the
parameter `η = 1 - 4p/3` composition multiplies `η`: for `p ∈ [3/4, 1]`, `D_p = D_q ∘ D_1` with
`q = 3 (1 - p) ∈ [0, 3/4]`, and the test passes to `D_p^{⊗m}` by closure under composition. The
test on all tensor powers bounds the entanglement fidelity of every code by `(2 + 3√2)/8 < 1`. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-! ### The test on all tensor powers bounds every code -/

/-- If every tensor power of `D_p` (`0 ≤ p ≤ 1`) obeys the symmetrized Schwarz test, the capacity
vanishes, with the constant `(2 + 3√2)/8`. -/
theorem zeroCapacity_of_schwarzTest {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hT : ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p) m)) : ZeroCapacity p :=
  ⟨(2 + 3 * Real.sqrt 2) / 8, const_lt_one, fun m _ _ _ _ hE hD =>
    fidelity_code_le (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m)
      (hT m) hE hD⟩

/-! ### Tensor powers of a channel followed by the transpose -/

section PPT

variable {κ μ α β : Type*} [Fintype κ] [Fintype μ] [Fintype β]

/-- If `Φ_M ∘ T = Φ_K` (`T` the transpose), the same holds for every tensor power. -/
theorem adjointMap_krausPow_ppt {K : κ → Matrix β α ℂ} {M : μ → Matrix β α ℂ}
    (h : ∀ X, adjointMap M Xᵀ = adjointMap K X) (n : ℕ)
    (X : Matrix (Fin n → β) (Fin n → β) ℂ) :
    adjointMap (krausPow M n) Xᵀ = adjointMap (krausPow K n) X := by
  classical
  have hs : ∀ y y' a b, heisKernel M y' y a b = heisKernel K y y' a b := fun y y' a b => by
    rw [heisKernel_eq_adjointMap_single, heisKernel_eq_adjointMap_single, ← h,
      Matrix.transpose_single]
  ext a b
  rw [adjointMap_krausPow_apply, adjointMap_krausPow_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [transpose_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ => hs _ _ _ _

end PPT

/-! ### The point `p = 1` -/

/-- The Kraus family of the conjugation by the Pauli matrix `Y`. -/
def yKraus : Unit → Matrix (Fin 2) (Fin 2) ℂ := fun _ => pauli 2

/-- `Y Aᵀ Y = (tr A) 1 - A` for every qubit operator `A`. -/
theorem pauli_two_transpose (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pauli 2 * Aᵀ * pauli 2 = A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, mul_apply, Fin.sum_univ_two, trace, vecMul, dotProduct]
  · linear_combination (-A 1 1) * Complex.I_sq
  · linear_combination (A 0 1) * Complex.I_sq
  · linear_combination (A 1 0) * Complex.I_sq
  · linear_combination (-A 0 0) * Complex.I_sq

/-- The channel `F = D_{1/2} ∘ (Y · Y)` (first `D_{1/2}`, then the conjugation by `Y`). -/
noncomputable def flipKraus : Unit × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  comp yKraus (depolarizing (1 / 2))

/-- `D_1` followed by the transpose is the channel `F`: `Φ_F(Xᵀ) = Φ_1(X)`. -/
theorem adjointMap_flip_transpose (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap flipKraus Xᵀ = adjointMap (depolarizing 1) X := by
  have hy : adjointMap yKraus Xᵀ = X.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - X := by
    rw [← pauli_two_transpose]
    simp [adjointMap, yKraus, pauli_conjTranspose]
  rw [flipKraus, adjointMap_comp, hy, adjointMap_depolarizing (by norm_num) (by norm_num),
    adjointMap_depolarizing (by norm_num) (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace, Fin.sum_univ_two, one_apply] <;> ring

/-- Every tensor power of `D_1` obeys the test. -/
theorem schwarzTest_one (m : ℕ) : SchwarzTest (krausPow (depolarizing 1) m) :=
  schwarzTest_of_ppt (isTracePreserving_krausPow
    (depolarizing_isTracePreserving (by norm_num) le_rfl) m)
    (adjointMap_krausPow_ppt adjointMap_flip_transpose m)

/-! ### From `p = 1` to `[3/4, 1]` by the semigroup law -/

/-- The test on all tensor powers of `D_p` on `[3/4, 1]`: `D_p^{⊗m} = D_q^{⊗m} ∘ D_1^{⊗m}` with
`q = 3 (1 - p)` (`η_p = η_1 η_q`), and the test is closed under composition with channels. -/
theorem schwarzTest_of_three_quarters_le {p : ℝ} (h1 : 3 / 4 ≤ p) (h2 : p ≤ 1) (m : ℕ) :
    SchwarzTest (krausPow (depolarizing p) m) := by
  set q := 3 * (1 - p) with hq
  have hq0 : 0 ≤ q := by rw [hq]; linarith
  have hq1 : q ≤ 1 := by rw [hq]; linarith
  have hrel : 1 - 4 * p / 3 = (1 - 4 * 1 / 3) * (1 - 4 * q / 3) := by
    rw [hq]
    ring
  have key : ∀ X, adjointMap (krausPow (depolarizing p) m) X =
      adjointMap (comp (krausPow (depolarizing q) m) (comp (krausPow (depolarizing 1) m)
        (idKraus (ξ := Fin m → Fin 2)))) X := fun X => by
    rw [adjointMap_comp, adjointMap_comp, adjointMap_idKraus, ← adjointMap_krausPow_comp]
    exact adjointMap_krausPow_congr (fun Y => (adjointMap_depolarizing_comp (by norm_num) le_rfl
      hq0 hq1 (by linarith) h2 hrel Y).symm) m X
  rw [schwarzTest_congr key]
  exact schwarzTest_comp (isTracePreserving_krausPow (depolarizing_isTracePreserving hq0 hq1) m)
    (schwarzTest_one m) isTracePreserving_idKraus

/-- The test on all tensor powers of `D_p` on `[1/4, 1]`. -/
theorem schwarzTest_of_quarter_le_of_le_one {p : ℝ} (h1 : 1 / 4 ≤ p) (h2 : p ≤ 1) (m : ℕ) :
    SchwarzTest (krausPow (depolarizing p) m) := by
  rcases le_total p (3 / 4) with h | h
  · exact schwarzTest_of_quarter_le h1 h m
  · exact schwarzTest_of_three_quarters_le h h2 m

/-! ### Conjunct (B) -/

/-- Conjunct (B) of `Statement`: the capacity of `D_p` vanishes for every `p ∈ [1/4, 1]`, with
the constant `(2 + 3√2)/8`. -/
theorem zeroCapacity_of_quarter_le : ∀ p : ℝ, 1 / 4 ≤ p → p ≤ 1 → ZeroCapacity p :=
  fun _ h1 h2 => zeroCapacity_of_schwarzTest (by linarith) h2
    (schwarzTest_of_quarter_le_of_le_one h1 h2)

/-- With conjunct (B) in the kernel, `Statement` is exactly conjunct (A): positive capacity on
`[0, 1/4)`. -/
theorem statement_iff_positiveCapacity :
    Statement ↔ ∀ p : ℝ, 0 ≤ p → p < 1 / 4 → PositiveCapacity p :=
  ⟨fun h => h.1, fun h => ⟨h, zeroCapacity_of_quarter_le⟩⟩

/-- The negation side: zero capacity at one `p ∈ [0, 1/4)` refutes conjunct (A), hence `Statement`
(the two sides are complementary, `zeroCapacity_iff_not_positiveCapacity`). -/
theorem not_statement_of_zeroCapacity {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1 / 4) (h : ZeroCapacity p) :
    ¬ Statement := fun hS =>
  (zeroCapacity_iff_not_positiveCapacity p).mp h (hS.1 p h0 h1)

/-- The test on all tensor powers of `D_p` at one `p ∈ [0, 1/4)` refutes `Statement`. -/
theorem not_statement_of_schwarzTest {p : ℝ} (h0 : 0 ≤ p) (h1 : p < 1 / 4)
    (hT : ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p) m)) : ¬ Statement :=
  not_statement_of_zeroCapacity h0 h1 (zeroCapacity_of_schwarzTest h0 (by linarith) hT)

end DepolarizingThreshold
