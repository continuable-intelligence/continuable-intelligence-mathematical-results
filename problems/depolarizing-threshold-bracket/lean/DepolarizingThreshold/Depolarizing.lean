import DepolarizingThreshold.Tensor

/-! The test for the depolarizing channel. In the Heisenberg picture
`Φ_p(X) = η X + ((1 - η)/2) (tr X) 1` with `η = 1 - 4p/3`. One use: the test holds exactly when
`2 η² ≤ 1` (closed form of the test matrix, both directions). Every tensor power at `p = 3/4`
obeys the test (a witness of the hypothesis of `statement_of_schwarzTest`, through the PPT case of
the Schwarz test). The test on `m` uses is monotone in the noise: `D_{p'} = D_q ∘ D_p` for
`p ≤ p' ≤ 3/4`. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-! ### The single-use map in closed form -/

/-- The Pauli twirl: `X σ X + Y σ Y + Z σ Z = 2 (tr σ) 1 - σ`. -/
theorem pauli_twirl (σ : Matrix (Fin 2) (Fin 2) ℂ) :
    pauli 1 * σ * pauli 1 + pauli 2 * σ * pauli 2 + pauli 3 * σ * pauli 3 =
      (2 * σ.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - σ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, mul_apply, Fin.sum_univ_two, trace, vecMul, dotProduct]
  · linear_combination (-σ 1 1) * Complex.I_sq
  · linear_combination (σ 1 0) * Complex.I_sq
  · linear_combination (σ 0 1) * Complex.I_sq
  · linear_combination (-σ 0 0) * Complex.I_sq

theorem depolarizing_conjTranspose (p : ℝ) (k : Fin 4) :
    (depolarizing p k)ᴴ = depolarizing p k := by
  rw [depolarizing, conjTranspose_smul, pauli_conjTranspose, Complex.star_def, Complex.conj_ofReal]

/-- `Φ_p(X) = η X + ((1 - η)/2) (tr X) 1`, `η = 1 - 4p/3` (the map is self-adjoint). -/
theorem adjointMap_depolarizing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap (depolarizing p) X = ((1 - 4 * p / 3 : ℝ) : ℂ) • X +
      ((((1 - (1 - 4 * p / 3)) / 2 : ℝ) : ℂ) * X.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have e : adjointMap (depolarizing p) X = krausMap (depolarizing p) X := by
    simp only [adjointMap, krausMap, depolarizing_conjTranspose]
  rw [e, krausMap_depolarizing h0 h1, pauli_twirl]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast
  ring

/-! ### One use: the test holds exactly when `2 η² ≤ 1` -/

/-- The test matrix of `D_p` in closed form: with `M = L - (tr L / 2) 1`,
`Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ = Mᴴ M + (1 - 2 η²) M Mᴴ`. -/
theorem schwarzMatrix_depolarizing {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (L : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap (depolarizing p) (L * Lᴴ + Lᴴ * L) -
        (2 : ℂ) • (adjointMap (depolarizing p) L * (adjointMap (depolarizing p) L)ᴴ) =
      (L - (L.trace / 2) • 1)ᴴ * (L - (L.trace / 2) • 1) +
        ((1 - 2 * (1 - 4 * p / 3) ^ 2 : ℝ) : ℂ) •
          ((L - (L.trace / 2) • 1) * (L - (L.trace / 2) • 1)ᴴ) := by
  rw [adjointMap_depolarizing h0 h1, adjointMap_depolarizing h0 h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, trace, conjTranspose_apply] <;> ring

/-- One use of `D_p` obeys the symmetrized Schwarz test exactly when `2 η² ≤ 1`, `η = 1 - 4p/3`;
on `[0, 1]` this is `p ≥ 3 (1 - 1/√2) / 4`. -/
theorem schwarzTest_depolarizing_iff {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    SchwarzTest (depolarizing p) ↔ 2 * (1 - 4 * p / 3) ^ 2 ≤ 1 := by
  constructor
  · intro h
    have H := (h (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ)).diag_nonneg (i := 0)
    rw [schwarzMatrix_depolarizing h0 h1] at H
    have H' : (0 : ℂ) ≤ ((1 - 2 * (1 - 4 * p / 3) ^ 2 : ℝ) : ℂ) := by
      push_cast
      simpa [mul_apply, Fin.sum_univ_two, trace, vecMul, dotProduct] using H
    have := Complex.zero_le_real.mp H'
    linarith
  · intro h L
    rw [schwarzMatrix_depolarizing h0 h1]
    exact (posSemidef_conjTranspose_mul_self _).add
      ((posSemidef_self_mul_conjTranspose _).smul (Complex.zero_le_real.mpr (by linarith)))

/-! ### Tensor powers of a transpose-invariant channel; the witness at `p = 3/4` -/

section Transpose

variable {κ α β : Type*} [Fintype κ] [Fintype β]

/-- The kernel is the map evaluated at a matrix unit. -/
theorem heisKernel_eq_adjointMap_single [DecidableEq β] (K : κ → Matrix β α ℂ) (y y' : β)
    (a b : α) : heisKernel K y y' a b = adjointMap K (Matrix.single y y' 1) a b := by
  rw [adjointMap_apply]
  simp [Matrix.single_apply, ite_and]

/-- If `Φ_K ∘ T = Φ_K` (`T` the transpose), the same holds for every tensor power. -/
theorem adjointMap_krausPow_transpose {K : κ → Matrix β α ℂ}
    (hT : ∀ X, adjointMap K Xᵀ = adjointMap K X) (n : ℕ)
    (X : Matrix (Fin n → β) (Fin n → β) ℂ) :
    adjointMap (krausPow K n) Xᵀ = adjointMap (krausPow K n) X := by
  classical
  have hs : ∀ y y' a b, heisKernel K y y' a b = heisKernel K y' y a b := fun y y' a b => by
    rw [heisKernel_eq_adjointMap_single, heisKernel_eq_adjointMap_single, ← hT,
      Matrix.transpose_single]
  ext a b
  rw [adjointMap_krausPow_apply, adjointMap_krausPow_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [transpose_apply]
  congr 1
  exact Finset.prod_congr rfl fun i _ => hs _ _ _ _

/-- Every tensor power of a trace-preserving transpose-invariant channel obeys the test (PPT case
of the Schwarz test with `M = N`). -/
theorem schwarzTest_krausPow_of_transpose [Fintype α] [DecidableEq α] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) (hT : ∀ X, adjointMap K Xᵀ = adjointMap K X) (n : ℕ) :
    SchwarzTest (krausPow K n) :=
  schwarzTest_of_ppt (isTracePreserving_krausPow hK n) (adjointMap_krausPow_transpose hT n)

end Transpose

/-- Witness of the hypothesis of `statement_of_schwarzTest` (at the noise `3/4`, outside its range
`p < 1/4`): every tensor power of the completely depolarizing channel obeys the test. -/
theorem schwarzTest_three_quarters (m : ℕ) :
    SchwarzTest (krausPow (depolarizing (3 / 4)) m) := by
  refine schwarzTest_krausPow_of_transpose
    (depolarizing_isTracePreserving (by norm_num) (by norm_num)) (fun X => ?_) m
  rw [adjointMap_depolarizing (by norm_num) (by norm_num),
    adjointMap_depolarizing (by norm_num) (by norm_num), trace_transpose]
  norm_num

/-! ### Monotonicity in the noise -/

theorem adjointMap_idKraus {α : Type*} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) :
    adjointMap (idKraus (ξ := α)) X = X := by
  simp [adjointMap, idKraus]

theorem isTracePreserving_idKraus {α : Type*} [Fintype α] [DecidableEq α] :
    IsTracePreserving (idKraus (ξ := α)) := by
  simp [IsTracePreserving, idKraus]

/-- `D_q ∘ D_p = D_r` when `η_r = η_p η_q`. -/
theorem adjointMap_depolarizing_comp {p q r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (h : 1 - 4 * r / 3 = (1 - 4 * p / 3) * (1 - 4 * q / 3)) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap (comp (depolarizing q) (depolarizing p)) X = adjointMap (depolarizing r) X := by
  rw [adjointMap_comp, adjointMap_depolarizing hq0 hq1, adjointMap_depolarizing hp0 hp1,
    adjointMap_depolarizing hr0 hr1, h]
  simp only [trace_add, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The test on `m` uses is monotone in the noise on `[0, 3/4]`: `Φ_{p'}^{⊗m} = Φ_p^{⊗m} ∘ Φ_q^{⊗m}`
with `η_q = η_{p'} / η_p`, and the test is closed under composition with channels. -/
theorem schwarzTest_depolarizing_mono {p p' : ℝ} (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 3 / 4)
    {m : ℕ} (h : SchwarzTest (krausPow (depolarizing p) m)) :
    SchwarzTest (krausPow (depolarizing p') m) := by
  rcases eq_or_lt_of_le (le_trans hpp' hp') with hp | hp
  · have : p' = p := by linarith
    rw [this]
    exact h
  · have hη : 0 < 1 - 4 * p / 3 := by linarith
    set q := 3 / 4 * (1 - (1 - 4 * p' / 3) / (1 - 4 * p / 3)) with hq
    have hρ0 : 0 ≤ (1 - 4 * p' / 3) / (1 - 4 * p / 3) := div_nonneg (by linarith) hη.le
    have hρ1 : (1 - 4 * p' / 3) / (1 - 4 * p / 3) ≤ 1 := (div_le_one hη).mpr (by linarith)
    have hq0 : 0 ≤ q := by rw [hq]; linarith
    have hq1 : q ≤ 1 := by rw [hq]; linarith
    have hrel : 1 - 4 * p' / 3 = (1 - 4 * p / 3) * (1 - 4 * q / 3) := by
      have hc : (1 - 4 * p / 3) * ((1 - 4 * p' / 3) / (1 - 4 * p / 3)) = 1 - 4 * p' / 3 :=
        mul_div_cancel₀ _ hη.ne'
      rw [hq]
      linear_combination -hc
    have key : ∀ X, adjointMap (krausPow (depolarizing p') m) X =
        adjointMap (comp (krausPow (depolarizing q) m) (comp (krausPow (depolarizing p) m)
          (idKraus (ξ := Fin m → Fin 2)))) X := fun X => by
      rw [adjointMap_comp, adjointMap_comp, adjointMap_idKraus, ← adjointMap_krausPow_comp]
      exact adjointMap_krausPow_congr (fun Y => (adjointMap_depolarizing_comp h0 (by linarith)
        hq0 hq1 (by linarith) (by linarith) hrel Y).symm) m X
    rw [schwarzTest_congr key]
    exact schwarzTest_comp (isTracePreserving_krausPow (depolarizing_isTracePreserving hq0 hq1) m)
      h isTracePreserving_idKraus

/-- The test on all tensor powers of `D_p` is monotone in the noise on `[0, 3/4]`. -/
theorem schwarzTest_all_mono {p p' : ℝ} (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 3 / 4)
    (h : ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p) m)) :
    ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p') m) := fun m =>
  schwarzTest_depolarizing_mono h0 hpp' hp' (h m)

end DepolarizingThreshold
