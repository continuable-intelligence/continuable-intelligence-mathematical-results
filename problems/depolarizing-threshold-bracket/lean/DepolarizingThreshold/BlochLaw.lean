import DepolarizingThreshold.OneUse

/-! The Bloch law of codes over tensor powers of `D_p`.

The entanglement fidelity of a trace-preserving qubit map is read off its Bloch diagonal,
`F_e = (1 + μ₁ + μ₂ + μ₃)/4` (`entanglementFidelity_eq_bloch`; the Pauli identity
`∑ₐ σₐ A σₐ = 2 tr(A) 1`). So the pair disk `μ_a² + μ_b² ≤ 1` of the Bloch diagonal alone bounds
the fidelity by `(2 + 3√2)/8 < 1` (`entanglementFidelity_le_of_blochDisk`). The predicate
`BlochLaw p` asks this disk of every code over `m` uses of `D_p`; it follows from
`CodeSchwarzTest p` (`blochLaw_of_codeSchwarzTest`, twirl closure and pair law), it gives zero
capacity (`zeroCapacity_of_blochLaw`), and one `p₀ ∈ [0, 1/4)` with `BlochLaw p₀` refutes
`Statement` (`not_statement_of_blochLaw`; the hypothesis is the subject of the implication, not a
premise). A Bloch witness refutes it (`not_blochLaw_of_blochWitness`), and one use bounds it below
by `3 (2 - √2)/8` (`quarterFrontier_le_of_blochLaw`). Satisfiability witnesses: `blochLaw_quarter`,
`zeroCapacity_of_blochLaw_witness`, `entanglementFidelity_le_of_blochDisk_witness`.

Decide sites (each on one fixed fact of `Fin 4`): the side facts `(1 : Fin 4) ≠ 0`,
`(2 : Fin 4) ≠ 0`, `(3 : Fin 4) ≠ 0`, `(1 : Fin 4) ≠ 2`, `(1 : Fin 4) ≠ 3`, `(2 : Fin 4) ≠ 3`.
`fin_cases` sites: one, in `pauli_sum_conj` (`fin_cases i <;> fin_cases j`), on the four entries of
the fixed `2 × 2` matrix identity.
No `decide` or `fin_cases` runs over a family that grows with `m`. -/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

section Bloch

variable {κ : Type*} [Fintype κ]

/-- The Pauli identity `∑ₐ σₐ A σₐ = 2 tr(A) 1` on `2 × 2` matrices. -/
theorem pauli_sum_conj (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a, pauli a * A * pauli a = (2 * A.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, pauli, Fin.sum_univ_two, Matrix.trace, Matrix.vecMul, dotProduct,
      Matrix.mul_apply] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The Bloch diagonal sums to the Kraus form of the fidelity: `∑ₐ μₐ = ∑ₖ ‖tr Kₖ‖²`. -/
theorem sum_blochDiag (K : κ → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ a, blochDiag K a = ∑ k, ‖(K k).trace‖ ^ 2 := by
  have hk : ∀ k, ∑ a, (pauli a * ((K k)ᴴ * pauli a * K k)).trace =
      2 * (star (K k).trace * (K k).trace) := by
    intro k
    have e : ∀ a, pauli a * ((K k)ᴴ * pauli a * K k) = pauli a * (K k)ᴴ * pauli a * K k := by
      intro a
      simp only [Matrix.mul_assoc]
    simp only [e, ← trace_sum, ← Finset.sum_mul, pauli_sum_conj, Matrix.smul_mul, Matrix.one_mul,
      trace_smul, trace_conjTranspose, smul_eq_mul]
    ring
  have hre : ∀ k, (2 * (star (K k).trace * (K k).trace)).re = 2 * ‖(K k).trace‖ ^ 2 := by
    intro k
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have h1 : ∀ a, blochDiag K a =
      (1 / 2 : ℝ) * (∑ k, (pauli a * ((K k)ᴴ * pauli a * K k)).trace).re := by
    intro a
    rw [blochDiag, adjointMap, Matrix.mul_sum, trace_sum]
  simp_rw [h1]
  rw [← Finset.mul_sum, ← Complex.re_sum, Finset.sum_comm]
  simp_rw [hk]
  rw [Complex.re_sum]
  simp_rw [hre]
  rw [← Finset.mul_sum]
  ring

/-- A trace-preserving map has `μ₀ = 1`. -/
theorem blochDiag_zero {K : κ → Matrix (Fin 2) (Fin 2) ℂ} (hK : IsTracePreserving K) :
    blochDiag K 0 = 1 := by
  have h0 : pauli 0 = 1 := by simp [pauli]
  rw [blochDiag, h0, adjointMap_one hK, Matrix.one_mul, trace_one]
  simp

/-- The entanglement fidelity of a channel in its Bloch diagonal: `F_e = (1 + μ₁ + μ₂ + μ₃)/4`. -/
theorem entanglementFidelity_eq_bloch {K : κ → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : IsTracePreserving K) :
    entanglementFidelity K = (1 + blochDiag K 1 + blochDiag K 2 + blochDiag K 3) / 4 := by
  rw [entanglementFidelity_eq, ← sum_blochDiag, Fin.sum_univ_four, blochDiag_zero hK]
  ring

/-- The pair disk of the Bloch diagonal bounds the fidelity: if `μ_a² + μ_b² ≤ 1` for the three
pairs, then `F_e ≤ (2 + 3√2)/8`. -/
theorem entanglementFidelity_le_of_blochDisk {K : κ → Matrix (Fin 2) (Fin 2) ℂ}
    (hK : IsTracePreserving K)
    (hD : ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b → blochDiag K a ^ 2 + blochDiag K b ^ 2 ≤ 1) :
    entanglementFidelity K ≤ (2 + 3 * Real.sqrt 2) / 8 := by
  rw [entanglementFidelity_eq_bloch hK]
  have h12 := hD 1 2 (by decide) (by decide) (by decide)
  have h13 := hD 1 3 (by decide) (by decide) (by decide)
  have h23 := hD 2 3 (by decide) (by decide) (by decide)
  set x := blochDiag K 1
  set y := blochDiag K 2
  set z := blochDiag K 3
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hsq : (x + y + z) ^ 2 ≤ (3 * Real.sqrt 2 / 2) ^ 2 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
  have hle : x + y + z ≤ 3 * Real.sqrt 2 / 2 :=
    (abs_le_of_sq_le_sq' hsq (by positivity)).2
  linarith

/-- The constant of the Bloch form is below `1`. -/
theorem const_bloch_lt_one : (2 + 3 * Real.sqrt 2) / 8 < 1 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

end Bloch

/-- The Bloch form of the code test at noise `p`: the Bloch diagonal of the
effective qubit map of every code over `m` uses of `D_p` lies in the disk of the pair law for
every pair of distinct non-identity labels. -/
def BlochLaw (p : ℝ) : Prop :=
  ∀ (m r s : ℕ) (E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ)
    (D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ),
    IsTracePreserving E → IsTracePreserving D → ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b →
      blochDiag (comp D (comp (krausPow (depolarizing p) m) E)) a ^ 2 +
        blochDiag (comp D (comp (krausPow (depolarizing p) m) E)) b ^ 2 ≤ 1

/-- Trace preservation of the effective map of a code. -/
theorem isTracePreserving_code {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m r s : ℕ}
    {E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ} {D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ}
    (hE : IsTracePreserving E) (hD : IsTracePreserving D) :
    IsTracePreserving (comp D (comp (krausPow (depolarizing p) m) E)) :=
  isTracePreserving_comp hD (isTracePreserving_comp
    (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m) hE)

/-- The code test gives its Bloch form (twirl closure and pair law). -/
theorem blochLaw_of_codeSchwarzTest {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : CodeSchwarzTest p) :
    BlochLaw p := by
  intro m r s E D hE hD a b ha hb hab
  exact pair_le_of_schwarzTest _ (adjointMap_pauliTwirl_pauli _)
    (blochDiag_zero (isTracePreserving_code h0 h1 hE hD)) ha hb hab
    (schwarzTest_pauliTwirl (h m r s E D hE hD))

/-- The Bloch form gives zero capacity, with the constant `(2 + 3√2)/8`. -/
theorem zeroCapacity_of_blochLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : BlochLaw p) :
    ZeroCapacity p :=
  ⟨(2 + 3 * Real.sqrt 2) / 8, const_bloch_lt_one, fun m r s E D hE hD =>
    entanglementFidelity_le_of_blochDisk (isTracePreserving_code h0 h1 hE hD)
      (h m r s E D hE hD)⟩

/-- Consumer: the Bloch law at one `p₀ ∈ [0, 1/4)` refutes `Statement`. The joint hypothesis
`BlochLaw p₀ ∧ 0 ≤ p₀ < 1/4` is the subject of the implication, not a premise. -/
theorem not_statement_of_blochLaw {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ < 1 / 4) (h : BlochLaw p₀) :
    ¬ Statement :=
  not_statement_of_zeroCapacity h0 h1 (zeroCapacity_of_blochLaw h0 (by linarith) h)

/-- A Bloch witness refutes the Bloch law. -/
theorem not_blochLaw_of_blochWitness {p : ℝ} (h : BlochWitness p) : ¬ BlochLaw p := by
  obtain ⟨m, r, s, E, D, a, b, hE, hD, ha, hb, hab, -, hpair⟩ := h
  exact fun hB => absurd (hB m r s E D hE hD a b ha hb hab) (not_le.mpr hpair)

/-- One use bounds the Bloch form: `BlochLaw p` at `p ∈ [0, 1]` forces `2 η² ≤ 1`. -/
theorem twoEtaSq_le_of_blochLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : BlochLaw p) :
    2 * (1 - 4 * p / 3) ^ 2 ≤ 1 := by
  have hK : ∀ c, adjointMap (comp decOne (comp (krausPow (depolarizing p) 1) encOne)) (pauli c) =
      ((depolSiteC (1 - 4 * p / 3) c : ℝ) : ℂ) • pauli c := by
    intro c
    rw [adjointMap_comp, adjointMap_comp, adjointMap_decOne, adjointMap_krausPow_one,
      adjointMap_depolarizing_pauli h0 h1, adjointMap_encOne]
    ext x x'
    simp [submatrix_apply]
  have hB := h 1 1 1 encOne decOne encOne_isTracePreserving decOne_isTracePreserving 1 2
    (by decide) (by decide) (by decide)
  rw [blochDiag_of_pauli hK, blochDiag_of_pauli hK] at hB
  simp only [depolSiteC, if_neg (show (1 : Fin 4) ≠ 0 by decide),
    if_neg (show (2 : Fin 4) ≠ 0 by decide)] at hB
  linarith

/-- The one-use frontier of the Bloch law: a `p ∈ [0, 1]` with the Bloch law lies at or above
`3 (2 - √2)/8`. -/
theorem quarterFrontier_le_of_blochLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : BlochLaw p) :
    3 * (2 - Real.sqrt 2) / 8 ≤ p := by
  have hq := twoEtaSq_le_of_blochLaw h0 h1 h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  by_contra hlt
  have hlt' := not_le.mp hlt
  nlinarith [mul_pos (show (0 : ℝ) < 1 - 4 * p / 3 - Real.sqrt 2 / 2 by linarith)
    (show (0 : ℝ) < 1 - 4 * p / 3 + Real.sqrt 2 / 2 by linarith)]

/-- Satisfiability witness of the predicate `BlochLaw`: at
`p = 1/4` from `codeSchwarzTest_quarter`. -/
theorem blochLaw_quarter : BlochLaw (1 / 4) :=
  blochLaw_of_codeSchwarzTest (by norm_num) (by norm_num) codeSchwarzTest_quarter

/-- Satisfiability witness of the hypotheses of `zeroCapacity_of_blochLaw`,
`twoEtaSq_le_of_blochLaw` and `quarterFrontier_le_of_blochLaw`: all three hold at
`p = 1/4`. -/
theorem zeroCapacity_of_blochLaw_witness : ZeroCapacity (1 / 4) :=
  zeroCapacity_of_blochLaw (by norm_num) (by norm_num) blochLaw_quarter

/-- Satisfiability witness of the hypotheses of `entanglementFidelity_le_of_blochDisk`: the trivial
code at `p = 1/4`. -/
theorem entanglementFidelity_le_of_blochDisk_witness :
    entanglementFidelity (comp decOne (comp (krausPow (depolarizing (1 / 4)) 1) encOne)) ≤
      (2 + 3 * Real.sqrt 2) / 8 :=
  entanglementFidelity_le_of_blochDisk
    (isTracePreserving_code (by norm_num) (by norm_num) encOne_isTracePreserving
      decOne_isTracePreserving)
    (blochLaw_quarter 1 1 1 encOne decOne encOne_isTracePreserving decOne_isTracePreserving)

end DepolarizingThreshold
