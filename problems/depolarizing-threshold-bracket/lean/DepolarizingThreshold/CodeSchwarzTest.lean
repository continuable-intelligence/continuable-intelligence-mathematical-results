import DepolarizingThreshold.CodeWitness

/-! The code form of the Schwarz test.

`CodeSchwarzTest p` asks the symmetrized Schwarz test only of the effective qubit maps of codes
over `m` uses of `D_p`, not of every operator on the `m`-site space. Chain to the question:
* the fidelity bound `zeroCapacity_of_codeSchwarzTest`: `CodeSchwarzTest p → ZeroCapacity p`
  with the constant `(2 + √2)/4`; one instance of the test, at `L = |0⟩⟨1|`
  (`L Lᴴ + Lᴴ L = 1`), bounds the off-diagonal part of `F_e = (1/4) ∑_k ‖tr K_k‖²`
  (`fidelity_le_of_schwarzTest_E01`), trace preservation the diagonal part;
* the cone step `codeSchwarzTest_of_hasParityCone`: the parity cone gives `CodeSchwarzTest`
  (`hasParityCone_iff_schwarzTest`, `schwarzTest_comp`);
* the consumer `not_statement_of_codeSchwarzTest`: `CodeSchwarzTest p₀` at one
  `p₀ ∈ [0, 1/4)` refutes `Statement`;
* the monotonicity `codeSchwarzTest_mono`: `CodeSchwarzTest` is an up-set in `p` on `[0, 3/4]`;
  `D_{p'} = D_p ∘ D_q` with `η_{p'} = η_p η_q`, and `D_q^{⊗m}` is absorbed into the encoder (its
  Kraus index reindexed by `Fintype.equivFin`).
Satisfiability witness of the predicate: `codeSchwarzTest_quarter` (every tensor power of `D_{1/4}`
passes the test, `schwarzTest_of_quarter_le`). -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-- The code form of the Schwarz test at noise `p`: the effective qubit map of every code of one
qubit over `m` uses of `D_p` (trace-preserving encoder `E` and decoder `D`) passes the
symmetrized Schwarz test. -/
def CodeSchwarzTest (p : ℝ) : Prop :=
  ∀ (m r s : ℕ) (E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ)
    (D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ),
    IsTracePreserving E → IsTracePreserving D →
      SchwarzTest (comp D (comp (krausPow (depolarizing p) m) E))

/-! ### The code test bounds the entanglement fidelity -/

/-- The trace of one Kraus operator in squares: `‖tr K‖² = |K₀₀|² + |K₁₁|² + 2 Re (conj K₀₀ K₁₁)`,
the last term written as the coherence `⟨0|K|0⟩* ⟨1|K|1⟩` of `re_kraus_le`. -/
theorem norm_trace_sq_eq (K : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖K.trace‖ ^ 2 = Complex.normSq (K 0 0) + Complex.normSq (K 1 1) +
      2 * (1 * (star (star ![1, 0] ⬝ᵥ (K *ᵥ ![1, 0])) * (star ![0, 1] ⬝ᵥ (K *ᵥ ![0, 1])))).re := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, trace, diag]
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

/-- One qubit: a trace-preserving qubit channel that passes the test at
the single operator `L = |0⟩⟨1|` has entanglement fidelity at most `(2 + √2)/4`. -/
theorem fidelity_le_of_schwarzTest_E01 {κ : Type*} [Fintype κ]
    {K : κ → Matrix (Fin 2) (Fin 2) ℂ} (hK : IsTracePreserving K) (hT : SchwarzTest K) :
    entanglementFidelity K ≤ (2 + Real.sqrt 2) / 4 := by
  have h := re_kraus_le hK hT ![1, 0] ![0, 1] 1 1 (by
    ext i j
    simp only [Matrix.add_apply, mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp)
    (by simp [dotProduct, Fin.sum_univ_two]) (by simp [dotProduct, Fin.sum_univ_two])
  have htp := sum_normSq_of_tp hK
  have hle : ∑ k, (Complex.normSq (K k 0 0) + Complex.normSq (K k 1 1)) ≤
      ∑ k, (Complex.normSq (K k 0 0) + Complex.normSq (K k 0 1) + Complex.normSq (K k 1 0) +
        Complex.normSq (K k 1 1)) :=
    Finset.sum_le_sum fun k _ => by
      nlinarith [Complex.normSq_nonneg (K k 0 1), Complex.normSq_nonneg (K k 1 0)]
  rw [htp] at hle
  rw [entanglementFidelity_eq]
  simp only [norm_trace_sq_eq, Finset.sum_add_distrib, ← Finset.mul_sum] at hle ⊢
  linarith

/-- The constant `(2 + √2)/4` is below `1`. -/
theorem const_E01_lt_one : (2 + Real.sqrt 2) / 4 < 1 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

/-- The code test at `p ∈ [0, 1]` gives zero capacity, with the constant `(2 + √2)/4`. -/
theorem zeroCapacity_of_codeSchwarzTest {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : CodeSchwarzTest p) :
    ZeroCapacity p :=
  ⟨(2 + Real.sqrt 2) / 4, const_E01_lt_one, fun m r s E D hE hD =>
    fidelity_le_of_schwarzTest_E01
      (isTracePreserving_comp hD (isTracePreserving_comp
        (isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m) hE))
      (h m r s E D hE hD)⟩

/-! ### Witness, the parity cone and the consumer -/

/-- The test on every tensor power of `D_p` gives the code test (`schwarzTest_comp`). -/
theorem codeSchwarzTest_of_schwarzTest {p : ℝ}
    (hT : ∀ m : ℕ, SchwarzTest (krausPow (depolarizing p) m)) : CodeSchwarzTest p :=
  fun m _ _ _ _ hE hD => schwarzTest_comp hD (hT m) hE

/-- Satisfiability witness of the predicate `CodeSchwarzTest`: at
`p = 1/4` every tensor power of `D_{1/4}` passes the test (the cloner extension). -/
theorem codeSchwarzTest_quarter : CodeSchwarzTest (1 / 4) :=
  codeSchwarzTest_of_schwarzTest fun m => schwarzTest_of_quarter_le (by norm_num) (by norm_num) m

/-- Satisfiability witness of the hypotheses of `zeroCapacity_of_codeSchwarzTest`: all three hold at
`p = 1/4`. -/
theorem zeroCapacity_of_codeSchwarzTest_witness : ZeroCapacity (1 / 4) :=
  zeroCapacity_of_codeSchwarzTest (by norm_num) (by norm_num) codeSchwarzTest_quarter

/-- The parity cone at `p` gives the code test at `p`. -/
theorem codeSchwarzTest_of_hasParityCone {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h34 : p ≠ 3 / 4)
    (hN : HasParityCone p) : CodeSchwarzTest p :=
  codeSchwarzTest_of_schwarzTest ((hasParityCone_iff_schwarzTest h0 h1 h34).mp hN)

/-- Satisfiability witness of the hypotheses of `codeSchwarzTest_of_hasParityCone`: all four hold at
`p = 1/4` (`hasParityCone_quarter`). -/
theorem codeSchwarzTest_of_hasParityCone_witness : CodeSchwarzTest (1 / 4) :=
  codeSchwarzTest_of_hasParityCone (by norm_num) (by norm_num) (by norm_num) hasParityCone_quarter

/-- The code test at one `p₀ ∈ [0, 1/4)` refutes `Statement`. The joint hypothesis
`CodeSchwarzTest p₀ ∧ 0 ≤ p₀ < 1/4` is the subject of the implication, not a premise; its
predicate is witnessed at `1/4` by `codeSchwarzTest_quarter`. -/
theorem not_statement_of_codeSchwarzTest {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ < 1 / 4)
    (h : CodeSchwarzTest p₀) : ¬ Statement :=
  not_statement_of_zeroCapacity h0 h1 (zeroCapacity_of_codeSchwarzTest h0 (by linarith) h)

/-! ### The code test is an up-set in the noise -/

section Reindex

variable {κ ι α β : Type*} [Fintype κ] [Fintype ι] [Fintype β]

/-- The Heisenberg-picture map does not see a relabelling of the Kraus index. -/
theorem adjointMap_reindex (e : ι ≃ κ) (K : κ → Matrix β α ℂ) (X : Matrix β β ℂ) :
    adjointMap (K ∘ e) X = adjointMap K X := by
  simp only [adjointMap, Function.comp_apply]
  exact Equiv.sum_comp e (fun k => (K k)ᴴ * X * K k)

/-- Trace preservation does not see a relabelling of the Kraus index. -/
theorem isTracePreserving_reindex [DecidableEq α] (e : ι ≃ κ) (K : κ → Matrix β α ℂ) :
    IsTracePreserving (K ∘ e) ↔ IsTracePreserving K := by
  change (∑ i, (K (e i))ᴴ * K (e i) = 1) ↔ ∑ k, (K k)ᴴ * K k = 1
  rw [Equiv.sum_comp e (fun k => (K k)ᴴ * K k)]

end Reindex

/-- `CodeSchwarzTest` is an up-set in `p` on `[0, 3/4]`. For `p < p'`, `D_{p'} = D_p ∘ D_q` with
`η_{p'} = η_p η_q`; the encoder `D_q^{⊗m} ∘ E` of the code at `p` is again a channel, its Kraus
index relabelled by `Fintype.equivFin`. -/
theorem codeSchwarzTest_mono {p p' : ℝ} (h0 : 0 ≤ p) (hpp' : p ≤ p') (hp' : p' ≤ 3 / 4)
    (h : CodeSchwarzTest p) : CodeSchwarzTest p' := by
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
    have hrel : 1 - 4 * p' / 3 = (1 - 4 * q / 3) * (1 - 4 * p / 3) := by
      have hc : (1 - 4 * p / 3) * ((1 - 4 * p' / 3) / (1 - 4 * p / 3)) = 1 - 4 * p' / 3 :=
        mul_div_cancel₀ _ hη.ne'
      rw [hq]
      linear_combination -hc
    intro m r s E D hE hD
    let e := Fintype.equivFin ((Fin m → Fin 4) × Fin r)
    have hE' : IsTracePreserving (comp (krausPow (depolarizing q) m) E ∘ e.symm) :=
      (isTracePreserving_reindex e.symm _).mpr (isTracePreserving_comp
        (isTracePreserving_krausPow (depolarizing_isTracePreserving hq0 hq1) m) hE)
    have hT := h m (Fintype.card ((Fin m → Fin 4) × Fin r)) s
      (comp (krausPow (depolarizing q) m) E ∘ e.symm) D hE' hD
    have hsite : ∀ Y, adjointMap (krausPow (depolarizing p') m) Y =
        adjointMap (krausPow (depolarizing q) m) (adjointMap (krausPow (depolarizing p) m) Y) :=
      fun Y => by
        rw [← adjointMap_krausPow_comp]
        exact adjointMap_krausPow_congr (fun Z => (adjointMap_depolarizing_comp hq0 hq1 h0
          (by linarith) (by linarith) (by linarith) hrel Z).symm) m Y
    have key : ∀ X, adjointMap (comp D (comp (krausPow (depolarizing p') m) E)) X =
        adjointMap (comp D (comp (krausPow (depolarizing p) m)
          (comp (krausPow (depolarizing q) m) E ∘ e.symm))) X := fun X => by
      rw [adjointMap_comp, adjointMap_comp, hsite,
        ← adjointMap_comp (krausPow (depolarizing q) m) E, ← adjointMap_reindex e.symm,
        adjointMap_comp, adjointMap_comp]
    exact (schwarzTest_congr key).mpr hT

/-- Satisfiability witness of the hypotheses of `codeSchwarzTest_mono`: all four
hold at `p = 1/4`, `p' = 1/2`. -/
theorem codeSchwarzTest_mono_witness : CodeSchwarzTest (1 / 2) :=
  codeSchwarzTest_mono (p := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    codeSchwarzTest_quarter

/-- The code test read through its monotonicity: the code test at one `p₀ ∈ [0, 1/4)` gives it on
the whole interval `[p₀, 3/4]`. -/
theorem codeSchwarzTest_of_le {p₀ p : ℝ} (h0 : 0 ≤ p₀) (h : CodeSchwarzTest p₀) (hp : p₀ ≤ p)
    (hp' : p ≤ 3 / 4) : CodeSchwarzTest p :=
  codeSchwarzTest_mono h0 hp hp' h

end DepolarizingThreshold
