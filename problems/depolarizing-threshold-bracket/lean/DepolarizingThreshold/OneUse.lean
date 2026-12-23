import DepolarizingThreshold.TwirlLaw

/-! The one-use frontier of the code test.

The trivial code (one use of `D_p`, encoder `encOne`, decoder `decOne`) has Pauli eigenvalues
`(1, η, η, η)` with `η = 1 - 4p/3`. For `0 < p ≤ 1` and `2 η² > 1` it leaves the disk of the
pair law, so it is a code witness and refutes `CodeSchwarzTest p`
(`not_codeSchwarzTest_of_twoEtaSq`). Read the other way, a `p₀` with `CodeSchwarzTest p₀`
satisfies `2 (1 - 4 p₀/3)² ≤ 1` (`twoEtaSq_le_of_codeSchwarzTest`), that is
`p₀ ≥ 3 (2 - √2)/8 = 0.21967...`
(`quarterFrontier_le_of_codeSchwarzTest`).

Decide sites (each on one fixed certificate): in `codeWitness_of_twoEtaSq` only, the three fields
`a ≠ 0`, `b ≠ 0`, `a ≠ b` of `CodeWitness` at `a = 1`, `b = 2` and the `if_neg` side facts
`(2 : Fin 4) ≠ 0` (twice) and `(1 : Fin 4) ≠ 0` (once), all in `Fin 4`. No `decide` runs over a
family that grows with `m`. -/

set_option autoImplicit false

open Matrix

namespace DepolarizingThreshold

/-- The trivial code is a code witness at every `p ∈ (0, 1]` with `2 (1 - 4p/3)² > 1`. -/
theorem codeWitness_of_twoEtaSq {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1)
    (h : 1 < 2 * (1 - 4 * p / 3) ^ 2) : CodeWitness p := by
  refine ⟨1, 1, 1, encOne, decOne, depolSiteC (1 - 4 * p / 3), 1, 2,
    encOne_isTracePreserving, decOne_isTracePreserving, fun c => ?_, by decide, by decide,
    by decide, ?_, ?_⟩
  · rw [adjointMap_comp, adjointMap_comp, adjointMap_decOne, adjointMap_krausPow_one,
      adjointMap_depolarizing_pauli h0.le h1, adjointMap_encOne]
    ext x x'
    simp [submatrix_apply]
  · simp only [depolSiteC, if_neg (show (2 : Fin 4) ≠ 0 by decide)]
    nlinarith [mul_pos h0 (show (0 : ℝ) < 2 - 4 * p / 3 by linarith)]
  · simp only [depolSiteC, if_neg (show (1 : Fin 4) ≠ 0 by decide),
      if_neg (show (2 : Fin 4) ≠ 0 by decide)]
    linarith

/-- One use refutes the code test below the one-use frontier. -/
theorem not_codeSchwarzTest_of_twoEtaSq {p : ℝ} (h0 : 0 < p) (h1 : p ≤ 1)
    (h : 1 < 2 * (1 - 4 * p / 3) ^ 2) : ¬ CodeSchwarzTest p :=
  not_codeSchwarzTest_of_blochWitness
    (blochWitness_of_codeWitness (codeWitness_of_twoEtaSq h0 h1 h))

/-- The one-use bracket of the code test: the code test at `p ∈ [0, 1]` forces `2 η² ≤ 1`. -/
theorem twoEtaSq_le_of_codeSchwarzTest {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : CodeSchwarzTest p) :
    2 * (1 - 4 * p / 3) ^ 2 ≤ 1 := by
  rcases h0.eq_or_lt with h0' | hp
  · subst h0'
    exact absurd (codeSchwarzTest_mono (p' := 1 / 5) le_rfl (by norm_num) (by norm_num) h)
      (not_codeSchwarzTest_of_blochWitness blochWitness_one_fifth)
  · exact not_lt.mp fun hlt => not_codeSchwarzTest_of_twoEtaSq hp h1 hlt h

/-- The one-use frontier of the code test: a `p ∈ [0, 1]` with the code test lies at or above
`3 (2 - √2)/8`. -/
theorem quarterFrontier_le_of_codeSchwarzTest {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : CodeSchwarzTest p) : 3 * (2 - Real.sqrt 2) / 8 ≤ p := by
  have hq := twoEtaSq_le_of_codeSchwarzTest h0 h1 h
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  by_contra hlt
  have hlt' := not_le.mp hlt
  nlinarith [mul_pos (show (0 : ℝ) < 1 - 4 * p / 3 - Real.sqrt 2 / 2 by linarith)
    (show (0 : ℝ) < 1 - 4 * p / 3 + Real.sqrt 2 / 2 by linarith)]

/-- Satisfiability witness of the hypotheses of `codeWitness_of_twoEtaSq` and
`not_codeSchwarzTest_of_twoEtaSq`: all three hold at `p = 1/5`. -/
theorem codeWitness_of_twoEtaSq_witness : CodeWitness (1 / 5) :=
  codeWitness_of_twoEtaSq (by norm_num) (by norm_num) (by norm_num)

/-- Satisfiability witness of the hypotheses of `twoEtaSq_le_of_codeSchwarzTest` and
`quarterFrontier_le_of_codeSchwarzTest`: all three hold at
`p = 1/4` (`codeSchwarzTest_quarter`). -/
theorem quarterFrontier_le_of_codeSchwarzTest_witness : 3 * (2 - Real.sqrt 2) / 8 ≤ (1 / 4 : ℝ) :=
  quarterFrontier_le_of_codeSchwarzTest (by norm_num) (by norm_num) codeSchwarzTest_quarter

end DepolarizingThreshold
