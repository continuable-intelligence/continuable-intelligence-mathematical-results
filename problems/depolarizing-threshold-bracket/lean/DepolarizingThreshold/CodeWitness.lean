import DepolarizingThreshold.CommutatorLaw

/-! Code witnesses against the parity cone.

The Schwarz test is closed under encoding and decoding (`schwarzTest_comp`), and a qubit map with
Pauli eigenvalues `λ` fails it as soon as two non-identity eigenvalues leave the disk of the pair
law, `λ_b² < 1 < λ_a² + λ_b²` (`not_schwarzTest_of_pauli_pair`). So one code of one qubit over `m`
uses of `D_p` whose effective map is Pauli diagonal and leaves that disk (`CodeWitness p`) refutes
the test of `D_p^{⊗m}` (`not_schwarzTest_of_code`), hence the parity cone at `p`
(`not_hasParityCone_of_codeWitness`); code witnesses arbitrarily close below `1/4` give "no parity
cone at any `p₀ < 1/4`" (`forall_not_hasParityCone_of_codeWitness`).

Decide sites (each on one fixed certificate): in the satisfiability witness `codeWitness_one_fifth`
only, six uses of `decide`, all on fixed facts in `Fin 4`: the three fields `a ≠ 0`, `b ≠ 0`,
`a ≠ b` of `CodeWitness` at `a = 1`, `b = 2` (`(1 : Fin 4) ≠ 0`, `(2 : Fin 4) ≠ 0`,
`(1 : Fin 4) ≠ 2`), and the three `if_neg` side facts `(2 : Fin 4) ≠ 0` (twice) and
`(1 : Fin 4) ≠ 0` (once) that evaluate `depolSiteC` at the eigenvalue entries. No `decide` runs
over a family that grows with `m`. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-- A code witness at noise `p`: a code of one qubit over `m` uses of `D_p` (trace-preserving
encoder `E` and decoder `D`) whose effective map is Pauli diagonal with eigenvalues `λ`, two of
them non-identity with `λ_b² < 1 < λ_a² + λ_b²`. -/
def CodeWitness (p : ℝ) : Prop :=
  ∃ (m r s : ℕ) (E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ)
    (D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ) (lam : Fin 4 → ℝ) (a b : Fin 4),
    IsTracePreserving E ∧ IsTracePreserving D ∧
      (∀ c, adjointMap (comp D (comp (krausPow (depolarizing p) m) E)) (pauli c) =
        (lam c : ℂ) • pauli c) ∧
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ lam b ^ 2 < 1 ∧ 1 < lam a ^ 2 + lam b ^ 2

/-- One code whose effective map leaves the disk of the pair law refutes the test of the tensor
power it uses. -/
theorem not_schwarzTest_of_code {p : ℝ} {m r s : ℕ} {E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ}
    {D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ} (hE : IsTracePreserving E)
    (hD : IsTracePreserving D) (lam : Fin 4 → ℝ)
    (hK : ∀ c, adjointMap (comp D (comp (krausPow (depolarizing p) m) E)) (pauli c) =
      (lam c : ℂ) • pauli c)
    {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hlb : lam b ^ 2 < 1)
    (hpair : 1 < lam a ^ 2 + lam b ^ 2) :
    ¬ SchwarzTest (krausPow (depolarizing p) m) := fun hS =>
  not_schwarzTest_of_pauli_pair lam hK ha hb hab hlb hpair (schwarzTest_comp hD hS hE)

theorem exists_not_schwarzTest_of_codeWitness {p : ℝ} (h : CodeWitness p) :
    ∃ m : ℕ, ¬ SchwarzTest (krausPow (depolarizing p) m) := by
  obtain ⟨m, r, s, E, D, lam, a, b, hE, hD, hK, ha, hb, hab, hlb, hpair⟩ := h
  exact ⟨m, not_schwarzTest_of_code hE hD lam hK ha hb hab hlb hpair⟩

/-- A code witness at `p` refutes the parity cone at `p`. -/
theorem not_hasParityCone_of_codeWitness {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h34 : p ≠ 3 / 4)
    (h : CodeWitness p) : ¬ HasParityCone p := by
  intro hN
  obtain ⟨m, hm⟩ := exists_not_schwarzTest_of_codeWitness h
  exact hm ((hasParityCone_iff_schwarzTest h0 h1 h34).mp hN m)

/-- No parity cone at any `p₀ < 1/4`, in code form: code witnesses arbitrarily close below the
cloner point refute the parity cone on all of `[0, 1/4)`. -/
theorem forall_not_hasParityCone_of_codeWitness
    (h : ∀ δ : ℝ, 0 < δ → ∃ p : ℝ, 1 / 4 - δ < p ∧ p < 1 / 4 ∧ CodeWitness p) :
    ∀ p₀ : ℝ, 0 ≤ p₀ → p₀ < 1 / 4 → ¬ HasParityCone p₀ := by
  refine forall_not_hasParityCone_of_near_quarter fun δ hδ => ?_
  have hm : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  obtain ⟨p, hp1, hp2, hw⟩ := h (min δ (1 / 4)) hm
  have hl := min_le_left δ (1 / 4)
  have hr := min_le_right δ (1 / 4)
  exact ⟨p, by linarith, hp2,
    not_hasParityCone_of_codeWitness (by linarith) (by linarith) (by intro e; linarith) hw⟩

/-! ### Satisfiability witness: the trivial code at `p = 1/5` -/

theorem adjointMap_decOne (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap decOne X =
      X.submatrix (Equiv.funUnique (Fin 1) (Fin 2)) (Equiv.funUnique (Fin 1) (Fin 2)) := by
  ext y y'
  simp only [adjointMap, Finset.univ_unique, Finset.sum_singleton, decOne, mul_apply,
    conjTranspose_apply, of_apply, submatrix_apply, Equiv.funUnique_apply, Fin.sum_univ_two]
  rcases Fin.exists_fin_two.mp ⟨y 0, rfl⟩ with h | h <;>
    rcases Fin.exists_fin_two.mp ⟨y' 0, rfl⟩ with h' | h' <;> simp [h, h']

theorem adjointMap_encOne (Y : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ) :
    adjointMap encOne Y =
      Y.submatrix (Equiv.funUnique (Fin 1) (Fin 2)).symm
        (Equiv.funUnique (Fin 1) (Fin 2)).symm := by
  ext x x'
  simp only [adjointMap, Finset.univ_unique, Finset.sum_singleton, encOne, mul_apply,
    conjTranspose_apply, of_apply, submatrix_apply, sum_qubits_one]
  fin_cases x <;> fin_cases x' <;> simp <;> rfl

/-- Satisfiability witness of the hypotheses of `not_schwarzTest_of_code` and of the predicate
`CodeWitness`: at `p = 1/5` the trivial code has eigenvalues
`(1, 11/15, 11/15, 11/15)` and `2 (11/15)² = 242/225 > 1`. `decide` is used only on the fixed
facts `1 ≠ 0`, `2 ≠ 0`, `1 ≠ 2` in `Fin 4`. -/
theorem codeWitness_one_fifth : CodeWitness (1 / 5) := by
  refine ⟨1, 1, 1, encOne, decOne, depolSiteC (1 - 4 * (1 / 5) / 3), 1, 2,
    encOne_isTracePreserving, decOne_isTracePreserving, fun c => ?_, by decide, by decide,
    by decide, ?_, ?_⟩
  · rw [adjointMap_comp, adjointMap_comp, adjointMap_decOne, adjointMap_krausPow_one,
      adjointMap_depolarizing_pauli (by norm_num) (by norm_num), adjointMap_encOne]
    ext x x'
    simp [submatrix_apply]
  · simp only [depolSiteC, if_neg (show (2 : Fin 4) ≠ 0 by decide)]
    norm_num
  · simp only [depolSiteC, if_neg (show (1 : Fin 4) ≠ 0 by decide),
      if_neg (show (2 : Fin 4) ≠ 0 by decide)]
    norm_num

end DepolarizingThreshold
