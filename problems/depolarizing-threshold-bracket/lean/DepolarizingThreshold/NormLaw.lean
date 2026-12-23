import DepolarizingThreshold.FidelityWitness

/-! The operator-norm form of the kappa law.

`NormLaw p` says that for every `m`, every pair of Hermitian contractions `A, B` and
every `c² + s² ≤ 1` the block operator `[[1, T], [Tᴴ, 1]]` is positive, where
`T = c D_p^{⊗m}†(A) + i s D_p^{⊗m}†(B)`; that is `‖T‖ ≤ 1`, so the law reads
`‖D_p^{⊗m}(L)‖ ≤ (‖Re L‖² + ‖Im L‖²)^{1/2}` for every operator `L`.

Mechanism. The block operator equals `1 - ((-c) X ⊗ A' + s Y ⊗ B')` (`blockOp_one_eq`),
the kappa operator of the pair `(X, Y)`; the fixed Clifford unitary `U` of `exists_clifford` at
the pair `(1, 2)` has `U X Uᴴ = Z` and `U Y Uᴴ = -X`, so conjugation gives the pair `(Z, X)`
and `kappaLaw_of_core` gives the kappa law (`kappaLaw_of_normLaw`); the converse is the
instance `a = 1, b = 2` (`normLaw_of_kappaLaw`). Consumer:
`not_statement_of_normLaw`. Satisfiability witness: `normLaw_threeQuarter`.

The hypothesis `NormLaw p₀` is the subject of the implication, not a premise.

Decide sites: none. `fin_cases` sites: in `blockOp_one_eq`, `fin_cases i <;> fin_cases j`
on the 4 blocks of one fixed `2 × 2` block identity; in `pauli_transpose`,
`fin_cases i <;> fin_cases j` on the 4 entries of the two fixed `2 × 2` identities.
`omega` sites: none. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-- The operator-norm form of the kappa law: `‖c D†(A) + i s D†(B)‖ ≤ 1` for Hermitian
contractions `A, B` and `c² + s² ≤ 1`, written as positivity of `[[1, T], [Tᴴ, 1]]`. -/
def NormLaw (p : ℝ) : Prop :=
  ∀ (m : ℕ) (A B : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ),
    (1 - A).PosSemidef → (1 + A).PosSemidef → (1 - B).PosSemidef → (1 + B).PosSemidef →
    ∀ c s : ℝ, c ^ 2 + s ^ 2 ≤ 1 →
      (blockOp 1 ((c : ℂ) • adjointMap (krausPow (depolarizing p) m) A +
        ((s : ℂ) * Complex.I) • adjointMap (krausPow (depolarizing p) m) B) 1).PosSemidef

/-- `(-P) ⊗ B = -(P ⊗ B)`. -/
theorem neg_kronecker {ι : Type*} (P : Matrix (Fin 2) (Fin 2) ℂ) (B : Matrix ι ι ℂ) :
    (-P) ⊗ₖ B = -(P ⊗ₖ B) := by
  ext ⟨i, x⟩ ⟨j, y⟩
  simp [kroneckerMap_apply]

/-- `Xᵀ = X` and `Yᵀ = -Y`. -/
theorem pauli_transpose : (pauli 1)ᵀ = pauli 1 ∧ (pauli 2)ᵀ = -pauli 2 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli]

/-- `[[1, cA + isB], [(cA + isB)ᴴ, 1]] = 1 - ((-c) X ⊗ A + s Y ⊗ B)` for Hermitian `A, B`. -/
theorem blockOp_one_eq {ι : Type*} [DecidableEq ι] {A B : Matrix ι ι ℂ} (hA : Aᴴ = A)
    (hB : Bᴴ = B) (c s : ℝ) :
    blockOp 1 ((c : ℂ) • A + ((s : ℂ) * Complex.I) • B) 1 =
      1 - (((-c : ℝ) : ℂ) • (pauli 1 ⊗ₖ A) + (s : ℂ) • (pauli 2 ⊗ₖ B)) := by
  have hA' : ∀ x y, star (A y x) = A x y := fun x y => by
    simpa [conjTranspose_apply] using congrFun (congrFun hA x) y
  have hB' : ∀ x y, star (B y x) = B x y := fun x y => by
    simpa [conjTranspose_apply] using congrFun (congrFun hB x) y
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    simp [blockOp, pauli, kroneckerMap_apply, Matrix.one_apply, conjTranspose_apply, hA', hB'] <;>
    ring

/-- The kappa law gives the norm law (the instance `(a, b) = (1, 2)`). -/
theorem normLaw_of_kappaLaw {p : ℝ} (h : KappaLaw p) : NormLaw p := by
  intro m A B ha1 ha2 hb1 hb2 c s hcs
  have hA : (adjointMap (krausPow (depolarizing p) m) A)ᴴ =
      adjointMap (krausPow (depolarizing p) m) A := by
    rw [← adjointMap_conjTranspose, conjTranspose_eq_of_one_sub ha1]
  have hB : (adjointMap (krausPow (depolarizing p) m) B)ᴴ =
      adjointMap (krausPow (depolarizing p) m) B := by
    rw [← adjointMap_conjTranspose, conjTranspose_eq_of_one_sub hb1]
  have hk := h m A B ha1 ha2 hb1 hb2 1 2 (by simp) (by simp) (by simp) (-c) (-s)
    (by nlinarith)
  rw [blockOp_one_eq hA hB]
  rw [pauli_transpose.1, pauli_transpose.2] at hk
  convert hk using 3
  rw [neg_kronecker]
  push_cast
  simp only [neg_neg, neg_smul, smul_neg]

/-- The norm law gives the kappa law: conjugation by the fixed Clifford unitary of the pair
`(1, 2)` turns the pair `(X, Y)` into the pair `(Z, X)`. -/
theorem kappaLaw_of_normLaw {p : ℝ} (h : NormLaw p) : KappaLaw p := by
  obtain ⟨U, hU, hZ, hX⟩ := exists_clifford (a := 1) (b := 2) (by simp) (by simp) (by simp)
  rw [pauli_transpose.1] at hZ
  rw [pauli_transpose.2] at hX
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hZ' : U * pauli 1 * Uᴴ = pauli 3 := by
    rw [← hZ]; simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hX' : U * pauli 2 * Uᴴ = -pauli 1 := by
    have : U * (-pauli 2) * Uᴴ = pauli 1 := by
      rw [← hX]; simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
      rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    rw [Matrix.mul_neg, Matrix.neg_mul] at this
    rw [← this, neg_neg]
  refine kappaLaw_of_core fun m Ma Mb ha1 ha2 hb1 hb2 c s hcs => ?_
  have hA : (adjointMap (krausPow (depolarizing p) m) Ma)ᴴ =
      adjointMap (krausPow (depolarizing p) m) Ma := by
    rw [← adjointMap_conjTranspose, conjTranspose_eq_of_one_sub ha1]
  have hB : (adjointMap (krausPow (depolarizing p) m) Mb)ᴴ =
      adjointMap (krausPow (depolarizing p) m) Mb := by
    rw [← adjointMap_conjTranspose, conjTranspose_eq_of_one_sub hb1]
  have hn := h m Ma Mb ha1 ha2 hb1 hb2 (-c) (-s) (by nlinarith)
  rw [blockOp_one_eq hA hB] at hn
  have hP := hn.conjTranspose_mul_mul_same
    (Uᴴ ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ))
  convert hP using 1
  simp only [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, ← mul_kronecker_mul, Matrix.one_mul, hUU,
    one_kronecker_one, hZ', hX']
  rw [neg_kronecker]
  push_cast
  simp only [neg_neg, neg_smul, smul_neg]

/-- Consumer: the norm law at one `p₀ ∈ [0, 1/4)` refutes `Statement`. -/
theorem not_statement_of_normLaw {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ < 1 / 4)
    (h : NormLaw p₀) : ¬ Statement :=
  not_statement_of_kappaLaw h0 h1 (kappaLaw_of_normLaw h)

/-- Satisfiability witness of the hypothesis of `kappaLaw_of_normLaw`: the norm law holds at
`p = 3/4`. -/
theorem normLaw_threeQuarter : NormLaw (3 / 4) :=
  normLaw_of_kappaLaw kappaLaw_threeQuarter

end DepolarizingThreshold
