import DepolarizingThreshold.BlochLaw

/-! The decoder law and the dual Bloch law.

The Heisenberg map of a trace-preserving decoder sends every Pauli matrix to a Hermitian
contraction: `1 ∓ D†(σ_a) = D†(1 ∓ σ_a)` and `1 ∓ σ_a = (1/2)(1 ∓ σ_a)ᴴ(1 ∓ σ_a)`
(`decoder_contraction`). So the Bloch diagonal of `D ∘ D_p^{⊗m} ∘ E` is the pairing
`(1/2) Re tr(σ_a Φ†(M_a))` of the code `Φ = D_p^{⊗m} ∘ E` with one contraction `M_a = D†(σ_a)`.
The predicate `DualBlochLaw p` asks the pair disk of these pairings for all contractions `M_a`,
`M_b` independently; by trace-norm duality it is the form `T_a² + T_b² ≤ 1`,
`T_a = ½‖Φ(σ_a)‖₁`. It gives the Bloch law (`blochLaw_of_dualBlochLaw`), hence one
`p₀ ∈ [0, 1/4)` with `DualBlochLaw p₀` refutes `Statement` (`not_statement_of_dualBlochLaw`; the
hypothesis is the subject of the implication, not a premise). Satisfiability witness:
`dualBlochLaw_threeQuarter` (`D_{3/4}` is completely depolarizing).

Decide sites: none. `fin_cases` sites: one, in `trace_pauli_eq_zero`, on the fixed index
`a : Fin 4` (four cases). No `decide` or `fin_cases` runs over a family that grows with `m`. -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-- `1 - σ_a` is positive semidefinite. -/
theorem posSemidef_one_sub_pauli (a : Fin 4) : (1 - pauli a).PosSemidef := by
  have e : (1 - pauli a) = (1 / 2 : ℂ) • ((1 - pauli a)ᴴ * (1 - pauli a)) := by
    rw [conjTranspose_sub, conjTranspose_one, pauli_conjTranspose]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, pauli_mul_self]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact (posSemidef_conjTranspose_mul_self _).smul (by rw [Complex.nonneg_iff]; norm_num)

/-- `1 + σ_a` is positive semidefinite. -/
theorem posSemidef_one_add_pauli (a : Fin 4) : (1 + pauli a).PosSemidef := by
  have e : (1 + pauli a) = (1 / 2 : ℂ) • ((1 + pauli a)ᴴ * (1 + pauli a)) := by
    rw [conjTranspose_add, conjTranspose_one, pauli_conjTranspose]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, pauli_mul_self]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [e]
  exact (posSemidef_conjTranspose_mul_self _).smul (by rw [Complex.nonneg_iff]; norm_num)

/-- Decoder contraction: the Heisenberg image of a Pauli matrix under a trace-preserving map
satisfies `-1 ≤ D†(σ_a) ≤ 1`. -/
theorem decoder_contraction {κ α : Type*} [Fintype κ] [Finite α] [DecidableEq α]
    {D : κ → Matrix (Fin 2) α ℂ} (hD : IsTracePreserving D) (a : Fin 4) :
    (1 - adjointMap D (pauli a)).PosSemidef ∧ (1 + adjointMap D (pauli a)).PosSemidef := by
  constructor
  · rw [← adjointMap_one hD, ← adjointMap_sub]
    exact posSemidef_adjointMap D (posSemidef_one_sub_pauli a)
  · rw [← adjointMap_one hD, ← adjointMap_add]
    exact posSemidef_adjointMap D (posSemidef_one_add_pauli a)

/-- The dual Bloch law at noise `p`: for every code `E` over `m` uses of `D_p` and every
pair of Hermitian contractions `M_a`, `M_b`, the pairings `(1/2) Re tr(σ_a Φ†(M_a))` and
`(1/2) Re tr(σ_b Φ†(M_b))`, `Φ = D_p^{⊗m} ∘ E`, lie in the disk of the pair law. -/
def DualBlochLaw (p : ℝ) : Prop :=
  ∀ (m r : ℕ) (E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ), IsTracePreserving E →
    ∀ Ma Mb : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
      (1 - Ma).PosSemidef → (1 + Ma).PosSemidef → (1 - Mb).PosSemidef → (1 + Mb).PosSemidef →
      ∀ a b : Fin 4, a ≠ 0 → b ≠ 0 → a ≠ b →
        ((1 / 2 : ℝ) *
            ((pauli a * adjointMap (comp (krausPow (depolarizing p) m) E) Ma).trace).re) ^ 2 +
          ((1 / 2 : ℝ) *
            ((pauli b * adjointMap (comp (krausPow (depolarizing p) m) E) Mb).trace).re) ^ 2 ≤ 1

/-- The dual Bloch law gives the Bloch law: every decoder is one pair of contractions. -/
theorem blochLaw_of_dualBlochLaw {p : ℝ} (h : DualBlochLaw p) : BlochLaw p := by
  intro m r s E D hE hD a b ha hb hab
  obtain ⟨ha1, ha2⟩ := decoder_contraction hD a
  obtain ⟨hb1, hb2⟩ := decoder_contraction hD b
  have := h m r E hE _ _ ha1 ha2 hb1 hb2 a b ha hb hab
  simpa only [blochDiag, adjointMap_comp] using this

/-- Consumer: `DualBlochLaw` at one `p₀ ∈ [0, 1/4)` refutes `Statement`. The joint hypothesis is
the subject of the implication, not a premise. -/
theorem not_statement_of_dualBlochLaw {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ < 1 / 4)
    (h : DualBlochLaw p₀) : ¬ Statement :=
  not_statement_of_blochLaw h0 h1 (blochLaw_of_dualBlochLaw h)

/-- One use bounds the dual Bloch law: a `p ∈ [0, 1]` with `DualBlochLaw p` lies at or above
`3 (2 - √2)/8`. -/
theorem quarterFrontier_le_of_dualBlochLaw {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : DualBlochLaw p) :
    3 * (2 - Real.sqrt 2) / 8 ≤ p :=
  quarterFrontier_le_of_blochLaw h0 h1 (blochLaw_of_dualBlochLaw h)

/-- A non-identity Pauli matrix is traceless. -/
theorem trace_pauli_eq_zero {a : Fin 4} (ha : a ≠ 0) : (pauli a).trace = 0 := by
  fin_cases a <;> simp_all [pauli, Matrix.trace, Fin.sum_univ_two]

/-- The identity string is the identity. -/
theorem pauliStr_zero {m : ℕ} : pauliStr (fun _ : Fin m => (0 : Fin 4)) = 1 := by
  ext y x
  simp only [pauliStr, tensorStr, of_apply, pauli_zero, Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · rw [if_neg h]
    have : ∃ i, y i ≠ x i := by
      by_contra hc
      exact h (funext fun i => not_not.mp (not_exists.mp hc i))
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- `D_{3/4}` is completely depolarizing: `Φ_{3/4}^{⊗m}(M) = l_0(M) 1`. -/
theorem adjointMap_krausPow_depol_threeQuarter {m : ℕ}
    (M : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    adjointMap (krausPow (depolarizing (3 / 4)) m) M =
      pauliCoord M (fun _ => 0) • (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) := by
  conv_lhs => rw [pauli_expand M]
  rw [adjointMap_sum]
  simp_rw [adjointMap_smul, adjointMap_depol_pauliStr (p := 3 / 4) (by norm_num) (by norm_num)]
  have h0 : (1 : ℝ) - 4 * (3 / 4) / 3 = 0 := by norm_num
  rw [h0, Finset.sum_eq_single (fun _ => (0 : Fin 4))]
  · simp [depolSiteC, pauliStr_zero]
  · intro P _ hP
    have : ∃ i, P i ≠ 0 := by
      by_contra hc
      exact hP (funext fun i => not_not.mp (not_exists.mp hc i))
    obtain ⟨i, hi⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [depolSiteC, hi])]
    simp
  · simp

/-- Satisfiability witness of the predicate `DualBlochLaw`: at
`p = 3/4` both pairings vanish. -/
theorem dualBlochLaw_threeQuarter : DualBlochLaw (3 / 4) := by
  intro m r E hE Ma Mb _ _ _ _ a b ha hb _
  have hz : ∀ (c : Fin 4), c ≠ 0 → ∀ M : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ,
      (pauli c * adjointMap (comp (krausPow (depolarizing (3 / 4)) m) E) M).trace = 0 := by
    intro c hc M
    rw [adjointMap_comp, adjointMap_krausPow_depol_threeQuarter, adjointMap_smul,
      adjointMap_one hE, Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_pauli_eq_zero hc,
      smul_zero]
  rw [hz a ha, hz b hb]
  norm_num

end DepolarizingThreshold
