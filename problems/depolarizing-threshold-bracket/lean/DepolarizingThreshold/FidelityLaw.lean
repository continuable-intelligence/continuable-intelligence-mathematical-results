import DepolarizingThreshold.PositiveSimulator

/-! The fidelity form of the kappa law: the fidelity bound
`‖D(αβᴴ + βαᴴ)‖₁ ≤ 2 F(D(ααᴴ), D(ββᴴ))` for every `m` gives `KappaLaw`
(`kappaLaw_of_fidelityBound`).

Lean form. The trace norm of a Hermitian `Γ` enters through its dual, `Re tr(M Γ)` for Hermitian
`-1 ≤ M ≤ 1`; the root fidelity through Watrous's semidefinite form, `F(ρ, σ) ≥ t` iff some `X`
has `[[ρ, X], [Xᴴ, σ]] ⪰ 0` and `Re tr X ≥ t` (`FidelityGE`). No spectral object is used.

Mechanism. For a Hermitian contraction `M` and `c² + t² ≤ 1` the operator
`1 - (c Z ⊗ M + t X ⊗ 1)` equals `(1 - (c Z + t X)) ⊗ P₊ + (1 - (-c Z + t X)) ⊗ P₋`,
`P_± = (1 ± M)/2`, so it is positive (`posSemidef_one_sub_blockContraction`); its trace against a
positive block operator gives `c tr(M(ρ - σ)) + 2 t Re tr X ≤ tr ρ + tr σ` (`fidelity_disk`).
The quadratic form of the kappa operator of the pair `(Z, X)` at `v = (α, β)` is
`tr ρ + tr σ - c tr(M_a(ρ - σ)) - s tr(M_b Γ)` (`kappaForm_eq`), and the other five pairs are
conjugates of it by fixed Clifford unitaries with entries in `ℚ(i)` (`exists_clifford`).

The hypothesis `∀ m, FidelityBound p m` is the subject of the implication, not a premise.

Decide sites: none. `fin_cases` sites: in `exists_clifford`, `fin_cases a <;> fin_cases b`
(16 cases of the fixed pair index, 10 closed by the hypotheses) and, for each of the six fixed
`2 × 2` unitaries, `fin_cases i <;> fin_cases j` on the 4 entries of each of its three identities
(72 entries). `omega` sites: none. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Blocks

variable {ι : Type*}

/-- The block operator `[[ρ, X], [Xᴴ, σ]]` on `ℂ² ⊗ ℂ^ι` (block index first). -/
def blockOp (ρ X σ : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.of fun i j => (![![ρ, X], ![Xᴴ, σ]] i.1 j.1) i.2 j.2

/-- `F(ρ, σ) ≥ t` in Watrous's semidefinite form. -/
def FidelityGE [Fintype ι] (ρ σ : Matrix ι ι ℂ) (t : ℝ) : Prop :=
  ∃ X : Matrix ι ι ℂ, (blockOp ρ X σ).PosSemidef ∧ t ≤ X.trace.re

/-- The `(i, j)` block of an operator on `ℂ² ⊗ ℂ^ι`. -/
def subBlock (Y : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) (i j : Fin 2) : Matrix ι ι ℂ :=
  Matrix.of fun x y => Y (i, x) (j, y)

theorem trace_kronecker_mul_subBlock [Fintype ι] (Q : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix ι ι ℂ)
    (Y : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    ((Q ⊗ₖ M) * Y).trace = ∑ i, ∑ j, Q i j * (M * subBlock Y j i).trace := by
  simp only [trace, diag, mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, subBlock, of_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  ring

theorem trace_eq_subBlock [Fintype ι] (Y : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) :
    Y.trace = (subBlock Y 0 0).trace + (subBlock Y 1 1).trace := by
  simp [trace, Fintype.sum_prod_type, Fin.sum_univ_two, subBlock]

/-- `1 - (c Z ⊗ M + t X ⊗ 1) ⪰ 0` for a Hermitian contraction `M` and `c² + t² ≤ 1`. -/
theorem posSemidef_one_sub_blockContraction [Finite ι] [DecidableEq ι] {M : Matrix ι ι ℂ}
    (h1 : (1 - M).PosSemidef) (h2 : (1 + M).PosSemidef) {c t : ℝ} (hct : c ^ 2 + t ^ 2 ≤ 1) :
    (1 - ((c : ℂ) • (pauli 3 ⊗ₖ M) +
      (t : ℂ) • (pauli 1 ⊗ₖ (1 : Matrix ι ι ℂ)))).PosSemidef := by
  have := Fintype.ofFinite ι
  have h31 : pauli 3 * pauli 1 + pauli 1 * pauli 3 = 0 := by
    rw [pauli_anticomm (a := 3) (b := 1) (by simp) (by simp) (by simp), add_neg_cancel]
  have hp := posSemidef_one_sub_pair (pauli_conjTranspose 3) (pauli_conjTranspose 1)
    (pauli_mul_self 3) (pauli_mul_self 1) h31 hct
  have hm := posSemidef_one_sub_pair (x := -c) (y := t) (pauli_conjTranspose 3)
    (pauli_conjTranspose 1)
    (pauli_mul_self 3) (pauli_mul_self 1) h31 (by nlinarith)
  have e : (1 : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ) -
      ((c : ℂ) • (pauli 3 ⊗ₖ M) + (t : ℂ) • (pauli 1 ⊗ₖ (1 : Matrix ι ι ℂ))) =
      (1 - ((c : ℂ) • pauli 3 + (t : ℂ) • pauli 1)) ⊗ₖ (((1 / 2 : ℝ) : ℂ) • (1 + M)) +
      (1 - (((-c : ℝ) : ℂ) • pauli 3 + (t : ℂ) • pauli 1)) ⊗ₖ
        (((1 / 2 : ℝ) : ℂ) • (1 - M)) := by
    rw [← one_kronecker_one]
    ext ⟨i, x⟩ ⟨j, y⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply,
      smul_eq_mul]
    push_cast
    ring
  have hh : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
  rw [e]
  exact (hp.kronecker (h2.smul hh)).add (hm.kronecker (h1.smul hh))

theorem trace_blockOp [Fintype ι] (ρ X σ : Matrix ι ι ℂ) :
    (blockOp ρ X σ).trace = ρ.trace + σ.trace := by
  simp [trace, blockOp, Fintype.sum_prod_type, Fin.sum_univ_two]

theorem subBlock_blockOp (ρ X σ : Matrix ι ι ℂ) :
    subBlock (blockOp ρ X σ) 0 0 = ρ ∧ subBlock (blockOp ρ X σ) 0 1 = X ∧
      subBlock (blockOp ρ X σ) 1 0 = Xᴴ ∧ subBlock (blockOp ρ X σ) 1 1 = σ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext x y <;> simp [subBlock, blockOp]

/-- The fidelity disk: a positive block operator `[[ρ, X], [Xᴴ, σ]]` and a Hermitian contraction
`M` give `c tr(M(ρ - σ)) + 2 t Re tr X ≤ tr ρ + tr σ` for `c² + t² ≤ 1`. -/
theorem fidelity_disk [Fintype ι] [DecidableEq ι] {ρ X σ M : Matrix ι ι ℂ}
    (hB : (blockOp ρ X σ).PosSemidef) (h1 : (1 - M).PosSemidef) (h2 : (1 + M).PosSemidef)
    {c t : ℝ} (hct : c ^ 2 + t ^ 2 ≤ 1) :
    c * ((M * ρ).trace - (M * σ).trace).re + 2 * t * X.trace.re ≤ (ρ.trace + σ.trace).re := by
  have h := trace_mul_nonneg_of_posSemidef (posSemidef_one_sub_blockContraction h1 h2 hct) hB
  obtain ⟨b00, b01, b10, b11⟩ := subBlock_blockOp ρ X σ
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    trace_sub, trace_add, trace_smul, trace_smul, trace_kronecker_mul_subBlock,
    trace_kronecker_mul_subBlock, trace_blockOp] at h
  simp only [Fin.sum_univ_two, b00, b01, b10, b11, pauli] at h
  have hre := (Complex.nonneg_iff.mp h).1
  have hXH : (Xᴴ).trace.re = X.trace.re := by rw [trace_conjTranspose]; simp
  simp at hre
  rw [Complex.add_re, Complex.sub_re]
  nlinarith [hXH]

end Blocks


section Core

theorem trace_adjointMap_mul {κ α β : Type*} [Fintype κ] [Fintype α] [Fintype β]
    (K : κ → Matrix β α ℂ) (M : Matrix β β ℂ) (Y : Matrix α α ℂ) :
    (adjointMap K M * Y).trace = (M * krausMap K Y).trace := by
  simp only [adjointMap, krausMap, Finset.sum_mul, Finset.mul_sum, trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (K k)ᴴ]
  simp only [Matrix.mul_assoc]

theorem krausMap_add {κ α β : Type*} [Fintype κ] [Fintype α] (K : κ → Matrix β α ℂ)
    (X Y : Matrix α α ℂ) : krausMap K (X + Y) = krausMap K X + krausMap K Y := by
  simp only [krausMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem conjTranspose_eq_of_one_sub {n : Type*} [DecidableEq n] {M : Matrix n n ℂ}
    (h : (1 - M).PosSemidef) : Mᴴ = M := by
  have e := h.1
  rw [IsHermitian, conjTranspose_sub, conjTranspose_one] at e
  exact sub_right_inj.mp e

/-- The fidelity bound at `m` uses: for all `α, β` and every Hermitian contraction `M`,
`F(D(ααᴴ), D(ββᴴ)) ≥ Re tr(M D(αβᴴ + βαᴴ)) / 2`, `D = D_p^{⊗m}`; over all `M` this is
`2 F(D(ααᴴ), D(ββᴴ)) ≥ ‖D(αβᴴ + βαᴴ)‖₁`. -/
def FidelityBound (p : ℝ) (m : ℕ) : Prop :=
  ∀ (α β : (Fin m → Fin 2) → ℂ) (M : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ),
    (1 - M).PosSemidef → (1 + M).PosSemidef →
      FidelityGE (krausMap (krausPow (depolarizing p) m) (vecMulVec α (star α)))
        (krausMap (krausPow (depolarizing p) m) (vecMulVec β (star β)))
        ((M * krausMap (krausPow (depolarizing p) m)
          (vecMulVec α (star β) + vecMulVec β (star α))).trace.re / 2)

/-- The fidelity bound gives the kappa operator of the pair `(Z, X)`. -/
theorem kappaCore_of_fidelityBound {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ}
    (hfb : FidelityBound p m)
    {Ma Mb : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ} (ha1 : (1 - Ma).PosSemidef)
    (ha2 : (1 + Ma).PosSemidef) (hb1 : (1 - Mb).PosSemidef) (hb2 : (1 + Mb).PosSemidef)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 ≤ 1) :
    (1 - ((c : ℂ) • (pauli 3 ⊗ₖ adjointMap (krausPow (depolarizing p) m) Ma) +
      (s : ℂ) • (pauli 1 ⊗ₖ adjointMap (krausPow (depolarizing p) m) Mb))).PosSemidef := by
  have hK : IsTracePreserving (krausPow (depolarizing p) m) :=
    isTracePreserving_krausPow (depolarizing_isTracePreserving h0 h1) m
  have hA : (adjointMap (krausPow (depolarizing p) m) Ma)ᴴ =
      adjointMap (krausPow (depolarizing p) m) Ma := by
    rw [← adjointMap_conjTranspose, conjTranspose_eq_of_one_sub ha1]
  have hB : (adjointMap (krausPow (depolarizing p) m) Mb)ᴴ =
      adjointMap (krausPow (depolarizing p) m) Mb := by
    rw [← adjointMap_conjTranspose, conjTranspose_eq_of_one_sub hb1]
  have hH : (1 - ((c : ℂ) • (pauli 3 ⊗ₖ adjointMap (krausPow (depolarizing p) m) Ma) +
      (s : ℂ) • (pauli 1 ⊗ₖ adjointMap (krausPow (depolarizing p) m) Mb))).IsHermitian := by
    unfold IsHermitian
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_add, conjTranspose_smul,
      conjTranspose_smul, conjTranspose_kronecker, conjTranspose_kronecker, pauli_conjTranspose,
      pauli_conjTranspose, hA, hB]
    simp
  refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
  have him := hH.im_star_dotProduct_mulVec_self v
  refine Complex.nonneg_iff.mpr ⟨?_, him.symm⟩
  have hblk : ∀ i j, subBlock (vecMulVec v (star v)) i j =
      vecMulVec (fun x => v (i, x)) (star fun x => v (j, x)) := by
    intro i j
    ext x y
    simp [subBlock, vecMulVec_apply]
  rw [dotProduct_mulVec_eq_trace, trace_mul_comm, Matrix.sub_mul, Matrix.one_mul,
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, trace_sub, trace_add, trace_smul,
    trace_smul, trace_kronecker_mul_subBlock, trace_kronecker_mul_subBlock,
    trace_eq_subBlock (vecMulVec v (star v))]
  simp only [Fin.sum_univ_two, hblk, trace_adjointMap_mul]
  rw [← trace_krausMap hK (vecMulVec (fun x => v (0, x)) (star fun x => v (0, x))),
    ← trace_krausMap hK (vecMulVec (fun x => v (1, x)) (star fun x => v (1, x)))]
  rcases le_or_gt 0 s with hs | hs
  · obtain ⟨X, hBX, hX⟩ := hfb (fun x => v (0, x)) (fun x => v (1, x)) Mb hb1 hb2
    have hd := fidelity_disk hBX ha1 ha2 (c := c) (t := s) hcs
    rw [krausMap_add, Matrix.mul_add, trace_add, Complex.add_re] at hX
    have hsX := mul_le_mul_of_nonneg_left hX hs
    simp [pauli] at hd hsX ⊢
    nlinarith
  · have hn1 : (1 - -Mb).PosSemidef := by rw [sub_neg_eq_add]; exact hb2
    have hn2 : (1 + -Mb).PosSemidef := by rw [← sub_eq_add_neg]; exact hb1
    obtain ⟨X, hBX, hX⟩ := hfb (fun x => v (0, x)) (fun x => v (1, x)) (-Mb) hn1 hn2
    have hd := fidelity_disk hBX ha1 ha2 (c := c) (t := -s) (by nlinarith)
    rw [krausMap_add, Matrix.neg_mul, Matrix.mul_add, trace_neg, trace_add, Complex.neg_re,
      Complex.add_re] at hX
    have hsX := mul_le_mul_of_nonneg_left hX (le_of_lt (neg_pos.mpr hs))
    simp [pauli] at hd hsX ⊢
    nlinarith

/-- Each ordered pair of distinct non-identity Pauli labels is the pair `(Z, X)` conjugated by a
fixed Clifford unitary with entries in `ℚ(i)`. -/
theorem exists_clifford {a b : Fin 4} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, Uᴴ * U = 1 ∧ Uᴴ * pauli 3 * U = (pauli a)ᵀ ∧
      Uᴴ * pauli 1 * U = (pauli b)ᵀ := by
  fin_cases a <;> fin_cases b
  all_goals first
    | exact absurd rfl ha
    | exact absurd rfl hb
    | exact absurd rfl hab
    | skip
  · refine ⟨!![(1 + Complex.I) / 2, (1 + Complex.I) / 2;
        (1 - Complex.I) / 2, (-1 + Complex.I) / 2],
      ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.ext_iff,
        map_ofNat] <;>
      norm_num
  · refine ⟨!![(1 + Complex.I) / 2, (1 + Complex.I) / 2;
        (1 + Complex.I) / 2, -(1 + Complex.I) / 2],
      ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.ext_iff,
        map_ofNat] <;>
      norm_num
  · refine ⟨!![(1 + Complex.I) / 2, (-1 + Complex.I) / 2;
        (-1 + Complex.I) / 2, (1 + Complex.I) / 2],
      ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.ext_iff,
        map_ofNat] <;>
      norm_num
  · refine ⟨!![(1 + Complex.I) / 2, (-1 + Complex.I) / 2;
        (1 + Complex.I) / 2, (1 - Complex.I) / 2],
      ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, Complex.ext_iff,
        map_ofNat] <;>
      norm_num
  · refine ⟨1, ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨!![1, 0; 0, Complex.I], ?_, ?_, ?_⟩ <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]

/-- The kappa operator of the pair `(Z, X)` for all `m` gives the kappa law. -/
theorem kappaLaw_of_core {p : ℝ}
    (h : ∀ (m : ℕ) (Ma Mb : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ),
      (1 - Ma).PosSemidef → (1 + Ma).PosSemidef → (1 - Mb).PosSemidef → (1 + Mb).PosSemidef →
      ∀ c s : ℝ, c ^ 2 + s ^ 2 ≤ 1 →
        (1 - ((c : ℂ) • (pauli 3 ⊗ₖ adjointMap (krausPow (depolarizing p) m) Ma) +
          (s : ℂ) • (pauli 1 ⊗ₖ adjointMap (krausPow (depolarizing p) m) Mb))).PosSemidef) :
    KappaLaw p := by
  intro m Ma Mb ha1 ha2 hb1 hb2 a b ha hb hab c s hcs
  obtain ⟨U, hU, hZ, hX⟩ := exists_clifford ha hb hab
  have hP := (h m Ma Mb ha1 ha2 hb1 hb2 c s hcs).conjTranspose_mul_mul_same
    (U ⊗ₖ (1 : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ))
  convert hP using 1
  simp only [conjTranspose_kronecker, conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← mul_kronecker_mul, Matrix.one_mul, hU, one_kronecker_one, hZ, hX]

/-- The fidelity bound for every `m` gives the kappa law. -/
theorem kappaLaw_of_fidelityBound {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (h : ∀ m : ℕ, FidelityBound p m) : KappaLaw p :=
  kappaLaw_of_core fun m _ _ ha1 ha2 hb1 hb2 _ _ hcs =>
    kappaCore_of_fidelityBound h0 h1 (h m) ha1 ha2 hb1 hb2 hcs

/-- Consumer: the fidelity bound for every `m` at one `p₀ ∈ [0, 1/4)` refutes `Statement`. -/
theorem not_statement_of_fidelityBound {p₀ : ℝ} (h0 : 0 ≤ p₀) (h1 : p₀ < 1 / 4)
    (h : ∀ m : ℕ, FidelityBound p₀ m) : ¬ Statement :=
  not_statement_of_kappaLaw h0 h1 (kappaLaw_of_fidelityBound h0 (by linarith) h)

end Core

end DepolarizingThreshold
