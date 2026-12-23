import DepolarizingThreshold.ParityTransfer

/-! The Schwarz test of `D_p^{⊗m}` in Pauli coordinates (the Pauli bridge), and the chain from a
parity cone to the negation of the statement.

Pauli strings on `m` sites are the functions `P : Fin m → Fin 4`; `σ_P = ⊗_i σ_{P i}` (`pauliStr`).
Every operator `L` on `m` qubits is `∑_P l_P σ_P` with `l_P = tr(σ_P L)/2^m` (`pauli_expand`). The
Heisenberg map of `D_p^{⊗m}` multiplies `σ_P` by `c_m(P) = ∏_i c(P i)` and `σ_P σ_Q` by
`A_m(P, Q) = ∏_i A(P i, Q i)`, and `σ_Q σ_P = S_m(P, Q) σ_P σ_Q`. Hence, with
`G_ρ(P, Q) = tr(ρ σ_P σ_Q)` and the multiplier `T_m = (A^{⊗m} + (A ∘ S)^{⊗m})/2 - (c cᵀ)^{⊗m}` of
`ParityTransfer`,
`tr(ρ [Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ]) = 2 ∑_{P,Q} l_P (T_m ∘ G_ρ)(P, Q) conj(l_Q)`
(`trace_schwarz_pauliSum`), uniformly in `m`. So positivity of `T_m ∘ G_ρ` for every state `ρ` gives
the Schwarz test of `D_p^{⊗m}` (`schwarzTest_of_multiplier`). A parity cone at `p₀`
(`HasParityCone p₀`: a family of pairs containing `(E_1, W_1)`, closed under the transfer step,
whose members make `(E - J) ∘ G_ρ` positive) gives the test for every `m`, hence `¬ Statement` when
`0 ≤ p₀ < 1/4` (`not_statement_of_parityCone`). -/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace DepolarizingThreshold

/-! ### String operators -/

section Strings

variable {m : ℕ}

/-- The operator `X_0 ⊗ ⋯ ⊗ X_{m-1}` on `m` qubits, with entries `∏ i, X i (y i) (x i)`. -/
def tensorStr (X : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  of fun y x => ∏ i, X i (y i) (x i)

theorem tensorStr_mul (X Y : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorStr X * tensorStr Y = tensorStr fun i => X i * Y i := by
  ext y x
  simp only [tensorStr, mul_apply, of_apply]
  rw [Fintype.prod_sum (fun (i : Fin m) (z : Fin 2) => X i (y i) z * Y i z (x i))]
  simp only [Finset.prod_mul_distrib]

theorem tensorStr_smul (s : Fin m → ℂ) (X : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorStr (fun i => s i • X i) = (∏ i, s i) • tensorStr X := by
  ext y x
  simp only [tensorStr, of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem tensorStr_conjTranspose (X : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorStr X)ᴴ = tensorStr fun i => (X i)ᴴ := by
  ext y x
  simp only [tensorStr, conjTranspose_apply, of_apply, star_prod]

/-- The Heisenberg map of `K^{⊗m}` acts site by site on a string operator. -/
theorem adjointMap_krausPow_tensorStr {κ : Type*} [Fintype κ] (K : κ → Matrix (Fin 2) (Fin 2) ℂ)
    (X : Fin m → Matrix (Fin 2) (Fin 2) ℂ) :
    adjointMap (krausPow K m) (tensorStr X) = tensorStr fun i => adjointMap K (X i) := by
  ext a b
  rw [adjointMap_krausPow_apply]
  simp only [tensorStr, of_apply, adjointMap_apply]
  rw [Fintype.prod_sum (fun (i : Fin m) (u : Fin 2) =>
    ∑ u', X i u u' * heisKernel K u u' (a i) (b i))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_sum
    (fun (i : Fin m) (u' : Fin 2) => X i (y i) u' * heisKernel K (y i) u' (a i) (b i))]
  simp only [Finset.prod_mul_distrib]

/-- The Pauli string `σ_P = ⊗_i σ_{P i}`. -/
def pauliStr (P : Fin m → Fin 4) : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  tensorStr fun i => pauli (P i)

theorem pauliStr_conjTranspose (P : Fin m → Fin 4) : (pauliStr P)ᴴ = pauliStr P := by
  simp only [pauliStr, tensorStr_conjTranspose, pauli_conjTranspose]

end Strings

/-! ### Site facts (one fixed qubit, sixteen pairs of labels) -/

theorem trace_pauli_mul (a b : Fin 4) :
    (pauli a * pauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli, trace, Fin.sum_univ_two] <;> norm_num

/-- `σ_b σ_a = S(a, b) σ_a σ_b`. -/
theorem pauli_mul_comm (a b : Fin 4) :
    pauli b * pauli a = ((pauliSign a b : ℝ) : ℂ) • (pauli a * pauli b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli, pauliSign, mul_apply, Fin.sum_univ_two]

/-- Completeness of the Pauli basis: `∑_a σ_a(y, x) σ_a(x', y') = 2 [y = y'] [x = x']`. -/
theorem pauli_complete (y x x' y' : Fin 2) :
    ∑ a, pauli a y x * pauli a x' y' = if y = y' ∧ x = x' then 2 else 0 := by
  fin_cases y <;> fin_cases x <;> fin_cases x' <;> fin_cases y' <;>
    simp [pauli, Fin.sum_univ_four] <;> norm_num

/-- `Φ_p(σ_a σ_b) = A(a, b) σ_a σ_b`, `A(a, b) = 1` if `a = b` and `η` otherwise. -/
theorem adjointMap_depolarizing_pauli_mul {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a b : Fin 4) :
    adjointMap (depolarizing p) (pauli a * pauli b) =
      ((depolSiteA (1 - 4 * p / 3) a b : ℝ) : ℂ) • (pauli a * pauli b) := by
  rw [adjointMap_depolarizing h0 h1, trace_pauli_mul]
  by_cases h : a = b
  · subst h
    simp only [pauli_mul_self, if_true, depolSiteA, of_apply]
    rw [← add_smul]
    congr 1
    push_cast
    ring
  · simp [h, depolSiteA]

/-- `Φ_p(σ_a) = c(a) σ_a`, `c = (1, η, η, η)`. -/
theorem adjointMap_depolarizing_pauli {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (a : Fin 4) :
    adjointMap (depolarizing p) (pauli a) =
      ((depolSiteC (1 - 4 * p / 3) a : ℝ) : ℂ) • pauli a := by
  have e : pauli a * pauli 0 = pauli a := by simp [pauli]
  have h := adjointMap_depolarizing_pauli_mul h0 h1 a 0
  rw [e] at h
  rw [h]
  congr 3

/-! ### String facts, uniform in `m` -/

section StringFacts

variable {m : ℕ}

theorem pauliStr_mul (P Q : Fin m → Fin 4) :
    pauliStr P * pauliStr Q = tensorStr fun i => pauli (P i) * pauli (Q i) :=
  tensorStr_mul _ _

/-- `σ_Q σ_P = S_m(P, Q) σ_P σ_Q`. -/
theorem pauliStr_mul_comm (P Q : Fin m → Fin 4) :
    pauliStr Q * pauliStr P = ((strProd pauliSign m P Q : ℝ) : ℂ) • (pauliStr P * pauliStr Q) := by
  rw [pauliStr_mul, pauliStr_mul]
  simp_rw [pauli_mul_comm (P _) (Q _)]
  rw [tensorStr_smul]
  congr 1
  simp only [strProd, of_apply]
  push_cast
  rfl

/-- `Φ_p^{⊗m}(σ_P σ_Q) = A_m(P, Q) σ_P σ_Q`. -/
theorem adjointMap_depol_pauliStr_mul {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (P Q : Fin m → Fin 4) :
    adjointMap (krausPow (depolarizing p) m) (pauliStr P * pauliStr Q) =
      ((strProd (depolSiteA (1 - 4 * p / 3)) m P Q : ℝ) : ℂ) • (pauliStr P * pauliStr Q) := by
  rw [pauliStr_mul, adjointMap_krausPow_tensorStr]
  simp_rw [adjointMap_depolarizing_pauli_mul h0 h1]
  rw [tensorStr_smul]
  congr 1
  simp only [strProd, of_apply]
  push_cast
  rfl

/-- `Φ_p^{⊗m}(σ_P) = c_m(P) σ_P`. -/
theorem adjointMap_depol_pauliStr {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (P : Fin m → Fin 4) :
    adjointMap (krausPow (depolarizing p) m) (pauliStr P) =
      ((∏ i, depolSiteC (1 - 4 * p / 3) (P i) : ℝ) : ℂ) • pauliStr P := by
  rw [pauliStr, adjointMap_krausPow_tensorStr]
  simp_rw [adjointMap_depolarizing_pauli h0 h1]
  rw [tensorStr_smul]
  push_cast
  rfl

/-- Completeness on strings: `∑_P σ_P(y, x) σ_P(x', y') = 2^m [y = y'] [x = x']`. -/
theorem pauliStr_complete (y x x' y' : Fin m → Fin 2) :
    ∑ P : Fin m → Fin 4, pauliStr P y x * pauliStr P x' y' =
      if y = y' ∧ x = x' then 2 ^ m else 0 := by
  simp only [pauliStr, tensorStr, of_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum
    (fun (i : Fin m) (a : Fin 4) => pauli a (y i) (x i) * pauli a (x' i) (y' i))]
  simp_rw [pauli_complete]
  by_cases h : y = y' ∧ x = x'
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg h]
    have : ∃ i, ¬ (y i = y' i ∧ x i = x' i) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact h ⟨funext fun i => (hc i).1, funext fun i => (hc i).2⟩
    obtain ⟨i, hi⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The Pauli coordinate `l_P = tr(σ_P L)/2^m`. -/
noncomputable def pauliCoord (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (P : Fin m → Fin 4) :
    ℂ :=
  (pauliStr P * L).trace / 2 ^ m

/-- Every operator on `m` qubits is `∑_P l_P σ_P`. -/
theorem pauli_expand (L : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    L = ∑ P, pauliCoord L P • pauliStr P := by
  ext y x
  have h2 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ two_ne_zero
  have e : ∀ P : Fin m → Fin 4, pauliCoord L P * pauliStr P y x =
      ∑ x', ∑ y', L y' x' * (pauliStr P y x * pauliStr P x' y') / 2 ^ m := by
    intro P
    simp only [pauliCoord, trace, diag, mul_apply, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    ring
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, e]
  rw [Finset.sum_comm]
  have e2 : ∀ x' : Fin m → Fin 2, ∑ P : Fin m → Fin 4, ∑ y' : Fin m → Fin 2,
      L y' x' * (pauliStr P y x * pauliStr P x' y') / 2 ^ m =
      ∑ y', L y' x' * (∑ P, pauliStr P y x * pauliStr P x' y') / 2 ^ m := by
    intro x'
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_div]
  simp only [e2, pauliStr_complete, mul_ite, mul_zero, ite_div, zero_div]
  simp only [mul_div_assoc, div_self h2, mul_one]
  rw [Finset.sum_eq_single x
    (fun b _ hb => Finset.sum_eq_zero fun a _ => if_neg fun h => hb h.2.symm) (by simp)]
  rw [Finset.sum_eq_single y (fun b _ hb => if_neg fun h => hb h.1.symm) (by simp)]
  simp

end StringFacts

/-! ### The Pauli bridge -/

section Bridge

variable {m : ℕ}

theorem adjointMap_sum {κ α β ι : Type*} [Fintype κ] [Fintype β] (K : κ → Matrix β α ℂ)
    (s : Finset ι) (X : ι → Matrix β β ℂ) :
    adjointMap K (∑ i ∈ s, X i) = ∑ i ∈ s, adjointMap K (X i) := by
  simp only [adjointMap, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

/-- The Pauli Gram matrix `G_ρ(P, Q) = tr(ρ σ_P σ_Q)`. -/
noncomputable def pauliGram (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) :
    Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℂ :=
  of fun P Q => (ρ * (pauliStr P * pauliStr Q)).trace

/-- The multiplier of `D_p`: `T_m` with the depolarizing site data at `η = 1 - 4p/3`. -/
noncomputable def depolMultiplier (p : ℝ) (m : ℕ) : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ :=
  schwarzMultiplier pauliSign (depolSiteA (1 - 4 * p / 3)) (depolSiteC (1 - 4 * p / 3)) m

/-- The Pauli bridge, trace form: for `L = ∑_P l_P σ_P`,
`tr(ρ [Φ(L Lᴴ + Lᴴ L) - 2 Φ(L) Φ(L)ᴴ]) = 2 ∑_{P,Q} l_P (T_m ∘ G_ρ)(P, Q) conj(l_Q)`. -/
theorem trace_schwarz_pauliSum {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ) (l : (Fin m → Fin 4) → ℂ) :
    (ρ * (adjointMap (krausPow (depolarizing p) m)
        ((∑ P, l P • pauliStr P) * (∑ P, l P • pauliStr P)ᴴ +
          (∑ P, l P • pauliStr P)ᴴ * (∑ P, l P • pauliStr P)) -
      (2 : ℂ) • (adjointMap (krausPow (depolarizing p) m) (∑ P, l P • pauliStr P) *
        (adjointMap (krausPow (depolarizing p) m) (∑ P, l P • pauliStr P))ᴴ))).trace =
      2 * ∑ P, ∑ Q, l P * ((((depolMultiplier p m).map ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ) P Q) *
        star (l Q) := by
  set c : (Fin m → Fin 4) → ℂ := fun P => ((∏ i, depolSiteC (1 - 4 * p / 3) (P i) : ℝ) : ℂ)
    with hc
  have hadj : (∑ P, l P • pauliStr P)ᴴ = ∑ Q, star (l Q) • pauliStr Q := by
    simp only [conjTranspose_sum, conjTranspose_smul, pauliStr_conjTranspose]
  have hPhi : adjointMap (krausPow (depolarizing p) m) (∑ P, l P • pauliStr P) =
      ∑ P, (l P * c P) • pauliStr P := by
    simp only [adjointMap_sum, adjointMap_smul, adjointMap_depol_pauliStr h0 h1, smul_smul, hc]
  have hPhiH : (∑ P, (l P * c P) • pauliStr P)ᴴ = ∑ Q, (star (l Q) * c Q) • pauliStr Q := by
    simp only [conjTranspose_sum, conjTranspose_smul, pauliStr_conjTranspose, star_mul', hc,
      Complex.star_def, Complex.conj_ofReal]
  have hcomm : (∑ Q, star (l Q) • pauliStr Q) * (∑ P, l P • pauliStr P) =
      ∑ P, ∑ Q, (l P * star (l Q) * ((strProd pauliSign m P Q : ℝ) : ℂ)) •
        (pauliStr P * pauliStr Q) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    rw [pauliStr_mul_comm P Q, smul_smul]
    congr 1
    ring
  have hLL : (∑ P, l P • pauliStr P) * (∑ Q, star (l Q) • pauliStr Q) =
      ∑ P, ∑ Q, (l P * star (l Q)) • (pauliStr P * pauliStr Q) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    exact Finset.sum_comm
  have hFF : (∑ P, (l P * c P) • pauliStr P) * (∑ Q, (star (l Q) * c Q) • pauliStr Q) =
      ∑ P, ∑ Q, (l P * c P * (star (l Q) * c Q)) • (pauliStr P * pauliStr Q) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    exact Finset.sum_comm
  have hT : ∀ P Q, (((depolMultiplier p m).map ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ) P Q =
      ((((strProd (depolSiteA (1 - 4 * p / 3)) m P Q : ℝ) : ℂ) +
          ((strProd (depolSiteA (1 - 4 * p / 3)) m P Q : ℝ) : ℂ) *
            ((strProd pauliSign m P Q : ℝ) : ℂ)) / 2 -
        c P * c Q) * pauliGram ρ P Q := by
    intro P Q
    simp only [hadamard_apply, map_apply, depolMultiplier, schwarzMultiplier, of_apply, hc,
      strProd, Finset.prod_mul_distrib]
    push_cast
    ring
  rw [hadj, hPhi, hPhiH, hcomm, hLL, hFF]
  simp only [adjointMap_add, adjointMap_sum, adjointMap_smul, adjointMap_depol_pauliStr_mul h0 h1,
    smul_smul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, trace_sub,
    trace_add, trace_sum, trace_smul, smul_eq_mul, hT, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
  simp only [pauliGram, of_apply]
  ring

theorem dotProduct_mulVec_eq_trace {n : Type*} [Fintype n] (v : n → ℂ) (M : Matrix n n ℂ) :
    star v ⬝ᵥ (M *ᵥ v) = (vecMulVec v (star v) * M).trace := by
  simp only [dotProduct, mulVec, trace, diag, mul_apply, vecMulVec_apply, Finset.mul_sum,
    Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The Pauli bridge, consumer form: positivity of `T_m ∘ G_ρ` for every state gives the Schwarz
test of `D_p^{⊗m}`. -/
theorem schwarzTest_of_multiplier {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)
    (hT : ∀ ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ, ρ.PosSemidef →
      (((depolMultiplier p m).map ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ).PosSemidef) :
    SchwarzTest (krausPow (depolarizing p) m) := by
  intro L
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, ← adjointMap_conjTranspose,
      conjTranspose_add, conjTranspose_mul, conjTranspose_conjTranspose, star_ofNat]
  · rw [dotProduct_mulVec_eq_trace]
    have hL := pauli_expand L
    set l := pauliCoord L
    rw [hL, trace_schwarz_pauliSum h0 h1]
    have hpos := (hT _ (posSemidef_vecMulVec_self_star v)).dotProduct_mulVec_nonneg (star l)
    simp only [dotProduct, mulVec, Pi.star_apply, star_star, Finset.mul_sum] at hpos
    refine mul_nonneg (by norm_num) (le_of_le_of_eq hpos ?_)
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => ?_
    ring

end Bridge

/-! ### A parity cone refutes the statement -/

/-- A parity cone at `p₀` (conditions (K1)-(K3)): a family `K` of pairs
of real string matrices with (K1) `(E_1, W_1) ∈ K`, (K2) closure under the transfer step, and (K3)
positivity of `(E - J) ∘ G_ρ` for every member and every state `ρ`; site data `B = A/(c cᵀ)` and
`S` of `D_{p₀}`. -/
structure ParityCone (p₀ : ℝ) where
  /-- The family of pairs `(E, W)` at each number of sites. -/
  K : ∀ m : ℕ, Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ →
    Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ → Prop
  /-- (K1): the one-site pair `(e, w)`. -/
  base : K 1 (evenPart (depolSiteB (1 - 4 * p₀ / 3)) pauliSign 1)
    (oddPart (depolSiteB (1 - 4 * p₀ / 3)) pauliSign 1)
  /-- (K2): closure under the transfer step. -/
  step : ∀ (m : ℕ) (E W : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ), K m E W →
    K (m + 1)
      (transferStep (siteEven (depolSiteB (1 - 4 * p₀ / 3)) pauliSign)
        (siteOdd (depolSiteB (1 - 4 * p₀ / 3)) pauliSign) E W)
      (transferStep (siteOdd (depolSiteB (1 - 4 * p₀ / 3)) pauliSign)
        (siteEven (depolSiteB (1 - 4 * p₀ / 3)) pauliSign) E W)
  /-- (K3): positivity of `(E - J) ∘ G_ρ` on states. -/
  pos : ∀ (m : ℕ) (E W : Matrix (Fin m → Fin 4) (Fin m → Fin 4) ℝ), K m E W →
    ∀ ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ, ρ.PosSemidef →
      (((E - of fun _ _ => 1).map ((↑) : ℝ → ℂ)) ⊙ pauliGram ρ).PosSemidef

/-- The law `HasParityCone(p₀)`: a parity cone exists at `p₀`. -/
def HasParityCone (p₀ : ℝ) : Prop := Nonempty (ParityCone p₀)

/-- A parity cone at one `p₀ ∈ [0, 1/4)` refutes `Statement` (zero capacity below
`1/4`). -/
theorem not_statement_of_parityCone {p₀ : ℝ} (hN : HasParityCone p₀) (h0 : 0 ≤ p₀)
    (h1 : p₀ < 1 / 4) : ¬ Statement := by
  obtain ⟨C⟩ := hN
  set B := depolSiteB (1 - 4 * p₀ / 3)
  have hη : (1 - 4 * p₀ / 3 : ℝ) ≠ 0 := by
    intro h
    linarith
  have hK : ∀ m : ℕ,
      C.K (m + 1) (evenPart B pauliSign (m + 1)) (oddPart B pauliSign (m + 1)) := by
    intro m
    induction m with
    | zero => exact C.base
    | succ m ih =>
      rw [evenPart_succ B pauliSign (m + 1), oddPart_succ B pauliSign (m + 1)]
      exact C.step _ _ _ ih
  have hE : ∀ (m : ℕ) (ρ : Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ), ρ.PosSemidef →
      (((evenPart B pauliSign m - of fun _ _ => 1).map ((↑) : ℝ → ℂ)) ⊙
        pauliGram ρ).PosSemidef := by
    intro m
    cases m with
    | zero =>
      intro ρ _
      rw [evenPart_zero, sub_self]
      simpa using (PosSemidef.zero : (0 : Matrix (Fin 0 → Fin 4) (Fin 0 → Fin 4) ℂ).PosSemidef)
    | succ m => exact C.pos _ _ _ (hK m)
  refine not_statement_of_schwarzTest h0 h1 fun m => ?_
  exact schwarzTest_of_multiplier h0 (by linarith) fun ρ hρ =>
    posSemidef_multiplier_of_parity B pauliSign (depolSiteA_eq hη) m _ (hE m ρ hρ)

end DepolarizingThreshold
