import DepolarizingThreshold.FidelityWitness

/-! The fidelity bound fails at one use: for every
`p ∈ [0, 3(2 - √2)/8)` the condition `FidelityBound p 1` fails (`not_fidelityBound_one`), hence
`∃ m, ¬ FidelityBound p m` there (`exists_not_fidelityBound_of_lt`).

Certificate. The orthogonal pair `α = |0⟩`, `β = |1⟩` and the Hermitian contraction `M = X`.
By duality `tr(M D(Y)) = tr(D†(M) Y)` and `D†(X) = η X` (`η = 1 - 4p/3`) the left side of
`FidelityBound p 1` is `Re tr(M D(αβᴴ + βαᴴ))/2 = η`. For any `X` with a positive block
`[[D(ααᴴ), X], [Xᴴ, D(ββᴴ)]]`, the fidelity disk (`fidelity_disk`) at the contraction
`Z` and `c = t = √2/2` gives `√2 η + √2 Re tr X ≤ 2` (`tr(Z D(ααᴴ)) = η = -tr(Z D(ββᴴ))`,
unit traces), so `Re tr X ≥ η` forces `√2 η ≤ 1`, which is false below `3(2 - √2)/8`.
No trace norm, fidelity value or spectral object enters.

The hypotheses `0 ≤ p`, `p < 3(2 - √2)/8` are data (witness `not_fidelityBound_one_zero`); the
refuted predicate is satisfiable at another instance (`fidelityBound_threeQuarter 1`).

Decide sites: none. `fin_cases` sites: none. `omega` sites: none. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Strings

variable {m : ℕ}

/-- A Pauli string squares to the identity. -/
theorem pauliStr_mul_self (P : Fin m → Fin 4) : pauliStr P * pauliStr P = 1 := by
  rw [pauliStr_mul]
  have e : (fun i => pauli (P i) * pauli (P i)) =
      fun i => pauli ((fun _ : Fin m => (0 : Fin 4)) i) := by
    funext i
    rw [pauli_mul_self]
    rfl
  rw [e]
  exact pauliStr_zero

/-- `1 - σ_P ⪰ 0`. -/
theorem posSemidef_one_sub_pauliStr (P : Fin m → Fin 4) :
    (1 - pauliStr P).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 - pauliStr P)
  have e : (1 - pauliStr P)ᴴ * (1 - pauliStr P) = (2 : ℂ) • (1 - pauliStr P) := by
    rw [conjTranspose_sub, conjTranspose_one, pauliStr_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      pauliStr_mul_self, two_smul]
    abel
  rw [e] at h
  have h2 := h.smul (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [smul_smul] at h2
  convert h2 using 1
  rw [show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by push_cast; norm_num, one_smul]

/-- `1 + σ_P ⪰ 0`. -/
theorem posSemidef_one_add_pauliStr (P : Fin m → Fin 4) :
    (1 + pauliStr P).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 + pauliStr P)
  have e : (1 + pauliStr P)ᴴ * (1 + pauliStr P) = (2 : ℂ) • (1 + pauliStr P) := by
    rw [conjTranspose_add, conjTranspose_one, pauliStr_conjTranspose, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      pauliStr_mul_self, two_smul]
    abel
  rw [e] at h
  have h2 := h.smul (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  rw [smul_smul] at h2
  convert h2 using 1
  rw [show ((1 / 2 : ℝ) : ℂ) * 2 = 1 by push_cast; norm_num, one_smul]

end Strings

/-- `tr(A |a⟩⟨b|) = A b a`. -/
theorem trace_mul_vecMulVec_single {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (a b : n) :
    (A * vecMulVec (Pi.single a 1) (star (Pi.single b 1))).trace = A b a := by
  simp [trace, mul_apply, vecMulVec_apply, Pi.single_apply]

/-- Entries of a Pauli string on one site. -/
theorem pauliStr_fin_one_apply (P : Fin 1 → Fin 4) (y x : Fin 1 → Fin 2) :
    pauliStr P y x = pauli (P 0) (y 0) (x 0) := by
  simp [pauliStr, tensorStr]

/-- `FidelityBound p 1` fails at every `p ∈ [0, 3(2 - √2)/8)`. -/
theorem not_fidelityBound_one {p : ℝ} (h0 : 0 ≤ p) (hp : p < 3 * (2 - Real.sqrt 2) / 8) :
    ¬ FidelityBound p 1 := by
  intro hfb
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hp1 : p ≤ 1 := by nlinarith
  have hηs : Real.sqrt 2 / 2 < 1 - 4 * p / 3 := by linarith
  have hK : IsTracePreserving (krausPow (depolarizing p) 1) :=
    isTracePreserving_krausPow (depolarizing_isTracePreserving h0 hp1) 1
  have hadj : ∀ (P : Fin 1 → Fin 4) (Y : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ),
      (pauliStr P * krausMap (krausPow (depolarizing p) 1) Y).trace =
        ((∏ i, depolSiteC (1 - 4 * p / 3) (P i) : ℝ) : ℂ) * (pauliStr P * Y).trace := by
    intro P Y
    rw [← trace_adjointMap_mul, adjointMap_depol_pauliStr h0 hp1, Matrix.smul_mul, trace_smul,
      smul_eq_mul]
  set e0 : Fin 1 → Fin 2 := fun _ => 0 with he0
  set e1 : Fin 1 → Fin 2 := fun _ => 1 with he1
  set α : (Fin 1 → Fin 2) → ℂ := Pi.single e0 1 with hα
  set β : (Fin 1 → Fin 2) → ℂ := Pi.single e1 1 with hβ
  obtain ⟨X, hB, hX⟩ := hfb α β (pauliStr fun _ => 1) (posSemidef_one_sub_pauliStr _)
    (posSemidef_one_add_pauliStr _)
  have hd := fidelity_disk hB (posSemidef_one_sub_pauliStr (fun _ : Fin 1 => (3 : Fin 4)))
    (posSemidef_one_add_pauliStr _) (c := Real.sqrt 2 / 2) (t := Real.sqrt 2 / 2)
    (by nlinarith)
  have hτ : ∀ γ : (Fin 1 → Fin 2) → ℂ, γ = α ∨ γ = β →
      (krausMap (krausPow (depolarizing p) 1) (vecMulVec γ (star γ))).trace = 1 := by
    rintro γ (rfl | rfl) <;>
    · rw [trace_krausMap hK, ← Matrix.one_mul (vecMulVec _ _), trace_mul_vecMulVec_single]
      simp
  rw [hτ α (Or.inl rfl), hτ β (Or.inr rfl), hadj, hadj, trace_mul_vecMulVec_single,
    trace_mul_vecMulVec_single, pauliStr_fin_one_apply,
    pauliStr_fin_one_apply] at hd
  rw [hadj, Matrix.mul_add, trace_add, trace_mul_vecMulVec_single,
    trace_mul_vecMulVec_single, pauliStr_fin_one_apply,
    pauliStr_fin_one_apply] at hX
  simp [he0, he1, pauli, depolSiteC] at hd hX
  nlinarith

/-- The fidelity bound fails below the one-use frontier: at one `m` (namely `m = 1`) for every
`p ∈ [0, 3(2 - √2)/8)`. -/
theorem exists_not_fidelityBound_of_lt {p : ℝ} (h0 : 0 ≤ p) (hp : p < 3 * (2 - Real.sqrt 2) / 8) :
    ∃ m : ℕ, ¬ FidelityBound p m :=
  ⟨1, not_fidelityBound_one h0 hp⟩

/-- Satisfiability witness of the hypotheses of `not_fidelityBound_one`. -/
theorem not_fidelityBound_one_zero : ¬ FidelityBound 0 1 := by
  refine not_fidelityBound_one le_rfl ?_
  have hs : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end DepolarizingThreshold
