import DepolarizingThreshold.Qubit

/-! The symmetrized Schwarz test holds for every channel with a symmetric two-extension
(antidegradable channels) and for every channel whose composition with the transpose is again a
channel (PPT channels). -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

section Congr

variable {κ μ α β : Type*} [Fintype κ] [Fintype μ] [Fintype β]

/-- The test depends on the Kraus family only through its Heisenberg-picture map. -/
theorem schwarzTest_congr [Fintype α] {K : κ → Matrix β α ℂ} {K' : μ → Matrix β α ℂ}
    (h : ∀ X, adjointMap K X = adjointMap K' X) : SchwarzTest K ↔ SchwarzTest K' := by
  simp only [SchwarzTest, h]

/-- A Kraus family is trace preserving exactly when its Heisenberg-picture map is unital. -/
theorem isTracePreserving_iff_adjointMap_one [DecidableEq α] [DecidableEq β]
    (K : κ → Matrix β α ℂ) : IsTracePreserving K ↔ adjointMap K 1 = 1 := by
  simp only [IsTracePreserving, adjointMap, Matrix.mul_one]

end Congr

section Extension

variable {κ μ α β : Type*} [Fintype κ] [Fintype μ] [Fintype α] [Fintype β] [DecidableEq α]
  [DecidableEq β]

/-- Antidegradable case: if a channel `W` into two copies of the output has both marginals
equal to `N` (a symmetric two-extension; it exists exactly when `N` is antidegradable), then `N`
obeys the symmetrized Schwarz test. Kadison-Schwarz for `W` at `X = L ⊗ 1 + 1 ⊗ L`, plus the square
`Z Zᴴ ⪰ 0` for `Z = Lᴴ ⊗ 1 - 1 ⊗ Lᴴ`. -/
theorem schwarzTest_of_twoExtension {N : κ → Matrix β α ℂ} {W : μ → Matrix (β × β) α ℂ}
    (hW : IsTracePreserving W)
    (h1 : ∀ X : Matrix β β ℂ, adjointMap W (X ⊗ₖ (1 : Matrix β β ℂ)) = adjointMap N X)
    (h2 : ∀ X : Matrix β β ℂ, adjointMap W ((1 : Matrix β β ℂ) ⊗ₖ X) = adjointMap N X) :
    SchwarzTest N := by
  intro L
  set X : Matrix (β × β) (β × β) ℂ := L ⊗ₖ (1 : Matrix β β ℂ) + (1 : Matrix β β ℂ) ⊗ₖ L with hX
  set Z : Matrix (β × β) (β × β) ℂ := Lᴴ ⊗ₖ (1 : Matrix β β ℂ) - (1 : Matrix β β ℂ) ⊗ₖ Lᴴ
    with hZ
  have hKS := kadisonSchwarz hW X
  have hZZ := posSemidef_adjointMap W (posSemidef_self_mul_conjTranspose Z)
  have eX : adjointMap W X = (2 : ℂ) • adjointMap N L := by
    rw [hX, adjointMap_add, h1, h2, two_smul]
  have eS : X * Xᴴ + Z * Zᴴ = (L * Lᴴ + Lᴴ * L) ⊗ₖ (1 : Matrix β β ℂ) +
      (1 : Matrix β β ℂ) ⊗ₖ (L * Lᴴ + Lᴴ * L) := by
    simp only [hX, hZ, conjTranspose_add, conjTranspose_sub, conjTranspose_kronecker,
      conjTranspose_one, conjTranspose_conjTranspose, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      add_kronecker, kronecker_add]
    abel
  have eW : adjointMap W (X * Xᴴ) + adjointMap W (Z * Zᴴ) =
      (2 : ℂ) • adjointMap N (L * Lᴴ + Lᴴ * L) := by
    rw [← adjointMap_add, eS, adjointMap_add, h1, h2, two_smul]
  have hsum := hKS.add hZZ
  have key : adjointMap N (L * Lᴴ + Lᴴ * L) - (2 : ℂ) • (adjointMap N L * (adjointMap N L)ᴴ) =
      ((1 / 2 : ℂ)) • (adjointMap W (X * Xᴴ) - adjointMap W X * (adjointMap W X)ᴴ +
        adjointMap W (Z * Zᴴ)) := by
    rw [sub_add_eq_add_sub, eW, eX, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_sub, smul_smul, smul_smul]
    norm_num
  rw [key]
  exact hsum.smul (by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.zero_le_real.mpr (by norm_num))

omit [DecidableEq β] in
/-- PPT case: if the Heisenberg-picture map composed with the transpose is again the map of a
Kraus family `M` (the channel followed by the transpose is completely positive), then `N` obeys the
test: Kadison-Schwarz for `M` at `Lᵀ` gives `Φ(L) Φ(L)ᴴ ⪯ Φ(Lᴴ L)`, Kadison-Schwarz for `N` gives
`Φ(L) Φ(L)ᴴ ⪯ Φ(L Lᴴ)`. -/
theorem schwarzTest_of_ppt {N : κ → Matrix β α ℂ} {M : μ → Matrix β α ℂ}
    (hN : IsTracePreserving N) (hM : ∀ X : Matrix β β ℂ, adjointMap M Xᵀ = adjointMap N X) :
    SchwarzTest N := by
  classical
  intro L
  have hMtp : IsTracePreserving M := by
    rw [isTracePreserving_iff_adjointMap_one]
    have := hM 1
    rwa [transpose_one, adjointMap_one hN] at this
  have h1 := kadisonSchwarz hN L
  have h2 := kadisonSchwarz hMtp Lᵀ
  have e1 : Lᵀ * Lᵀᴴ = (Lᴴ * L)ᵀ := by
    rw [transpose_mul]
    congr 1
  rw [e1, hM, hM] at h2
  convert h1.add h2 using 1
  rw [adjointMap_add, two_smul]
  abel

end Extension

end DepolarizingThreshold
