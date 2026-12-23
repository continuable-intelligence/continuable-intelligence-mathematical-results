import DepolarizingThreshold.Sanity

/-! The symmetrized Schwarz test (a quadratic test) in the Heisenberg
picture, its closure under composition with channels, and the reduction of the statement to the
test on all tensor powers: if every tensor power of a channel obeys the test, every one-qubit code
over it has entanglement fidelity at most `(1 + 3/√2)/4`. -/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-! ### The Heisenberg-picture map -/

section Adjoint

variable {κ α β : Type*} [Fintype κ] [Fintype β]

/-- The Heisenberg-picture map `Φ(X) = ∑ K_kᴴ X K_k` of a Kraus family (the adjoint of `krausMap K`
for the trace pairing). -/
noncomputable def adjointMap (K : κ → Matrix β α ℂ) (X : Matrix β β ℂ) : Matrix α α ℂ :=
  ∑ k, (K k)ᴴ * X * K k

/-- The symmetrized Schwarz test: `2 Φ(L) Φ(L)ᴴ ≤ Φ(L Lᴴ + Lᴴ L)` for every `L`, with `Φ` the
Heisenberg-picture map of `K`. -/
def SchwarzTest [Fintype α] (K : κ → Matrix β α ℂ) : Prop :=
  ∀ L : Matrix β β ℂ,
    (adjointMap K (L * Lᴴ + Lᴴ * L) - (2 : ℂ) • (adjointMap K L * (adjointMap K L)ᴴ)).PosSemidef

theorem adjointMap_add (K : κ → Matrix β α ℂ) (X Y : Matrix β β ℂ) :
    adjointMap K (X + Y) = adjointMap K X + adjointMap K Y := by
  simp only [adjointMap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem adjointMap_sub (K : κ → Matrix β α ℂ) (X Y : Matrix β β ℂ) :
    adjointMap K (X - Y) = adjointMap K X - adjointMap K Y := by
  simp only [adjointMap, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem adjointMap_smul (K : κ → Matrix β α ℂ) (c : ℂ) (X : Matrix β β ℂ) :
    adjointMap K (c • X) = c • adjointMap K X := by
  simp only [adjointMap, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem adjointMap_conjTranspose (K : κ → Matrix β α ℂ) (X : Matrix β β ℂ) :
    adjointMap K Xᴴ = (adjointMap K X)ᴴ := by
  simp only [adjointMap, conjTranspose_sum, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem adjointMap_one [DecidableEq α] [DecidableEq β] {K : κ → Matrix β α ℂ}
    (hK : IsTracePreserving K) : adjointMap K 1 = 1 := by
  simp only [adjointMap, Matrix.mul_one]
  exact hK

/-- The Heisenberg-picture map is positive. -/
theorem posSemidef_adjointMap [Finite α] (K : κ → Matrix β α ℂ) {X : Matrix β β ℂ}
    (hX : X.PosSemidef) : (adjointMap K X).PosSemidef :=
  posSemidef_sum _ fun k _ => hX.conjTranspose_mul_mul_same (K k)

/-- Kadison-Schwarz for a trace-preserving Kraus family, with the explicit sum of squares
`Φ(L Lᴴ) - Φ(L) Φ(L)ᴴ = ∑_k B_kᴴ B_k`, `B_k = Lᴴ K_k - K_k Φ(L)ᴴ`. -/
theorem kadisonSchwarz [Fintype α] [DecidableEq α] {K : κ → Matrix β α ℂ} (hK : IsTracePreserving K)
    (L : Matrix β β ℂ) :
    (adjointMap K (L * Lᴴ) - adjointMap K L * (adjointMap K L)ᴴ).PosSemidef := by
  set X := (adjointMap K L)ᴴ with hXdef
  have hsum : ∑ k, (Lᴴ * K k - K k * X)ᴴ * (Lᴴ * K k - K k * X) =
      adjointMap K (L * Lᴴ) - adjointMap K L * X - Xᴴ * adjointMap K Lᴴ +
        Xᴴ * (∑ k, (K k)ᴴ * K k) * X := by
    simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul,
      Matrix.mul_sub, adjointMap, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
      Matrix.mul_assoc]
    abel
  rw [hK, Matrix.mul_one, adjointMap_conjTranspose, ← hXdef, hXdef, conjTranspose_conjTranspose]
    at hsum
  have h : adjointMap K (L * Lᴴ) - adjointMap K L * (adjointMap K L)ᴴ =
      ∑ k, (Lᴴ * K k - K k * X)ᴴ * (Lᴴ * K k - K k * X) := by
    rw [hsum]
    abel
  rw [h]
  exact posSemidef_sum _ fun k _ => posSemidef_conjTranspose_mul_self _

end Adjoint

/-! ### Composition with channels -/

theorem adjointMap_comp {κ μ α β γ : Type*} [Fintype κ] [Fintype μ] [Fintype β] [Fintype γ]
    (K : κ → Matrix γ β ℂ) (L : μ → Matrix β α ℂ) (X : Matrix γ γ ℂ) :
    adjointMap (comp K L) X = adjointMap L (adjointMap K X) := by
  simp only [adjointMap, comp, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_assoc]
  exact Finset.sum_comm

/-- Closure of the test: if `N` obeys the test, so does
`D ∘ N ∘ E` for every pair of channels `E`, `D` (Kadison-Schwarz for `E` and `D`, positivity of
the Heisenberg-picture map of `N`). -/
theorem schwarzTest_comp {κ μ ν α β γ δ : Type*} [Fintype κ] [Fintype μ] [Fintype ν]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [DecidableEq α] [DecidableEq γ]
    {D : ν → Matrix δ γ ℂ} {N : μ → Matrix γ β ℂ} {E : κ → Matrix β α ℂ}
    (hD : IsTracePreserving D) (hN : SchwarzTest N) (hE : IsTracePreserving E) :
    SchwarzTest (comp D (comp N E)) := by
  intro L
  simp only [adjointMap_comp]
  have P1 := kadisonSchwarz hD L
  have P2 := kadisonSchwarz hD Lᴴ
  rw [conjTranspose_conjTranspose, adjointMap_conjTranspose, conjTranspose_conjTranspose] at P2
  have P3 := hN (adjointMap D L)
  have P4 := posSemidef_adjointMap N (P1.add P2)
  have P5 := posSemidef_adjointMap E (P3.add P4)
  have P6 := (kadisonSchwarz hE (adjointMap N (adjointMap D L))).smul
    (show (0 : ℂ) ≤ 2 by norm_num)
  convert P5.add P6 using 1
  simp only [adjointMap_add, adjointMap_sub, adjointMap_smul, smul_sub]
  abel

end DepolarizingThreshold
