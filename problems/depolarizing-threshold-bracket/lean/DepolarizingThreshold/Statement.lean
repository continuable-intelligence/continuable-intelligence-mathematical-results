import Mathlib

/-!
# The quantum-capacity threshold of the qubit depolarizing channel

R. G. Ahmed, S. Bhalerao, S. Lee, F. Leditzky, D. Leung, L. Schaeffer and G. Smith, *A depolarizing
choir sings in Gaussian harmony*, arXiv:2609.39747v3, p. 1, write of the threshold `p_th`, the
supremum of the noise `p` for which the quantum capacity of
`D_p(ρ) = (1 - p)ρ + (p/3)(XρX + YρY + ZρZ)` is positive, that it is "not known exactly", between
lower bounds from explicit inner codes and the upper bound `p_th ≤ 1/4` "obtained by a no-cloning
argument".

`Statement` takes the candidate value `1/4`: positive capacity for `0 ≤ p < 1/4` and zero
capacity for `1/4 ≤ p ≤ 1`. Its negation, zero capacity at some `p < 1/4`, narrows the bracket.

Both sides are stated operationally, in codes of one qubit over `m` uses of `D_p`: an encoder `E`
(a channel from one qubit into `m` qubits, any finite trace-preserving Kraus family), the `m` uses
of `D_p`, and a decoder `D` (a channel back to one qubit), judged by the entanglement fidelity.
`PositiveCapacity p`: codes of one qubit with entanglement fidelity arbitrarily close to `1`;
`ZeroCapacity p`: a uniform bound `c' < 1` on the fidelity of every code of one qubit. The two are
complementary (`Sanity.zeroCapacity_iff_not_positiveCapacity`). Their relation to `Q(D_p) > 0` and
`Q(D_p) = 0` is argued in the note.

The channel is `depolarizing p`, with Kraus operators `√(1-p) 1, √(p/3) X, √(p/3) Y, √(p/3) Z`
(total Pauli error rate `p`).
-/

set_option autoImplicit false

open Matrix
open scoped Kronecker ComplexOrder

namespace DepolarizingThreshold

/-! ### General notions -/

section General

variable {κ μ α β γ δ ξ : Type*} [Fintype κ] [Fintype μ] [Fintype α] [Fintype β] [Fintype γ]
  [Fintype δ] [Fintype ξ] [DecidableEq α] [DecidableEq β] [DecidableEq ξ]

/-- The map `ρ ↦ ∑ K_k ρ K_k^*` of a Kraus family. -/
noncomputable def krausMap (K : κ → Matrix β α ℂ) (ρ : Matrix α α ℂ) : Matrix β β ℂ :=
  ∑ k, K k * ρ * (K k)ᴴ

/-- `∑ K_k^* K_k = 1`: the Kraus map preserves the trace. -/
def IsTracePreserving (K : κ → Matrix β α ℂ) : Prop :=
  ∑ k, (K k)ᴴ * K k = 1

/-- The Kraus family of the tensor product of two channels. -/
noncomputable def tensor (K : κ → Matrix β α ℂ) (L : μ → Matrix δ γ ℂ) :
    κ × μ → Matrix (β × δ) (α × γ) ℂ :=
  fun k => K k.1 ⊗ₖ L k.2

/-- The Kraus family of the identity channel on `ℂ^ξ`. -/
def idKraus : Unit → Matrix ξ ξ ℂ := fun _ => 1

/-- The operator `|φ⟩⟨φ|` of a vector. -/
def pure (φ : α → ℂ) : Matrix α α ℂ := vecMulVec φ (star φ)

/-- The Kraus family of the `n`-fold tensor power of a channel: on the basis `Fin n → α` of
`(ℂ^α)^{⊗n}`, the operator of the string `s : Fin n → κ` is `K (s 0) ⊗ ⋯ ⊗ K (s (n-1))`, with
entries `∏ i, K (s i) (y i) (x i)`. -/
def krausPow (K : κ → Matrix β α ℂ) (n : ℕ) : (Fin n → κ) → Matrix (Fin n → β) (Fin n → α) ℂ :=
  fun s => of fun y x => ∏ i, K (s i) (y i) (x i)

end General

/-! ### The qubit depolarizing channel -/

/-- The Pauli matrices `1, X, Y, Z` (indices `0, 1, 2, 3`). -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- The probabilities `(1 - p, p/3, p/3, p/3)` of `1, X, Y, Z`: total Pauli error rate `p`. -/
noncomputable def depolWeight (p : ℝ) : Fin 4 → ℝ := ![1 - p, p / 3, p / 3, p / 3]

/-- The Kraus operators `√(1-p) 1, √(p/3) X, √(p/3) Y, √(p/3) Z` of the depolarizing channel
`D_p(ρ) = (1 - p) ρ + (p/3) (X ρ X + Y ρ Y + Z ρ Z)`. -/
noncomputable def depolarizing (p : ℝ) (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sqrt (depolWeight p k) : ℂ) • pauli k

/-! ### Codes and their entanglement fidelity -/

section Codes

variable {κ μ α β γ : Type*} [Fintype β]

/-- The Kraus family of the composition `K ∘ L` of two channels (first `L`, then `K`): the
operator of the pair `(k, l)` is `K k * L l`. -/
def comp (K : κ → Matrix γ β ℂ) (L : μ → Matrix β α ℂ) : κ × μ → Matrix γ α ℂ :=
  fun k => K k.1 * L k.2

end Codes

/-- The maximally entangled unit vector `Φ = (|00⟩ + |11⟩)/√2` on `ℂ^2 ⊗ ℂ^2` (reference qubit
first). -/
noncomputable def bell : Fin 2 × Fin 2 → ℂ :=
  fun s => if s.1 = s.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0

/-- The entanglement fidelity `F_e(N) = ⟨Φ|(id ⊗ N)(|Φ⟩⟨Φ|)|Φ⟩` of a qubit channel `N`, with `Φ`
the maximally entangled state of a reference qubit and the input qubit. -/
noncomputable def entanglementFidelity {κ : Type*} [Fintype κ]
    (N : κ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  (star bell ⬝ᵥ (krausMap (tensor (idKraus (ξ := Fin 2)) N) (pure bell) *ᵥ bell)).re

/-! ### The statement -/

/-- Positive capacity, operationally: for every `ε > 0` some code of one qubit over `m` uses of
`D_p` (trace-preserving encoder `E` and decoder `D`) has entanglement fidelity at least
`1 - ε`. -/
def PositiveCapacity (p : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (m r s : ℕ) (E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ)
    (D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ),
    IsTracePreserving E ∧ IsTracePreserving D ∧
      1 - ε ≤ entanglementFidelity (comp D (comp (krausPow (depolarizing p) m) E))

/-- Zero capacity, operationally: a constant `c < 1` bounds the entanglement fidelity of every code
of one qubit over any number `m` of uses of `D_p`. -/
def ZeroCapacity (p : ℝ) : Prop :=
  ∃ c : ℝ, c < 1 ∧
    ∀ m r s : ℕ, ∀ E : Fin r → Matrix (Fin m → Fin 2) (Fin 2) ℂ,
      ∀ D : Fin s → Matrix (Fin 2) (Fin m → Fin 2) ℂ,
        IsTracePreserving E → IsTracePreserving D →
          entanglementFidelity (comp D (comp (krausPow (depolarizing p) m) E)) ≤ c

/-- The threshold of the qubit depolarizing channel is `1/4`: the capacity is positive for
`0 ≤ p < 1/4` and vanishes for `1/4 ≤ p ≤ 1`. -/
def Statement : Prop :=
  (∀ p : ℝ, 0 ≤ p → p < 1 / 4 → PositiveCapacity p) ∧
    ∀ p : ℝ, 1 / 4 ≤ p → p ≤ 1 → ZeroCapacity p

end DepolarizingThreshold
