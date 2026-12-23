import CayleyPGroupTimesTwo.CoherentLadder

set_option autoImplicit false

/-!
# The ladder pair law against the base cycle

* **`hasHamiltonianCycle_of_ladder_pair`**: a Hamiltonian cycle `ℓ` of the quotient (one cycle,
  any voltage) and a coherent ladder on it whose switched labelling `ℓ'` is again one cycle; if
  the ladder value `Π_i r i (ℓ (w (i + 1)))⁻¹` is `≠ 1`, then `mulCayley S` has a Hamiltonian
  cycle. No hypothesis on `factorVolt ℓ`: either it is `≠ 1` (the base cycle lifts) or it is `1`
  (the switched cycle lifts, with voltage the ladder value).
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

section LadderPair

variable {G Q : Type} [Group G] [Group Q]

/-- **Ladder pair law against the base cycle.** -/
theorem hasHamiltonianCycle_of_ladder_pair [Fintype G] [Fintype Q] [DecidableEq G]
    (φ : G →* Q) (hφ : Function.Surjective φ) (hker : φ.ker ≤ Subgroup.center G)
    (hp : (Nat.card φ.ker).Prime) (S : Set G) (s : Q → G) (hs : ∀ q, φ (s q) = q)
    (ℓ ℓ' : Q → G) (hℓ : ∀ q, ℓ q ∈ S ∨ (ℓ q)⁻¹ ∈ S) (hcyc₀ : IsOneCycle (succMap φ ℓ))
    (m : ℕ) (w : ℕ → Q) (r : ℕ → G)
    (hwper : ∀ i, w (i + m) = w i) (hwinj : ∀ i j, i < m → j < m → w i = w j → i = j)
    (hrung : ∀ i, w i * φ (r i) = w (i + 1) * φ (ℓ (w (i + 1))))
    (hℓw : ∀ i, i < m → ℓ' (w i) = r i) (hℓoff : ∀ q, (∀ i, i < m → w i ≠ q) → ℓ' q = ℓ q)
    (hℓ' : ∀ q, ℓ' q ∈ S ∨ (ℓ' q)⁻¹ ∈ S) (hcyc : IsOneCycle (succMap φ ℓ'))
    (hZ : walkProd (fun i => r i * (ℓ (w (i + 1)))⁻¹) m ≠ 1)
    (h3 : 3 ≤ Fintype.card G) :
    HasHamiltonianCycle (mulCayley S) := by
  by_cases hν : factorVolt φ s hs hker ℓ = 1
  · refine hasHamiltonianCycle_of_ladder_volt φ hφ hker hp S s hs ℓ ℓ' m w r hwper hwinj hrung
      hℓw hℓoff hℓ' hcyc ?_ h3
    rw [hν]
    simpa using hZ
  · exact hasHamiltonianCycle_of_oneCycle φ hφ hker hp S s hs ℓ hℓ hcyc₀ hν h3

end LadderPair

end CayleyPGroupTimesTwo
