import CayleyPGroupTimesTwo.BlockSnake
import CayleyPGroupTimesTwo.ClassTwo

set_option autoImplicit false

/-!
# The case `P' ≅ C_p × C_p` with a generating odd/even pair of labels

`hasHamiltonianCycle_of_rung_two_labels`: for an odd prime `p` and a finite `p`-group `P` with
`|P'| = p²` and `P'` of exponent `p`, under the strong-induction hypothesis of `ResidualStatement`,
every connected Cayley graph `mulCayley S` on `P × ℤ₂` such that `S` contains an odd label
`(x, ζ)` and an even label `(y, 1)` with `P = ⟨x, y⟩` has a Hamiltonian cycle. Class two is
`hasHamiltonianCycle_of_class_two` (every `S`); class three is
`hasHamiltonianCycle_of_two_labels_rung`. What the case still needs is the
case of `S` without such a pair.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **The case with a generating odd/even pair.** -/
theorem hasHamiltonianCycle_of_rung_two_labels {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (x y : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hy : ((y, 1) : P × C2) ∈ S)
    (hgen : Subgroup.closure {x, y} = ⊤) :
    HasHamiltonianCycle (mulCayley S) := by
  by_cases hcen : commutator P ≤ Subgroup.center P
  · exact hasHamiltonianCycle_of_class_two hp hp2 hP hIH hcen hcard hexp S hconn
  · exact hasHamiltonianCycle_of_two_labels_rung hp hp2 hP hcard hexp hcen S x y hx hy hgen

end CayleyPGroupTimesTwo
