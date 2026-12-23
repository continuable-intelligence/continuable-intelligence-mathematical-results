import CayleyPGroupTimesTwo.Parity

set_option autoImplicit false

/-!
# Case reductions of `Statement` to Hamiltonian cycles on `P` (K, easy case)

For every finite group `P` of odd order (no `p`-group hypothesis is used here) and every
`S ⊆ P × ℤ₂`, with `S_odd = {x ∈ S : x.2 = ζ}`:

* `hasHamiltonianCycle_mono`: a Hamiltonian cycle of a subgraph is one of the graph.
* `hasHamiltonianCycle_of_odd_part` (K, easy case `⟨c⁻¹(1)⟩ = P`): if `Cay(P; π(S_odd))` has a
  Hamiltonian cycle, then `mulCayley S` has one (all `|P|` edges of the lifted cycle are odd).
* Together with (`hasHamiltonianCycle_of_mem_z`), Witte's theorem on `π(S)` and on
  `π(S_odd)` would dispose of the two cases `z ∈ S` and `⟨π(S_odd)⟩ = P`; the remaining case of
  `Statement` is `z ∉ S` and `⟨π(S_odd)⟩ ≠ P` (step K proper). Witte's theorem is not assumed
  anywhere in this file.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- A Hamiltonian cycle of a subgraph on the same vertex set is a Hamiltonian cycle of the
graph. -/
theorem hasHamiltonianCycle_mono {V : Type} [DecidableEq V] {G G' : SimpleGraph V}
    (h : G ≤ G') (hG : HasHamiltonianCycle G) : HasHamiltonianCycle G' := by
  obtain ⟨a, p, hp⟩ := hG
  exact ⟨a, p.map (Hom.ofLE h), hp.map (f := Hom.ofLE h) Function.bijective_id⟩

/-- **K, easy case.** If `|P|` is odd and the Cayley graph of `P` on the projections of the odd
elements of `S` has a Hamiltonian cycle, then `mulCayley S` on `P × ℤ₂` has one. -/
theorem hasHamiltonianCycle_of_odd_part {P : Type} [Group P] [Fintype P] [DecidableEq P]
    (S : Set (P × C2)) (hodd : Odd (Fintype.card P))
    (h : HasHamiltonianCycle (mulCayley (Prod.fst '' {x ∈ S | x.2 = zeta}))) :
    HasHamiltonianCycle (mulCayley S) :=
  hasHamiltonianCycle_mono (mulCayley_mono (fun _ hx => hx.1))
    (hasHamiltonianCycle_of_all_odd _ hodd (fun _ hx => hx.2) h)

end CayleyPGroupTimesTwo
