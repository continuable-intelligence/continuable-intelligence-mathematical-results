import WittePGroupHamiltonian.Statement
import CayleyPGroupTimesTwo.Witte

set_option autoImplicit false

/-!
# Main theorem

`main : Statement` is the theorem `CayleyPGroupTimesTwo.main_pgroup` of the copied module
`CayleyPGroupTimesTwo.Witte`: its type `CayleyPGroupTimesTwo.PGroupStatement` has the same
quantifier prefix and the same bodies of `HasHamiltonianCycle` and `AllCayleyHamiltonian` as
`Statement`, so the two types are equal by unfolding definitions.

The proof of `main_pgroup` (copied, unchanged) follows the cyclic-layer lemma of Maghsoudi,
Marušič and Miraftab (arXiv:2611.13415v1, Lemma 2.4 and Corollary 2.6): `layer_hamiltonian`
proves that a strongly connected layered digraph over a finite `p`-group has a directed
Hamiltonian cycle (induction on the order, for all numbers of layers at once, through a
homomorphism onto `ℤ_p` given by the Burnside basis theorem of the copied library
`BurnsideBasis`), and the case of one layer with the symmetric label set `S ∪ S⁻¹` gives the
undirected Hamiltonian cycle. Where the paper chooses a minimal generating set of the Frattini
quotient, the Lean proof chooses an extremal homomorphism (see the docstring of
`CayleyPGroupTimesTwo.Witte`).
-/

namespace WittePGroupHamiltonian

/-- **Witte's theorem, undirected form.** For every prime `p` and every finite `p`-group `P`
with `|P| ≥ 3`, every connected Cayley graph on `P` has a Hamiltonian cycle. -/
theorem main : Statement :=
  CayleyPGroupTimesTwo.main_pgroup

end WittePGroupHamiltonian
