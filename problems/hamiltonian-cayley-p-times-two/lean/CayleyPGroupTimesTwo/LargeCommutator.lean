import CayleyPGroupTimesTwo.SmallCommutator

set_option autoImplicit false

/-!
# `Statement` reduced to the groups with large commutator subgroup

`LargeCommutatorResidual` is `ResidualStatement` restricted to the `p`-groups outside the class
`D = {P: |P'| ≤ p², e ^ p = 1 on P'}`: `P'` of order at least `p³`, or of order `p²` and
cyclic (`P' ≅ C_{p²}`), these being the only `p`-groups outside `D`.
`statement_of_largeCommutatorResidual`: it implies `Statement` (inside `D` the theorem
`allCayleyHamiltonian_of_small_commutator` closes every case).
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **The residual case of `Statement` outside the class `|P'| ≤ p²`, `P'` of exponent `p`.** -/
def LargeCommutatorResidual : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      (∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
        Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
          AllCayleyHamiltonian (Q × C2)) →
      3 ≤ Fintype.card (P × C2) →
      ∀ S : Set (P × C2), (mulCayley S).Connected → ((1 : P), zeta) ∉ S →
        Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤ →
        (∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1) →
        ¬ (Nat.card (commutator P) ≤ p ^ 2 ∧ ∀ e ∈ commutator P, e ^ p = 1) →
        HasHamiltonianCycle (mulCayley S)

/-- **`Statement` from its residual case outside the class `D`.** -/
theorem statement_of_largeCommutatorResidual (h : LargeCommutatorResidual) : Statement := by
  refine statement_of_residual fun p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc => ?_
  by_cases hD : Nat.card (commutator P) ≤ p ^ 2 ∧ ∀ e ∈ commutator P, e ^ p = 1
  · exact allCayleyHamiltonian_of_small_commutator hp hp2 P hP hD.1 hD.2 h3 S hconn
  · exact h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD

/-- The converse: `LargeCommutatorResidual` is a case of `Statement`. -/
theorem largeCommutatorResidual_of_statement (h : Statement) : LargeCommutatorResidual := by
  intro p hp hp2 P _ _ _ hP _ h3 S hconn _ _ _ _
  exact h p hp hp2 P hP h3 S hconn

/-- **`Statement` is equivalent to its residual case outside `D`.** -/
theorem statement_iff_largeCommutatorResidual : Statement ↔ LargeCommutatorResidual :=
  ⟨largeCommutatorResidual_of_statement, statement_of_largeCommutatorResidual⟩

end CayleyPGroupTimesTwo
