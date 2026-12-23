import CayleyPGroupTimesTwo.CentralEven
import CayleyPGroupTimesTwo.Reduction

set_option autoImplicit false

/-!
# `Statement` is equivalent to its residual case

`ResidualStatement` is `Statement` restricted to the case that none of the proved steps covers,
with the strong-induction hypothesis on `|P|` made available:

* `z = (1, ζ) ∉ S`;
* `⟨π(S_odd)⟩ ≠ P` (Witte's theorem covers `⟨π(S_odd)⟩ = P`);
* every `x ∈ S` with `π x ∈ Z(P)` is `1` (the cases `(t, ζ) ∈ S`, `t ∈ Z(P)`, and
  `(t, 1) ∈ S`, `1 ≠ t ∈ Z(P)`, are covered);
* every connected Cayley graph on `Q × ℤ₂` with at least three vertices is Hamiltonian for every
  `p`-group `Q` with `|Q| < |P|`.

`statement_of_residual : ResidualStatement → Statement` runs the strong induction on `|P|`;
`residual_of_statement` is the trivial converse, so `statement_iff_residual` holds. The residual
is exactly the content of `Statement` that is still missing; it forces `P` nonabelian (every
generator of a commutative `P` is central).
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **The residual case of `Statement`.** For every odd prime `p` and finite `p`-group `P` such
that `Q × ℤ₂` satisfies the conclusion of `Statement` for every `p`-group `Q` smaller than `P`,
every connected Cayley graph `mulCayley S` on `P × ℤ₂` with at least three vertices, with
`(1, ζ) ∉ S`, `⟨π(S_odd)⟩ ≠ P` and no element `x ≠ 1` of `S` with `π x ∈ Z(P)`, has a Hamiltonian
cycle. -/
def ResidualStatement : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 →
    ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      (∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
        Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
          AllCayleyHamiltonian (Q × C2)) →
      3 ≤ Fintype.card (P × C2) →
      ∀ S : Set (P × C2), (mulCayley S).Connected → ((1 : P), zeta) ∉ S →
        Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤ →
        (∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1) →
        HasHamiltonianCycle (mulCayley S)

/-- The projection of a generating set of `P × ℤ₂` generates `P`. -/
theorem connected_fst {P : Type} [Group P] (S : Set (P × C2)) (hconn : (mulCayley S).Connected) :
    (mulCayley (Prod.fst '' S)).Connected := by
  have h : (Prod.fst '' S : Set P) = MonoidHom.fst P C2 '' S := rfl
  rw [connected_iff_closure_eq_top, h, ← MonoidHom.map_closure,
    (connected_iff_closure_eq_top S).1 hconn, ← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.2 Prod.fst_surjective

/-- **Reduction of `Statement` to its residual case** (strong induction on `|P|`; the cases
`z ∈ S`, `⟨π(S_odd)⟩ = P`, central odd label, central even label are closed
with Witte's theorem `main_pgroup`). -/
theorem statement_of_residual (hres : ResidualStatement) : Statement := by
  intro p hp hp2
  suffices h : ∀ N, ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      Fintype.card P = N → 3 ≤ Fintype.card (P × C2) → AllCayleyHamiltonian (P × C2) by
    intro P _ _ _ hP h3
    exact h _ P hP rfl h3
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro P _ _ _ hP hN h3 S hconn
    have hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
        Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
          AllCayleyHamiltonian (Q × C2) :=
      fun Q _ _ _ hQ hlt h3Q => ih _ (hN ▸ hlt) Q hQ rfl h3Q
    have h3P := three_le_card_of_isPGroup hp hp2 hP h3
    by_cases hz : ((1 : P), zeta) ∈ S
    · exact hasHamiltonianCycle_of_mem_z S hz h3
        (main_pgroup p hp P hP h3P _ (connected_fst S hconn))
    by_cases hodd : Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) = ⊤
    · have hoddc : Odd (Fintype.card P) := by
        have : Fact p.Prime := ⟨hp⟩
        obtain ⟨a, ha⟩ := hP.exists_card_eq
        rw [Nat.card_eq_fintype_card] at ha
        rw [ha]
        exact (hp.odd_of_ne_two hp2).pow
      exact hasHamiltonianCycle_of_odd_part S hoddc
        (main_pgroup p hp P hP h3P _ ((connected_iff_closure_eq_top _).2 hodd))
    by_cases hc : ∃ x ∈ S, x.1 ∈ Subgroup.center P ∧ x ≠ 1
    · obtain ⟨⟨t, c⟩, hx, ht, hne⟩ := hc
      rcases C2_eq_one_or_zeta c with rfl | rfl
      · exact hasHamiltonianCycle_of_central_even hP hIH S hconn ht
          (fun h => hne (Prod.ext h rfl)) hx
      · exact hasHamiltonianCycle_of_central_odd hp hp2 hP h3 S hconn ht hx
    push Not at hc
    exact hres p hp hp2 P hP hIH h3 S hconn hz hodd hc

/-- The residual case is a case of `Statement`. -/
theorem residual_of_statement (h : Statement) : ResidualStatement := by
  intro p hp hp2 P _ _ _ hP _ h3 S hconn _ _ _
  exact h p hp hp2 P hP h3 S hconn

/-- **`Statement` is equivalent to its residual case.** -/
theorem statement_iff_residual : Statement ↔ ResidualStatement :=
  ⟨residual_of_statement, statement_of_residual⟩

end CayleyPGroupTimesTwo
