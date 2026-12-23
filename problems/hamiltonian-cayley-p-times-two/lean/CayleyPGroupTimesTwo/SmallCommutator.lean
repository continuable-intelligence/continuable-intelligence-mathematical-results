import CayleyPGroupTimesTwo.SubquotientIH
import CayleyPGroupTimesTwo.PrimeCommutator
import CayleyPGroupTimesTwo.Residual

set_option autoImplicit false

/-!
# `Statement` for every `P` with `P'` of exponent `p` and order at most `p²`

`allCayleyHamiltonian_of_small_commutator`: for an odd prime `p` and a finite `p`-group `P` whose
commutator subgroup `P'` has order at most `p²` and exponent dividing `p`, every connected Cayley
graph on `P × ℤ₂` with at least three vertices has a Hamiltonian cycle. No induction hypothesis:
the class `D = {P: |P'| ≤ p², e ^ p = 1 on P'}` is closed under subquotients
(`commutator_of_isSubquotient`), and every case theorem of this project uses its induction
hypothesis
on subquotients only (`CayleyPGroupTimesTwo.SubquotientIH`), so a strong induction on `|P|` inside
`D` closes. The cases are those of `statement_of_residual`: `(1, ζ) ∈ S`, `⟨π(S_odd)⟩ = P`, a
central label, and in the residual case
`|P'| = 1` (impossible: every odd label would be central), `|P'| = p` and `|P'| = p²` (the case,
`hasHamiltonianCycle_of_rung_subq`). Uniform in `p`, `P`, `S`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- **`Statement` on the class `|P'| ≤ p²`, `P'` of exponent `p`.** For every odd prime `p` and
every finite `p`-group `P` whose commutator subgroup has order at most `p²` and satisfies
`e ^ p = 1`, every connected Cayley graph on `P × ℤ₂` with at least three vertices has a
Hamiltonian cycle. -/
theorem allCayleyHamiltonian_of_small_commutator {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      Nat.card (commutator P) ≤ p ^ 2 → (∀ e ∈ commutator P, e ^ p = 1) →
      3 ≤ Fintype.card (P × C2) → AllCayleyHamiltonian (P × C2) := by
  have : Fact p.Prime := ⟨hp⟩
  suffices h : ∀ N, ∀ (P : Type) [Group P] [Fintype P] [DecidableEq P], IsPGroup p P →
      Fintype.card P = N → Nat.card (commutator P) ≤ p ^ 2 → (∀ e ∈ commutator P, e ^ p = 1) →
      3 ≤ Fintype.card (P × C2) → AllCayleyHamiltonian (P × C2) by
    intro P _ _ _ hP hcP heP h3
    exact h _ P hP rfl hcP heP h3
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro P _ _ _ hP hN hcP heP h3 S hconn
    have hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
        Fintype.card Q < Fintype.card P → IsSubquotient Q P → 3 ≤ Fintype.card (Q × C2) →
          AllCayleyHamiltonian (Q × C2) := by
      intro Q _ _ _ hQ hlt hsub h3Q
      obtain ⟨hcQ, heQ⟩ := commutator_of_isSubquotient hsub
      exact ih _ (hN ▸ hlt) Q hQ rfl (hcQ.trans hcP) (heQ p heP) h3Q
    have h3P := three_le_card_of_isPGroup hp hp2 hP h3
    by_cases hz : ((1 : P), zeta) ∈ S
    · exact hasHamiltonianCycle_of_mem_z S hz h3
        (main_pgroup p hp P hP h3P _ (connected_fst S hconn))
    by_cases hodd : Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) = ⊤
    · have hoddc : Odd (Fintype.card P) := by
        obtain ⟨a, ha⟩ := hP.exists_card_eq
        rw [Nat.card_eq_fintype_card] at ha
        rw [ha]
        exact (hp.odd_of_ne_two hp2).pow
      exact hasHamiltonianCycle_of_odd_part S hoddc
        (main_pgroup p hp P hP h3P _ ((connected_iff_closure_eq_top _).2 hodd))
    by_cases hc : ∃ x ∈ S, x.1 ∈ Subgroup.center P ∧ x ≠ 1
    · obtain ⟨⟨t, c⟩, hx, ht, hne⟩ := hc
      rcases C2_eq_one_or_zeta c with rfl | rfl
      · exact hasHamiltonianCycle_of_central_even_subq hP hIH S hconn ht
          (fun h => hne (Prod.ext h rfl)) hx
      · exact hasHamiltonianCycle_of_central_odd hp hp2 hP h3 S hconn ht hx
    push Not at hc
    -- the order of `P'` is `1`, `p` or `p²`
    obtain ⟨k, hk⟩ := (hP.to_subgroup (commutator P)).exists_card_eq
    have hk2 : k ≤ 2 := by
      rw [hk] at hcP
      exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hcP
    interval_cases k
    · -- `P' = 1`: the odd label of a connected `S` would be central
      exfalso
      obtain ⟨⟨x, ε⟩, hxS, hε⟩ := exists_odd_of_connected S hconn
      simp only at hε
      subst hε
      have hbot : commutator P = ⊥ := Subgroup.eq_bot_of_card_eq _ (by rw [hk, pow_zero])
      have hxZ : x ∈ Subgroup.center P := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hm : ⁅g, x⁆ ∈ commutator P := by
          rw [_root_.commutator_def]
          exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x)
        rw [hbot, Subgroup.mem_bot] at hm
        exact commutatorElement_eq_one_iff_mul_comm.1 hm
      exact zeta_ne_one (congrArg Prod.snd (hc _ hxS hxZ))
    · exact hasHamiltonianCycle_of_card_commutator hp hp2 hP (by rw [hk, pow_one]) S hconn hc
    · exact hasHamiltonianCycle_of_rung_subq hp hp2 hP hIH hk heP S hconn hodd hc

end CayleyPGroupTimesTwo
