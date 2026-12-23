import CayleyPGroupTimesTwo.ExchangeHamSpan

set_option autoImplicit false

/-!
# Assembly of the Hamiltonian span law: `HamSpanCOV → JointCOV`

`HamSpanCOV`: for every case of
`CollisionRemainder` an admissible `N` with the Hamiltonian span law on the quotient
`(P ⧸ N) × C2`. It gives `JointCOV` (through `jointCoverAt_of_hamSpan_gen`), hence `HCovData` and
`Statement`. These are reductions to the hypothesis `HamSpanCOV`.

No enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph

/-- **`HamSpanCOV`**: for every case of `CollisionRemainder` an admissible `N` with the span law
`HamSpanLaw` for `quotMap N`. -/
def HamSpanCOV : Prop :=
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
        ¬ CutSquareConfig p P S → ¬ TwoCosetPlusConfig p P S → ¬ ParallelLadderConfig P S →
        ¬ CollisionConfig p P S →
        ∃ N : Subgroup P, N ≤ Subgroup.center P ∧ Nat.card N = p ∧ N ≠ ⊤ ∧
          ∀ [N.Normal] [Fintype (P ⧸ N)] [DecidableEq (P ⧸ N)], HamSpanLaw p (quotMap N) S

/-- **`HamSpanCOV` gives `JointCOV`.** -/
theorem jointCov_of_hamSpanCov (h : HamSpanCOV) : JointCOV := by
  intro p hp hp2 P _ _ _ hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  obtain ⟨N, hNc, hNp, hNtop, hlaw⟩ := h p hp hp2 P hP hIH h3 S hconn hz hodd hc hD hC hT hL hK
  refine ⟨N, hNc, hNp, hNtop, ?_⟩
  intro _ _ _ s hs hker ℓ hℓ hcyc _
  have hgen : Subgroup.closure S = ⊤ := (connected_iff_closure_eq_top S).1 hconn
  obtain ⟨t, ht⟩ : S.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, Subgroup.closure_empty] at hgen
    have h1 : ∀ x : P × C2, x = 1 := fun x =>
      Subgroup.mem_bot.1 (hgen ▸ Subgroup.mem_top x)
    have : Fintype.card (P × C2) ≤ 1 :=
      Fintype.card_le_one_iff.2 (fun a b => by rw [h1 a, h1 b])
    omega
  have hcard : Nat.card (quotMap N).ker = p := (card_ker_quotMap N).trans hNp
  have hHS := hlaw
  rw [← hcard] at hHS hp hp2 ⊢
  exact jointCoverAt_of_hamSpan_gen (quotMap N) S s hs hker hp (hp.odd_of_ne_two hp2) hgen t ht
    ℓ hℓ hcyc hHS

/-- **Assembly (Hamiltonian span form).** `HamSpanCOV` implies `Statement`. -/
theorem statement_of_hamSpanCov (h : HamSpanCOV) : Statement :=
  statement_of_jointCov (jointCov_of_hamSpanCov h)

end CayleyPGroupTimesTwo
