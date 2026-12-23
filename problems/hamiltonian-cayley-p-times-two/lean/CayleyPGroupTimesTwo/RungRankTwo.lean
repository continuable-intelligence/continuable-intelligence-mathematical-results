import CayleyPGroupTimesTwo.RungOddLabel
import CayleyPGroupTimesTwo.RungTwoLabels
import CayleyPGroupTimesTwo.Residual

set_option autoImplicit false

/-!
# The case `P' ≅ C_p × C_p` at rank two

`hasHamiltonianCycle_of_rung_rank_two` is the residual case of `Statement` (the hypotheses of
`ResidualStatement`) for a finite `p`-group `P` with `|P'| = p²`, `P'` of exponent `p` and
`|P : Φ(P)| = p²` (`d(P) = 2`): `mulCayley S` has a Hamiltonian cycle.

* Class two: `hasHamiltonianCycle_of_class_two`.
* Class three, an odd label `(x, ζ)` (it exists, `x ≠ 1`, `x ∉ Z(P)` by the residual conditions):
  outside `hasHamiltonianCycle_of_odd_label_rung`.
*  (`⁅h, x⁆ ∉ γ₃` for some `h`): then `x ∉ Φ(P)` (`commutatorElement_mem_of_mem_frattini`), and
  `exists_even_pair_of_rank_two` gives an even label `(y, 1) ∈ S` with `⟨x, y⟩ = P` (the odd labels
  generate a proper subgroup `O`, `O Φ(P) < P`; a label outside `O Φ(P)` is even, and the chain
  `Φ(P) < ⟨x⟩ Φ(P) < ⟨x, y⟩ Φ(P)` has no room below `P` when `|P: Φ(P)| = p²`);
  `hasHamiltonianCycle_of_rung_two_labels` closes.

Uniform in `p`, `P`, `S`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- A proper subgroup of a subgroup of a finite `p`-group has at most `1 / p` of its order. -/
theorem mul_card_le_of_lt {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) {H K : Subgroup P} (hHK : H < K) : p * Nat.card H ≤ Nat.card K := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha⟩ := (hP.to_subgroup K).exists_card_eq
  obtain ⟨b, hb⟩ := (hP.to_subgroup H).exists_card_eq
  have hdvd : Nat.card H ∣ Nat.card K := Subgroup.card_dvd_of_le hHK.le
  rw [ha, hb] at hdvd
  have hba : b ≤ a := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 hdvd
  have hne : b ≠ a := by
    intro h
    apply hHK.ne
    exact Subgroup.eq_of_le_of_card_ge hHK.le (by rw [ha, hb, h])
  rw [ha, hb, ← pow_succ']
  exact Nat.pow_le_pow_right hp.pos (by omega)

/-- **Rank two: an odd label outside `Φ(P)` has a generating even partner.** -/
theorem exists_even_pair_of_rank_two {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    (hP : IsPGroup p P) (hd : (frattini P).index = p ^ 2) (S : Set (P × C2))
    (hconn : (mulCayley S).Connected)
    (hodd : Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hxF : x ∉ frattini P) :
    ∃ y : P, ((y, 1) : P × C2) ∈ S ∧ Subgroup.closure {x, y} = ⊤ := by
  set F := frattini P with hFdef
  set O := Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) with hOdef
  have hxO : x ∈ O := Subgroup.subset_closure ⟨(x, zeta), ⟨hx, rfl⟩, rfl⟩
  have hOF : O ⊔ F ≠ ⊤ := fun h => hodd (frattini_nongenerating h)
  -- a label outside `O Φ(P)`; it is even
  obtain ⟨s, hs, hsO⟩ : ∃ s ∈ S, s.1 ∉ O ⊔ F := by
    by_contra hall
    push Not at hall
    apply hOF
    rw [eq_top_iff, ← (connected_iff_closure_eq_top _).1 (connected_fst S hconn),
      Subgroup.closure_le]
    rintro _ ⟨s, hs, rfl⟩
    exact hall s hs
  have hs2 : s.2 = 1 := by
    rcases C2_eq_one_or_zeta s.2 with h | h
    · exact h
    · have hsO' : s.1 ∈ O := Subgroup.subset_closure ⟨s, ⟨hs, h⟩, rfl⟩
      exact absurd ((le_sup_left : O ≤ O ⊔ F) hsO') hsO
  refine ⟨s.1, by rwa [show ((s.1, 1) : P × C2) = s from Prod.ext rfl hs2.symm], ?_⟩
  -- the chain `Φ(P) < ⟨x⟩ Φ(P) < ⟨x, y⟩ Φ(P)`
  set M := Subgroup.closure ({x} : Set P) ⊔ F with hMdef
  set J := Subgroup.closure ({x, s.1} : Set P) ⊔ F with hJdef
  have hFM : F < M := by
    refine lt_of_le_of_ne le_sup_right (fun h => hxF ?_)
    rw [h]
    exact le_sup_left (b := F) (Subgroup.subset_closure (Set.mem_singleton x))
  have hMJ : M < J := by
    refine lt_of_le_of_ne (sup_le_sup_right (Subgroup.closure_mono
      (Set.singleton_subset_iff.2 (Set.mem_insert _ _))) _) (fun h => hsO ?_)
    have hsJ : s.1 ∈ J :=
      le_sup_left (b := F) (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
    rw [← h] at hsJ
    exact sup_le_sup_right ((Subgroup.closure_le O).2 (Set.singleton_subset_iff.2 hxO)) _ hsJ
  have hJ : J = ⊤ := by
    by_contra hJ
    have h1 := mul_card_le_of_lt hp hP hFM
    have h2 := mul_card_le_of_lt hp hP hMJ
    have h3 := mul_card_le_of_lt hp hP (lt_top_iff_ne_top.2 hJ)
    have h4 := F.card_mul_index
    rw [hd] at h4
    rw [Subgroup.card_top] at h3
    have e1 : p * (p * (p * Nat.card F)) ≤ Nat.card P :=
      le_trans (Nat.mul_le_mul_left p (le_trans (Nat.mul_le_mul_left p h1) h2)) h3
    rw [← h4, show Nat.card F * p ^ 2 = 1 * (p * (p * Nat.card F)) by ring] at e1
    have hq : 0 < p * (p * Nat.card F) := Nat.mul_pos hp.pos (Nat.mul_pos hp.pos Nat.card_pos)
    have := Nat.le_of_mul_le_mul_right e1 hq
    exact absurd hp.two_le (by omega)
  exact frattini_nongenerating hJ

/-- **The case `P' ≅ C_p × C_p` at rank two.** -/
theorem hasHamiltonianCycle_of_rung_rank_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (hd : (frattini P).index = p ^ 2) (S : Set (P × C2)) (hconn : (mulCayley S).Connected)
    (hodd : Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤)
    (hc : ∀ x ∈ S, x.1 ∈ Subgroup.center P → x = 1) :
    HasHamiltonianCycle (mulCayley S) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hcen : commutator P ≤ Subgroup.center P
  · exact hasHamiltonianCycle_of_class_two hp hp2 hP hIH hcen hcard hexp S hconn
  obtain ⟨⟨x, ε⟩, hxS, hε⟩ := exists_odd_of_connected S hconn
  simp only at hε
  subst hε
  have hxZ : x ∉ Subgroup.center P := by
    intro h
    have h1 := hc _ hxS h
    exact zeta_ne_one (congrArg Prod.snd h1)
  by_cases hor : (∀ g : P, ⁅g, x⁆ ∈ ⁅commutator P, (⊤ : Subgroup P)⁆) ∨
      x ∉ Subgroup.centralizer (commutator P : Set P) ∨
      ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.zpowers x
  · exact hasHamiltonianCycle_of_odd_label_rung hp hp2 hP hcard hcen S hconn x hxS hxZ hor
  · have hxF : x ∉ frattini P := by
      intro hF
      exact hor (Or.inl (commutatorElement_mem_of_mem_frattini hP hexp hF))
    obtain ⟨y, hy, hgen⟩ := exists_even_pair_of_rank_two hp hP hd S hconn hodd x hxS hxF
    exact hasHamiltonianCycle_of_rung_two_labels hp hp2 hP hIH hcard hexp S hconn x y hxS hy hgen

end CayleyPGroupTimesTwo
