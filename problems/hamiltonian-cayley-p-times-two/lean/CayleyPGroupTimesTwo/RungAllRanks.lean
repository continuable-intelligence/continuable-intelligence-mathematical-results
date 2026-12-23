import CayleyPGroupTimesTwo.SnakeOffCentral
import CayleyPGroupTimesTwo.RungRankTwo

set_option autoImplicit false

/-!
# The case `P' ≅ C_p × C_p` for every rank

`hasHamiltonianCycle_of_rung_offcentral_label`: at the case (`|P'| = p²`, `P'` of exponent `p`,
not central) (an odd label `(x, ζ)` with `x ∈ C_P(P')` and some `⁅h, x⁆ ∉ γ₃`),
under the hypotheses of `ResidualStatement`, `mulCayley S` has a Hamiltonian cycle. Some label
`E ∈ S` has `⁅E.1, x⁆ ∉ γ₃` (the `g` with `⁅g, x⁆ ∈ γ₃` form the subgroup `commPreimage x γ₃`,
which is proper). If `⟨E.1⟩ N ≠ P` (`N` the normal closure of `{x} ∪ P'`)
(`hasHamiltonianCycle_of_snake_offcentral`) closes. Otherwise `⟨E.1, x⟩ Φ(P) = P`, so
`⟨E.1, x⟩ = P`; `E` is even because the odd labels generate a proper subgroup, and
`hasHamiltonianCycle_of_rung_two_labels` closes.

`hasHamiltonianCycle_of_rung`: the residual case of `Statement` with `|P'| = p²` and `P'` of
exponent `p`, every rank: class two by `hasHamiltonianCycle_of_class_two`; outside by
`hasHamiltonianCycle_of_odd_label_rung`; by the theorem above. This is the case
`P' ≅ C_p²` of the ladder for all `P` (the rank hypothesis of `hasHamiltonianCycle_of_rung_rank_two`
is dropped). Uniform in `p`, `P`, `S`; no `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- **The off-central label case, every rank.** -/
theorem hasHamiltonianCycle_of_rung_offcentral_label {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {P : Type} [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (hnc : ¬ commutator P ≤ Subgroup.center P) (S : Set (P × C2))
    (hconn : (mulCayley S).Connected)
    (hodd : Subgroup.closure (Prod.fst '' {x ∈ S | x.2 = zeta}) ≠ ⊤) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S)
    (hxC : x ∈ Subgroup.centralizer (commutator P : Set P))
    (hxW : ∃ h : P, ⁅h, x⁆ ∉ ⁅commutator P, (⊤ : Subgroup P)⁆) :
    HasHamiltonianCycle (mulCayley S) := by
  have : Fact p.Prime := ⟨hp⟩
  set W := ⁅commutator P, (⊤ : Subgroup P)⁆ with hWdef
  have hcP' : ∀ g h : P, ⁅g, h⁆ ∈ commutator P := by
    intro g h
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
  -- a label whose value lies outside `γ₃`
  obtain ⟨E, hE, hEW⟩ : ∃ E ∈ S, ⁅E.1, x⁆ ∉ W := by
    by_contra hall
    push Not at hall
    obtain ⟨h, hh⟩ := hxW
    apply hh
    have hle : Subgroup.closure (Prod.fst '' S) ≤ commPreimage x W := by
      rw [Subgroup.closure_le]
      rintro _ ⟨s, hs, rfl⟩
      exact hall s hs
    rw [(connected_iff_closure_eq_top _).1 (connected_fst S hconn)] at hle
    exact hle (Subgroup.mem_top h)
  by_cases hM : Subgroup.zpowers E.1 ⊔
      Subgroup.normalClosure (insert x (commutator P : Set P)) = ⊤
  · -- `⟨E.1, x⟩ = P`
    set F := frattini P with hFdef
    set H := Subgroup.closure ({x, E.1} : Set P) ⊔ F with hHdef
    have hxH : x ∈ H := le_sup_left (b := F) (Subgroup.subset_closure (Set.mem_insert _ _))
    have hEH : E.1 ∈ H :=
      le_sup_left (b := F) (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hP'H : commutator P ≤ H := (BurnsideBasis.commutator_le_frattini hP).trans le_sup_right
    have hNH : Subgroup.normalClosure (insert x (commutator P : Set P)) ≤ H := by
      refine (Subgroup.closure_le H).2 ?_
      intro a ha
      obtain ⟨b, hb, hba⟩ := Group.mem_conjugatesOfSet_iff.1 ha
      obtain ⟨c, rfl⟩ := isConj_iff.1 hba
      have heq : c * b * c⁻¹ = ⁅c, b⁆ * b := by rw [commutatorElement_def]; group
      rw [SetLike.mem_coe, heq]
      have hbH : b ∈ H := by
        rcases hb with hb | hb
        · rw [hb]
          exact hxH
        · exact hP'H hb
      exact H.mul_mem (hP'H (hcP' c b)) hbH
    have hHtop : H = ⊤ := by
      rw [eq_top_iff, ← hM]
      exact sup_le ((Subgroup.zpowers_le).2 hEH) hNH
    have hgen : Subgroup.closure ({x, E.1} : Set P) = ⊤ := frattini_nongenerating hHtop
    rcases C2_eq_one_or_zeta E.2 with h2 | h2
    · have hy : ((E.1, 1) : P × C2) ∈ S := by
        rwa [show ((E.1, 1) : P × C2) = E from Prod.ext rfl h2.symm]
      exact hasHamiltonianCycle_of_rung_two_labels hp hp2 hP hIH hcard hexp S hconn x E.1 hx hy
        hgen
    · exfalso
      apply hodd
      rw [eq_top_iff, ← hgen, Subgroup.closure_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Subgroup.subset_closure ⟨(z, zeta), ⟨hx, rfl⟩, rfl⟩
      · exact Subgroup.subset_closure ⟨E, ⟨hE, h2⟩, rfl⟩
  · exact hasHamiltonianCycle_of_snake_offcentral hp hp2 hP hcard hnc S hconn x hx hxC E hE hEW hM

/-- **Step: the case `P' ≅ C_p × C_p`, every rank.** The residual case of `Statement` for a
finite `p`-group `P` with `|P'| = p²` and `P'` of exponent `p`. -/
theorem hasHamiltonianCycle_of_rung {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Fintype P] [DecidableEq P] (hP : IsPGroup p P)
    (hIH : ∀ (Q : Type) [Group Q] [Fintype Q] [DecidableEq Q], IsPGroup p Q →
      Fintype.card Q < Fintype.card P → 3 ≤ Fintype.card (Q × C2) →
        AllCayleyHamiltonian (Q × C2))
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected)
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
  · push Not at hor
    obtain ⟨⟨h, hh⟩, hxC, -⟩ := hor
    exact hasHamiltonianCycle_of_rung_offcentral_label hp hp2 hP hIH hcard hexp hcen S hconn hodd
      x hxS hxC ⟨h, hh⟩

end CayleyPGroupTimesTwo
