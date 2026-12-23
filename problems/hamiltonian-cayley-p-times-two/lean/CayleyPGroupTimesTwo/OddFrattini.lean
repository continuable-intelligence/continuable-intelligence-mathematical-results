import CayleyPGroupTimesTwo.QuotientPath
import CayleyPGroupTimesTwo.FrattiniCentral

set_option autoImplicit false

/-!
# An odd label in the Frattini subgroup at the case `P' ≅ C_p × C_p`

Let `p` be an odd prime and `P` a finite `p`-group with `|P'| = p²`, `P'` of exponent `p` and `P'`
not central (class three), so `γ₃ = ⁅P', P⁆` is central of order `p` (`gamma_three_central`). Let
`(x, ζ) ∈ S` with `x ∈ Φ(P)`, `x ∉ Z(P)`, and let the even labels of `S` generate `P`.

* `⁅g, x⁆ ∈ γ₃` for every `g` (`commutatorElement_mem_of_mem_frattini`), so every conjugate of `x`
  is `⁅g, x⁆ x`: the normal closure `N` of `x` lies in the centralizer `K = C_P(x)`, a proper
  subgroup.
* For `g ∉ K` the commutator `⁅g, x⁆ = (g x g⁻¹) x⁻¹` is a nontrivial element of `γ₃`, so it
  generates `γ₃`, and `⟨x, g x g⁻¹⟩ ⊇ γ₃ x ⊇ N`.
* `exists_path_of_quotient` gives a Hamiltonian path of `Cay(P / N; even labels)` from `N` whose
  last vertex `g` lies outside `K`; `hasHamiltonianCycle_of_path_rung` closes.

`hasHamiltonianCycle_of_odd_frattini` is uniform in `p`, `P` and `S`; it needs neither `d(P) = 2`
nor the induction hypothesis. No `decide`, no enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- **An odd label in `Φ(P) \ Z(P)` with generating even labels.** -/
theorem hasHamiltonianCycle_of_odd_frattini {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hexp : ∀ e ∈ commutator P, e ^ p = 1)
    (hnc : ¬ commutator P ≤ Subgroup.center P) (S : Set (P × C2)) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hxF : x ∈ frattini P) (hxZ : x ∉ Subgroup.center P)
    (hE : Subgroup.closure (Prod.fst '' {s ∈ S | s.2 = 1}) = ⊤) :
    HasHamiltonianCycle (mulCayley S) := by
  have : Fact p.Prime := ⟨hp⟩
  set W := ⁅commutator P, (⊤ : Subgroup P)⁆ with hWdef
  obtain ⟨hWZ, -, hWcard⟩ := gamma_three_central hp hP hcard hnc
  have hcomm : ∀ g : P, ⁅g, x⁆ ∈ W := commutatorElement_mem_of_mem_frattini hP hexp hxF
  have hconj : ∀ g : P, g * x * g⁻¹ = ⁅g, x⁆ * x := by
    intro g
    rw [commutatorElement_def]
    group
  -- the centralizer `K` of `x` and the normal closure `N` of `x`
  set K := Subgroup.centralizer ({x} : Set P) with hKdef
  have hmemK : ∀ g : P, g ∈ K ↔ x * g = g * x := by
    intro g
    rw [hKdef, Subgroup.mem_centralizer_iff]
    simp
  have hKtop : K ≠ ⊤ := by
    intro h
    apply hxZ
    rw [Subgroup.mem_center_iff]
    intro g
    exact ((hmemK g).1 (h ▸ Subgroup.mem_top g)).symm
  set N := Subgroup.normalClosure ({x} : Set P) with hNdef
  have hxN : x ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton x)
  have hNle : ∀ H : Subgroup P, x ∈ H → W ≤ H → N ≤ H := by
    intro H hxH hWH
    refine (Subgroup.closure_le H).2 ?_
    intro a ha
    obtain ⟨b, hb, hba⟩ := Group.mem_conjugatesOfSet_iff.1 ha
    rw [Set.mem_singleton_iff] at hb
    rw [hb] at hba
    obtain ⟨c, rfl⟩ := isConj_iff.1 hba
    rw [hconj]
    exact H.mul_mem (hWH (hcomm c)) hxH
  have hNK : N ≤ K := by
    refine (Subgroup.closure_le K).2 ?_
    intro a ha
    obtain ⟨b, hb, hba⟩ := Group.mem_conjugatesOfSet_iff.1 ha
    rw [Set.mem_singleton_iff] at hb
    rw [hb] at hba
    obtain ⟨c, rfl⟩ := isConj_iff.1 hba
    rw [SetLike.mem_coe, hmemK, hconj, ← mul_assoc,
      (Subgroup.mem_center_iff.1 (hWZ (hcomm c)) x)]
  -- the path of the quotient
  set E : Set P := Prod.fst '' {s ∈ S | s.2 = 1} with hEdef
  have hE' : Subgroup.closure E ⊔ N = ⊤ := by
    rw [hE, top_sup_eq]
  obtain ⟨n, hn, hcardN, y, hy, hdist, hend⟩ :=
    exists_path_of_quotient hp2 hP N K hNK hKtop E hE'
  have hy' : ∀ j, j + 1 < n → ((y j, 1) : P × C2) ∈ S ∨ ((y j, 1) : P × C2)⁻¹ ∈ S := by
    intro j hj
    rcases hy j hj with h | h
    · obtain ⟨s, ⟨hs, hs2⟩, hs1⟩ := h
      left
      have hseq : s = (y j, 1) := Prod.ext hs1 hs2
      rwa [← hseq]
    · obtain ⟨s, ⟨hs, hs2⟩, hs1⟩ := h
      right
      have hseq : s = ((y j, 1) : P × C2)⁻¹ := Prod.ext (by simpa using hs1) (by simpa using hs2)
      rwa [← hseq]
  -- `N ≤ ⟨x, g x g⁻¹⟩` for the last vertex `g` of the path
  set g := walkProd y (n - 1) with hgdef
  set H := Subgroup.closure ({x, g * x * g⁻¹} : Set P) with hHdef
  have hxH : x ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hcH : ⁅g, x⁆ ∈ H := by
    have h1 : g * x * g⁻¹ ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have h2 := H.mul_mem h1 (H.inv_mem hxH)
    rwa [← commutatorElement_def] at h2
  have hc1 : ⁅g, x⁆ ≠ 1 := by
    intro h
    apply hend
    rw [hmemK]
    exact (commutatorElement_eq_one_iff_mul_comm.1 h).symm
  have hWH : W ≤ H := by
    have hzle : Subgroup.zpowers ⁅g, x⁆ ≤ W := (Subgroup.zpowers_le).2 (hcomm g)
    have hzeq : Subgroup.zpowers ⁅g, x⁆ = W := by
      refine Subgroup.eq_of_le_of_card_ge hzle ?_
      have hdvd : Nat.card (Subgroup.zpowers ⁅g, x⁆) ∣ p :=
        hWcard ▸ Subgroup.card_dvd_of_le hzle
      rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
      · exfalso
        apply hc1
        rw [Nat.card_zpowers, orderOf_eq_one_iff] at h1
        exact h1
      · rw [h1, hWcard]
    rw [← hzeq]
    exact (Subgroup.zpowers_le).2 hcH
  exact hasHamiltonianCycle_of_path_rung hp2 hP S x hx N inferInstance hxN hn hcardN y hy' hdist
    (hNle H hxH hWH)

end CayleyPGroupTimesTwo
