import CayleyPGroupTimesTwo.PathRungAll
import CayleyPGroupTimesTwo.FrattiniCentral
import CayleyPGroupTimesTwo.ConjugatePrism

set_option autoImplicit false

/-!
# One odd label at the case `P' ≅ C_p × C_p`, every rank

Let `p` be an odd prime and `P` a finite `p`-group of class three with `|P'| = p²`, so
`γ₃ = ⁅P', P⁆` is central of order `p` (`gamma_three_central`). Let `S` be connected and
`(x, ζ) ∈ S` with `x ∉ Z(P)`. In each case below `hasHamiltonianCycle_of_rung_subgroup` closes with
`N` the normal closure of `x`:

* `hasHamiltonianCycle_of_odd_gamma`: `⁅g, x⁆ ∈ γ₃` for all `g` (e.g. `x ∈ Φ(P)`). Every conjugate
  of `x` is `⁅g, x⁆ x`; `K = C_P(x)`; for `g ∉ K` the commutator `⁅g, x⁆ ≠ 1` generates `γ₃`, so
  `⟨x, g x g⁻¹⟩ ⊇ γ₃ x ⊇ N`.
* `hasHamiltonianCycle_of_odd_not_gamma`: `⁅h, x⁆ ∉ γ₃` for some `h`, and `x ∉ C_P(P')` or
  `γ₃ ≤ ⟨x⟩`. `K` is the pullback of the centralizer of `x γ₃` in `P / γ₃`, proper and containing
  `N`; for `g ∉ K`, `c = ⁅g, x⁆ ∈ P' \ γ₃`; `γ₃ ≤ ⟨x, c⟩` (by `⁅c, x⁆ ≠ 1` when `x ∉ C_P(P')`,
  since `C_{P'}(x) = γ₃`), hence `⟨c⟩ γ₃ = P' ≤ ⟨x, g x g⁻¹⟩`, and `N ≤ ⟨x⟩ P'`.
* `hasHamiltonianCycle_of_odd_label_rung`: the two cases together. What is left for one odd label is
  exactly: `⁅h, x⁆ ∉ γ₃` for some `h`, `x ∈ C_P(P')`, `γ₃ ⊄ ⟨x⟩`.

Uniform in `p`, `P`, `S`; no rank hypothesis, no induction hypothesis, no `decide`, no
enumeration.
-/

namespace CayleyPGroupTimesTwo

open SimpleGraph
open scoped commutatorElement

/-- A nontrivial element of a subgroup of prime order generates it. -/
theorem zpowers_eq_of_card_prime {p : ℕ} (hp : p.Prime) {P : Type} [Group P] [Finite P]
    {W : Subgroup P} (hW : Nat.card W = p) {w : P} (hwW : w ∈ W) (hw1 : w ≠ 1) :
    Subgroup.zpowers w = W := by
  have hzle : Subgroup.zpowers w ≤ W := (Subgroup.zpowers_le).2 hwW
  refine Subgroup.eq_of_le_of_card_ge hzle ?_
  have hdvd : Nat.card (Subgroup.zpowers w) ∣ p := hW ▸ Subgroup.card_dvd_of_le hzle
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1
  · exfalso
    apply hw1
    rw [Nat.card_zpowers, orderOf_eq_one_iff] at h1
    exact h1
  · rw [h1, hW]

/-- The normal closure of `x` lies in every subgroup that contains `x` and every `⁅g, x⁆`. -/
theorem normalClosure_le_of_commutator {P : Type} [Group P] {x : P} {H : Subgroup P}
    (hxH : x ∈ H) (hc : ∀ g : P, ⁅g, x⁆ ∈ H) : Subgroup.normalClosure ({x} : Set P) ≤ H := by
  refine (Subgroup.closure_le H).2 ?_
  intro a ha
  obtain ⟨b, hb, hba⟩ := Group.mem_conjugatesOfSet_iff.1 ha
  rw [Set.mem_singleton_iff] at hb
  rw [hb] at hba
  obtain ⟨c, rfl⟩ := isConj_iff.1 hba
  have heq : c * x * c⁻¹ = ⁅c, x⁆ * x := by rw [commutatorElement_def]; group
  rw [SetLike.mem_coe, heq]
  exact H.mul_mem (hc c) hxH

/-- **An odd label central modulo `γ₃`.** -/
theorem hasHamiltonianCycle_of_odd_gamma {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hxZ : x ∉ Subgroup.center P)
    (hxW : ∀ g : P, ⁅g, x⁆ ∈ ⁅commutator P, (⊤ : Subgroup P)⁆) :
    HasHamiltonianCycle (mulCayley S) := by
  have : Fact p.Prime := ⟨hp⟩
  set W := ⁅commutator P, (⊤ : Subgroup P)⁆ with hWdef
  obtain ⟨hWZ, -, hWcard⟩ := gamma_three_central hp hP hcard hnc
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
  have hNK : N ≤ K := by
    refine normalClosure_le_of_commutator ((hmemK x).2 rfl) (fun g => ?_)
    rw [hmemK]
    exact ((Subgroup.mem_center_iff.1 (hWZ (hxW g))) x)
  refine hasHamiltonianCycle_of_rung_subgroup hp2 hP S hconn x hx N K hxN hNK hKtop ?_
  intro g hg
  set H := Subgroup.closure ({x, g * x * g⁻¹} : Set P) with hHdef
  have hxH : x ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hcH : ⁅g, x⁆ ∈ H := by
    have h1 : g * x * g⁻¹ ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have h2 := H.mul_mem h1 (H.inv_mem hxH)
    rwa [← commutatorElement_def] at h2
  have hc1 : ⁅g, x⁆ ≠ 1 := by
    intro h
    apply hg
    rw [hmemK]
    exact (commutatorElement_eq_one_iff_mul_comm.1 h).symm
  have hWH : W ≤ H := by
    refine le_trans (le_of_eq (zpowers_eq_of_card_prime hp hWcard (hxW g) hc1).symm) ?_
    exact (Subgroup.zpowers_le).2 hcH
  exact normalClosure_le_of_commutator hxH (fun h => hWH (hxW h))

/-- **An odd label not central modulo `γ₃`, outside.** -/
theorem hasHamiltonianCycle_of_odd_not_gamma {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S)
    (hxW : ∃ h : P, ⁅h, x⁆ ∉ ⁅commutator P, (⊤ : Subgroup P)⁆)
    (hor : x ∉ Subgroup.centralizer (commutator P : Set P) ∨
      ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.zpowers x) :
    HasHamiltonianCycle (mulCayley S) := by
  have : Fact p.Prime := ⟨hp⟩
  set W := ⁅commutator P, (⊤ : Subgroup P)⁆ with hWdef
  obtain ⟨hWZ, hWP', hWcard⟩ := gamma_three_central hp hP hcard hnc
  have hcP' : ∀ g h : P, ⁅g, h⁆ ∈ commutator P := by
    intro g h
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
  have hcW : ∀ c : P, c ∈ commutator P → ∀ h : P, ⁅c, h⁆ ∈ W := by
    intro c hc h
    exact Subgroup.commutator_mem_commutator hc (Subgroup.mem_top h)
  set K := (Subgroup.centralizer ({(x : P ⧸ W)} : Set (P ⧸ W))).comap (QuotientGroup.mk' W)
    with hKdef
  have hmemK : ∀ g : P, g ∈ K ↔ ⁅g, x⁆ ∈ W := fun g => mem_comap_centralizer_iff W g x
  have hKtop : K ≠ ⊤ := by
    obtain ⟨h, hh⟩ := hxW
    intro hK
    exact hh ((hmemK h).1 (hK ▸ Subgroup.mem_top h))
  set N := Subgroup.normalClosure ({x} : Set P) with hNdef
  have hxN : x ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton x)
  have hxK : x ∈ K := by
    rw [hmemK, commutatorElement_self]
    exact W.one_mem
  have hNK : N ≤ K := by
    refine normalClosure_le_of_commutator hxK (fun g => ?_)
    rw [hmemK]
    exact hcW _ (hcP' g x) x
  refine hasHamiltonianCycle_of_rung_subgroup hp2 hP S hconn x hx N K hxN hNK hKtop ?_
  intro g hg
  rw [hmemK] at hg
  set c := ⁅g, x⁆ with hcdef
  set H := Subgroup.closure ({x, g * x * g⁻¹} : Set P) with hHdef
  have hxH : x ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hcH : c ∈ H := by
    have h1 : g * x * g⁻¹ ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    have h2 := H.mul_mem h1 (H.inv_mem hxH)
    rwa [← commutatorElement_def] at h2
  have hcP : c ∈ commutator P := hcP' g x
  -- `γ₃ ≤ H`
  have hWH : W ≤ H := by
    rcases hor with hxC | hWx
    · have hcx1 : ⁅c, x⁆ ≠ 1 := by
        intro h1
        apply hxC
        have hJ : commutator P ⊓ Subgroup.centralizer ({x} : Set P) = commutator P := by
          refine eq_of_card_prime_sq hp (N := W) (le_inf hWP' ?_) inf_le_left hWcard hcard
            (u := c) (Subgroup.mem_inf.2 ⟨hcP, ?_⟩) hg
          · intro w hw
            rw [Subgroup.mem_centralizer_iff]
            intro h hh
            rw [Set.mem_singleton_iff] at hh
            rw [hh]
            exact (Subgroup.mem_center_iff.1 (hWZ hw) x)
          · rw [Subgroup.mem_centralizer_iff]
            intro h hh
            rw [Set.mem_singleton_iff] at hh
            rw [hh]
            exact (commutatorElement_eq_one_iff_mul_comm.1 h1).symm
        rw [Subgroup.mem_centralizer_iff]
        intro e he
        have he' : e ∈ commutator P ⊓ Subgroup.centralizer ({x} : Set P) := by
          rw [hJ]
          exact he
        have h2 := Subgroup.mem_centralizer_iff.1 he'.2 x (Set.mem_singleton x)
        exact h2.symm
      have hcxH : ⁅c, x⁆ ∈ H := by
        rw [commutatorElement_def]
        exact H.mul_mem (H.mul_mem (H.mul_mem hcH hxH) (H.inv_mem hcH)) (H.inv_mem hxH)
      refine le_trans (le_of_eq (zpowers_eq_of_card_prime hp hWcard (hcW c hcP x) hcx1).symm) ?_
      exact (Subgroup.zpowers_le).2 hcxH
    · exact hWx.trans ((Subgroup.zpowers_le).2 hxH)
  -- `P' ≤ H`
  have hP'H : commutator P ≤ H := by
    have hJ : commutator P ⊓ H = commutator P :=
      eq_of_card_prime_sq hp (N := W) (le_inf hWP' hWH) inf_le_left hWcard hcard
        (u := c) (Subgroup.mem_inf.2 ⟨hcP, hcH⟩) hg
    rw [← hJ]
    exact inf_le_right
  exact normalClosure_le_of_commutator hxH (fun h => hP'H (hcP' h x))

/-- **One odd label outside at the case.** Let `p` be an odd prime, `P` a finite `p`-group
of class three with `|P'| = p²`, `S` connected, `(x, ζ) ∈ S` with `x ∉ Z(P)`. If `x` is central
modulo `γ₃`, or `x ∉ C_P(P')`, or `γ₃ ≤ ⟨x⟩`, then `mulCayley S` has a Hamiltonian cycle. -/
theorem hasHamiltonianCycle_of_odd_label_rung {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {P : Type}
    [Group P] [Finite P] [DecidableEq P] (hP : IsPGroup p P)
    (hcard : Nat.card (commutator P) = p ^ 2) (hnc : ¬ commutator P ≤ Subgroup.center P)
    (S : Set (P × C2)) (hconn : (mulCayley S).Connected) (x : P)
    (hx : ((x, zeta) : P × C2) ∈ S) (hxZ : x ∉ Subgroup.center P)
    (hor : (∀ g : P, ⁅g, x⁆ ∈ ⁅commutator P, (⊤ : Subgroup P)⁆) ∨
      x ∉ Subgroup.centralizer (commutator P : Set P) ∨
      ⁅commutator P, (⊤ : Subgroup P)⁆ ≤ Subgroup.zpowers x) :
    HasHamiltonianCycle (mulCayley S) := by
  by_cases hxW : ∀ g : P, ⁅g, x⁆ ∈ ⁅commutator P, (⊤ : Subgroup P)⁆
  · exact hasHamiltonianCycle_of_odd_gamma hp hp2 hP hcard hnc S hconn x hx hxZ hxW
  · push Not at hxW
    have hor' := hor.resolve_left (by push Not; exact hxW)
    exact hasHamiltonianCycle_of_odd_not_gamma hp hp2 hP hcard hnc S hconn x hx hxW hor'

end CayleyPGroupTimesTwo
