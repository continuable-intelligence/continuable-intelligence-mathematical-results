import RotaBinary.Statement

/-!
# A regular relation splits into permutations

`exists_perms_of_regular`: if every `c : κ` is related to exactly `d` elements `S c` and every
`k : κ` lies in exactly `d` of the sets `S c`, then there are `d` permutations `ρ r` of `κ` with
`ρ r c ∈ S c` and `r ↦ ρ r c` injective, so that the values `ρ r c` run through `S c` once each
(Kőnig's edge colouring of a regular bipartite graph). The step is Hall's theorem
(`Finset.all_card_le_biUnion_card_iff_exists_injective`): a set `A` of size `a` meets `d a`
incidences, which lie over `A.biUnion S`, each point of it carrying at most `d`
(`card_le_card_biUnion_of_regular`); the matching is removed and the relation stays regular of
degree `d - 1`.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Hall's condition for a regular relation. -/
theorem card_le_card_biUnion_of_regular (d : ℕ) (hd : 0 < d) (S : κ → Finset κ)
    (hS : ∀ c, (S c).card = d) (hT : ∀ k, (Finset.univ.filter fun c => k ∈ S c).card = d)
    (A : Finset κ) : A.card ≤ (A.biUnion S).card := by
  set U := A.biUnion S with hU
  have h1 : ∀ c ∈ A, (S c).card = ∑ k ∈ U, if k ∈ S c then 1 else 0 := by
    intro c hc
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 (Finset.subset_biUnion_of_mem S hc)]
  have h2 : ∑ c ∈ A, (S c).card = ∑ k ∈ U, (A.filter fun c => k ∈ S c).card := by
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_filter]
  have h3 : ∀ k ∈ U, (A.filter fun c => k ∈ S c).card ≤ d := by
    intro k _
    rw [← hT k]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ A))
  have h4 : d * A.card ≤ d * U.card := by
    calc d * A.card = ∑ c ∈ A, (S c).card := by
          rw [Finset.sum_congr rfl fun c _ => hS c, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ k ∈ U, (A.filter fun c => k ∈ S c).card := h2
      _ ≤ ∑ _k ∈ U, d := Finset.sum_le_sum h3
      _ = d * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact Nat.le_of_mul_le_mul_left h4 hd

/-- **A regular relation is a union of permutations.** -/
theorem exists_perms_of_regular :
    ∀ (d : ℕ) (S : κ → Finset κ), (∀ c, (S c).card = d) →
      (∀ k, (Finset.univ.filter fun c => k ∈ S c).card = d) →
      ∃ ρ : Fin d → Equiv.Perm κ, (∀ r c, ρ r c ∈ S c) ∧
        ∀ c, Function.Injective fun r => ρ r c := by
  intro d
  induction d with
  | zero =>
    intro S _ _
    exact ⟨Fin.elim0, fun r => Fin.elim0 r, fun c r => Fin.elim0 r⟩
  | succ d ih =>
    intro S hS hT
    have hall := card_le_card_biUnion_of_regular (d + 1) (Nat.succ_pos d) S hS hT
    obtain ⟨g, hg, hgS⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective S).1 hall
    have hgb : Function.Bijective g := Finite.injective_iff_bijective.1 hg
    set e : Equiv.Perm κ := Equiv.ofBijective g hgb with he
    have heg : ∀ c, e c = g c := fun c => rfl
    set S' : κ → Finset κ := fun c => (S c).erase (g c) with hS'
    have hS'c : ∀ c, (S' c).card = d := by
      intro c
      simp only [hS']
      rw [Finset.card_erase_of_mem (hgS c), hS c, Nat.add_sub_cancel]
    have hT' : ∀ k, (Finset.univ.filter fun c => k ∈ S' c).card = d := by
      intro k
      have hk : g (e.symm k) = k := by rw [← heg, Equiv.apply_symm_apply]
      have hfil : (Finset.univ.filter fun c => k ∈ S' c) =
          (Finset.univ.filter fun c => k ∈ S c).erase (e.symm k) := by
        ext c
        simp only [hS', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨hne, hkc⟩
          refine ⟨fun h => hne ?_, hkc⟩
          rw [h, hk]
        · rintro ⟨hne, hkc⟩
          refine ⟨fun h => hne ?_, hkc⟩
          rw [← heg] at h
          rw [h, Equiv.symm_apply_apply]
      rw [hfil, Finset.card_erase_of_mem, hT k, Nat.add_sub_cancel]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h := hgS (e.symm k)
      rwa [hk] at h
    obtain ⟨ρ', hρ'S, hρ'i⟩ := ih S' hS'c hT'
    refine ⟨Fin.cons e ρ', fun r c => ?_, fun c => ?_⟩
    · refine Fin.cases ?_ (fun r' => ?_) r
      · simp only [Fin.cons_zero]
        rw [heg]
        exact hgS c
      · have h := hρ'S r' c
        simp only [hS'] at h
        simpa using Finset.mem_of_mem_erase h
    · have hfun : (fun r : Fin (d + 1) => (Fin.cons e ρ' : Fin (d + 1) → Equiv.Perm κ) r c) =
          Fin.cons (e c) (fun r' => ρ' r' c) := by
        funext r
        refine Fin.cases ?_ (fun r' => ?_) r <;> simp
      rw [hfun, Fin.cons_injective_iff]
      refine ⟨?_, hρ'i c⟩
      rintro ⟨r', hr'⟩
      have h := hρ'S r' c
      simp only [hS'] at h
      have hr'' : ρ' r' c = g c := by rw [← heg]; exact hr'
      rw [hr''] at h
      exact (Finset.notMem_erase (g c) (S c)) h

end RotaBinary
