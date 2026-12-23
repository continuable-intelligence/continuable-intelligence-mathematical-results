import RotaBinary.FullPXQChN
import RotaBinary.FullPXWitness

/-!
# The full-flat law with a short row, the assembly

* three vectors of row `s` in `P`: `fullPX_good_of_card`;
* exactly two, at the slots `a ≠ b`: rows reindexed by `e = swap 3 s`, the full rows by the
  permutations of `fullPX_perm_of_card`, the short row by `ρ` with `ρ 2 = a`, `ρ 3 = b`
  (`fullPXq_perm_two`); the result is the normalized frame `N`, and `fullPXq_chN` with
  `fullPXq_reindex` gives the placement.

* **`fullPXq_full`**: the full-flat law with a short row.

## decide sites

Only inequalities of numerals of `Fin 4` and `Fin 5` (constant size). No `fin_cases`.
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

/-- Two distinct slots met by a permutation at the slots 2, 3. -/
theorem fullPXq_perm_two (a b : Fin 5) (hab : a ≠ b) :
    ∃ ρ : Equiv.Perm (Fin 5), ρ 2 = a ∧ ρ 3 = b := by
  have hac : a ≠ Equiv.swap 2 a 3 := by
    intro h
    have h' := congrArg (Equiv.swap 2 a) h
    rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at h'
    exact absurd h' (by decide)
  refine ⟨(Equiv.swap 2 a).trans (Equiv.swap (Equiv.swap 2 a 3) b), ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac hab]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left]

open Classical in
/-- (The full-flat law with a short row) **Three full rows and a short row with two vectors in a
flat of dimension three have a placement with independent column normals.** -/
theorem fullPXq_full (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2)
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (s : Fin 4)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (hdim : finrank (ZMod 2) P = 3)
    (hfull : ∀ r, r ≠ s → 3 ≤ (Finset.univ.filter fun k => A r k ∈ P).card)
    (hshort : 2 ≤ (Finset.univ.filter fun k => A s k ∈ P).card) :
    ∃ σ : Fin 4 → Equiv.Perm (Fin 5), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  by_cases h3 : 3 ≤ (Finset.univ.filter fun k => A s k ∈ P).card
  · refine fullPX_good_of_card A hA P hdim fun i => ?_
    by_cases his : i = s
    · rw [his]
      exact h3
    · exact hfull i his
  have h2 : (Finset.univ.filter fun k => A s k ∈ P).card = 2 := by omega
  obtain ⟨a, b, hab, hS⟩ := Finset.card_eq_two.1 h2
  have memS : ∀ k, A s k ∈ P ↔ k = a ∨ k = b := by
    intro k
    have h := Finset.ext_iff.1 hS k
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h
    exact ⟨fun hk => h.1 ⟨Finset.mem_univ _, hk⟩, fun hk => (h.2 hk).2⟩
  obtain ⟨ρ, hρ2, hρ3⟩ := fullPXq_perm_two a b hab
  have hτ : ∀ r : Fin 4, ∃ τ : Equiv.Perm (Fin 5),
      r ≠ s → ∀ k : Fin 3, A r (τ (Fin.natAdd 2 k)) ∈ P := by
    intro r
    by_cases hr : r = s
    · exact ⟨1, fun h => absurd hr h⟩
    · obtain ⟨τ, hτ⟩ := fullPX_perm_of_card _ (hfull r hr)
      exact ⟨τ, fun _ k => (Finset.mem_filter.1 (hτ k)).2⟩
  choose τ hτ using hτ
  let e : Equiv.Perm (Fin 4) := Equiv.swap 3 s
  have he3 : e 3 = s := Equiv.swap_apply_left 3 s
  have hes : ∀ r : Fin 4, r ≠ 3 → e r ≠ s := fun r hr h => hr (e.injective (h.trans he3.symm))
  let π : Fin 4 → Equiv.Perm (Fin 5) := fun r => if r = 3 then ρ else τ (e r)
  have hπ3 : π 3 = ρ := if_pos rfl
  have hπr : ∀ r : Fin 4, r ≠ 3 → π r = τ (e r) := fun r hr => if_neg hr
  have off : ∀ k : Fin 5, k ≠ 2 → k ≠ 3 → A (e 3) (π 3 k) ∉ P := by
    intro k hk2 hk3 hm
    rw [he3, hπ3, memS, ← hρ2, ← hρ3] at hm
    rcases hm with h | h
    · exact hk2 (ρ.injective h)
    · exact hk3 (ρ.injective h)
  have hN : fullPXq_NormN (fun i k => A (e i) (π i k)) P := by
    refine ⟨fun i => (hA (e i)).comp (π i) (π i).injective, hdim, ?_, ?_, ?_,
      off 0 (by decide) (by decide), off 1 (by decide) (by decide),
      off 4 (by decide) (by decide)⟩
    · intro i k
      have hi : i.castSucc ≠ 3 := (Fin.castSucc_lt_last i).ne
      change A (e i.castSucc) (π i.castSucc (Fin.natAdd 2 k)) ∈ P
      rw [hπr _ hi]
      exact hτ _ (hes _ hi) k
    · change A (e 3) (π 3 2) ∈ P
      rw [he3, hπ3, hρ2, memS]
      exact Or.inl rfl
    · change A (e 3) (π 3 3) ∈ P
      rw [he3, hπ3, hρ3, memS]
      exact Or.inr rfl
  exact fullPXq_reindex A e π (fullPXq_chN _ P hN)

end RotaBinary
