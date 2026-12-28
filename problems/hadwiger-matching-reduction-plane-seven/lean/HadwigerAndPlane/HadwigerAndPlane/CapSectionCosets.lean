import HadwigerAndPlane.CapCliquePartners
import HadwigerAndPlane.CapCompleteSection

set_option autoImplicit false

/-!
# Complete sections of index at most four and the subgroups of index at most eight

For `S : Finset V` in a finite
ZMod 2-module `V`, `T_d = {s ∈ S | s + d ∈ S}`; a subgroup is a finset with `0`, closed under
`+`. The sections of `S` by the subgroups `H` with `m ≤ 4 |H|` are complete when every `d ∈ H`
with `d ≠ 0` and `d ∉ S` has some `s ∈ S ∩ H` with `s + d ∈ S`; with `m = 2 ^ n` this is the
hypothesis on sections in `capBound_of_section_complete`.

* `exists_mem_inter_of_section`: for a subgroup `U` with `m ≤ 8 |U|` and `y ∉ U`, `y ∉ S`,
  some `a ∈ S ∩ U` has `a + y ∈ S`, by the section of the subgroup `U ∪ (U + y)`.
* `not_avoid_of_section`: no outer `d ∉ U` has `U ∩ T_d = ∅`, so the coset law
  `card_le_cm_of_coset` never applies to a subgroup of index at most eight.
* `zero_plane_iff_empty`: for a class of sets with complete sections, the statement "every member
  has an outer `d` and a subgroup `U` with `m ≤ 8 |U|`, `d ∉ U` and `U ∩ T_d = ∅`" holds iff
  the class is empty.
* `card_sub_card_le_mul_of_section`: `|V| - |U| ≤ |S \ U| (|S ∩ U| + 1)`, since every point off
  `S ∪ U` is `a + b` with `a ∈ S ∩ U` and `b ∈ S \ U`.
* At index eight: `7 |U| ≤ (|S ∩ U| + 1) |S|` (`seven_mul_card_le_mul_of_section`), so the
  hypothesis of `two_pow_le_eight_mul_cm_of_subgroup` fails (`not_subgroup_law_of_section`), and
  `64 |S| < 5 |V|` gives `|S ∩ U| ≥ 11` (`eleven_le_card_inter_of_section`).

No enumeration: one section at one vector, and a cover by the sumset of two sections.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Membership in `U ∪ (U + y)`: `w` or `w + y` lies in `U`. -/
theorem mem_union_image_add_iff [DecidableEq V] {U : Finset V} {y w : V} :
    w ∈ U ∪ U.image (fun u => u + y) ↔ w ∈ U ∨ w + y ∈ U := by
  rw [mem_union, mem_image]
  constructor
  · rintro (h | ⟨u, hu, rfl⟩)
    · exact Or.inl h
    · right
      rw [add_assoc, add_self_zmod_two, add_zero]
      exact hu
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨w + y, h, by rw [add_assoc, add_self_zmod_two, add_zero]⟩

/-- `U ∪ (U + y)` is closed under `+` when `U` is. -/
theorem add_mem_union_image_add [DecidableEq V] {U : Finset V} {y : V}
    (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U) :
    ∀ x ∈ U ∪ U.image (fun u => u + y), ∀ z ∈ U ∪ U.image (fun u => u + y),
      x + z ∈ U ∪ U.image (fun u => u + y) := by
  intro x hx z hz
  rw [mem_union_image_add_iff] at hx hz ⊢
  rcases hx with hx | hx <;> rcases hz with hz | hz
  · exact Or.inl (hUadd x hx z hz)
  · right
    rw [add_assoc]
    exact hUadd x hx _ hz
  · right
    rw [add_right_comm]
    exact hUadd _ hx z hz
  · left
    have h := hUadd _ hx _ hz
    rwa [add_add_add_comm, add_self_zmod_two, add_zero] at h

/-- The section of `U ∪ (U + y)`: if the sections by the subgroups `H` with `m ≤ 4 |H|` are
complete, `U` is a subgroup with `m ≤ 8 |U|` and `y ∉ U`, `y ∉ S`, then some `a ∈ S ∩ U` has
`a + y ∈ S`. -/
theorem exists_mem_inter_of_section {S U : Finset V} {m : ℕ} {y : V}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ 4 * H.card →
      ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S)
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U) (hU : m ≤ 8 * U.card)
    (hyU : y ∉ U) (hyS : y ∉ S) : ∃ a ∈ S, a ∈ U ∧ a + y ∈ S := by
  classical
  have hdisj : Disjoint U (U.image fun u => u + y) := by
    refine disjoint_left.2 fun w hwU hwI => hyU ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hwI
    have h := hUadd u hu _ hwU
    rwa [← add_assoc, add_self_zmod_two, zero_add] at h
  have hcard : (U ∪ U.image fun u => u + y).card = 2 * U.card := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective y)]
    ring
  have hy0 : y ≠ 0 := fun h => hyU (h ▸ hU0)
  have hyH : y ∈ U ∪ U.image fun u => u + y :=
    mem_union_image_add_iff.2 (Or.inr (by rw [add_self_zmod_two]; exact hU0))
  obtain ⟨s, hs, hsH, hsy⟩ := hsec _ (mem_union_left _ hU0) (add_mem_union_image_add hUadd)
    (by rw [hcard]; omega) y hyH hy0 hyS
  rcases mem_union_image_add_iff.1 hsH with h | h
  · exact ⟨s, hs, h, hsy⟩
  · exact ⟨s + y, hsy, h, by rw [add_assoc, add_self_zmod_two, add_zero]; exact hs⟩

/-- With complete sections of index at most four, no outer `d ∉ U` has `U ∩ T_d = ∅` for a
subgroup `U` with `m ≤ 8 |U|`: the hypotheses of the coset law `card_le_cm_of_coset` fail. -/
theorem not_avoid_of_section {S U : Finset V} {m : ℕ} {d : V}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ 4 * H.card →
      ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U) (hU : m ≤ 8 * U.card)
    (hdS : d ∉ S) (hdU : d ∉ U) : ¬ ∀ u ∈ U, ¬ (u ∈ S ∧ u + d ∈ S) := fun hT => by
  obtain ⟨a, ha, haU, had⟩ := exists_mem_inter_of_section hsec hU0 hUadd hU hdU hdS
  exact hT a haU ⟨ha, had⟩

/-- For a class `P` of sets whose sections by the subgroups `H` with `m ≤ 4 |H|` are complete,
"every member has a subgroup `U` with `m ≤ 8 |U|` and an outer `d ∉ U` with `U ∩ T_d = ∅`"
holds iff no set is in the class. -/
theorem zero_plane_iff_empty {m : ℕ} (P : Finset V → Prop)
    (hP : ∀ S, P S → ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) →
      m ≤ 4 * H.card → ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S) :
    (∀ S, P S → ∃ U : Finset V, ∃ d : V, (0 : V) ∈ U ∧ (∀ x ∈ U, ∀ z ∈ U, x + z ∈ U) ∧
      m ≤ 8 * U.card ∧ d ∉ S ∧ d ∉ U ∧ ∀ u ∈ U, ¬ (u ∈ S ∧ u + d ∈ S)) ↔ ∀ S, ¬ P S := by
  constructor
  · intro h S hS
    obtain ⟨U, d, hU0, hUadd, hU, hdS, hdU, hT⟩ := h S hS
    exact not_avoid_of_section (hP S hS) hU0 hUadd hU hdS hdU hT
  · intro h S hS
    exact absurd hS (h S)

/-- The cover of the complement of a subgroup `U` with `m ≤ 8 |U|`, for complete sections of
index at most four: `|V| - |U| ≤ |S \ U| (|S ∩ U| + 1)`. -/
theorem card_sub_card_le_mul_of_section [Fintype V] [DecidableEq V] {S U : Finset V} {m : ℕ}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ 4 * H.card →
      ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S)
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U) (hU : m ≤ 8 * U.card) :
    Fintype.card V - U.card ≤ (S \ U).card * ((S ∩ U).card + 1) := by
  have hcov : (univ : Finset V) \ U ⊆
      (S \ U) ∪ ((S ∩ U) ×ˢ (S \ U)).image (fun p => p.1 + p.2) := by
    intro y hy
    have hyU : y ∉ U := (mem_sdiff.1 hy).2
    by_cases hyS : y ∈ S
    · exact mem_union_left _ (mem_sdiff.2 ⟨hyS, hyU⟩)
    · obtain ⟨a, ha, haU, hay⟩ := exists_mem_inter_of_section hsec hU0 hUadd hU hyU hyS
      have hb : a + y ∉ U := fun h => hyU (by
        have h2 := hUadd a haU _ h
        rwa [add_add_self_left] at h2)
      exact mem_union_right _ (mem_image.2 ⟨(a, a + y),
        mem_product.2 ⟨mem_inter.2 ⟨ha, haU⟩, mem_sdiff.2 ⟨hay, hb⟩⟩, add_add_self_left a y⟩)
  have h1 := card_le_card hcov
  rw [card_univ_sdiff] at h1
  have h2 := card_union_le (S \ U) (((S ∩ U) ×ˢ (S \ U)).image fun p => p.1 + p.2)
  have h3 : (((S ∩ U) ×ˢ (S \ U)).image fun p => p.1 + p.2).card ≤
      (S ∩ U).card * (S \ U).card := card_image_le.trans (card_product _ _).le
  have h4 : (S \ U).card * ((S ∩ U).card + 1) = (S \ U).card + (S ∩ U).card * (S \ U).card := by
    ring
  rw [h4]
  generalize (S ∩ U).card * (S \ U).card = P at h3 ⊢
  omega

/-- At index eight, complete sections of index at most four give `7 |U| ≤ (|S ∩ U| + 1) |S|`. -/
theorem seven_mul_card_le_mul_of_section [Fintype V] [DecidableEq V] {S U : Finset V} {m : ℕ}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ 4 * H.card →
      ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S)
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U)
    (hU8 : Fintype.card V = 8 * U.card) (hm : m ≤ Fintype.card V) :
    7 * U.card ≤ ((S ∩ U).card + 1) * S.card := by
  have h := card_sub_card_le_mul_of_section hsec hU0 hUadd (hm.trans hU8.le)
  have h2 : (S \ U).card * ((S ∩ U).card + 1) ≤ S.card * ((S ∩ U).card + 1) :=
    Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
  have h3 : S.card * ((S ∩ U).card + 1) = ((S ∩ U).card + 1) * S.card := mul_comm _ _
  rw [hU8] at h
  generalize (S \ U).card * ((S ∩ U).card + 1) = A at h h2
  generalize ((S ∩ U).card + 1) * S.card = B at h3 ⊢
  omega

/-- At index eight, with `|V| = 2 ^ n` and complete sections of index at most four, the
hypothesis `(|S ∩ U| + 1) |S| + 2 ^ (n - 2) ≤ 2 ^ n` of
`two_pow_le_eight_mul_cm_of_subgroup` fails. -/
theorem not_subgroup_law_of_section [Fintype V] [DecidableEq V] {S U : Finset V} {n : ℕ}
    (hn : 3 ≤ n) (hV : Fintype.card V = 2 ^ n)
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → 2 ^ n ≤ 4 * H.card →
      ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S)
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U) (hU8 : 2 ^ n = 8 * U.card) :
    ¬ (((S.filter fun s => s ∈ U).card + 1) * S.card + 2 ^ (n - 2) ≤ 2 ^ n) := by
  have h7 := seven_mul_card_le_mul_of_section hsec hU0 hUadd (hV.trans hU8) hV.ge
  rw [filter_mem_eq_inter]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have h8 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  have h4 : 2 ^ (k + 3 - 2) = 2 * 2 ^ k := by
    rw [show k + 3 - 2 = k + 1 by omega]
    ring
  have hpos : 0 < U.card := card_pos.2 ⟨0, hU0⟩
  rw [h4, h8]
  rw [h8] at hU8
  generalize ((S ∩ U).card + 1) * S.card = B at h7 ⊢
  omega

/-- At index eight, with `64 |S| < 5 |V|` and complete sections of index at most four, every
subgroup `U` with `|V| = 8 |U|` holds at least `11` points of `S`. -/
theorem eleven_le_card_inter_of_section [Fintype V] [DecidableEq V] {S U : Finset V} {m : ℕ}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ 4 * H.card →
      ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S)
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U)
    (hU8 : Fintype.card V = 8 * U.card) (hm : m ≤ Fintype.card V)
    (hband : 64 * S.card < 5 * Fintype.card V) : 11 ≤ (S ∩ U).card := by
  have h7 := seven_mul_card_le_mul_of_section hsec hU0 hUadd hU8 hm
  rcases Nat.lt_or_ge (S ∩ U).card 11 with hlt | hge
  · exfalso
    have h2 : ((S ∩ U).card + 1) * S.card ≤ 11 * S.card := Nat.mul_le_mul_right _ (by omega)
    rw [hU8] at hband
    generalize ((S ∩ U).card + 1) * S.card = B at h7 h2
    omega
  · exact hge

end HadwigerAndPlane
