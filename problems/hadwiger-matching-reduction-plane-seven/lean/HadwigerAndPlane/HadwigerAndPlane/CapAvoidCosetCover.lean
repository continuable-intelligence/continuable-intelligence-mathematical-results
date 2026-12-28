import HadwigerAndPlane.CapCosetAvoidCount

set_option autoImplicit false

/-!
# Avoided directions meet every other coset

For `S : Finset V` in a finite `ZMod 2`-module `V`, `T_e = {a ∈ S | a + e ∈ S}` and a subgroup
`P` of index `32` (a finset with `0`, closed under `+`), a direction `x ∉ P` with `x ∉ S` and
no point of `T_x` in `P` is avoided by `P`. Under saturation (every subgroup `K` of index `16`
and every `e ∉ K`, `e ∉ S` have a point of `T_e` in `K`), `T_x` meets every coset `δ + P`
with `δ ∉ P` and `δ + x ∉ P`, the thirty cosets other than `P` and `x + P`: in the quotient
by `P` the image of `T_x / ⟨x⟩` is the whole set of fifteen nonzero classes.

* `card_filter_mem_or_add_mem`: for `δ ∉ P` the union `P ∪ (δ + P)` has `2 |P|` points.
* `exists_mem_coset_of_avoid_of_saturated`: an avoided direction `x` has a point of `T_x` in
  every coset `δ + P` with `δ ∉ P`, `δ + x ∉ P`.
* `exists_add_eq_of_avoid_of_saturated`: such `x` is a sum `u + v` with `u ∈ S ∩ (δ + P)` and
  `v ∈ S ∩ (δ + x + P)`.
* `card_filter_avoid_coset_le_card_add`: the avoided directions in one coset `γ + P` number at
  most `|(S ∩ (δ + P)) + (S ∩ (δ + γ + P))|` for every `δ` off `P ∪ (γ + P)`.

No enumeration: one subgroup `P ∪ (δ + P)` of index `16` per coset and the saturation law.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section AvoidCosetCover

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- For `δ ∉ P` the union `P ∪ (δ + P)` of a subgroup and one of its cosets has `2 |P|`
points. -/
theorem card_filter_mem_or_add_mem [Fintype V] [DecidableEq V] {P : Finset V} {δ : V}
    (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) (hδ : δ ∉ P) :
    (univ.filter fun v : V => v ∈ P ∨ v + δ ∈ P).card = 2 * P.card := by
  have hsplit : (univ.filter fun v : V => v ∈ P ∨ v + δ ∈ P) =
      P ∪ P.image (fun u => u + δ) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨v + δ, h, add_add_cancel_two v δ⟩
    · rintro (h | ⟨u, hu, rfl⟩)
      · exact Or.inl h
      · right
        rwa [add_add_cancel_two]
  have hdisj : Disjoint P (P.image fun u => u + δ) := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv'
    apply hδ
    have h := hPadd _ hu _ hv
    rwa [add_add_self_left] at h
  rw [hsplit, card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective δ)]
  ring

/-- Saturation forces an avoided direction into every other coset: if `P` has index `32`,
`x ∉ P`, `x ∉ S` and no point of `T_x` lies in `P`, then for every `δ ∉ P` with `δ + x ∉ P`
some `u ∈ δ + P` has `u ∈ S` and `u + x ∈ S`. -/
theorem exists_mem_coset_of_avoid_of_saturated [Fintype V] {S P : Finset V}
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card) {x δ : V} (hxP : x ∉ P) (hxS : x ∉ S)
    (havoid : ∀ u ∈ P, ¬ (u ∈ S ∧ u + x ∈ S)) (hδ : δ ∉ P) (hδx : δ + x ∉ P) :
    ∃ u, u + δ ∈ P ∧ u ∈ S ∧ u + x ∈ S := by
  classical
  have hK0 : (0 : V) ∈ univ.filter fun v : V => v ∈ P ∨ v + δ ∈ P :=
    mem_filter.2 ⟨mem_univ _, Or.inl hP0⟩
  have hKadd : ∀ a ∈ univ.filter (fun v : V => v ∈ P ∨ v + δ ∈ P),
      ∀ b ∈ univ.filter (fun v : V => v ∈ P ∨ v + δ ∈ P),
        a + b ∈ univ.filter fun v : V => v ∈ P ∨ v + δ ∈ P := by
    intro a ha b hb
    rcases (mem_filter.1 ha).2 with ha' | ha' <;> rcases (mem_filter.1 hb).2 with hb' | hb'
    · exact mem_filter.2 ⟨mem_univ _, Or.inl (hPadd _ ha' _ hb')⟩
    · refine mem_filter.2 ⟨mem_univ _, Or.inr ?_⟩
      have h := hPadd _ ha' _ hb'
      rwa [← add_assoc] at h
    · refine mem_filter.2 ⟨mem_univ _, Or.inr ?_⟩
      have h := hPadd _ ha' _ hb'
      have h2 : a + δ + b = a + b + δ := by abel
      rwa [h2] at h
    · refine mem_filter.2 ⟨mem_univ _, Or.inl ?_⟩
      have h := hPadd _ ha' _ hb'
      have h2 : a + δ + (b + δ) = a + b := by
        calc a + δ + (b + δ) = a + b + (δ + δ) := by abel
          _ = a + b := by rw [add_self_zmod_two, add_zero]
      rwa [h2] at h
  have hKc : Fintype.card V = 16 * (univ.filter fun v : V => v ∈ P ∨ v + δ ∈ P).card := by
    rw [card_filter_mem_or_add_mem hPadd hδ, hV]
    ring
  have hxK : x ∉ univ.filter fun v : V => v ∈ P ∨ v + δ ∈ P := by
    intro hx
    rcases (mem_filter.1 hx).2 with h | h
    · exact hxP h
    · exact hδx (by rwa [add_comm] at h)
  obtain ⟨u, huK, huS, hux⟩ := hsat _ hK0 hKadd hKc x hxK hxS
  rcases (mem_filter.1 huK).2 with h | h
  · exact absurd ⟨huS, hux⟩ (havoid u h)
  · exact ⟨u, h, huS, hux⟩

/-- The sumset form: under saturation an avoided direction `x` of a subgroup `P` of index `32`
is `u + v` with `u ∈ S ∩ (δ + P)` and `v ∈ S ∩ (δ + x + P)` for every `δ ∉ P` with
`δ + x ∉ P`. -/
theorem exists_add_eq_of_avoid_of_saturated [Fintype V] [DecidableEq V] {S P : Finset V}
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card) {x δ : V} (hxP : x ∉ P) (hxS : x ∉ S)
    (havoid : ∀ u ∈ P, ¬ (u ∈ S ∧ u + x ∈ S)) (hδ : δ ∉ P) (hδx : δ + x ∉ P) :
    ∃ u ∈ S.filter (fun a => a + δ ∈ P), ∃ v ∈ S.filter (fun a => a + δ + x ∈ P), u + v = x := by
  obtain ⟨u, huδ, huS, hux⟩ :=
    exists_mem_coset_of_avoid_of_saturated hsat hP0 hPadd hV hxP hxS havoid hδ hδx
  refine ⟨u, mem_filter.2 ⟨huS, huδ⟩, u + x, mem_filter.2 ⟨hux, ?_⟩, add_add_self_left u x⟩
  have h2 : u + x + δ + x = u + δ := by
    calc u + x + δ + x = u + δ + (x + x) := by abel
      _ = u + δ := by rw [add_self_zmod_two, add_zero]
  rwa [h2]

/-- Under saturation the directions avoided by a subgroup `P` of index `32` inside one coset
`γ + P` number at most `|(S ∩ (δ + P)) + (S ∩ (δ + γ + P))|`, for every `δ ∉ P` with
`δ + γ ∉ P`. -/
theorem card_filter_avoid_coset_le_card_add [Fintype V] [DecidableEq V] {S P : Finset V}
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card) {γ δ : V} (hδ : δ ∉ P) (hδγ : δ + γ ∉ P) :
    (univ.filter fun e : V =>
        e ∉ P ∧ e ∉ S ∧ (∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)) ∧ e + γ ∈ P).card ≤
      ((S.filter fun a => a + δ ∈ P) + (S.filter fun a => a + δ + γ ∈ P)).card := by
  refine card_le_card fun e he => ?_
  obtain ⟨heP, heS, hav, heγ⟩ := (mem_filter.1 he).2
  have hδe : δ + e ∉ P := by
    intro h
    apply hδγ
    have h' := hPadd _ h _ heγ
    have h2 : δ + e + (e + γ) = δ + γ := by
      calc δ + e + (e + γ) = δ + γ + (e + e) := by abel
        _ = δ + γ := by rw [add_self_zmod_two, add_zero]
    rwa [h2] at h'
  obtain ⟨u, hu, v, hv, huv⟩ :=
    exists_add_eq_of_avoid_of_saturated hsat hP0 hPadd hV heP heS hav hδ hδe
  refine Finset.mem_add.2 ⟨u, hu, v, mem_filter.2 ⟨(mem_filter.1 hv).1, ?_⟩, huv⟩
  have h1 := hPadd _ (mem_filter.1 hv).2 _ heγ
  have h2 : v + δ + e + (e + γ) = v + δ + γ := by
    calc v + δ + e + (e + γ) = v + δ + γ + (e + e) := by abel
      _ = v + δ + γ := by rw [add_self_zmod_two, add_zero]
  rwa [h2] at h1

end AvoidCosetCover

end HadwigerAndPlane
