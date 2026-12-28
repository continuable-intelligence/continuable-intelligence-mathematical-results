import HadwigerAndPlane.CapLowCosetDirections
import HadwigerAndPlane.CapAnnihilatorFlat

set_option autoImplicit false

/-!
# One coset of a subgroup of index 32: the sumset count

For `S : Finset V` in a finite ZMod 2-module `V`, `T_e = {a ∈ S | a + e ∈ S}`, a subgroup `P`
(a finset with `0`, closed under `+`) and `δ ∉ P`, write `A = P ∩ S`, `B = S ∩ (δ + P)` and `G`
for the directions `e ∈ δ + P` with `e ∉ S` and no point of `T_e` in `P`.

* `card_le_card_filter_coset_add_card_add`: `δ + P ⊆ G ∪ B ∪ (A + B)`, so
  `|P| ≤ |G| + |B| + |A + B|`.
* `card_le_eight_mul_cm_of_coset_sumset`: at index `32`, with `M` bounding `T_e + T_e` on outer
  directions, `|B| + |A + B| + 3 M < |P|` gives `|V| ≤ 8 cm`.
* `card_le_add_card_add_of_cm_lt`: if `8 cm < |V|`, every subgroup `P` of index `32` and every
  `δ ∉ P` have `|P| ≤ |B| + |A + B| + 3 M`.
* `exists_index_thirty_two_of_lt_two_hundred_fifty_six`: on the class with `M < 256` every outer
  direction `d` has a subgroup of index `32` with `d ∉ P` and no point of `T_d`.

No enumeration: one cover by three sets, the greedy choice of `exists_four_plane_free`, and the
contrapositive of `two_hundred_fifty_six_le_of_index`.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section CosetSumset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- In one coset `δ + P` the directions `e ∉ S` with no point of `T_e` in `P`, the points of
`S ∩ (δ + P)` and the sumset `(P ∩ S) + (S ∩ (δ + P))` cover the coset:
`|P| ≤ |G| + |B| + |A + B|`. -/
theorem card_le_card_filter_coset_add_card_add [Fintype V] [DecidableEq V] {S P : Finset V}
    (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) (δ : V) :
    P.card ≤ ((P.image fun p => δ + p).filter fun e =>
        e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)).card +
      (S.filter fun s => s + δ ∈ P).card +
        ((P.filter fun u => u ∈ S) + S.filter fun s => s + δ ∈ P).card := by
  have hsub : P.image (fun p => δ + p) ⊆
      ((P.image fun p => δ + p).filter fun e => e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)) ∪
        (S.filter fun s => s + δ ∈ P) ∪
          ((P.filter fun u => u ∈ S) + S.filter fun s => s + δ ∈ P) := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 he
    have hδ : δ + p + δ = p := by
      calc δ + p + δ = (δ + δ) + p := by abel
        _ = p := by rw [add_self_zmod_two, zero_add]
    by_cases hG : δ + p ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + (δ + p) ∈ S)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨he, hG⟩))
    · rw [not_and_or] at hG
      rcases hG with hS | hu
      · refine mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨not_not.1 hS, ?_⟩))
        rw [hδ]
        exact hp
      · push Not at hu
        obtain ⟨u, huP, huS, hue⟩ := hu
        refine mem_union_right _ (Finset.mem_add.2 ⟨u, mem_filter.2 ⟨huP, huS⟩, u + (δ + p),
          mem_filter.2 ⟨hue, ?_⟩, add_add_self_left u (δ + p)⟩)
        have hq : u + (δ + p) + δ = u + p := by
          calc u + (δ + p) + δ = u + p + (δ + δ) := by abel
            _ = u + p := by rw [add_self_zmod_two, add_zero]
        rw [hq]
        exact hPadd u huP p hp
  have himg : (P.image fun p => δ + p).card = P.card :=
    card_image_of_injective _ (add_right_injective δ)
  have h1 := card_le_card hsub
  have h2 := card_union_le
    (((P.image fun p => δ + p).filter fun e => e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)) ∪
      (S.filter fun s => s + δ ∈ P))
    ((P.filter fun u => u ∈ S) + S.filter fun s => s + δ ∈ P)
  have h3 := card_union_le
    ((P.image fun p => δ + p).filter fun e => e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S))
    (S.filter fun s => s + δ ∈ P)
  rw [himg] at h1
  omega

/-- The sumset form of the low coset at index `32`: with `M` bounding `T_e + T_e` on outer
directions, a subgroup `P` with `|V| = 32 |P|` and `δ ∉ P` with
`|S ∩ (δ + P)| + |(P ∩ S) + (S ∩ (δ + P))| + 3 M < |P|` give `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_coset_sumset [Fintype V] [DecidableEq V] {S P : Finset V}
    {M : ℕ} (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card) {δ : V} (hδ : δ ∉ P)
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
    (hdef : (S.filter fun s => s + δ ∈ P).card +
      ((P.filter fun u => u ∈ S) + S.filter fun s => s + δ ∈ P).card + 3 * M < P.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hcount := card_le_card_filter_coset_add_card_add (S := S) hPadd δ
  obtain ⟨d, hdG, hdpl⟩ := exists_four_plane_free (S := S)
    (G := (P.image fun p => δ + p).filter fun e => e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S))
    (M := M) (fun e he => hM e (fun h0 => by
      obtain ⟨p, hp, hpe⟩ := mem_image.1 (mem_filter.1 he).1
      apply hδ
      have h1 : δ = p := by
        calc δ = δ + p + p := (add_add_cancel_two δ p).symm
          _ = p := by rw [hpe, h0, zero_add]
      rw [h1]
      exact hp) (mem_filter.1 he).2.1) (by omega)
  have hmem : ∀ i, ∃ p ∈ P, δ + p = d i := fun i => mem_image.1 (mem_filter.1 (hdG i)).1
  choose p hp hdp using hmem
  have hdS : ∀ i, d i ∉ S := fun i => (mem_filter.1 (hdG i)).2.1
  have hT : ∀ i, ∀ u ∈ P, ¬ (u ∈ S ∧ u + d i ∈ S) := fun i => (mem_filter.1 (hdG i)).2.2
  have hd0P : d 0 ∉ P := by
    intro h
    apply hδ
    have h' := hPadd _ h _ (hp 0)
    rwa [← hdp 0, add_assoc, add_self_zmod_two, add_zero] at h'
  have hdd : ∀ i, d i + d 0 ∈ P := by
    intro i
    have e : d i + d 0 = p i + p 0 := by
      rw [← hdp i, ← hdp 0]
      calc δ + p i + (δ + p 0) = (δ + δ) + (p i + p 0) := by abel
        _ = p i + p 0 := by rw [add_self_zmod_two, zero_add]
    rw [e]
    exact hPadd _ (hp i) _ (hp 0)
  exact card_le_eight_mul_cm_of_one_coset d hP0 hPadd hV hd0P hdd hdS hT hdpl

/-- The class law in sumset form: if `8 cm (capGraph S) < |V|`, every subgroup `P` with
`|V| = 32 |P|` and every `δ ∉ P` have `|P| ≤ |S ∩ (δ + P)| + |(P ∩ S) + (S ∩ (δ + P))| + 3 M`. -/
theorem card_le_add_card_add_of_cm_lt [Fintype V] [DecidableEq V] {S P : Finset V} {M : ℕ}
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card) {δ : V} (hδ : δ ∉ P)
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M) :
    P.card ≤ (S.filter fun s => s + δ ∈ P).card +
      ((P.filter fun u => u ∈ S) + S.filter fun s => s + δ ∈ P).card + 3 * M := by
  by_contra h
  have h8 := card_le_eight_mul_cm_of_coset_sumset hP0 hPadd hV hδ hM (by omega)
  omega

/-- On the class (`S` sum-free, `8 cm < |V|`, saturation at every subgroup of index `16`) with
every outer sumset `T_e + T_e` of at most `M < 256` points, every outer direction `d` has a
subgroup `P` of index `32` with `d ∉ P` and no point of `T_d`. -/
theorem exists_index_thirty_two_of_lt_two_hundred_fifty_six [Fintype V] [DecidableEq V]
    {S : Finset V} {M : ℕ} (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    (hM : ∀ e : V, e ≠ 0 → e ∉ S →
      ((S.filter fun a => a + e ∈ S) + (S.filter fun a => a + e ∈ S)).card ≤ M)
    (hM256 : M < 256) {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S) :
    ∃ P : Finset V, (0 : V) ∈ P ∧ (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧ d ∉ P ∧
      (∀ u ∈ P, ¬ (u ∈ S ∧ u + d ∈ S)) ∧ Fintype.card V = 32 * P.card := by
  by_contra hno
  have h := two_hundred_fifty_six_le_of_index hcap hcm hsat hd0 hdS
    (fun P hP0 hPadd hV hdP hT => absurd ⟨P, hP0, hPadd, hdP, hT, hV⟩ hno) hM
  omega

end CosetSumset

end HadwigerAndPlane
