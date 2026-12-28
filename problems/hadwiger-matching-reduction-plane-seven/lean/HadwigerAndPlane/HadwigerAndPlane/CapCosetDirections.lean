import HadwigerAndPlane.CapBlockingDirections
import HadwigerAndPlane.CapGreedy

set_option autoImplicit false

/-!
# Saturated caps: the coset law in several directions

For `S : Finset V` in a finite ZMod 2-module `V`, `T_d = {a ∈ S | a + d ∈ S}` and
`P(d, e) = capPlanes S d e` (base points of planes of `S` in the directions `d, e`), so
`P(d, d) = T_d`. Saturation at every subgroup of index `16` is the premise of
`thirty_two_mul_card_le_of_avoid`.

* `mul_card_le_cm_of_coset_directions`: outer directions `d i ∉ P` with `P ∩ T_(d i) = ∅` and
  cosets `c i + P` whose cross cosets `c i + c j + P` miss `{0, d i, d j, d i + d j}` and
  `P(d i, d j)` give `k |P| ≤ cm` (the pairs `(c i + p, d i)` form a pair family).
* `mul_card_le_mul_cm_of_coset_directions`: with `|V| = m |P|`, `k |V| ≤ m cm`.
* `card_le_eight_mul_cm_of_four_cosets`: four directions on one subgroup of index `32` give
  `|V| ≤ 8 cm`.
* `exists_mem_coset_of_saturated`: under saturation a subgroup `P` of index `32` avoiding `T_d`
  and `d` meets `T_d` on every coset other than `P` and `d + P` (`P ∪ (v + P)` has index `16`).
* `injective_of_saturated_of_coset_directions`: under saturation the directions of such a family
  at index `32` are pairwise distinct.
* `exists_index_thirty_two_of_card_filter_le`: on the class an outer `d` with `|T_d| ≤ 30` has a
  subgroup of index exactly `32` avoiding `T_d` and `d`.

No enumeration: one pair family indexed by a product, one subgroup of index `16` built from a
coset, and the subgroup of largest size avoiding a set.
-/

namespace HadwigerAndPlane

open Finset

section CosetDirections

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Coset law in several directions: outer `d i ∉ P` with no point of `T_(d i)` in `P` and cosets
`c i + P` whose cross cosets `c i + c j + P` miss `{0, d i, d j, d i + d j}` and `P(d i, d j)`
give `k |P| ≤ cm (capGraph S)`. -/
theorem mul_card_le_cm_of_coset_directions [Finite V] [DecidableEq V] {S P : Finset V}
    {k : ℕ} (d c : Fin k → V) (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hdS : ∀ i, d i ∉ S) (hdP : ∀ i, d i ∉ P) (hT : ∀ i, ∀ u ∈ P, ¬ (u ∈ S ∧ u + d i ∈ S))
    (hcross : ∀ i j, i ≠ j → ∀ u ∈ P,
      c i + c j + u ∉ ({0, d i, d j, d i + d j} : Finset V) ∧
        c i + c j + u ∉ capPlanes S (d i) (d j)) :
    k * P.card ≤ connectedMatchingNumber (capGraph S) := by
  have hkey : ∀ i j : Fin k, ∀ a ∈ P, ∀ b ∈ P, (i, a) ≠ (j, b) →
      (c i + a) + (c j + b) ∉ ({0, d i, d j, d i + d j} : Finset V) ∧
        (c i + a) + (c j + b) ∉ capPlanes S (d i) (d j) := by
    intro i j a ha b hb hne
    have hz : (c i + a) + (c j + b) = c i + c j + (a + b) := by abel
    rw [hz]
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun h => hne (by rw [h])
      have hc : c i + c i + (a + b) = a + b := by rw [add_self_zmod_two (c i), zero_add]
      rw [hc]
      have hu := hPadd a ha b hb
      have hab0 : a + b ≠ 0 := fun h => hab (by
        calc a = a + b + b := (add_add_cancel_two a b).symm
          _ = b := by rw [h, zero_add])
      refine ⟨fun h => ?_, fun h => ?_⟩
      · simp only [mem_insert, mem_singleton] at h
        rcases h with h | h | h | h
        · exact hab0 h
        · exact hdP i (h ▸ hu)
        · exact hdP i (h ▸ hu)
        · rw [add_self_zmod_two (d i)] at h
          exact hab0 h
      · obtain ⟨h1, h2, -⟩ := by simpa only [capPlanes, mem_filter] using h
        exact hT i _ hu ⟨h1, h2⟩
    · exact hcross i j hij (a + b) (hPadd a ha b hb)
  have hd0 : ∀ i, d i ≠ 0 := fun i h => hdP i (h ▸ hP0)
  obtain ⟨F, hF⟩ : ∃ F : Finset (V × V),
      F = ((univ : Finset (Fin k)) ×ˢ P).image fun ip => (c ip.1 + ip.2, d ip.1) := ⟨_, rfl⟩
  have hinj : Set.InjOn (fun ip : Fin k × V => (c ip.1 + ip.2, d ip.1))
      ↑((univ : Finset (Fin k)) ×ˢ P) := by
    rintro ⟨i, a⟩ hia ⟨j, b⟩ hjb h
    by_contra hne
    have ha : a ∈ P := (mem_product.1 (mem_coe.1 hia)).2
    have hb : b ∈ P := (mem_product.1 (mem_coe.1 hjb)).2
    have h1 : c i + a = c j + b := congrArg Prod.fst h
    apply (hkey i j a ha b hb hne).1
    rw [h1, add_self_zmod_two (c j + b)]
    exact mem_insert_self _ _
  have hcard : F.card = k * P.card := by
    rw [hF, card_image_of_injOn hinj, card_product, card_univ, Fintype.card_fin]
  have hfam : IsPairFamily S (univ.image d) F := by
    refine ⟨fun p hp => ?_, fun p hp q hq hpq => ?_⟩
    · rw [hF] at hp
      obtain ⟨⟨i, a⟩, -, rfl⟩ := mem_image.1 hp
      exact mem_image_of_mem d (mem_univ i)
    · rw [hF] at hp hq
      obtain ⟨⟨i, a⟩, hia, rfl⟩ := mem_image.1 hp
      obtain ⟨⟨j, b⟩, hjb, rfl⟩ := mem_image.1 hq
      have ha : a ∈ P := (mem_product.1 hia).2
      have hb : b ∈ P := (mem_product.1 hjb).2
      have hne : (i, a) ≠ (j, b) := fun h => hpq (by rw [h])
      obtain ⟨h1, h2⟩ := hkey i j a ha b hb hne
      change c j + b ∉ ({c i + a, c i + a + d i, c i + a + d j, c i + a + d i + d j} : Finset V) ∧
        (c i + a) + (c j + b) ∉ capPlanes S (d i) (d j)
      refine ⟨fun hmem => h1 ?_, h2⟩
      simp only [mem_insert, mem_singleton] at hmem ⊢
      rcases hmem with h | h | h | h
      · left
        rw [h, add_self_zmod_two (c i + a)]
      · right; left
        rw [h, add_add_self_left]
      · right; right; left
        rw [h, add_add_self_left]
      · right; right; right
        rw [h, add_assoc (c i + a) (d i) (d j), add_add_self_left]
  have hD : ∀ e ∈ univ.image d, e ≠ 0 ∧ e ∉ S := by
    intro e he
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    exact ⟨hd0 i, hdS i⟩
  have h := le_cm_of_pairFamily hD hfam
  rw [hcard] at h
  exact h

/-- With `|V| = m |P|` the coset law in several directions gives `k |V| ≤ m cm (capGraph S)`. -/
theorem mul_card_le_mul_cm_of_coset_directions [Fintype V] [DecidableEq V] {S P : Finset V}
    {k m : ℕ} (d c : Fin k → V) (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = m * P.card)
    (hdS : ∀ i, d i ∉ S) (hdP : ∀ i, d i ∉ P) (hT : ∀ i, ∀ u ∈ P, ¬ (u ∈ S ∧ u + d i ∈ S))
    (hcross : ∀ i j, i ≠ j → ∀ u ∈ P,
      c i + c j + u ∉ ({0, d i, d j, d i + d j} : Finset V) ∧
        c i + c j + u ∉ capPlanes S (d i) (d j)) :
    k * Fintype.card V ≤ m * connectedMatchingNumber (capGraph S) := by
  have h := mul_card_le_cm_of_coset_directions d c hP0 hPadd hdS hdP hT hcross
  rw [hV]
  calc k * (m * P.card) = m * (k * P.card) := by ring
    _ ≤ m * connectedMatchingNumber (capGraph S) := Nat.mul_le_mul_left m h

/-- Four directions on one subgroup of index `32` with cross cosets off the planes give
`|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_four_cosets [Fintype V] [DecidableEq V] {S P : Finset V}
    (d c : Fin 4 → V) (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card)
    (hdS : ∀ i, d i ∉ S) (hdP : ∀ i, d i ∉ P) (hT : ∀ i, ∀ u ∈ P, ¬ (u ∈ S ∧ u + d i ∈ S))
    (hcross : ∀ i j, i ≠ j → ∀ u ∈ P,
      c i + c j + u ∉ ({0, d i, d j, d i + d j} : Finset V) ∧
        c i + c j + u ∉ capPlanes S (d i) (d j)) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h := mul_card_le_cm_of_coset_directions d c hP0 hPadd hdS hdP hT hcross
  omega

/-- Index-`32` coset law: under saturation at every subgroup of index `16`, a subgroup `P` with
`|V| = 32 |P|`, `d ∉ S`, `d ∉ P` and no point of `T_d` meets `T_d` on every coset `v + P` with
`v ∉ P` and `v + d ∉ P`. -/
theorem exists_mem_coset_of_saturated [Fintype V] {S P : Finset V}
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card) {d : V} (hdS : d ∉ S) (hdP : d ∉ P)
    (hT : ∀ u ∈ P, ¬ (u ∈ S ∧ u + d ∈ S)) {v : V} (hvP : v ∉ P) (hvd : v + d ∉ P) :
    ∃ u ∈ P, v + u ∈ S ∧ v + u + d ∈ S := by
  classical
  have hdisj : Disjoint P (P.image fun p => v + p) := by
    refine disjoint_left.2 fun x hxP hxI => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hxI
    have h := hPadd _ hxP p hp
    rw [add_assoc, add_self_zmod_two, add_zero] at h
    exact hvP h
  have hcardK : (P ∪ P.image fun p => v + p).card = 2 * P.card := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_right_injective v), two_mul]
  have hK0 : (0 : V) ∈ P ∪ P.image fun p => v + p := mem_union_left _ hP0
  have hKadd : ∀ x ∈ P ∪ P.image (fun p => v + p), ∀ y ∈ P ∪ P.image (fun p => v + p),
      x + y ∈ P ∪ P.image fun p => v + p := by
    intro x hx y hy
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
    · exact mem_union_left _ (hPadd x hx y hy)
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
      exact mem_union_right _ (mem_image.2 ⟨x + q, hPadd x hx q hq, by abel⟩)
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      exact mem_union_right _ (mem_image.2 ⟨p + y, hPadd p hp y hy, by abel⟩)
    · obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
      refine mem_union_left _ ?_
      have hpq : v + p + (v + q) = p + q := by
        calc v + p + (v + q) = (v + v) + (p + q) := by abel
          _ = p + q := by rw [add_self_zmod_two, zero_add]
      rw [hpq]
      exact hPadd p hp q hq
  have hdK : d ∉ P ∪ P.image fun p => v + p := by
    intro h
    rcases mem_union.1 h with h | h
    · exact hdP h
    · obtain ⟨p, hp, hpd⟩ := mem_image.1 h
      apply hvd
      rw [← hpd, add_add_self_left]
      exact hp
  have h16 : Fintype.card V = 16 * (P ∪ P.image fun p => v + p).card := by
    rw [hV, hcardK]
    ring
  obtain ⟨u, hu, huS, hud⟩ := hsat _ hK0 hKadd h16 d hdK hdS
  rcases mem_union.1 hu with h | h
  · exact absurd ⟨huS, hud⟩ (hT u h)
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 h
    exact ⟨p, hp, huS, hud⟩

/-- Under saturation at index `16` the directions of a coset family on a subgroup of index `32`
are pairwise distinct: a repeated direction `d` needs a cross coset off `P` and `d + P` free of
`P(d, d) = T_d`. -/
theorem injective_of_saturated_of_coset_directions [Fintype V] [DecidableEq V]
    {S P : Finset V} {k : ℕ}
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card) (d c : Fin k → V)
    (hdS : ∀ i, d i ∉ S) (hdP : ∀ i, d i ∉ P) (hT : ∀ i, ∀ u ∈ P, ¬ (u ∈ S ∧ u + d i ∈ S))
    (hcross : ∀ i j, i ≠ j → ∀ u ∈ P,
      c i + c j + u ∉ ({0, d i, d j, d i + d j} : Finset V) ∧
        c i + c j + u ∉ capPlanes S (d i) (d j)) :
    Function.Injective d := by
  intro i j hij
  by_contra hne
  have hw : c i + c j ∉ P := fun h => (hcross i j hne (c i + c j) h).1 (by
    rw [add_self_zmod_two (c i + c j)]
    exact mem_insert_self _ _)
  have hwd : c i + c j + d i ∉ P := fun h => (hcross i j hne _ h).1 (by
    rw [add_add_self_left]
    exact mem_insert_of_mem (mem_insert_self _ _))
  obtain ⟨u, hu, h1, h2⟩ :=
    exists_mem_coset_of_saturated hsat hP0 hPadd hV (hdS i) (hdP i) (hT i) hw hwd
  apply (hcross i j hne u hu).2
  rw [← hij]
  simp only [capPlanes, mem_filter]
  exact ⟨h1, h2, h2, by rw [add_add_cancel_two]; exact h1⟩

/-- On the class (`0 ∉ S`, `8 cm < |V|`, saturation at index `16`) an outer `d` with `|T_d| ≤ 30`
has a subgroup of index exactly `32` with `d ∉ P` and no point of `T_d`. -/
theorem exists_index_thirty_two_of_card_filter_le [Fintype V] [DecidableEq V] {S : Finset V}
    (hS0 : (0 : V) ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S) (hle : (S.filter fun a => a + d ∈ S).card ≤ 30) :
    ∃ P : Finset V, (0 : V) ∈ P ∧ (∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) ∧ d ∉ P ∧
      (∀ u ∈ P, ¬ (u ∈ S ∧ u + d ∈ S)) ∧ Fintype.card V = 32 * P.card := by
  have hA0 : (0 : V) ∉ insert d (S.filter fun a => a + d ∈ S) := by
    rw [mem_insert, not_or]
    exact ⟨fun h => hd0 h.symm, fun h => hS0 (mem_filter.1 h).1⟩
  obtain ⟨P, hP0, hPadd, hPA, hcos⟩ := exists_closed_avoid_cosets hA0
  have hdP : d ∉ P := hPA d (mem_insert_self _ _)
  have hT : ∀ u ∈ P, ¬ (u ∈ S ∧ u + d ∈ S) := fun u hu h =>
    hPA u (mem_insert_of_mem (mem_filter.2 h)) hu
  have h32 := thirty_two_mul_card_le_of_avoid hcm hsat hdS hP0 hPadd hdP hT
  have hcov := card_le_succ_mul_of_cosets hcos
  have hAc := card_insert_le d (S.filter fun a => a + d ∈ S)
  have hle' : (insert d (S.filter fun a => a + d ∈ S)).card + 1 ≤ 32 := by omega
  have hup : Fintype.card V ≤ 32 * P.card := hcov.trans (Nat.mul_le_mul_right _ hle')
  exact ⟨P, hP0, hPadd, hdP, hT, le_antisymm hup h32⟩

end CosetDirections

end HadwigerAndPlane
