import HadwigerAndPlane.CapTwistedMatching

set_option autoImplicit false

/-!
# Rank-one twists read on four sections

For `S, K : Finset V` in a ZMod 2-module `V`, `K` closed under `+` and `c, d, c + d ∉ K`, the
sections of `S` on the cosets `K`, `c + K`, `d + K`, `c + d + K` are read inside `K`:
`D₀ = K ∩ S`, `A = {u ∈ K | u + c ∈ S}`, `B = {u ∈ K | u + d ∈ S}`,
`C = {u ∈ K | u + c + d ∈ S}`, and `twistCover S K c d = B ∪ (D₀ + B) ∪ ((A ∩ C) + (A ∩ C))`.

* `twist_premise_iff`: the premises of `two_mul_card_le_cm_of_twist` at `ℓ ∈ K` hold iff
  `d ∉ S`, `K ∩ T_d = ∅` and `ℓ ∉ twistCover S K c d`; `exists_twist_iff`: some `ℓ ∈ K`
  passes iff `d ∉ S`, `K ∩ T_d = ∅` and `K ⊄ twistCover S K c d`.
* `two_mul_card_le_cm_of_sections`: then `2 |K| ≤ cm (capGraph S)`.
* `mem_add_of_section_complete`, `subset_twistCover_iff`: a complete section `H` holding the
  four cosets puts every `x ∈ K \ B` in `(D₀ + B) ∪ (A + C)`, and there
  `K ⊆ twistCover S K c d` iff `A + C ⊆ twistCover S K c d`.
* `two_mul_card_le_cm_of_card_lt`: the count `|B| + |D₀| |B| + |A ∩ C|² < |K|` gives the twist.
* `two_mul_card_le_cm_of_hole`: `D₀ ∪ B` inside a subgroup `K' ⊆ K`, `A ∩ C` inside one coset
  of `K'` and `ℓ ∈ K \ K'` give the twist.
* `cover_of_lt`: a set with `8 cm < |V|` covers every datum with `|V| ≤ 16 |K|`.

No enumeration: identities in characteristic two, pointwise sums and one count.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section TwistSections

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The cover of the rank-one test, `B ∪ (D₀ + B) ∪ ((A ∩ C) + (A ∩ C))`, with the sections
`D₀ = K ∩ S`, `A = {u ∈ K | u + c ∈ S}`, `B = {u ∈ K | u + d ∈ S}`,
`C = {u ∈ K | u + c + d ∈ S}`. -/
def twistCover [DecidableEq V] (S K : Finset V) (c d : V) : Finset V :=
  K.filter (fun u => u + d ∈ S) ∪
    (K.filter (fun u => u ∈ S) + K.filter (fun u => u + d ∈ S)) ∪
    ((K.filter (fun u => u + c ∈ S) ∩ K.filter (fun u => u + c + d ∈ S)) +
      (K.filter (fun u => u + c ∈ S) ∩ K.filter (fun u => u + c + d ∈ S)))

/-- In characteristic two, `y + a + (y + b) = a + b`. -/
theorem add_add_add_left_zmod_two (y a b : V) : y + a + (y + b) = a + b := by
  rw [add_comm y a, add_comm y b]
  exact add_add_add_right_zmod_two a b y

omit [Module (ZMod 2) V] in
/-- Membership in the cover: `ℓ ∈ B`, or `ℓ = y + z` with `y ∈ D₀`, `z ∈ B`, or `ℓ = y + z` with
`y, z ∈ A ∩ C`. -/
theorem mem_twistCover [DecidableEq V] {S K : Finset V} {c d ℓ : V} :
    ℓ ∈ twistCover S K c d ↔
      (ℓ ∈ K ∧ ℓ + d ∈ S) ∨ (∃ y ∈ K, y ∈ S ∧ ∃ z ∈ K, z + d ∈ S ∧ y + z = ℓ) ∨
        ∃ y ∈ K, y + c ∈ S ∧ y + c + d ∈ S ∧
          ∃ z ∈ K, z + c ∈ S ∧ z + c + d ∈ S ∧ y + z = ℓ := by
  unfold twistCover
  constructor
  · intro h
    rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · exact Or.inl (mem_filter.1 h)
      · obtain ⟨y, hy, z, hz, hyz⟩ := Finset.mem_add.1 h
        exact Or.inr (Or.inl ⟨y, (mem_filter.1 hy).1, (mem_filter.1 hy).2, z,
          (mem_filter.1 hz).1, (mem_filter.1 hz).2, hyz⟩)
    · obtain ⟨y, hy, z, hz, hyz⟩ := Finset.mem_add.1 h
      obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
      obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
      exact Or.inr (Or.inr ⟨y, (mem_filter.1 hy1).1, (mem_filter.1 hy1).2,
        (mem_filter.1 hy2).2, z, (mem_filter.1 hz1).1, (mem_filter.1 hz1).2,
        (mem_filter.1 hz2).2, hyz⟩)
  · rintro (h | ⟨y, hyK, hyS, z, hzK, hzS, hyz⟩ | ⟨y, hyK, hy1, hy2, z, hzK, hz1, hz2, hyz⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 h))
    · exact mem_union_left _ (mem_union_right _ (Finset.mem_add.2
        ⟨y, mem_filter.2 ⟨hyK, hyS⟩, z, mem_filter.2 ⟨hzK, hzS⟩, hyz⟩))
    · exact mem_union_right _ (Finset.mem_add.2
        ⟨y, mem_inter.2 ⟨mem_filter.2 ⟨hyK, hy1⟩, mem_filter.2 ⟨hyK, hy2⟩⟩, z,
          mem_inter.2 ⟨mem_filter.2 ⟨hzK, hz1⟩, mem_filter.2 ⟨hzK, hz2⟩⟩, hyz⟩)

/-- The rank-one premises at `ℓ ∈ K` read on the four sections: they hold iff `d ∉ S`,
`K ∩ T_d = ∅` and `ℓ ∉ twistCover S K c d`. -/
theorem twist_premise_iff [DecidableEq V] {S K : Finset V} {c d ℓ : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hℓ : ℓ ∈ K) :
    ((d ∉ S ∧ d + ℓ ∉ S) ∧ (∀ u ∈ K, u ∈ S → u + d ∉ S ∧ u + d + ℓ ∉ S) ∧
      ∀ u ∈ K, ¬ (u + c ∈ S ∧ u + c + ℓ ∈ S ∧ u + c + d ∈ S ∧ u + c + d + ℓ ∈ S)) ↔
    (d ∉ S ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) ∧ ℓ ∉ twistCover S K c d := by
  rw [mem_twistCover]
  constructor
  · rintro ⟨⟨hd, hdℓ⟩, hT, hP⟩
    refine ⟨⟨hd, fun u hu h => (hT u hu h.1).1 h.2⟩, ?_⟩
    rintro (⟨-, h⟩ | ⟨y, hyK, hyS, z, -, hzd, rfl⟩ | ⟨y, hyK, hy1, hy2, z, -, hz1, hz2, rfl⟩)
    · exact hdℓ (by rw [add_comm]; exact h)
    · apply (hT y hyK hyS).2
      rw [add_add_add_left_zmod_two y d z, add_comm d z]
      exact hzd
    · apply hP y hyK
      refine ⟨hy1, ?_, hy2, ?_⟩
      · rw [add_add_add_left_zmod_two y c z, add_comm c z]
        exact hz1
      · rw [add_assoc y c d, add_add_add_left_zmod_two y (c + d) z, add_comm (c + d) z,
          ← add_assoc z c d]
        exact hz2
  · rintro ⟨⟨hd, hT0⟩, hU⟩
    have hU1 : ¬ (ℓ ∈ K ∧ ℓ + d ∈ S) := fun h => hU (Or.inl h)
    have hU2 : ∀ y ∈ K, y ∈ S → ∀ z ∈ K, z + d ∈ S → y + z ≠ ℓ :=
      fun y hyK hyS z hzK hzd h => hU (Or.inr (Or.inl ⟨y, hyK, hyS, z, hzK, hzd, h⟩))
    have hU3 : ∀ y ∈ K, y + c ∈ S → y + c + d ∈ S → ∀ z ∈ K, z + c ∈ S → z + c + d ∈ S →
        y + z ≠ ℓ := fun y hyK hy1 hy2 z hzK hz1 hz2 h =>
      hU (Or.inr (Or.inr ⟨y, hyK, hy1, hy2, z, hzK, hz1, hz2, h⟩))
    refine ⟨⟨hd, fun h => hU1 ⟨hℓ, by rw [add_comm]; exact h⟩⟩, fun u hu huS =>
      ⟨fun h => hT0 u hu ⟨huS, h⟩, fun h => hU2 u hu huS (u + ℓ) (hKadd u hu ℓ hℓ)
        (by rw [add_right_comm u ℓ d]; exact h) (add_add_self_left u ℓ)⟩, ?_⟩
    rintro u hu ⟨h1, h2, h3, h4⟩
    refine hU3 u hu h1 h3 (u + ℓ) (hKadd u hu ℓ hℓ) ?_ ?_ (add_add_self_left u ℓ)
    · rw [add_right_comm u ℓ c]
      exact h2
    · rw [add_right_comm u ℓ c, add_right_comm (u + c) ℓ d]
      exact h4

/-- Some `ℓ ∈ K` passes the rank-one test iff `d ∉ S`, `K ∩ T_d = ∅` and the cover misses a
point of `K`. -/
theorem exists_twist_iff [DecidableEq V] {S K : Finset V} {c d : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) :
    (∃ ℓ ∈ K, (d ∉ S ∧ d + ℓ ∉ S) ∧ (∀ u ∈ K, u ∈ S → u + d ∉ S ∧ u + d + ℓ ∉ S) ∧
      ∀ u ∈ K, ¬ (u + c ∈ S ∧ u + c + ℓ ∈ S ∧ u + c + d ∈ S ∧ u + c + d + ℓ ∈ S)) ↔
    (d ∉ S ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) ∧ ¬ K ⊆ twistCover S K c d := by
  rw [not_subset]
  constructor
  · rintro ⟨ℓ, hℓ, h⟩
    obtain ⟨h1, h2⟩ := (twist_premise_iff hKadd hℓ).1 h
    exact ⟨h1, ℓ, hℓ, h2⟩
  · rintro ⟨h1, ℓ, hℓ, h2⟩
    exact ⟨ℓ, hℓ, (twist_premise_iff hKadd hℓ).2 ⟨h1, h2⟩⟩

/-- A point of `K` outside the cover, with `d ∉ S` and `K ∩ T_d = ∅`, gives
`2 |K| ≤ cm (capGraph S)`. -/
theorem two_mul_card_le_cm_of_sections [Finite V] [DecidableEq V] {S K : Finset V} {c d ℓ : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hc : c ∉ K) (hd : d ∉ K) (hcd : c + d ∉ K)
    (hdS : d ∉ S) (hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) (hℓ : ℓ ∈ K)
    (hℓU : ℓ ∉ twistCover S K c d) :
    2 * K.card ≤ connectedMatchingNumber (capGraph S) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (twist_premise_iff hKadd hℓ).2 ⟨⟨hdS, hT⟩, hℓU⟩
  exact two_mul_card_le_cm_of_twist hKadd hℓ hc hd hcd h1 h2 h3 h4

/-- A complete section `H` holding the four cosets of `K`: every `x ∈ K` with `x + d ∉ S` is
`y + z` with `y ∈ D₀`, `z ∈ B`, or with `y ∈ A`, `z ∈ C`. -/
theorem mem_add_of_section_complete {S K H : Finset V} {c d x : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hd : d ∉ K)
    (hH : ∀ h ∈ H, h ∈ K ∨ h + c ∈ K ∨ h + d ∈ K ∨ h + c + d ∈ K)
    (hdH : ∀ u ∈ K, u + d ∈ H)
    (hsec : ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hx : x ∈ K) (hxd : x + d ∉ S) :
    (∃ y ∈ K, y ∈ S ∧ ∃ z ∈ K, z + d ∈ S ∧ y + z = x) ∨
      ∃ y ∈ K, y + c ∈ S ∧ ∃ z ∈ K, z + c + d ∈ S ∧ y + z = x := by
  have he0 : x + d ≠ 0 := fun h => hd (by rw [← eq_of_add_eq_zero_of_two h]; exact hx)
  obtain ⟨s, hs, hsH, hse⟩ := hsec _ (hdH x hx) he0 hxd
  rcases hH s hsH with h | h | h | h
  · refine Or.inl ⟨s, h, hs, s + x, hKadd s h x hx, ?_, add_add_self_left s x⟩
    rw [← add_assoc] at hse
    exact hse
  · obtain ⟨u, hu, rfl⟩ : ∃ u ∈ K, s = u + c :=
      ⟨s + c, h, by rw [add_assoc, add_self_zmod_two, add_zero]⟩
    refine Or.inr ⟨u, hu, hs, u + x, hKadd u hu x hx, ?_, add_add_self_left u x⟩
    rw [← add_assoc, add_right_comm u c x] at hse
    exact hse
  · obtain ⟨u, hu, rfl⟩ : ∃ u ∈ K, s = u + d :=
      ⟨s + d, h, by rw [add_assoc, add_self_zmod_two, add_zero]⟩
    rw [add_add_add_right_zmod_two] at hse
    refine Or.inl ⟨u + x, hKadd u hu x hx, hse, u, hu, hs, ?_⟩
    rw [add_comm u x, add_assoc, add_self_zmod_two, add_zero]
  · obtain ⟨u, hu, rfl⟩ : ∃ u ∈ K, s = u + c + d :=
      ⟨s + c + d, h, by rw [add_assoc (s + c + d) c d, add_assoc s c d,
        add_assoc s (c + d) (c + d), add_self_zmod_two, add_zero]⟩
    rw [add_add_add_right_zmod_two, add_right_comm u c x] at hse
    refine Or.inr ⟨u + x, hKadd u hu x hx, hse, u, hu, hs, ?_⟩
    rw [add_comm u x, add_assoc, add_self_zmod_two, add_zero]

/-- On a complete section holding the four cosets, `K` lies in the cover iff the mixed sum
`A + C` does. -/
theorem subset_twistCover_iff [DecidableEq V] {S K H : Finset V} {c d : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hd : d ∉ K)
    (hH : ∀ h ∈ H, h ∈ K ∨ h + c ∈ K ∨ h + d ∈ K ∨ h + c + d ∈ K)
    (hdH : ∀ u ∈ K, u + d ∈ H)
    (hsec : ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S) :
    K ⊆ twistCover S K c d ↔
      K.filter (fun u => u + c ∈ S) + K.filter (fun u => u + c + d ∈ S) ⊆
        twistCover S K c d := by
  constructor
  · intro h w hw
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.1 hw
    exact h (hKadd y (mem_filter.1 hy).1 z (mem_filter.1 hz).1)
  · intro h x hx
    by_cases hxd : x + d ∈ S
    · exact mem_twistCover.2 (Or.inl ⟨hx, hxd⟩)
    rcases mem_add_of_section_complete hKadd hd hH hdH hsec hx hxd with
      h1 | ⟨y, hyK, hy, z, hzK, hz, hyz⟩
    · exact mem_twistCover.2 (Or.inr (Or.inl h1))
    · exact h (Finset.mem_add.2 ⟨y, mem_filter.2 ⟨hyK, hy⟩, z, mem_filter.2 ⟨hzK, hz⟩, hyz⟩)

/-- The count law: `|B| + |D₀| |B| + |A ∩ C|² < |K|` with `d ∉ S` and `K ∩ T_d = ∅` gives
`2 |K| ≤ cm (capGraph S)`. -/
theorem two_mul_card_le_cm_of_card_lt [Finite V] [DecidableEq V] {S K : Finset V} {c d : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hc : c ∉ K) (hd : d ∉ K) (hcd : c + d ∉ K)
    (hdS : d ∉ S) (hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S))
    (hcount : (K.filter fun u => u + d ∈ S).card +
      (K.filter fun u => u ∈ S).card * (K.filter fun u => u + d ∈ S).card +
      (K.filter (fun u => u + c ∈ S) ∩ K.filter (fun u => u + c + d ∈ S)).card *
        (K.filter (fun u => u + c ∈ S) ∩ K.filter (fun u => u + c + d ∈ S)).card < K.card) :
    2 * K.card ≤ connectedMatchingNumber (capGraph S) := by
  have hU : (twistCover S K c d).card < K.card := by
    unfold twistCover
    refine lt_of_le_of_lt ?_ hcount
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add le_rfl Finset.card_add_le)) Finset.card_add_le)
  obtain ⟨ℓ, hℓ, hℓU⟩ := exists_mem_notMem_of_card_lt_card hU
  exact two_mul_card_le_cm_of_sections hKadd hc hd hcd hdS hT hℓ hℓU

/-- The hole law: `D₀ ∪ B` inside a subgroup `K'`, `A ∩ C` inside one coset `y + K'` and
`ℓ ∈ K \ K'`, with `d ∉ S` and `K ∩ T_d = ∅`, give `2 |K| ≤ cm (capGraph S)`. -/
theorem two_mul_card_le_cm_of_hole [Finite V] {S K K' : Finset V}
    {c d ℓ y : V} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hc : c ∉ K) (hd : d ∉ K)
    (hcd : c + d ∉ K) (hdS : d ∉ S) (hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S))
    (hK'add : ∀ x ∈ K', ∀ z ∈ K', x + z ∈ K') (hℓ : ℓ ∈ K) (hℓK' : ℓ ∉ K')
    (hD : ∀ u ∈ K, u ∈ S → u ∈ K') (hB : ∀ u ∈ K, u + d ∈ S → u ∈ K')
    (hAC : ∀ u ∈ K, u + c ∈ S → u + c + d ∈ S → u + y ∈ K') :
    2 * K.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  refine two_mul_card_le_cm_of_sections hKadd hc hd hcd hdS hT hℓ ?_
  rw [mem_twistCover]
  rintro (⟨-, h⟩ | ⟨a, haK, haS, b, hbK, hbd, rfl⟩ | ⟨a, haK, ha1, ha2, b, hbK, hb1, hb2, rfl⟩)
  · exact hℓK' (hB ℓ hℓ h)
  · exact hℓK' (hK'add a (hD a haK haS) b (hB b hbK hbd))
  · have h := hK'add _ (hAC a haK ha1 ha2) _ (hAC b hbK hb1 hb2)
    rw [add_add_add_right_zmod_two] at h
    exact hℓK' h

/-- A set with `8 cm < |V|` covers every rank-one datum with `|V| ≤ 16 |K|`: `d ∈ S`, or
`K ∩ T_d ≠ ∅`, or `K ⊆ twistCover S K c d`. -/
theorem cover_of_lt [Fintype V] [DecidableEq V] {S K : Finset V} {c d : V}
    (hlt : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hc : c ∉ K) (hd : d ∉ K) (hcd : c + d ∉ K)
    (hK : Fintype.card V ≤ 16 * K.card) :
    d ∈ S ∨ (∃ u ∈ K, u ∈ S ∧ u + d ∈ S) ∨ K ⊆ twistCover S K c d := by
  by_cases h1 : d ∈ S
  · exact Or.inl h1
  by_cases h2 : ∃ u ∈ K, u ∈ S ∧ u + d ∈ S
  · exact Or.inr (Or.inl h2)
  by_cases h3 : K ⊆ twistCover S K c d
  · exact Or.inr (Or.inr h3)
  exfalso
  obtain ⟨ℓ, hℓ, hℓU⟩ := not_subset.1 h3
  have h := two_mul_card_le_cm_of_sections hKadd hc hd hcd h1
    (fun u hu hu' => h2 ⟨u, hu, hu'⟩) hℓ hℓU
  omega

end TwistSections

end HadwigerAndPlane
