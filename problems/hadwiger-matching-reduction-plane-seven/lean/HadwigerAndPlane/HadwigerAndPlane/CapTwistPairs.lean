import HadwigerAndPlane.CapTwistSections

set_option autoImplicit false

/-!
# Rank-one twists as two free directions in one coset

For `S, K : Finset V` in a ZMod 2-module `V` with `K` closed under `+`: a direction `e` is free
for `K` when `e ∉ S` and no `u ∈ K ∩ S` has `u + e ∈ S`, and
`P(d, d') = {w ∈ S | w + d ∈ S, w + d' ∈ S, w + d + d' ∈ S}`.

* `free_iff_not_mem_add`: `e` is free for `K` iff `e ∉ S ∪ ((K ∩ S) + S)`.
* `card_le_of_saturated`, `exists_free_of_card_inter_le`: if no direction off `K` is free,
  then `|V| ≤ |S| + |K| + |K ∩ S| |S|`; at `|V| = 16 |K|` with `64 |S| < 5 |V|` a subgroup with
  at most eleven points of `S` has a free direction off `K`.
* `mem_twistCover_iff_pair`: for `ℓ ∈ K` and `d' = d + ℓ`, `ℓ ∈ twistCover S K c d` iff `d'` is
  not free for `K` or `P(d, d')` meets `c + K`.
* `exists_twist_iff_pair`: the rank-one premises hold at some `ℓ ∈ K` iff `d` and some `d'`
  with `d + d' ∈ K` are free for `K` and `P(d, d')` misses `c + K`;
  `two_mul_card_le_cm_of_pair`: then `2 |K| ≤ cm (capGraph S)`.
* `two_mul_card_le_cm_of_pair_count`: free `d, d'` with `d + d' ∈ K`, `d ∉ K` and
  `2 |K| + |P(d, d') + K| < |V|` give `2 |K| ≤ cm`, the coset count with `2 |K|` in place of
  `4 |K|` for two directions in one coset of `K`.
* `not_exists_twist_of_saturated`: with no free direction off `K` no rank-one datum lives
  on `K`.

No enumeration: identities in characteristic two, pointwise sums and one count.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section TwistPairs

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- `e` is free for `K` iff `e ∉ S ∪ ((K ∩ S) + S)`. -/
theorem free_iff_not_mem_add [DecidableEq V] {S K : Finset V} {e : V} :
    (e ∉ S ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S)) ↔
      e ∉ S ∪ (K.filter (fun u => u ∈ S) + S) := by
  rw [mem_union, not_or]
  constructor
  · rintro ⟨he, hT⟩
    refine ⟨he, fun h => ?_⟩
    obtain ⟨u, hu, s, hs, hus⟩ := Finset.mem_add.1 h
    obtain ⟨huK, huS⟩ := mem_filter.1 hu
    refine hT u huK ⟨huS, ?_⟩
    rw [← hus, add_add_self_left]
    exact hs
  · rintro ⟨he, hA⟩
    exact ⟨he, fun u hu h => hA (Finset.mem_add.2
      ⟨u, mem_filter.2 ⟨hu, h.1⟩, u + e, h.2, add_add_self_left u e⟩)⟩

/-- If no direction off `K` is free, every point lies in `S ∪ K ∪ ((K ∩ S) + S)`, so
`|V| ≤ |S| + |K| + |K ∩ S| |S|`. -/
theorem card_le_of_saturated [Fintype V] [DecidableEq V] {S K : Finset V}
    (hsat : ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) :
    Fintype.card V ≤ S.card + K.card + (K.filter (fun u => u ∈ S)).card * S.card := by
  have hcov : (univ : Finset V) ⊆ S ∪ K ∪ (K.filter (fun u => u ∈ S) + S) := by
    intro e _
    by_cases heK : e ∈ K
    · exact mem_union_left _ (mem_union_right _ heK)
    by_cases heS : e ∈ S
    · exact mem_union_left _ (mem_union_left _ heS)
    obtain ⟨u, hu, huS, hue⟩ := hsat e heK heS
    exact mem_union_right _ (Finset.mem_add.2
      ⟨u, mem_filter.2 ⟨hu, huS⟩, u + e, hue, add_add_self_left u e⟩)
  have h1 := card_le_card hcov
  rw [card_univ] at h1
  have h2 := card_union_le (S ∪ K) (K.filter (fun u => u ∈ S) + S)
  have h3 := card_union_le S K
  have h4 : (K.filter (fun u => u ∈ S) + S).card ≤ (K.filter (fun u => u ∈ S)).card * S.card :=
    Finset.card_add_le
  omega

/-- At `|V| = 16 |K|` with `64 |S| < 5 |V|`, a subgroup with at most eleven points of `S` has a
free direction off `K`. -/
theorem exists_free_of_card_inter_le [Fintype V] [DecidableEq V] {S K : Finset V}
    (hK16 : Fintype.card V = 16 * K.card) (hband : 64 * S.card < 5 * Fintype.card V)
    (hKS : (K.filter (fun u => u ∈ S)).card ≤ 11) :
    ∃ e : V, e ∉ K ∧ e ∉ S ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S) := by
  by_contra hcon
  have hsat : ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S := by
    intro e heK heS
    by_contra h
    exact hcon ⟨e, heK, heS, fun u hu hh => h ⟨u, hu, hh.1, hh.2⟩⟩
  have h := card_le_of_saturated hsat
  have hm := Nat.mul_le_mul_right S.card hKS
  generalize (K.filter (fun u => u ∈ S)).card * S.card = M at h hm
  omega

/-- For `ℓ ∈ K` and `d' = d + ℓ`: `ℓ ∈ twistCover S K c d` iff `d'` is not free for `K` or
`P(d, d')` meets `c + K`. -/
theorem mem_twistCover_iff_pair [DecidableEq V] {S K : Finset V} {c d ℓ : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hℓ : ℓ ∈ K) :
    ℓ ∈ twistCover S K c d ↔
      (d + ℓ ∈ S ∨ ∃ u ∈ K, u ∈ S ∧ u + (d + ℓ) ∈ S) ∨
        ∃ u ∈ K, u + c ∈ S ∧ u + c + d ∈ S ∧ u + c + (d + ℓ) ∈ S ∧
          u + c + d + (d + ℓ) ∈ S := by
  have e1 : ∀ y z : V, y + (d + (y + z)) = z + d := fun y z => by
    have h : y + (d + (y + z)) = z + d + (y + y) := by abel
    rw [h, add_self_zmod_two, add_zero]
  have e2 : ∀ y z : V, y + c + (d + (y + z)) = z + c + d := fun y z => by
    have h : y + c + (d + (y + z)) = z + c + d + (y + y) := by abel
    rw [h, add_self_zmod_two, add_zero]
  have e3 : ∀ y z : V, y + c + d + (d + (y + z)) = z + c := fun y z => by
    have h : y + c + d + (d + (y + z)) = z + c + (y + y) + (d + d) := by abel
    rw [h, add_self_zmod_two, add_self_zmod_two, add_zero, add_zero]
  rw [mem_twistCover]
  constructor
  · rintro (⟨-, h⟩ | ⟨y, hyK, hyS, z, -, hzd, rfl⟩ | ⟨y, hyK, hy1, hy2, z, -, hz1, hz2, rfl⟩)
    · exact Or.inl (Or.inl (by rw [add_comm]; exact h))
    · exact Or.inl (Or.inr ⟨y, hyK, hyS, by rw [e1]; exact hzd⟩)
    · exact Or.inr ⟨y, hyK, hy1, hy2, by rw [e2]; exact hz2, by rw [e3]; exact hz1⟩
  · rintro ((h | ⟨u, hu, huS, hud⟩) | ⟨u, hu, h1, h2, h3, h4⟩)
    · exact Or.inl ⟨hℓ, by rw [add_comm]; exact h⟩
    · refine Or.inr (Or.inl ⟨u, hu, huS, u + ℓ, hKadd u hu ℓ hℓ, ?_, add_add_self_left u ℓ⟩)
      have h : u + ℓ + d = u + (d + ℓ) := by abel
      rw [h]
      exact hud
    · refine Or.inr (Or.inr ⟨u, hu, h1, h2, u + ℓ, hKadd u hu ℓ hℓ, ?_, ?_,
        add_add_self_left u ℓ⟩)
      · have h : u + c + d + (d + ℓ) = u + ℓ + c + (d + d) := by abel
        rw [h, add_self_zmod_two, add_zero] at h4
        exact h4
      · have h : u + ℓ + c + d = u + c + (d + ℓ) := by abel
        rw [h]
        exact h3

/-- The rank-one premises hold at some `ℓ ∈ K` iff `d` and some `d'` with `d + d' ∈ K` are free
for `K` and no point of `P(d, d')` lies on `c + K`. -/
theorem exists_twist_iff_pair {S K : Finset V} {c d : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) :
    (∃ ℓ ∈ K, (d ∉ S ∧ d + ℓ ∉ S) ∧ (∀ u ∈ K, u ∈ S → u + d ∉ S ∧ u + d + ℓ ∉ S) ∧
      ∀ u ∈ K, ¬ (u + c ∈ S ∧ u + c + ℓ ∈ S ∧ u + c + d ∈ S ∧ u + c + d + ℓ ∈ S)) ↔
    (d ∉ S ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) ∧ ∃ d' : V, d + d' ∈ K ∧
      (d' ∉ S ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + d' ∈ S)) ∧
        ∀ u ∈ K, ¬ (u + c ∈ S ∧ u + c + d ∈ S ∧ u + c + d' ∈ S ∧ u + c + d + d' ∈ S) := by
  classical
  rw [exists_twist_iff hKadd, not_subset]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨ℓ, hℓ, hU⟩
    have h := (mem_twistCover_iff_pair (c := c) (d := d) hKadd hℓ).not.1 hU
    refine ⟨d + ℓ, by rw [add_add_self_left]; exact hℓ,
      ⟨fun h' => h (Or.inl (Or.inl h')), fun u hu h' => h (Or.inl (Or.inr ⟨u, hu, h'.1, h'.2⟩))⟩,
      fun u hu h' => h (Or.inr ⟨u, hu, h'⟩)⟩
  · rintro ⟨d', hdd', ⟨hd'S, hT'⟩, hP⟩
    refine ⟨d + d', hdd', fun h => ?_⟩
    rw [mem_twistCover_iff_pair hKadd hdd', add_add_self_left] at h
    rcases h with (h | ⟨u, hu, h1, h2⟩) | ⟨u, hu, h⟩
    · exact hd'S h
    · exact hT' u hu ⟨h1, h2⟩
    · exact hP u hu h

/-- Two free directions `d, d'` in one coset of `K` and a coset `c + K` off `K ∪ (d + K)` with
no point of `P(d, d')` give `2 |K| ≤ cm (capGraph S)`. -/
theorem two_mul_card_le_cm_of_pair [Finite V] {S K : Finset V} {c d d' : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hc : c ∉ K) (hd : d ∉ K) (hcd : c + d ∉ K)
    (hdS : d ∉ S) (hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) (hdd' : d + d' ∈ K)
    (hd'S : d' ∉ S) (hT' : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d' ∈ S))
    (hP : ∀ u ∈ K, ¬ (u + c ∈ S ∧ u + c + d ∈ S ∧ u + c + d' ∈ S ∧ u + c + d + d' ∈ S)) :
    2 * K.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  refine two_mul_card_le_cm_of_sections hKadd hc hd hcd hdS hT hdd' fun h => ?_
  rw [mem_twistCover_iff_pair hKadd hdd', add_add_self_left] at h
  rcases h with (h | ⟨u, hu, h1, h2⟩) | ⟨u, hu, h⟩
  · exact hd'S h
  · exact hT' u hu ⟨h1, h2⟩
  · exact hP u hu h

/-- The sharp coset count for two free directions in one coset of `K`: `d ∉ K`,
`d + d' ∈ K` and `2 |K| + |P(d, d') + K| < |V|` give `2 |K| ≤ cm (capGraph S)`. -/
theorem two_mul_card_le_cm_of_pair_count [Fintype V] [DecidableEq V] {S K : Finset V}
    {d d' : V} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hd : d ∉ K)
    (hdS : d ∉ S) (hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) (hdd' : d + d' ∈ K)
    (hd'S : d' ∉ S) (hT' : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d' ∈ S))
    (hcount : 2 * K.card + ((S.filter fun w => w + d ∈ S ∧ w + d' ∈ S ∧ w + d + d' ∈ S) +
      K).card < Fintype.card V) :
    2 * K.card ≤ connectedMatchingNumber (capGraph S) := by
  have hF : (K ∪ K.image (fun u => u + d) ∪
      ((S.filter fun w => w + d ∈ S ∧ w + d' ∈ S ∧ w + d + d' ∈ S) + K)).card <
        (univ : Finset V).card := by
    rw [card_univ]
    refine lt_of_le_of_lt ?_ hcount
    have h1 := card_union_le (K ∪ K.image (fun u => u + d))
      ((S.filter fun w => w + d ∈ S ∧ w + d' ∈ S ∧ w + d + d' ∈ S) + K)
    have h2 := card_union_le K (K.image (fun u => u + d))
    have h3 : (K.image (fun u => u + d)).card ≤ K.card := card_image_le
    omega
  obtain ⟨c, -, hcF⟩ := exists_mem_notMem_of_card_lt_card hF
  rw [mem_union, mem_union, not_or, not_or] at hcF
  obtain ⟨⟨hcK, hcdK⟩, hcP⟩ := hcF
  have hcd : c + d ∉ K := fun h => hcdK (mem_image.2 ⟨c + d, h, by
    rw [add_assoc, add_self_zmod_two, add_zero]⟩)
  refine two_mul_card_le_cm_of_pair hKadd hcK hd hcd hdS hT hdd' hd'S hT' fun u hu h => hcP ?_
  refine Finset.mem_add.2 ⟨u + c, mem_filter.2 ⟨h.1, h.2⟩, u, hu, ?_⟩
  rw [add_comm u c, add_assoc, add_self_zmod_two, add_zero]

omit [Module (ZMod 2) V] in
/-- With no free direction off `K`, no rank-one datum `(K, c, d)` with `d ∉ K` exists. -/
theorem not_exists_twist_of_saturated {S K : Finset V} {c d : V}
    (hsat : ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) (hd : d ∉ K) :
    ¬ ∃ ℓ ∈ K, (d ∉ S ∧ d + ℓ ∉ S) ∧ (∀ u ∈ K, u ∈ S → u + d ∉ S ∧ u + d + ℓ ∉ S) ∧
      ∀ u ∈ K, ¬ (u + c ∈ S ∧ u + c + ℓ ∈ S ∧ u + c + d ∈ S ∧ u + c + d + ℓ ∈ S) := by
  rintro ⟨ℓ, -, ⟨hdS, -⟩, hT, -⟩
  obtain ⟨u, hu, huS, hud⟩ := hsat d hd hdS
  exact (hT u hu huS).1 hud

end TwistPairs

end HadwigerAndPlane
