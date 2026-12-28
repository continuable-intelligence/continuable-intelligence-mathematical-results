import HadwigerAndPlane.CapCosetMass

set_option autoImplicit false

/-!
# Heavy cosets, periods, and the choice of a direction inside its coset

For `S : Finset V` in a finite ZMod 2-module `V`, `T_e = {s ∈ S | s + e ∈ S}`; a subgroup is a
finset `K` with `0 ∈ K`, closed under `+`; `σ(y) = |{u ∈ K | y + u ∈ S}| = |S ∩ (y + K)|` is the
number of points of `S` in the coset `y + K`.

* `card_filter_inter_le_card_filter_add`, `card_filter_add_card_filter_le`: `a ↦ a + d` maps
  `T_d ∩ T_e` into `T_(d + e)`, so `|T_d| + |T_e| ≤ |S| + |T_(d + e)|`.
* `notMem_of_lt_card_add_card`: for a cap, two cosets `c + K`, `c' + K` holding together more
  than `|K|` points of `S` give `S ∩ (c + c' + K) = ∅`.
* `add_mem_of_complete_of_heavy`: a complete cap whose every coset of `K` meeting it is more
  than half full has every element of `K` as a period; `exists_light_coset_of_complete`: a
  complete cap with a non-period in `K` has a point `s` with `2 σ(s) ≤ |K|`.
* `filter_subset_add_of_subset_add`, `exists_mem_mul_card_le_of_coset`: with `S ⊆ X + K`,
  `T_e` lies in `X_e + K`, `X_e = {x ∈ X | ∃ u ∈ K, x + u ∈ S, x + u + e ∈ S}`, and in every
  coset `δ + K` some `e` has `|K| |X_e| ≤ ∑_{x ∈ X} min(|K|, σ(x) σ(x + δ))`.
* `card_le_eight_mul_cm_of_coset_choice`: a partial transversal `R` of cosets missing `S` and
  `K`, with `∑_{x ∈ X} min(|K|, σ(x) σ(x + δ)) ≤ τ |K|` on `R`, `τ² ≤ 4 |R|` and
  `|V| = 8 r |K|`, gives `|V| ≤ 8 cm`; `card_le_eight_mul_cm_of_coset_choice_markov`: the same
  from `τ² ≤ 2 |R|` and `2 ∑_{δ ∈ R} ∑_{x ∈ X} min(|K|, σ(x) σ(x + δ)) < (τ |K| + 1) |R|`.

No enumeration: one injection, one cover of a coset, one average over a coset, and Markov's
inequality on one threshold.
-/

namespace HadwigerAndPlane

open Finset
open scoped Pointwise

/-- Markov's inequality on one threshold: `2 ∑_{i ∈ R} q i < (c + 1) |R|` leaves more than half
of `R` with `q i ≤ c`. -/
theorem lt_two_mul_card_filter_of_sum_lt {ι : Type} (R : Finset ι) (q : ι → ℕ) (c : ℕ)
    (h : 2 * ∑ i ∈ R, q i < (c + 1) * R.card) :
    R.card < 2 * (R.filter fun i => q i ≤ c).card := by
  have hsplit := card_filter_add_card_filter_not (s := R) (fun i => q i ≤ c)
  have hbad : (R.filter fun i => ¬ q i ≤ c).card * (c + 1) ≤ ∑ i ∈ R, q i := by
    calc (R.filter fun i => ¬ q i ≤ c).card * (c + 1)
        = ∑ _i ∈ R.filter fun i => ¬ q i ≤ c, (c + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ R.filter fun i => ¬ q i ≤ c, q i :=
          sum_le_sum fun i hi => by have := (mem_filter.1 hi).2; omega
      _ ≤ ∑ i ∈ R, q i := sum_le_sum_of_subset (filter_subset _ _)
  have h1 : 2 * (R.filter fun i => ¬ q i ≤ c).card * (c + 1) < R.card * (c + 1) := by
    nlinarith
  have h2 := Nat.lt_of_mul_lt_mul_right h1
  omega

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- The sum law of the directions: `a ↦ a + d` maps `T_d ∩ T_e` into `T_(d + e)`. -/
theorem card_filter_inter_le_card_filter_add [DecidableEq V] (S : Finset V) (d e : V) :
    ((S.filter fun s => s + d ∈ S) ∩ S.filter fun s => s + e ∈ S).card ≤
      (S.filter fun s => s + (d + e) ∈ S).card := by
  refine card_le_card_of_injOn (fun a => a + d) (fun a ha => ?_)
    (fun a _ b _ h => add_right_cancel h)
  rw [mem_coe, mem_inter, mem_filter, mem_filter] at ha
  rw [mem_coe, mem_filter]
  refine ⟨ha.1.2, ?_⟩
  rw [show a + d + (d + e) = a + e + (d + d) by abel, add_self_zmod_two, add_zero]
  exact ha.2.2

/-- `|T_d| + |T_e| ≤ |S| + |T_(d + e)|`. -/
theorem card_filter_add_card_filter_le [DecidableEq V] (S : Finset V) (d e : V) :
    (S.filter fun s => s + d ∈ S).card + (S.filter fun s => s + e ∈ S).card ≤
      S.card + (S.filter fun s => s + (d + e) ∈ S).card := by
  have h1 := card_union_add_card_inter (S.filter fun s => s + d ∈ S)
    (S.filter fun s => s + e ∈ S)
  have h2 : ((S.filter fun s => s + d ∈ S) ∪ S.filter fun s => s + e ∈ S).card ≤ S.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have h3 := card_filter_inter_le_card_filter_add S d e
  omega

/-- Two heavy cosets of a cap: `|S ∩ (c + K)| + |S ∩ (c' + K)| > |K|` gives
`S ∩ (c + c' + K) = ∅`. -/
theorem notMem_of_lt_card_add_card [DecidableEq V] {S K : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) {c c' : V}
    (hlt : K.card < (S.filter fun s => s + c ∈ K).card + (S.filter fun s => s + c' ∈ K).card)
    {z : V} (hz : z + c + c' ∈ K) : z ∉ S := by
  intro hzS
  have hXC : (S.filter fun s => s + c ∈ K).image (fun x => x + z) ⊆
      K.image fun k => k + c' := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    refine mem_image.2 ⟨x + z + c', ?_, by rw [add_assoc, add_self_zmod_two, add_zero]⟩
    have h := hKadd _ (mem_filter.1 hx).2 _ hz
    rwa [show x + c + (z + c + c') = x + z + c' + (c + c) by abel, add_self_zmod_two,
      add_zero] at h
  have hYC : (S.filter fun s => s + c' ∈ K) ⊆ K.image fun k => k + c' := by
    intro y hy
    exact mem_image.2 ⟨y + c', (mem_filter.1 hy).2, by
      rw [add_assoc, add_self_zmod_two, add_zero]⟩
  have hd : ¬ Disjoint ((S.filter fun s => s + c ∈ K).image (fun x => x + z))
      (S.filter fun s => s + c' ∈ K) := by
    intro hd
    have h1 := card_le_card (union_subset hXC hYC)
    rw [card_union_of_disjoint hd, card_image_of_injective _ (add_left_injective z),
      card_image_of_injective _ (add_left_injective c')] at h1
    omega
  obtain ⟨y, hy1, hy2⟩ := not_disjoint_iff.1 hd
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hy1
  refine hcap x (mem_filter.1 hx).1 (x + z) (mem_filter.1 hy2).1 ?_
  rwa [← add_assoc, add_self_zmod_two, zero_add]

/-- Half-dense cosets are periods: in a complete cap `S` (every nonzero `x ∉ S` is a sum of two
points of `S`) whose every coset of `K` meeting `S` is more than half full, `s + k ∈ S` for
`s ∈ S` and `k ∈ K`. -/
theorem add_mem_of_complete_of_heavy [DecidableEq V] {S K : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hheavy : ∀ s ∈ S, K.card < 2 * (S.filter fun t => t + s ∈ K).card)
    {s k : V} (hs : s ∈ S) (hk : k ∈ K) : s + k ∈ S := by
  by_contra hz
  by_cases h0 : s + k = 0
  · have hsk : s = k := by
      calc s = s + (k + k) := by rw [add_self_zmod_two, add_zero]
        _ = s + k + k := by rw [add_assoc]
        _ = k := by rw [h0, zero_add]
    refine notMem_of_lt_card_add_card hcap hKadd (c := s) (c' := s)
      (by have := hheavy s hs; omega) (z := s) ?_ hs
    rw [add_assoc, add_self_zmod_two, add_zero, hsk]
    exact hk
  · rcases hcomp _ h0 with h | ⟨a, ha, b, hb, hab⟩
    · exact hz h
    · refine notMem_of_lt_card_add_card hcap hKadd (c := a) (c' := b)
        (by have := hheavy a ha; have := hheavy b hb; omega) (z := s) ?_ hs
      rw [add_assoc, hab, ← add_assoc, add_self_zmod_two, zero_add]
      exact hk

/-- A complete cap with a non-period `f ∈ K` has a light coset: some `s ∈ S` with
`2 |S ∩ (s + K)| ≤ |K|`. -/
theorem exists_light_coset_of_complete [DecidableEq V] {S K : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) {f : V} (hf : f ∈ K) (hper : ∃ s ∈ S, s + f ∉ S) :
    ∃ s ∈ S, 2 * (S.filter fun t => t + s ∈ K).card ≤ K.card := by
  by_contra h
  obtain ⟨s, hs, hsf⟩ := hper
  exact hsf (add_mem_of_complete_of_heavy hcap hcomp hKadd (fun t ht => by
    by_contra h'
    exact h ⟨t, ht, by omega⟩) hs hf)

omit [Module (ZMod 2) V] in
/-- With `S ⊆ X + K`, `T_e` lies in the cosets of the points of `X` carrying a point of
`T_e`. -/
theorem filter_subset_add_of_subset_add [DecidableEq V] {S K X : Finset V} (hX : S ⊆ X + K)
    (e : V) : (S.filter fun s => s + e ∈ S) ⊆
      (X.filter fun x => ∃ u ∈ K, x + u ∈ S ∧ x + u + e ∈ S) + K := by
  intro a ha
  obtain ⟨haS, hae⟩ := mem_filter.1 ha
  obtain ⟨x, hx, u, hu, rfl⟩ := mem_add.1 (hX haS)
  exact add_mem_add (mem_filter.2 ⟨hx, u, hu, haS, hae⟩) hu

/-- The count of a coset does not depend on its representative: `σ(y + u) = σ(y)` for
`u ∈ K`. -/
theorem card_filter_add_add_eq [DecidableEq V] {S K : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) {u : V} (hu : u ∈ K) (y : V) :
    (K.filter fun k => y + u + k ∈ S).card = (K.filter fun k => y + k ∈ S).card := by
  refine card_bij (fun k _ => k + u) (fun k hk => ?_) (fun a _ b _ h => add_right_cancel h)
    (fun k hk => ⟨k + u, ?_, ?_⟩)
  · obtain ⟨hkK, hkS⟩ := mem_filter.1 hk
    refine mem_filter.2 ⟨hKadd k hkK u hu, ?_⟩
    rwa [show y + (k + u) = y + u + k by abel]
  · obtain ⟨hkK, hkS⟩ := mem_filter.1 hk
    refine mem_filter.2 ⟨hKadd k hkK u hu, ?_⟩
    rwa [show y + u + (k + u) = y + k + (u + u) by abel, add_self_zmod_two, add_zero]
  · rw [add_assoc, add_self_zmod_two, add_zero]

/-- In the coset `δ + K`, the directions `δ + k` whose `T` meets the coset of `x` number at most
`min(|K|, σ(x) σ(x + δ))`. -/
theorem card_filter_exists_le [DecidableEq V] {S K : Finset V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (x δ : V) :
    (K.filter fun k => ∃ u ∈ K, x + u ∈ S ∧ x + u + (δ + k) ∈ S).card ≤
      min K.card ((K.filter fun u => x + u ∈ S).card *
        (K.filter fun u => x + δ + u ∈ S).card) := by
  refine le_min (card_filter_le _ _) ?_
  calc (K.filter fun k => ∃ u ∈ K, x + u ∈ S ∧ x + u + (δ + k) ∈ S).card
      ≤ ((K.filter fun u => x + u ∈ S).biUnion
          fun u => K.filter fun k => x + δ + u + k ∈ S).card := by
        refine card_le_card fun k hk => ?_
        obtain ⟨hkK, u, hu, hxu, hxuk⟩ := mem_filter.1 hk
        refine mem_biUnion.2 ⟨u, mem_filter.2 ⟨hu, hxu⟩, mem_filter.2 ⟨hkK, ?_⟩⟩
        rwa [show x + δ + u + k = x + u + (δ + k) by abel]
    _ ≤ ∑ u ∈ K.filter fun u => x + u ∈ S, (K.filter fun k => x + δ + u + k ∈ S).card :=
        card_biUnion_le
    _ = ∑ _u ∈ K.filter fun u => x + u ∈ S, (K.filter fun k => x + δ + k ∈ S).card := by
        refine sum_congr rfl fun u hu => ?_
        exact card_filter_add_add_eq hKadd (mem_filter.1 hu).1 (x + δ)
    _ = (K.filter fun u => x + u ∈ S).card * (K.filter fun u => x + δ + u ∈ S).card := by
        rw [sum_const, smul_eq_mul]

/-- The choice of a direction inside its coset: some `k ∈ K` has
`|K| |X_(δ + k)| ≤ ∑_{x ∈ X} min(|K|, σ(x) σ(x + δ))`. -/
theorem exists_mem_mul_card_le_of_coset [DecidableEq V] {S K X : Finset V} (hK0 : (0 : V) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (δ : V) :
    ∃ k ∈ K, K.card * (X.filter fun x => ∃ u ∈ K, x + u ∈ S ∧ x + u + (δ + k) ∈ S).card ≤
      ∑ x ∈ X, min K.card ((K.filter fun u => x + u ∈ S).card *
        (K.filter fun u => x + δ + u ∈ S).card) := by
  obtain ⟨k, hk, hmin⟩ := exists_min_image K
    (fun k => (X.filter fun x => ∃ u ∈ K, x + u ∈ S ∧ x + u + (δ + k) ∈ S).card) ⟨0, hK0⟩
  refine ⟨k, hk, ?_⟩
  calc K.card * (X.filter fun x => ∃ u ∈ K, x + u ∈ S ∧ x + u + (δ + k) ∈ S).card
      = ∑ _k' ∈ K, (X.filter fun x => ∃ u ∈ K, x + u ∈ S ∧ x + u + (δ + k) ∈ S).card := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ k' ∈ K, (X.filter fun x => ∃ u ∈ K, x + u ∈ S ∧ x + u + (δ + k') ∈ S).card :=
        sum_le_sum fun k' hk' => hmin k' hk'
    _ = ∑ x ∈ X, (K.filter fun k' => ∃ u ∈ K, x + u ∈ S ∧ x + u + (δ + k') ∈ S).card := by
        simp only [card_filter]
        exact sum_comm
    _ ≤ _ := sum_le_sum fun x _ => card_filter_exists_le hKadd x δ

/-- The coset-choice law: `S ⊆ X + K`, a nonempty partial transversal `R` of `V / K` of cosets
`δ + K` missing `S` and `K`, `∑_{x ∈ X} min(|K|, σ(x) σ(x + δ)) ≤ τ |K|` on `R`,
`τ² ≤ 4 |R|` and `|V| = 8 r |K|` give `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_coset_choice [Fintype V] [DecidableEq V] {S K X R : Finset V}
    {r τ : ℕ} (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hX : S ⊆ X + K)
    (hRne : R.Nonempty) (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hRK : ∀ δ ∈ R, δ ∉ K) (hRS : ∀ δ ∈ R, ∀ u ∈ K, δ + u ∉ S)
    (hq : ∀ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun u => x + u ∈ S).card *
      (K.filter fun u => x + δ + u ∈ S).card) ≤ τ * K.card)
    (hτ : τ * τ ≤ 4 * R.card) (hV : Fintype.card V = 8 * r * K.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hKpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  have hch : ∀ δ ∈ R, ∃ k ∈ K,
      (X.filter fun x => ∃ u ∈ K, x + u ∈ S ∧ x + u + (δ + k) ∈ S).card ≤ τ := by
    intro δ hδ
    obtain ⟨k, hk, hle⟩ := exists_mem_mul_card_le_of_coset (S := S) (X := X) hK0 hKadd δ
    refine ⟨k, hk, ?_⟩
    have h := hle.trans (hq δ hδ)
    rw [mul_comm τ] at h
    exact Nat.le_of_mul_le_mul_left h hKpos
  have : Nonempty V := ⟨0⟩
  choose! g hgK hg using hch
  have hinj : Set.InjOn (fun δ => δ + g δ) R := by
    intro δ hδ δ' hδ' h
    have h' : δ + δ' = g δ + g δ' := add_eq_add_swap_zmod_two h
    exact htr δ hδ δ' hδ' (by rw [h']; exact hKadd _ (hgK δ hδ) _ (hgK δ' hδ'))
  have hDc : (R.image fun δ => δ + g δ).card = R.card := card_image_of_injOn hinj
  refine card_le_eight_mul_cm_of_aligned (D := R.image fun δ => δ + g δ) hK0 hKadd
    (hRne.image _) ?_ ?_ ?_ hV
  · intro e he e' he' hee
    obtain ⟨δ, hδ, rfl⟩ := mem_image.1 he
    obtain ⟨δ', hδ', rfl⟩ := mem_image.1 he'
    have hK2 : δ + δ' ∈ K := by
      have h1 := hKadd _ hee _ (hKadd _ (hgK δ hδ) _ (hgK δ' hδ'))
      rwa [show δ + g δ + (δ' + g δ') + (g δ + g δ') =
          δ + δ' + ((g δ + g δ) + (g δ' + g δ')) by abel, add_self_zmod_two,
        add_self_zmod_two, add_zero, add_zero] at h1
    rw [htr δ hδ δ' hδ' hK2]
  · intro e he
    obtain ⟨δ, hδ, rfl⟩ := mem_image.1 he
    refine ⟨hRS δ hδ _ (hgK δ hδ), fun hK => hRK δ hδ ?_, fun u hu hue => ?_⟩
    · have h1 := hKadd _ hK _ (hgK δ hδ)
      rwa [add_assoc, add_self_zmod_two, add_zero] at h1
    · refine hRS δ hδ (u + g δ) (hKadd _ hu _ (hgK δ hδ)) ?_
      rw [show δ + (u + g δ) = u + (δ + g δ) by abel]
      exact hue.2
  · intro e he
    obtain ⟨δ, hδ, rfl⟩ := mem_image.1 he
    refine ⟨_, filter_subset_add_of_subset_add hX (δ + g δ), ?_⟩
    have h := hg δ hδ
    rw [hDc]
    exact (Nat.mul_le_mul h h).trans hτ

/-- The coset-choice law with Markov's threshold: `τ² ≤ 2 |R|` and
`2 ∑_{δ ∈ R} ∑_{x ∈ X} min(|K|, σ(x) σ(x + δ)) < (τ |K| + 1) |R|` give `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_coset_choice_markov [Fintype V] [DecidableEq V]
    {S K X R : Finset V} {r τ : ℕ} (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hX : S ⊆ X + K) (htr : ∀ e ∈ R, ∀ e' ∈ R, e + e' ∈ K → e = e')
    (hRK : ∀ δ ∈ R, δ ∉ K) (hRS : ∀ δ ∈ R, ∀ u ∈ K, δ + u ∉ S)
    (hτ : τ * τ ≤ 2 * R.card)
    (hmass : 2 * ∑ δ ∈ R, ∑ x ∈ X, min K.card ((K.filter fun u => x + u ∈ S).card *
      (K.filter fun u => x + δ + u ∈ S).card) < (τ * K.card + 1) * R.card)
    (hV : Fintype.card V = 8 * r * K.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hbig : R.card < 2 * (R.filter fun δ => ∑ x ∈ X, min K.card
      ((K.filter fun u => x + u ∈ S).card * (K.filter fun u => x + δ + u ∈ S).card) ≤
        τ * K.card).card :=
    lt_two_mul_card_filter_of_sum_lt R _ (τ * K.card) hmass
  refine card_le_eight_mul_cm_of_coset_choice (R := R.filter fun δ => ∑ x ∈ X, min K.card
    ((K.filter fun u => x + u ∈ S).card * (K.filter fun u => x + δ + u ∈ S).card) ≤
      τ * K.card) hK0 hKadd hX (card_pos.1 (by omega)) (fun e he e' he' =>
        htr e (mem_filter.1 he).1 e' (mem_filter.1 he').1)
    (fun δ hδ => hRK δ (mem_filter.1 hδ).1) (fun δ hδ => hRS δ (mem_filter.1 hδ).1)
    (fun δ hδ => (mem_filter.1 hδ).2) ?_ hV
  calc τ * τ ≤ 2 * R.card := hτ
    _ ≤ _ := by omega

end HadwigerAndPlane
