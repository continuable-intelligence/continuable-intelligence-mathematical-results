import HadwigerAndPlane.CapSaturationCount
import HadwigerAndPlane.CapLightDirections

set_option autoImplicit false

/-!
# Saturated caps: the section law at one subgroup and heavy directions

For `S : Finset V` in a finite ZMod 2-module `V`, saturation at an additive subgroup `K` means
that every `e ∉ K ∪ S` has some `u ∈ K ∩ S` with `u + e ∈ S` (`CapTwistPairs.lean`). An outer
direction is `d ≠ 0` with `d ∉ S`, and `T_d = {a ∈ S | a + d ∈ S}`.

* `card_le_add_mul_of_saturated_at`: saturation at `K` gives
  `|V| ≤ |K| + (|K ∩ S| + 1) |S \ K|`: every point off `K ∪ S` is a sum of a point of `K ∩ S`
  and a point of `S \ K`.
* `fifteen_mul_card_le_of_saturated_at`: at `|V| = 16 |K|` the section law
  `15 |V| ≤ 16 (|K ∩ S| + 1) |S \ K|`; `card_filter_not_mem_add_card_filter_mem`:
  `|S \ K| + |K ∩ S| = |S|`.
* `sixteen_mul_card_filter_exists_le`, `exists_pi_dual_avoid`: at most `|A| N / 16` maps
  `f : Fin 4 → Dual V` kill a point of a set `A ∌ 0` (`N = |Fin 4 → Dual V|`), so for
  `|A| ≤ 15` some `f` kills no point of `A`.
* `fifteen_le_card_filter_of_saturated`: if `0 ∉ S`, `8 cm (capGraph S) < |V|` and `S` is
  saturated at every subgroup of index `16`, every outer `d` has `15 ≤ |T_d|`; so the light law
  `card_le_four_mul_cm_of_light` (`|T_d| ≤ 9`) has no instance on this class.
* `fifteen_mul_card_le_sq_of_saturated`: for a cap of this class
  `15 |V| ≤ |S|² + 14 |S| + 15`.

No enumeration: one cover by sums, one union bound over all maps to `(ZMod 2)⁴`, the index law of
`CapSaturationCount.lean` and the coset law.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section SaturatedDirections

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Saturation at `K` covers every point off `K ∪ S` by `(K ∩ S) + (S \ K)`, so
`|V| ≤ |K| + (|K ∩ S| + 1) |S \ K|`. -/
theorem card_le_add_mul_of_saturated_at [Fintype V] [DecidableEq V] {S K : Finset V}
    (hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hsat : ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) :
    Fintype.card V ≤ K.card +
      ((K.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s ∉ K).card := by
  have hcov : (univ : Finset V) ⊆ K ∪ (S.filter fun s => s ∉ K) ∪
      ((K.filter fun u => u ∈ S) + (S.filter fun s => s ∉ K)) := by
    intro e _
    by_cases heK : e ∈ K
    · exact mem_union_left _ (mem_union_left _ heK)
    by_cases heS : e ∈ S
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨heS, heK⟩))
    obtain ⟨u, hu, huS, hue⟩ := hsat e heK heS
    refine mem_union_right _ (Finset.mem_add.2 ⟨u, mem_filter.2 ⟨hu, huS⟩, u + e,
      mem_filter.2 ⟨hue, fun h => heK ?_⟩, add_add_self_left u e⟩)
    have h' := hKadd u hu (u + e) h
    rwa [add_add_self_left] at h'
  have h1 := card_le_card hcov
  rw [card_univ] at h1
  have h2 := card_union_le (K ∪ (S.filter fun s => s ∉ K))
    ((K.filter fun u => u ∈ S) + (S.filter fun s => s ∉ K))
  have h3 := card_union_le K (S.filter fun s => s ∉ K)
  have h4 : ((K.filter fun u => u ∈ S) + (S.filter fun s => s ∉ K)).card ≤
      (K.filter fun u => u ∈ S).card * (S.filter fun s => s ∉ K).card := Finset.card_add_le
  rw [add_mul, one_mul]
  generalize (K.filter fun u => u ∈ S).card * (S.filter fun s => s ∉ K).card = P at h4 ⊢
  omega

/-- At index sixteen the section law reads `15 |V| ≤ 16 (|K ∩ S| + 1) |S \ K|`. -/
theorem fifteen_mul_card_le_of_saturated_at [Fintype V] [DecidableEq V] {S K : Finset V}
    (hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) (hK16 : Fintype.card V = 16 * K.card)
    (hsat : ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) :
    15 * Fintype.card V ≤
      16 * (((K.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s ∉ K).card) := by
  have h := card_le_add_mul_of_saturated_at hKadd hsat
  generalize ((K.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s ∉ K).card = P at h ⊢
  omega

omit [AddCommGroup V] [Module (ZMod 2) V] in
/-- `|S \ K| + |K ∩ S| = |S|`. -/
theorem card_filter_not_mem_add_card_filter_mem [DecidableEq V] (S K : Finset V) :
    (S.filter fun s => s ∉ K).card + (K.filter fun u => u ∈ S).card = S.card := by
  have h1 : (K.filter fun u => u ∈ S) = S.filter fun s => s ∈ K := by
    ext v
    simp only [mem_filter]
    exact and_comm
  have h2 := card_filter_add_card_filter_not (s := S) (fun s => s ∈ K)
  rw [h1]
  omega

/-- Union bound: at most `|A| N / 16` maps `f : Fin 4 → Dual V` kill a point of a set `A ∌ 0`. -/
theorem sixteen_mul_card_filter_exists_le [Fintype (Module.Dual (ZMod 2) V)] {A : Finset V}
    (hA0 : (0 : V) ∉ A) :
    16 * (univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∃ t ∈ A, ∀ i, f i t = 0).card ≤
      A.card * Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) := by
  classical
  have hsub : (univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∃ t ∈ A, ∀ i, f i t = 0) ⊆
      A.biUnion fun t =>
        univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∀ i, f i t = 0 := by
    intro f hf
    obtain ⟨t, ht, hft⟩ := (mem_filter.1 hf).2
    exact mem_biUnion.2 ⟨t, ht, mem_filter.2 ⟨mem_univ _, hft⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 : 16 * ∑ t ∈ A,
      (univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∀ i, f i t = 0).card =
        A.card * Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) := by
    rw [mul_sum, sum_congr rfl fun t ht =>
      sixteen_mul_card_filter_pi_dual_eq (fun h => hA0 (h ▸ ht)), sum_const, smul_eq_mul]
  generalize A.card * Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) = M at h2 ⊢
  omega

/-- For a set `A ∌ 0` with at most fifteen points some `f : Fin 4 → Dual V` kills no point of
`A`. -/
theorem exists_pi_dual_avoid [Finite (Module.Dual (ZMod 2) V)] {A : Finset V}
    (hA0 : (0 : V) ∉ A) (hA : A.card ≤ 15) :
    ∃ f : Fin 4 → Module.Dual (ZMod 2) V, ∀ t ∈ A, ¬ ∀ i, f i t = 0 := by
  classical
  let : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  have h := sixteen_mul_card_filter_exists_le hA0
  have hNpos : 0 < Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) := Fintype.card_pos
  have hm := Nat.mul_le_mul_right (Fintype.card (Fin 4 → Module.Dual (ZMod 2) V)) hA
  have hlt :
      (univ.filter fun f : Fin 4 → Module.Dual (ZMod 2) V => ∃ t ∈ A, ∀ i, f i t = 0).card <
        (univ : Finset (Fin 4 → Module.Dual (ZMod 2) V)).card := by
    rw [card_univ]
    generalize A.card * Fintype.card (Fin 4 → Module.Dual (ZMod 2) V) = M at h hm
    omega
  obtain ⟨f, -, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  exact ⟨f, fun t ht hft => hf (mem_filter.2 ⟨mem_univ _, t, ht, hft⟩)⟩

/-- Heavy directions: if `0 ∉ S`, `8 cm (capGraph S) < |V|` and `S` is saturated at every
subgroup of index `16`, every outer direction `d` has `15 ≤ |T_d|`. -/
theorem fifteen_le_card_filter_of_saturated [Fintype V] [DecidableEq V] {S : Finset V}
    (hS0 : (0 : V) ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S)
    {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S) :
    15 ≤ (S.filter fun a => a + d ∈ S).card := by
  have : Finite (Module.Dual (ZMod 2) V) :=
    Finite.of_injective (fun g : Module.Dual (ZMod 2) V => (g : V → ZMod 2))
      fun a b h => LinearMap.ext (congrFun h)
  let : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hA0 : (0 : V) ∉ insert d (S.filter fun a => a + d ∈ S) := by
    rw [mem_insert, not_or]
    exact ⟨fun h => hd0 h.symm, fun h => hS0 (mem_filter.1 h).1⟩
  have hAcard : (insert d (S.filter fun a => a + d ∈ S)).card ≤ 15 :=
    (card_insert_le _ _).trans (by omega)
  obtain ⟨f, hf⟩ := exists_pi_dual_avoid hA0 hAcard
  set K := univ.filter fun v : V => ∀ i, f i v = 0 with hKdef
  have hK0 : (0 : V) ∈ K := mem_filter.2 ⟨mem_univ _, fun i => map_zero (f i)⟩
  have hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
    intro x hx y hy
    rw [hKdef, mem_filter] at hx hy ⊢
    exact ⟨mem_univ _, fun i => by rw [map_add, hx.2 i, hy.2 i, add_zero]⟩
  have hdK : d ∉ K := fun h => hf d (mem_insert_self _ _) (mem_filter.1 h).2
  have hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S) := fun u hu h =>
    hf u (mem_insert_of_mem (mem_filter.2 h)) (mem_filter.1 hu).2
  rcases card_eq_or_le_of_pi_dual f with h16 | h8
  · obtain ⟨u, hu, huS, hud⟩ := hsat K hK0 hKadd h16 d hdK hdS
    exact hT u hu ⟨huS, hud⟩
  · rw [← hKdef] at h8
    have hle := card_le_cm_of_coset hK0 hKadd hdS hdK hT
    omega

/-- On the same class a cap has `15 |V| ≤ |S|² + 14 |S| + 15`. -/
theorem fifteen_mul_card_le_sq_of_saturated [Fintype V] {S : Finset V}
    (hcap : ∀ a ∈ S, ∀ a' ∈ S, a + a' ∉ S)
    (hcm : 8 * connectedMatchingNumber (capGraph S) < Fintype.card V)
    (hsat : ∀ K : Finset V, (0 : V) ∈ K → (∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) →
      Fintype.card V = 16 * K.card → ∀ e : V, e ∉ K → e ∉ S → ∃ u ∈ K, u ∈ S ∧ u + e ∈ S) :
    15 * Fintype.card V ≤ S.card * S.card + 14 * S.card + 15 := by
  classical
  have hS0 : (0 : V) ∉ S := fun h0 => hcap 0 h0 0 h0 (by rw [add_zero]; exact h0)
  by_contra hlt
  replace hlt := not_le.1 hlt
  have h : S.card * S.card + 14 * S.card < (14 + 1) * (Fintype.card V - 1) := by
    generalize S.card * S.card = Q at hlt ⊢
    omega
  obtain ⟨d, hd0, hdS, hd⟩ := exists_light_of_sq_lt hcap 14 h
  have h15 := fifteen_le_card_filter_of_saturated hS0 hcm hsat hd0 hdS
  omega

end SaturatedDirections

end HadwigerAndPlane
