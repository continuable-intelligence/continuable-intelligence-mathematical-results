import HadwigerAndPlane.CapTwoDirections

set_option autoImplicit false

/-!
# Planes over a coset, the energy of a cap, and several directions on one subgroup

For `S : Finset V` in a finite
ZMod 2-module `V`, `T_d = {s ∈ S | s + d ∈ S}`,
`P(d, f) = {w ∈ S | w + d ∈ S, w + f ∈ S, w + d + f ∈ S}` (so `P(d, d) = T_d`),
`D_K = {e ∉ K ∪ S | K ∩ T_e = ∅}` and `E(S) = {(a, b, c) ∈ S³ | a + b + c ∈ S}`.

* `card_mul_card_le_cm_of_directions`: a subgroup `K`, directions `d a ∉ S ∪ K` with
  `K ∩ T_(d a) = ∅` and cosets `y a` with `y a + y b ∉ K + {0, d a, d b, d a + d b}` and
  `(y a + y b + K) ∩ P(d a, d b) = ∅` for `a ≠ b` give `|I| |K| ≤ cm (capGraph S)`.
* `exists_add_notMem_of_card_lt`: `|W| + |P| |K| < |V|` gives `y ∉ W` with
  `(y + K) ∩ P = ∅`.
* `two_mul_card_le_cm_of_plane_count`: two directions of `D_K` and
  `(4 + |P(d, f)|) |K| < |V|` give `2 |K| ≤ cm`; at index sixteen `|P(d, f)| < 12` gives
  `|V| ≤ 8 cm` (`card_le_eight_mul_cm_of_plane_count`).
* `sum_card_plane_le_energy`, `exists_card_plane_lt_of_energy`,
  `card_le_eight_mul_cm_of_energy`: the planes of all pairs of `D` inject into `E(S)`, so
  `|E(S)| < 12 |D_K|²` at index sixteen gives `|V| ≤ 8 cm`.
* `mul_card_le_cm_of_plane_count`: directions `d 0, …, d (r - 1)` of `D_K` with
  `(∑_{b < a} (4 + |P(d a, d b)|)) |K| < |V|` for every `a < r` give `r |K| ≤ cm`; the cosets
  are chosen one after another (`exists_coset_of_plane_count`).
* `card_le_mul_of_avoid_of_section`, `fourteen_le_card_plane_diagonal_of_section`: with complete
  sections of index at most four and `m ≤ 16 |K|`, a direction of `D_K` has
  `|V| ≤ (2 + |T_d|) |K|`, so `|P(d, d)| ≥ 14` at index sixteen and the pair `(d, d)` never meets
  the plane count.
* `not_avoid_of_section_index`: complete sections of index at most `M` leave `D_K` empty for
  `m ≤ 2 M |K|`; `not_section_complete_pair`: the section of `{0, e}` is incomplete at
  `e ∉ S ∪ {0}`.

No enumeration: families indexed by a product, one translate avoiding a sumset by a count, and
one injection of planes into zero-sum triples.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- A direction outside a nonempty subgroup is nonzero. -/
theorem ne_zero_of_notMem_of_mem {K : Finset V} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    {u e : V} (hu : u ∈ K) (he : e ∉ K) : e ≠ 0 := fun h => he (by
  have h0 := hKadd u hu u hu
  rw [add_self_zmod_two] at h0
  rw [h]
  exact h0)

/-- Pairs `{u + p, u + p + e}` and `{v + q, v + q + f}` with `u, v ∈ K` have distinct points
when `p + q ∉ K + {0, e, f, e + f}`. -/
theorem pair_cross_ne {K : Finset V} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) {u v p q e f : V}
    (hu : u ∈ K) (hv : v ∈ K)
    (hY : p + q ∉ K ∧ p + q + e ∉ K ∧ p + q + f ∉ K ∧ p + q + e + f ∉ K) :
    u + p ≠ v + q ∧ u + p ≠ v + q + f ∧ u + p + e ≠ v + q ∧ u + p + e ≠ v + q + f := by
  have key : ∀ p' q' : V, u + p' = v + q' → p' + q' ∈ K := fun p' q' h => by
    rw [(add_eq_add_swap_zmod_two h).symm]
    exact hKadd u hu v hv
  refine ⟨fun h => hY.1 (key p q h), fun h => hY.2.2.1 ?_, fun h => hY.2.1 ?_,
    fun h => hY.2.2.2 ?_⟩
  · have h' := key p (q + f) (by rw [h, add_assoc])
    rwa [← add_assoc] at h'
  · have h' := key (p + e) q (by rw [← add_assoc]; exact h)
    rwa [add_right_comm p e q] at h'
  · have h' := key (p + e) (q + f) (by simpa only [add_assoc] using h)
    have e' : p + e + (q + f) = p + q + e + f := by abel
    rwa [e'] at h'

/-- Directions on one subgroup: `K` closed under `+`, directions `d a ∉ S ∪ K` with
`K ∩ T_(d a) = ∅` (`a ∈ I`), and cosets `y a` with `y a + y b ∉ K + {0, d a, d b, d a + d b}`
and `(y a + y b + K) ∩ P(d a, d b) = ∅` for `a ≠ b` give `|I| |K| ≤ cm (capGraph S)`: the pairs
`{u + y a, u + y a + d a}` for `a ∈ I`, `u ∈ K`. -/
theorem card_mul_card_le_cm_of_directions {ι : Type} [Finite V]
    {S K : Finset V} {I : Finset ι} {d y : ι → V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : ∀ a ∈ I, d a ∉ S) (hdK : ∀ a ∈ I, d a ∉ K)
    (hT : ∀ a ∈ I, ∀ u ∈ K, ¬ (u ∈ S ∧ u + d a ∈ S))
    (hY : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → y a + y b ∉ K ∧ y a + y b + d a ∉ K ∧
      y a + y b + d b ∉ K ∧ y a + y b + d a + d b ∉ K)
    (hP : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ∀ w ∈ K, ¬ (w + (y a + y b) ∈ S ∧
      w + (y a + y b) + d a ∈ S ∧ w + (y a + y b) + d b ∈ S ∧
      w + (y a + y b) + d a + d b ∈ S)) :
    I.card * K.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  rw [← card_product]
  refine card_le_connectedMatchingNumber_of_family (I ×ˢ K)
    (fun p => ({p.2 + y p.1, p.2 + y p.1 + d p.1} : Finset V))
    (fun j hj => ?_) (fun j hj => ?_) (fun i hi j hj hij => ?_) (fun i hi j hj hij => ?_)
  · obtain ⟨ha, hu⟩ := mem_product.1 hj
    exact card_pair (ne_add_of_ne_zero (ne_zero_of_notMem_of_mem hKadd hu (hdK _ ha)) _)
  · obtain ⟨ha, -⟩ := mem_product.1 hj
    rw [coe_pair]
    exact SimpleGraph.isClique_pair.2 fun h => ⟨h, by rw [add_add_self_left]; exact hdS _ ha⟩
  · obtain ⟨a, u⟩ := i
    obtain ⟨b, v⟩ := j
    obtain ⟨ha, hu⟩ := mem_product.1 hi
    obtain ⟨hb, hv⟩ := mem_product.1 hj
    dsimp only at ha hu hb hv ⊢
    by_cases hab : a = b
    · subst hab
      have huv : u ≠ v := fun h => hij (by rw [h])
      refine disjoint_pair_of_add_ne (fun h => huv (add_right_cancel h)) ?_
      rw [add_add_add_right_zmod_two]
      intro h
      exact hdK a ha (by rw [← h]; exact hKadd u hu v hv)
    · obtain ⟨h1, h2, h3, h4⟩ := pair_cross_ne hKadd hu hv (hY a ha b hb hab)
      exact disjoint_pair_cross h1 h2 h3 h4
  · obtain ⟨a, u⟩ := i
    obtain ⟨b, v⟩ := j
    obtain ⟨ha, hu⟩ := mem_product.1 hi
    obtain ⟨hb, hv⟩ := mem_product.1 hj
    dsimp only at ha hu hb hv ⊢
    by_cases hab : a = b
    · subst hab
      have huv : u ≠ v := fun h => hij (by rw [h])
      refine exists_adj_pair_of_not_mem (fun h => huv (add_right_cancel h)) ?_ ?_
      · rw [add_add_add_right_zmod_two]
        intro h
        exact hdK a ha (by rw [← h]; exact hKadd u hu v hv)
      · rw [add_add_add_right_zmod_two]
        exact hT a ha _ (hKadd u hu v hv)
    · obtain ⟨h1, h2, h3, h4⟩ := pair_cross_ne hKadd hu hv (hY a ha b hb hab)
      refine exists_adj_cross_of_not_mem h1 h2 h3 h4 ?_
      rw [add_add_add_comm u (y a) v (y b)]
      exact hP a ha b hb hab _ (hKadd u hu v hv)

omit [Module (ZMod 2) V] in
/-- A translate avoiding a set: `|W| + |P| |K| < |V|` gives `y ∉ W` with `u + y ∉ P` for every
`u ∈ K`, since otherwise `V ⊆ W ∪ (P - K)`. -/
theorem exists_add_notMem_of_card_lt [Fintype V] {W P K : Finset V}
    (h : W.card + P.card * K.card < Fintype.card V) :
    ∃ y, y ∉ W ∧ ∀ u ∈ K, u + y ∉ P := by
  classical
  by_contra hne
  have hcov : (univ : Finset V) ⊆ W ∪ (P ×ˢ K).image (fun q => q.1 - q.2) := by
    intro y _
    by_cases hyW : y ∈ W
    · exact mem_union_left _ hyW
    · by_cases hex : ∃ u ∈ K, u + y ∈ P
      · obtain ⟨u, hu, hP⟩ := hex
        exact mem_union_right _
          (mem_image.2 ⟨(u + y, u), mem_product.2 ⟨hP, hu⟩, add_sub_cancel_left u y⟩)
      · exact absurd ⟨y, hyW, fun u hu h => hex ⟨u, hu, h⟩⟩ hne
  have h1 := card_le_card hcov
  rw [card_univ] at h1
  have h2 := card_union_le W ((P ×ˢ K).image fun q => q.1 - q.2)
  have h3 : ((P ×ˢ K).image fun q => q.1 - q.2).card ≤ P.card * K.card :=
    card_image_le.trans (card_product _ _).le
  generalize P.card * K.card = q at h h3
  omega

/-- The plane count on a coset: `K` closed under `+`, `d, f ∉ S ∪ K`, `K ∩ T_d = K ∩ T_f = ∅`
and `(4 + |P(d, f)|) |K| < |V|` give `2 |K| ≤ cm (capGraph S)`: a coset `y + K` off
`K + {0, d, f, d + f}` missing `P(d, f)` exists by the count, then the law of two directions. -/
theorem two_mul_card_le_cm_of_plane_count [Fintype V] [DecidableEq V] {S K : Finset V} {d f : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : d ∉ S) (hfS : f ∉ S) (hdK : d ∉ K)
    (hfK : f ∉ K) (hTd : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) (hTf : ∀ u ∈ K, ¬ (u ∈ S ∧ u + f ∈ S))
    (hcount : (4 + (S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S).card) * K.card <
      Fintype.card V) :
    2 * K.card ≤ connectedMatchingNumber (capGraph S) := by
  set W := K ∪ K.image (fun u => u + d) ∪ K.image (fun u => u + f) ∪
    K.image (fun u => u + (d + f)) with hW
  have hWc : W.card ≤ 4 * K.card := by
    rw [hW]
    have h1 := card_union_le (K ∪ K.image (fun u => u + d) ∪ K.image (fun u => u + f))
      (K.image fun u => u + (d + f))
    have h2 := card_union_le (K ∪ K.image (fun u => u + d)) (K.image fun u => u + f)
    have h3 := card_union_le K (K.image fun u => u + d)
    have i1 : (K.image fun u => u + d).card ≤ K.card := card_image_le
    have i2 : (K.image fun u => u + f).card ≤ K.card := card_image_le
    have i3 : (K.image fun u => u + (d + f)).card ≤ K.card := card_image_le
    omega
  obtain ⟨y, hyW, hyP⟩ := exists_add_notMem_of_card_lt (W := W) (K := K)
    (P := S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S) (by
      have e : (4 + (S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S).card) * K.card =
          4 * K.card + (S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S).card *
            K.card := by ring
      rw [e] at hcount
      generalize (S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S).card * K.card = q
        at hcount ⊢
      omega)
  have hback : ∀ e w, w + e ∈ K → w ∈ K.image (fun u => u + e) := fun e w h =>
    mem_image.2 ⟨w + e, h, by rw [add_assoc, add_self_zmod_two, add_zero]⟩
  exact two_mul_card_le_cm_of_two_directions (y := y) hKadd hdS hfS hdK hfK
    (fun h => hyW (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
    (fun h => hyW (mem_union_left _ (mem_union_left _ (mem_union_right _ (hback d y h)))))
    (fun h => hyW (mem_union_left _ (mem_union_right _ (hback f y h))))
    (fun h => hyW (mem_union_right _ (hback (d + f) y (by rw [← add_assoc]; exact h))))
    hTd hTf (fun u hu hP => hyP u hu (mem_filter.2 ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2⟩))

/-- The plane count at index sixteen: `|V| = 16 |K|` and `|P(d, f)| < 12` give `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_plane_count [Fintype V] [DecidableEq V] {S K : Finset V}
    {d f : V} (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : d ∉ S)
    (hfS : f ∉ S) (hdK : d ∉ K) (hfK : f ∉ K) (hTd : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S))
    (hTf : ∀ u ∈ K, ¬ (u ∈ S ∧ u + f ∈ S)) (hK16 : Fintype.card V = 16 * K.card)
    (hP : (S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S).card < 12) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  have h15 : (4 + (S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S).card) * K.card ≤
      15 * K.card := Nat.mul_le_mul_right _ (by omega)
  have h := two_mul_card_le_cm_of_plane_count hKadd hdS hfS hdK hfK hTd hTf (by omega)
  omega

/-- The planes of all pairs of directions of `D` inject into the zero-sum triples of `S`:
`∑_{(d, f) ∈ D × D} |P(d, f)| ≤ |{(a, b, c) ∈ S³ | a + b + c ∈ S}|`, by
`(d, f, w) ↦ (w, w + d, w + f)`. -/
theorem sum_card_plane_le_energy [DecidableEq V] (S D : Finset V) :
    ∑ p ∈ D ×ˢ D, (S.filter fun w => w + p.1 ∈ S ∧ w + p.2 ∈ S ∧ w + p.1 + p.2 ∈ S).card ≤
      ((S ×ˢ S ×ˢ S).filter fun q => q.1 + q.2.1 + q.2.2 ∈ S).card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun x => (x.2, x.2 + x.1.1, x.2 + x.1.2)) ?_ ?_
  · intro x hx
    obtain ⟨-, hw⟩ := mem_sigma.1 (mem_coe.1 hx)
    obtain ⟨hwS, h1, h2, h3⟩ := mem_filter.1 hw
    refine mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨hwS, mem_product.2 ⟨h1, h2⟩⟩, ?_⟩)
    have e : x.2 + (x.2 + x.1.1) + (x.2 + x.1.2) = x.2 + x.1.1 + x.1.2 := by
      rw [add_add_self_left]
      abel
    dsimp only
    rw [e]
    exact h3
  · rintro ⟨⟨d, f⟩, w⟩ - ⟨⟨d', f'⟩, w'⟩ - h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h1, h2⟩ := h
    rw [add_left_cancel h1, add_left_cancel h2]

/-- An energy count: `|E(S)| < t |D|²` gives `d, f ∈ D` with `|P(d, f)| < t`. -/
theorem exists_card_plane_lt_of_energy [DecidableEq V] {S D : Finset V} {t : ℕ}
    (h : ((S ×ˢ S ×ˢ S).filter fun q => q.1 + q.2.1 + q.2.2 ∈ S).card <
      t * (D.card * D.card)) :
    ∃ d ∈ D, ∃ f ∈ D, (S.filter fun w => w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S).card < t := by
  by_contra hne
  have hge : ∀ p ∈ D ×ˢ D,
      t ≤ (S.filter fun w => w + p.1 ∈ S ∧ w + p.2 ∈ S ∧ w + p.1 + p.2 ∈ S).card := by
    intro p hp
    obtain ⟨hd, hf⟩ := mem_product.1 hp
    by_contra hlt
    exact hne ⟨p.1, hd, p.2, hf, Nat.lt_of_not_le hlt⟩
  have hsum := sum_le_sum hge
  rw [sum_const, card_product, smul_eq_mul] at hsum
  have hE := sum_card_plane_le_energy S D
  have hc : D.card * D.card * t = t * (D.card * D.card) := mul_comm _ _
  rw [hc] at hsum
  generalize t * (D.card * D.card) = Q at h hsum
  omega

/-- The energy law at index sixteen: with `D_K = {e ∉ K ∪ S | K ∩ T_e = ∅}`, `|V| = 16 |K|` and
`|E(S)| < 12 |D_K|²` give `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_energy [Fintype V] [DecidableEq V] {S K : Finset V}
    (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hK16 : Fintype.card V = 16 * K.card)
    (hE : ((S ×ˢ S ×ˢ S).filter fun q => q.1 + q.2.1 + q.2.2 ∈ S).card <
      12 * ((univ.filter fun e => e ∉ K ∧ e ∉ S ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S)).card *
        (univ.filter fun e => e ∉ K ∧ e ∉ S ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S)).card)) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  obtain ⟨d, hd, f, hf, hP⟩ := exists_card_plane_lt_of_energy hE
  obtain ⟨-, hdK, hdS, hTd⟩ := mem_filter.1 hd
  obtain ⟨-, hfK, hfS, hTf⟩ := mem_filter.1 hf
  exact card_le_eight_mul_cm_of_plane_count hK0 hKadd hdS hfS hdK hfK hTd hTf hK16 hP

/-- `c + q ∈ K` gives `c = q + k` with `k = c + q ∈ K`. -/
theorem eq_add_of_add_mem {K : Finset V} {c q : V} (h : c + q ∈ K) : ∃ k ∈ K, c = q + k :=
  ⟨c + q, h, by rw [add_comm c q, add_add_self_left]⟩

/-- One step of the coset choice: directions `d b` with cosets `y b` (`b ∈ B`), a new direction
`e` and `(∑_{b ∈ B} (4 + |P(e, d b)|)) |K| < |V|` give `z` with `z + y b ∉ K + {0, e, d b, e + d b}`
and `(z + y b + K) ∩ P(e, d b) = ∅` for every `b ∈ B`. -/
theorem exists_coset_of_plane_count [Fintype V] [DecidableEq V] {ι : Type} {S K : Finset V}
    {B : Finset ι} {d y : ι → V} {e : V}
    (h : (∑ b ∈ B, (4 + (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S).card)) *
      K.card < Fintype.card V) :
    ∃ z : V, ∀ b ∈ B, (z + y b ∉ K ∧ z + y b + e ∉ K ∧ z + y b + d b ∉ K ∧
      z + y b + e + d b ∉ K) ∧ ∀ w ∈ K, ¬ (w + (z + y b) ∈ S ∧ w + (z + y b) + e ∈ S ∧
        w + (z + y b) + d b ∈ S ∧ w + (z + y b) + e + d b ∈ S) := by
  set Q : ι → Finset V := fun b => insert 0 (insert e (insert (d b) (insert (e + d b)
    (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S)))) with hQ
  set F := B.biUnion fun b => (Q b ×ˢ K).image fun p => p.1 + p.2 + y b with hF
  have hQc : ∀ b, (Q b).card ≤
      4 + (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S).card := by
    intro b
    rw [hQ]
    dsimp only
    refine (card_insert_le _ _).trans ?_
    have h1 := card_insert_le e (insert (d b) (insert (e + d b)
      (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S)))
    have h2 := card_insert_le (d b) (insert (e + d b)
      (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S))
    have h3 := card_insert_le (e + d b)
      (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S)
    omega
  have hFc : F.card ≤ (∑ b ∈ B,
      (4 + (S.filter fun w => w + e ∈ S ∧ w + d b ∈ S ∧ w + e + d b ∈ S).card)) * K.card := by
    rw [hF, sum_mul]
    refine card_biUnion_le.trans (sum_le_sum fun b _ => ?_)
    exact card_image_le.trans ((card_product _ _).le.trans (Nat.mul_le_mul_right _ (hQc b)))
  obtain ⟨z, -, hzF⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [card_univ]; omega : F.card < (univ : Finset V).card)
  have hin : ∀ b ∈ B, ∀ q ∈ Q b, ∀ k ∈ K, z + y b ≠ q + k := by
    intro b hb q hq k hk hzq
    refine hzF (mem_biUnion.2 ⟨b, hb, mem_image.2 ⟨(q, k), mem_product.2 ⟨hq, hk⟩, ?_⟩⟩)
    dsimp only
    rw [← hzq, add_assoc, add_self_zmod_two, add_zero]
  have hmem : ∀ b, (0 : V) ∈ Q b ∧ e ∈ Q b ∧ d b ∈ Q b ∧ e + d b ∈ Q b := fun b => by
    rw [hQ]
    dsimp only
    refine ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)),
      mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))⟩
  refine ⟨z, fun b hb => ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_⟩⟩
  · exact hin b hb 0 (hmem b).1 _ h (by rw [zero_add])
  · obtain ⟨k, hk, hzk⟩ := eq_add_of_add_mem h
    exact hin b hb e (hmem b).2.1 k hk hzk
  · obtain ⟨k, hk, hzk⟩ := eq_add_of_add_mem h
    exact hin b hb (d b) (hmem b).2.2.1 k hk hzk
  · rw [add_assoc (z + y b) e (d b)] at h
    obtain ⟨k, hk, hzk⟩ := eq_add_of_add_mem h
    exact hin b hb (e + d b) (hmem b).2.2.2 k hk hzk
  · intro w hw hP
    have hq : w + (z + y b) ∈ Q b := by
      rw [hQ]
      dsimp only
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_filter.2 ⟨hP.1, hP.2.1, hP.2.2.1, hP.2.2.2⟩))))
    exact hin b hb _ hq w hw (by rw [add_comm w, add_assoc, add_self_zmod_two, add_zero])

omit [Module (ZMod 2) V] in
/-- The conditions on two cosets are symmetric. -/
theorem cosets_symm {S K : Finset V} {p q e f : V}
    (h : (p + q ∉ K ∧ p + q + e ∉ K ∧ p + q + f ∉ K ∧ p + q + e + f ∉ K) ∧
      ∀ w ∈ K, ¬ (w + (p + q) ∈ S ∧ w + (p + q) + e ∈ S ∧ w + (p + q) + f ∈ S ∧
        w + (p + q) + e + f ∈ S)) :
    (q + p ∉ K ∧ q + p + f ∉ K ∧ q + p + e ∉ K ∧ q + p + f + e ∉ K) ∧
      ∀ w ∈ K, ¬ (w + (q + p) ∈ S ∧ w + (q + p) + f ∈ S ∧ w + (q + p) + e ∈ S ∧
        w + (q + p) + f + e ∈ S) := by
  rw [add_comm q p]
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  refine ⟨⟨h1, h3, h2, by rwa [add_right_comm (p + q) f e]⟩, fun w hw ha => h5 w hw
    ⟨ha.1, ha.2.2.1, ha.2.1, by rw [add_right_comm (w + (p + q)) e f]; exact ha.2.2.2⟩⟩

/-- The coset choice for a sequence of directions: `(∑_{b < a} (4 + |P(d a, d b)|)) |K| < |V|` for
every `a < r` gives cosets `y` with the conditions of `card_mul_card_le_cm_of_directions` for every
pair `b < a < r`. -/
theorem exists_cosets_of_plane_count [Fintype V] [DecidableEq V] {S K : Finset V} {d : ℕ → V}
    {r : ℕ} (hcount : ∀ a < r, (∑ b ∈ range a,
      (4 + (S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S).card)) * K.card <
        Fintype.card V) :
    ∃ y : ℕ → V, ∀ a < r, ∀ b < a, (y a + y b ∉ K ∧ y a + y b + d a ∉ K ∧
      y a + y b + d b ∉ K ∧ y a + y b + d a + d b ∉ K) ∧ ∀ w ∈ K, ¬ (w + (y a + y b) ∈ S ∧
        w + (y a + y b) + d a ∈ S ∧ w + (y a + y b) + d b ∈ S ∧
        w + (y a + y b) + d a + d b ∈ S) := by
  induction r with
  | zero => exact ⟨fun _ => 0, fun a ha => absurd ha (Nat.not_lt_zero a)⟩
  | succ r ih =>
    obtain ⟨y, hy⟩ := ih fun a ha => hcount a (Nat.lt_succ_of_lt ha)
    obtain ⟨z, hz⟩ := exists_coset_of_plane_count (B := range r) (d := d) (y := y) (e := d r)
      (hcount r (Nat.lt_succ_self r))
    refine ⟨fun i => if i = r then z else y i, fun a ha b hba => ?_⟩
    have hbr : b ≠ r := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with har | rfl
    · have har' : a ≠ r := by omega
      simp only [if_neg har', if_neg hbr]
      exact hy a har b hba
    · simp only [if_neg hbr]
      exact hz b (mem_range.2 hba)

/-- Directions by a plane count: `K` closed under `+`, directions `d a ∉ S ∪ K` with
`K ∩ T_(d a) = ∅` for `a < r`, and `(∑_{b < a} (4 + |P(d a, d b)|)) |K| < |V|` for every `a < r`
give `r |K| ≤ cm (capGraph S)`. -/
theorem mul_card_le_cm_of_plane_count [Fintype V] [DecidableEq V] {S K : Finset V}
    {d : ℕ → V} {r : ℕ} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : ∀ a < r, d a ∉ S)
    (hdK : ∀ a < r, d a ∉ K) (hT : ∀ a < r, ∀ u ∈ K, ¬ (u ∈ S ∧ u + d a ∈ S))
    (hcount : ∀ a < r, (∑ b ∈ range a,
      (4 + (S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S).card)) * K.card <
        Fintype.card V) :
    r * K.card ≤ connectedMatchingNumber (capGraph S) := by
  obtain ⟨y, hy⟩ := exists_cosets_of_plane_count hcount
  have hC : ∀ a ∈ range r, ∀ b ∈ range r, a ≠ b → (y a + y b ∉ K ∧ y a + y b + d a ∉ K ∧
      y a + y b + d b ∉ K ∧ y a + y b + d a + d b ∉ K) ∧ ∀ w ∈ K, ¬ (w + (y a + y b) ∈ S ∧
        w + (y a + y b) + d a ∈ S ∧ w + (y a + y b) + d b ∈ S ∧
        w + (y a + y b) + d a + d b ∈ S) := by
    intro a ha b hb hab
    rw [mem_range] at ha hb
    rcases lt_or_gt_of_ne hab with h | h
    · exact cosets_symm (hy b hb a h)
    · exact hy a ha b h
  have h := card_mul_card_le_cm_of_directions (I := range r) (d := d) (y := y) hKadd
    (fun a ha => hdS a (mem_range.1 ha)) (fun a ha => hdK a (mem_range.1 ha))
    (fun a ha => hT a (mem_range.1 ha)) (fun a ha b hb hab => (hC a ha b hb hab).1)
    (fun a ha b hb hab => (hC a ha b hb hab).2)
  rwa [card_range] at h

/-- Directions by a plane count at index `|V| / |K|`: with `|V| ≤ 8 r |K|` they give
`|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_plane_count_directions [Fintype V] [DecidableEq V]
    {S K : Finset V} {d : ℕ → V} {r : ℕ} (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hdS : ∀ a < r, d a ∉ S) (hdK : ∀ a < r, d a ∉ K)
    (hT : ∀ a < r, ∀ u ∈ K, ¬ (u ∈ S ∧ u + d a ∈ S))
    (hcount : ∀ a < r, (∑ b ∈ range a,
      (4 + (S.filter fun w => w + d a ∈ S ∧ w + d b ∈ S ∧ w + d a + d b ∈ S).card)) * K.card <
        Fintype.card V)
    (hr : Fintype.card V ≤ 8 * (r * K.card)) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h := mul_card_le_cm_of_plane_count hKadd hdS hdK hT hcount
  omega

/-- The diagonal on the class: with complete sections of index at most four, `m ≤ 16 |K|`,
`d ∉ S ∪ K` and `K ∩ T_d = ∅` give `|V| ≤ (2 + |T_d|) |K|`; at index sixteen `|T_d| ≥ 14`, so the
pair `(d, d)` never meets the plane count of `card_le_eight_mul_cm_of_plane_count`. -/
theorem card_le_mul_of_avoid_of_section [Fintype V] [DecidableEq V] {S K : Finset V} {m : ℕ}
    {d : V}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ 4 * H.card →
      ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hK : m ≤ 16 * K.card)
    (hdS : d ∉ S) (hdK : d ∉ K) (hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) :
    Fintype.card V ≤ (2 + (S.filter fun s => s + d ∈ S).card) * K.card := by
  by_contra hlt
  have hW : (K ∪ K.image (fun u => u + d)).card +
      (S.filter fun s => s + d ∈ S).card * K.card < Fintype.card V := by
    have h1 := card_union_le K (K.image fun u => u + d)
    have h2 : (K.image fun u => u + d).card ≤ K.card := card_image_le
    have e : (2 + (S.filter fun s => s + d ∈ S).card) * K.card =
        2 * K.card + (S.filter fun s => s + d ∈ S).card * K.card := by ring
    rw [e] at hlt
    generalize (S.filter fun s => s + d ∈ S).card * K.card = q at hlt ⊢
    omega
  obtain ⟨y, hyW, hyT⟩ := exists_add_notMem_of_card_lt hW
  have hyK : y ∉ K := fun h => hyW (mem_union_left _ h)
  have hdisj : Disjoint K (K.image fun u => u + y) := by
    refine disjoint_left.2 fun w hwK hwI => hyK ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hwI
    have h := hKadd u hu _ hwK
    rwa [← add_assoc, add_self_zmod_two, zero_add] at h
  have hcard : (K ∪ K.image fun u => u + y).card = 2 * K.card := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective y)]
    ring
  have hdU : d ∉ K ∪ K.image (fun u => u + y) := by
    rw [mem_union_image_add_iff]
    rintro (h | h)
    · exact hdK h
    · exact hyW (mem_union_right _ (mem_image.2 ⟨d + y, h, by
        rw [add_comm d y, add_assoc, add_self_zmod_two, add_zero]⟩))
  obtain ⟨a, ha, haU, had⟩ := exists_mem_inter_of_section hsec (mem_union_left _ hK0)
    (add_mem_union_image_add hKadd) (by rw [hcard]; omega) hdU hdS
  rcases mem_union_image_add_iff.1 haU with h | h
  · exact hT a h ⟨ha, had⟩
  · have e : a + y + y = a := by rw [add_assoc, add_self_zmod_two, add_zero]
    exact hyT (a + y) h (mem_filter.2 ⟨by rw [e]; exact ha, by rw [e]; exact had⟩)

/-- On the class at index sixteen the diagonal pair fails the plane count: with complete sections of
index at most four, `|V| = 16 |K|`, `d ∉ S ∪ K` and `K ∩ T_d = ∅`, `|P(d, d)| ≥ 14`. -/
theorem fourteen_le_card_plane_diagonal_of_section [Fintype V] [DecidableEq V] {S K : Finset V}
    {d : V}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) →
      Fintype.card V ≤ 4 * H.card → ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hK16 : Fintype.card V = 16 * K.card) (hdS : d ∉ S) (hdK : d ∉ K)
    (hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) :
    14 ≤ (S.filter fun w => w + d ∈ S ∧ w + d ∈ S ∧ w + d + d ∈ S).card := by
  have h := card_le_mul_of_avoid_of_section hsec hK0 hKadd hK16.le hdS hdK hT
  have e : (S.filter fun w => w + d ∈ S ∧ w + d ∈ S ∧ w + d + d ∈ S) =
      S.filter fun s => s + d ∈ S := by
    refine filter_congr fun w hw => ?_
    rw [add_assoc w d d, add_self_zmod_two, add_zero]
    exact ⟨fun h => h.1, fun h => ⟨h, h, hw⟩⟩
  rw [e]
  have hpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  rw [hK16] at h
  have h' := Nat.le_of_mul_le_mul_right h hpos
  omega

/-- The ladder over indices: with complete sections of index at most `M`, no direction
`d ∉ S ∪ K` of a subgroup `K` with `m ≤ 2 M |K|` has `K ∩ T_d = ∅`. -/
theorem not_avoid_of_section_index {S K : Finset V} {m M : ℕ} {d : V}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ M * H.card →
      ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hK : m ≤ 2 * M * K.card)
    (hdS : d ∉ S) (hdK : d ∉ K) : ¬ ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S) := fun hT => by
  classical
  have hdisj : Disjoint K (K.image fun u => u + d) := by
    refine disjoint_left.2 fun w hwK hwI => hdK ?_
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hwI
    have h := hKadd u hu _ hwK
    rwa [← add_assoc, add_self_zmod_two, zero_add] at h
  have hcard : (K ∪ K.image fun u => u + d).card = 2 * K.card := by
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective d)]
    ring
  have hd0 : d ≠ 0 := fun h => hdK (h ▸ hK0)
  have hdH : d ∈ K ∪ K.image fun u => u + d :=
    mem_union_image_add_iff.2 (Or.inr (by rw [add_self_zmod_two]; exact hK0))
  obtain ⟨s, hs, hsH, hsd⟩ := hsec _ (mem_union_left _ hK0) (add_mem_union_image_add hKadd)
    (by rw [hcard]; calc m ≤ 2 * M * K.card := hK
                       _ = M * (2 * K.card) := by ring) d hdH hd0 hdS
  rcases mem_union_image_add_iff.1 hsH with h | h
  · exact hT s h ⟨hs, hsd⟩
  · exact hT (s + d) h ⟨hsd, by rwa [add_assoc, add_self_zmod_two, add_zero]⟩

omit [Module (ZMod 2) V] in
/-- The bottom of the ladder: the section of `{0, e}` is incomplete at `e ∉ S`. -/
theorem not_section_complete_pair [DecidableEq V] {S : Finset V} {e : V} (heS : e ∉ S) :
    ¬ ∃ s ∈ S, s ∈ ({0, e} : Finset V) ∧ s + e ∈ S := by
  rintro ⟨s, hs, hsH, hse⟩
  rcases mem_insert.1 hsH with rfl | h
  · rw [zero_add] at hse
    exact heS hse
  · rw [mem_singleton] at h
    exact heS (h ▸ hs)

end HadwigerAndPlane
