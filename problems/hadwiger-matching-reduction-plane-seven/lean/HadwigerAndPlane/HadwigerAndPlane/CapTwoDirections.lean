import HadwigerAndPlane.CapSectionCosets

set_option autoImplicit false

/-!
# Two directions on one subgroup: incomplete sections of index eight and sixteen

For `S : Finset V` in a finite
ZMod 2-module `V`, `T_d = {s ∈ S | s + d ∈ S}` and
`P(d, f) = {w | w ∈ S, w + d ∈ S, w + f ∈ S, w + d + f ∈ S}`.

* `card_add_card_le_cm_of_two_directions`: pairs `{x, x + d}` (`x ∈ A`) and `{z, z + f}`
  (`z ∈ B`), disjoint, with `x + x' ∉ T_d`, `z + z' ∉ T_f` and `x + z ∉ P(d, f)`, give
  `|A| + |B| ≤ cm (capGraph S)`.
* `two_mul_card_le_cm_of_two_directions`: a subgroup `K`, `0, d, y, y + f` in four distinct
  cosets of `K`, `K ∩ (T_d ∪ T_f) = ∅` and `(y + K) ∩ P(d, f) = ∅` give `2 |K| ≤ cm`.
* `avoid_iff_section_incomplete`: `K ∩ T_d = ∅` iff the section of `K ∪ (K + d)` is
  incomplete at `d`; so the hypotheses above are two incomplete sections of index eight.
* `not_avoid_of_section_eight`, `two_directions_iff_empty`: complete sections of index at
  most eight exclude them; `eight_mul_card_lt_of_avoid_of_section`: complete sections of index at
  most four force `8 |K| < |V|`.
* `card_le_cm_of_two_points`: one subgroup `U` whose section is incomplete at two points
  `d, f`, and `y ∉ U` with `(y + U) ∩ P(d, f) = ∅`, give `|U| ≤ cm`; for a cap,
  `d + f ∈ S` gives `P(d, f) = ∅` (`not_plane_of_add_mem`).
* `card_le_cm_of_sparse_section`: a cap, `s ∈ S ∩ U`, `y ∉ U` and
  `2 (1 + k + k²) < |U|` with `k = |S ∩ U|` give `|U| ≤ cm`.
* `two_mul_card_le_cm_of_sparse_sixteenth`: a cap, `s ∈ S`, `4 |K| < |V|` and
  `2 (|K| + |S| + |S ∩ K| |S|) < |V|` give `2 |K| ≤ cm`; at `|V| = 16 |K|` the condition
  reads `(|S ∩ K| + 1) |S| < 7 |K|` and gives `|V| ≤ 8 cm`.
* `not_avoid_coset_of_section`: the one-direction law on a coset `a + U` is the coset law on
  `U`; with complete sections of index at most four it never applies at index at most eight.

No enumeration: two families of pairs indexed by a disjoint sum, and one translate of a set
meeting it by a count.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- `a = b + c` gives `a + b = c`. -/
theorem add_eq_of_eq_add_zmod_two {a b c : V} (h : a = b + c) : a + b = c := by
  rw [h, add_right_comm, add_self_zmod_two, zero_add]

/-- `a + b = c + e` gives `a + c = b + e`. -/
theorem add_eq_add_swap_zmod_two {a b c e : V} (h : a + b = c + e) : a + c = b + e := by
  rw [eq_sub_of_add_eq h]
  calc c + e - b + c = (c + c) + e - (b + b) + b := by abel
    _ = b + e := by rw [add_self_zmod_two, add_self_zmod_two]; abel

/-- `u + y + (u' + y) = u + u'`. -/
theorem add_add_add_right_zmod_two (u u' y : V) : u + y + (u' + y) = u + u' := by
  rw [add_add_add_comm, add_self_zmod_two, add_zero]

/-- Two pairs `{x, x + d}` and `{x', x' + d}` with `x ≠ x'` and `x + x' ≠ d` are disjoint. -/
theorem disjoint_pair_of_add_ne [DecidableEq V] {d x x' : V} (hxx : x ≠ x') (hd : x + x' ≠ d) :
    Disjoint ({x, x + d} : Finset V) {x', x' + d} := by
  refine disjoint_left.2 fun v hv hv' => ?_
  simp only [mem_insert, mem_singleton] at hv hv'
  rcases hv with rfl | rfl <;> rcases hv' with h | h
  · exact hxx h
  · exact hd (add_eq_of_eq_add_zmod_two h)
  · exact hd (by rw [← h, add_add_self_left])
  · exact hxx (add_right_cancel h)

omit [Module (ZMod 2) V] in
/-- The pairs `{x, x + d}` and `{z, z + f}` are disjoint when their points differ across. -/
theorem disjoint_pair_cross [DecidableEq V] {d f x z : V} (h1 : x ≠ z) (h2 : x ≠ z + f)
    (h3 : x + d ≠ z) (h4 : x + d ≠ z + f) : Disjoint ({x, x + d} : Finset V) {z, z + f} := by
  refine disjoint_left.2 fun v hv hv' => ?_
  simp only [mem_insert, mem_singleton] at hv hv'
  rcases hv with rfl | rfl <;> rcases hv' with h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

/-- The pairs `{x, x + d}` and `{x', x' + d}` touch in `capGraph S` when `x ≠ x'`,
`x + x' ≠ d` and `x + x' ∉ T_d`. -/
theorem exists_adj_pair_of_not_mem [DecidableEq V] {S : Finset V} {d x x' : V} (hxx : x ≠ x')
    (hd : x + x' ≠ d) (hT : ¬ (x + x' ∈ S ∧ x + x' + d ∈ S)) :
    ∃ v ∈ ({x, x + d} : Finset V), ∃ w ∈ ({x', x' + d} : Finset V), (capGraph S).Adj v w := by
  by_cases h : x + x' ∈ S
  · refine ⟨x, mem_insert_self _ _, x' + d, mem_insert_of_mem (mem_singleton_self _), ?_, ?_⟩
    · intro h'
      exact hd (add_eq_of_eq_add_zmod_two h')
    · rw [← add_assoc]
      exact fun h2 => hT ⟨h, h2⟩
  · exact ⟨x, mem_insert_self _ _, x', mem_insert_self _ _, hxx, h⟩

omit [Module (ZMod 2) V] in
/-- The pairs `{x, x + d}` and `{z, z + f}` touch when their points differ across and
`x + z ∉ P(d, f)`. -/
theorem exists_adj_cross_of_not_mem [DecidableEq V] {S : Finset V} {d f x z : V}
    (h1 : x ≠ z) (h2 : x ≠ z + f) (h3 : x + d ≠ z) (h4 : x + d ≠ z + f)
    (hP : ¬ (x + z ∈ S ∧ x + z + d ∈ S ∧ x + z + f ∈ S ∧ x + z + d + f ∈ S)) :
    ∃ v ∈ ({x, x + d} : Finset V), ∃ w ∈ ({z, z + f} : Finset V), (capGraph S).Adj v w := by
  have hx : x ∈ ({x, x + d} : Finset V) := mem_insert_self _ _
  have hxd : x + d ∈ ({x, x + d} : Finset V) := mem_insert_of_mem (mem_singleton_self _)
  have hz : z ∈ ({z, z + f} : Finset V) := mem_insert_self _ _
  have hzf : z + f ∈ ({z, z + f} : Finset V) := mem_insert_of_mem (mem_singleton_self _)
  by_cases a1 : x + z ∈ S
  · by_cases a2 : x + z + d ∈ S
    · by_cases a3 : x + z + f ∈ S
      · refine ⟨x + d, hxd, z + f, hzf, h4, ?_⟩
        have e : x + d + (z + f) = x + z + d + f := by abel
        rw [e]
        exact fun a4 => hP ⟨a1, a2, a3, a4⟩
      · refine ⟨x, hx, z + f, hzf, h2, ?_⟩
        rw [← add_assoc]
        exact a3
    · refine ⟨x + d, hxd, z, hz, h3, ?_⟩
      rw [add_right_comm]
      exact a2
  · exact ⟨x, hx, z, hz, h1, a1⟩

/-- Two directions: pairs `{x, x + d}` (`x ∈ A`) and `{z, z + f}` (`z ∈ B`) for `d, f ∉ S`,
pairwise disjoint (`x + x' ≠ d`, `z + z' ≠ f`, distinct points across) and pairwise touching
(`x + x' ∉ T_d`, `z + z' ∉ T_f`, `x + z ∉ P(d, f)`), give `|A| + |B| ≤ cm (capGraph S)`. -/
theorem card_add_card_le_cm_of_two_directions [Finite V] {S A B : Finset V} {d f : V}
    (hdS : d ∉ S) (hfS : f ∉ S)
    (hA : ∀ x ∈ A, ∀ x' ∈ A, x + x' ≠ d) (hB : ∀ z ∈ B, ∀ z' ∈ B, z + z' ≠ f)
    (hAB : ∀ x ∈ A, ∀ z ∈ B, x ≠ z ∧ x ≠ z + f ∧ x + d ≠ z ∧ x + d ≠ z + f)
    (hTA : ∀ x ∈ A, ∀ x' ∈ A, x ≠ x' → ¬ (x + x' ∈ S ∧ x + x' + d ∈ S))
    (hTB : ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' → ¬ (z + z' ∈ S ∧ z + z' + f ∈ S))
    (hP : ∀ x ∈ A, ∀ z ∈ B,
      ¬ (x + z ∈ S ∧ x + z + d ∈ S ∧ x + z + f ∈ S ∧ x + z + d + f ∈ S)) :
    A.card + B.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have hpair : ∀ (e x : V), e ∉ S → e ≠ 0 → ({x, x + e} : Finset V).card = 2 ∧
      (capGraph S).IsClique (({x, x + e} : Finset V) : Set V) := fun e x heS he0 =>
    ⟨card_pair (ne_add_of_ne_zero he0 x), by
      rw [coe_pair]
      exact SimpleGraph.isClique_pair.2 fun h => ⟨h, by rw [add_add_self_left]; exact heS⟩⟩
  have hd0 : ∀ x ∈ A, d ≠ 0 := fun x hx h => hA x hx x hx (by rw [add_self_zmod_two, h])
  have hf0 : ∀ z ∈ B, f ≠ 0 := fun z hz h => hB z hz z hz (by rw [add_self_zmod_two, h])
  rw [← card_disjSum]
  refine card_le_connectedMatchingNumber_of_family (A.disjSum B)
    (Sum.elim (fun x => ({x, x + d} : Finset V)) fun z => ({z, z + f} : Finset V))
    (fun j hj => ?_) (fun j hj => ?_) (fun i hi j hj hij => ?_) (fun i hi j hj hij => ?_)
  · rcases j with x | z
    · exact (hpair d x hdS (hd0 x (inl_mem_disjSum.1 hj))).1
    · exact (hpair f z hfS (hf0 z (inr_mem_disjSum.1 hj))).1
  · rcases j with x | z
    · exact (hpair d x hdS (hd0 x (inl_mem_disjSum.1 hj))).2
    · exact (hpair f z hfS (hf0 z (inr_mem_disjSum.1 hj))).2
  · rcases i with x | z <;> rcases j with x' | z'
    · have hne : x ≠ x' := fun h => hij (congrArg Sum.inl h)
      exact disjoint_pair_of_add_ne hne (hA x (inl_mem_disjSum.1 hi) x' (inl_mem_disjSum.1 hj))
    · obtain ⟨h1, h2, h3, h4⟩ := hAB x (inl_mem_disjSum.1 hi) z' (inr_mem_disjSum.1 hj)
      exact disjoint_pair_cross h1 h2 h3 h4
    · obtain ⟨h1, h2, h3, h4⟩ := hAB x' (inl_mem_disjSum.1 hj) z (inr_mem_disjSum.1 hi)
      exact (disjoint_pair_cross h1 h2 h3 h4).symm
    · have hne : z ≠ z' := fun h => hij (congrArg Sum.inr h)
      exact disjoint_pair_of_add_ne hne (hB z (inr_mem_disjSum.1 hi) z' (inr_mem_disjSum.1 hj))
  · rcases i with x | z <;> rcases j with x' | z'
    · have hx := inl_mem_disjSum.1 hi
      have hx' := inl_mem_disjSum.1 hj
      have hne : x ≠ x' := fun h => hij (congrArg Sum.inl h)
      exact exists_adj_pair_of_not_mem hne (hA x hx x' hx') (hTA x hx x' hx' hne)
    · have hx := inl_mem_disjSum.1 hi
      have hz := inr_mem_disjSum.1 hj
      obtain ⟨h1, h2, h3, h4⟩ := hAB x hx z' hz
      exact exists_adj_cross_of_not_mem h1 h2 h3 h4 (hP x hx z' hz)
    · have hz := inr_mem_disjSum.1 hi
      have hx := inl_mem_disjSum.1 hj
      obtain ⟨h1, h2, h3, h4⟩ := hAB x' hx z hz
      obtain ⟨v, hv, w, hw, hvw⟩ := exists_adj_cross_of_not_mem h1 h2 h3 h4 (hP x' hx z hz)
      exact ⟨w, hw, v, hv, hvw.symm⟩
    · have hz := inr_mem_disjSum.1 hi
      have hz' := inr_mem_disjSum.1 hj
      have hne : z ≠ z' := fun h => hij (congrArg Sum.inr h)
      exact exists_adj_pair_of_not_mem hne (hB z hz z' hz') (hTB z hz z' hz' hne)

/-- The law of two directions on a subgroup: `K` a subgroup, `d, f ∉ S`, `0, d, y, y + f` in four
distinct cosets of `K`, `K ∩ T_d = K ∩ T_f = ∅` and `(y + K) ∩ P(d, f) = ∅` give
`2 |K| ≤ cm (capGraph S)`: the pairs `{x, x + d}` (`x ∈ K`) and `{z, z + f}` (`z ∈ y + K`). -/
theorem two_mul_card_le_cm_of_two_directions [Finite V] {S K : Finset V} {d f y : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : d ∉ S) (hfS : f ∉ S)
    (hdK : d ∉ K) (hfK : f ∉ K) (hyK : y ∉ K) (hydK : y + d ∉ K) (hyfK : y + f ∉ K)
    (hydfK : y + d + f ∉ K)
    (hTd : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) (hTf : ∀ u ∈ K, ¬ (u ∈ S ∧ u + f ∈ S))
    (hP : ∀ u ∈ K, ¬ (u + y ∈ S ∧ u + y + d ∈ S ∧ u + y + f ∈ S ∧ u + y + d + f ∈ S)) :
    2 * K.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have hBc : (K.image fun u => u + y).card = K.card :=
    card_image_of_injective _ (add_left_injective y)
  have hA : ∀ x ∈ K, ∀ x' ∈ K, x + x' ≠ d := fun x hx x' hx' h => hdK (h ▸ hKadd x hx x' hx')
  have hB : ∀ z ∈ K.image (fun u => u + y), ∀ z' ∈ K.image (fun u => u + y), z + z' ≠ f := by
    intro z hz z' hz' h
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hz'
    rw [add_add_add_right_zmod_two] at h
    exact hfK (h ▸ hKadd u hu u' hu')
  have hAB : ∀ x ∈ K, ∀ z ∈ K.image (fun u => u + y),
      x ≠ z ∧ x ≠ z + f ∧ x + d ≠ z ∧ x + d ≠ z + f := by
    intro x hx z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    have hxu := hKadd x hx u hu
    refine ⟨fun h => hyK ?_, fun h => hyfK ?_, fun h => hydK ?_, fun h => hydfK ?_⟩
    · rwa [add_eq_of_eq_add_zmod_two h] at hxu
    · rw [add_assoc] at h
      rwa [add_eq_of_eq_add_zmod_two h] at hxu
    · rw [add_eq_add_swap_zmod_two h, add_comm] at hxu
      exact hxu
    · rw [add_assoc] at h
      rw [add_eq_add_swap_zmod_two h] at hxu
      have e : d + (y + f) = y + d + f := by abel
      rwa [e] at hxu
  have hTA : ∀ x ∈ K, ∀ x' ∈ K, x ≠ x' → ¬ (x + x' ∈ S ∧ x + x' + d ∈ S) :=
    fun x hx x' hx' _ => hTd _ (hKadd x hx x' hx')
  have hTB : ∀ z ∈ K.image (fun u => u + y), ∀ z' ∈ K.image (fun u => u + y), z ≠ z' →
      ¬ (z + z' ∈ S ∧ z + z' + f ∈ S) := by
    intro z hz z' hz' _
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    obtain ⟨u', hu', rfl⟩ := mem_image.1 hz'
    rw [add_add_add_right_zmod_two]
    exact hTf _ (hKadd u hu u' hu')
  have hPAB : ∀ x ∈ K, ∀ z ∈ K.image (fun u => u + y),
      ¬ (x + z ∈ S ∧ x + z + d ∈ S ∧ x + z + f ∈ S ∧ x + z + d + f ∈ S) := by
    intro x hx z hz
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hz
    rw [← add_assoc]
    exact hP _ (hKadd x hx u hu)
  have h := card_add_card_le_cm_of_two_directions hdS hfS hA hB hAB hTA hTB hPAB
  rw [hBc] at h
  omega

/-- The law of two directions at index sixteen: `|V| ≤ 16 |K|` gives `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_two_directions [Fintype V] {S K : Finset V} {d f y : V}
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : d ∉ S) (hfS : f ∉ S)
    (hdK : d ∉ K) (hfK : f ∉ K) (hyK : y ∉ K) (hydK : y + d ∉ K) (hyfK : y + f ∉ K)
    (hydfK : y + d + f ∉ K)
    (hTd : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) (hTf : ∀ u ∈ K, ¬ (u ∈ S ∧ u + f ∈ S))
    (hP : ∀ u ∈ K, ¬ (u + y ∈ S ∧ u + y + d ∈ S ∧ u + y + f ∈ S ∧ u + y + d + f ∈ S))
    (hK : Fintype.card V ≤ 16 * K.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have h := two_mul_card_le_cm_of_two_directions hKadd hdS hfS hdK hfK hyK hydK hyfK hydfK
    hTd hTf hP
  omega

/-- For a cap, `d + f ∈ S` leaves no `w` with `w, w + d, w + f, w + d + f ∈ S`. -/
theorem not_plane_of_add_mem {S : Finset V} (hcap : ∀ x ∈ S, ∀ z ∈ S, x + z ∉ S) {d f : V}
    (hdf : d + f ∈ S) (w : V) : ¬ (w ∈ S ∧ w + d ∈ S ∧ w + f ∈ S ∧ w + d + f ∈ S) :=
  fun ⟨_, h2, h3, _⟩ => hcap _ h2 _ h3 (by rwa [add_add_add_comm, add_self_zmod_two, zero_add])

/-- The section reading: `K ∩ T_d = ∅` iff no `s ∈ S ∩ (K ∪ (K + d))` has `s + d ∈ S`, i.e. the
section of the subgroup `K ∪ (K + d)` is incomplete at `d`. -/
theorem avoid_iff_section_incomplete [DecidableEq V] {S K : Finset V} {d : V} :
    (∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) ↔
      ∀ s ∈ S, s ∈ K ∪ K.image (fun u => u + d) → s + d ∉ S := by
  constructor
  · intro h s hs hsU hsd
    rcases mem_union_image_add_iff.1 hsU with hK | hK
    · exact h s hK ⟨hs, hsd⟩
    · exact h _ hK ⟨hsd, by rwa [add_assoc, add_self_zmod_two, add_zero]⟩
  · intro h u hu hT
    exact h u hT.1 (mem_union_left _ hu) hT.2

/-- With complete sections of index at most four, `d ∉ S`, `d ∉ K` and `K ∩ T_d = ∅` force
`8 |K| < m`: on the class a subgroup of the two-direction law has index sixteen. -/
theorem eight_mul_card_lt_of_avoid_of_section {S K : Finset V} {m : ℕ} {d : V}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ 4 * H.card →
      ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hdS : d ∉ S) (hdK : d ∉ K)
    (hT : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) : 8 * K.card < m := by
  by_contra h
  exact not_avoid_of_section hsec hK0 hKadd (by omega) hdS hdK hT

/-- With complete sections of index at most eight, no outer `d ∉ K` has `K ∩ T_d = ∅` for a
subgroup `K` with `m ≤ 16 |K|`. -/
theorem not_avoid_of_section_eight {S K : Finset V} {m : ℕ} {d : V}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ 8 * H.card →
      ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hK0 : (0 : V) ∈ K) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hK : m ≤ 16 * K.card)
    (hdS : d ∉ S) (hdK : d ∉ K) : ¬ ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S) := fun hT => by
  obtain ⟨a, ha, haK, had⟩ := exists_mem_inter_of_section (m := (m + 1) / 2)
    (fun H hH0 hHadd hH => hsec H hH0 hHadd (by omega)) hK0 hKadd (by omega) hdK hdS
  exact hT a haK ⟨ha, had⟩

/-- For a class `P` of sets whose sections by the subgroups `H` with `m ≤ 8 |H|` are complete,
"every member has the data of the two-direction law with `m ≤ 16 |K|`" holds iff no set is in
the class. -/
theorem two_directions_iff_empty {m : ℕ} (P : Finset V → Prop)
    (hP : ∀ S, P S → ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) →
      m ≤ 8 * H.card → ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S) :
    (∀ S, P S → ∃ K : Finset V, ∃ d f y : V, (0 : V) ∈ K ∧ (∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) ∧
      m ≤ 16 * K.card ∧ d ∉ S ∧ f ∉ S ∧ d ∉ K ∧ f ∉ K ∧ y ∉ K ∧ y + d ∉ K ∧ y + f ∉ K ∧
      y + d + f ∉ K ∧ (∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S)) ∧ (∀ u ∈ K, ¬ (u ∈ S ∧ u + f ∈ S)) ∧
      ∀ u ∈ K, ¬ (u + y ∈ S ∧ u + y + d ∈ S ∧ u + y + f ∈ S ∧ u + y + d + f ∈ S)) ↔
    ∀ S, ¬ P S := by
  constructor
  · intro h S hS
    obtain ⟨K, d, f, y, hK0, hKadd, hK, hdS, -, hdK, -, -, -, -, -, hTd, -, -⟩ := h S hS
    exact not_avoid_of_section_eight (hP S hS) hK0 hKadd hK hdS hdK hTd
  · intro h S hS
    exact absurd hS (h S)

/-- One section at two points: a subgroup `U` with `d, f ∈ U`, `d, f ≠ 0`, `d, f ∉ S`, the section
`S ∩ U` incomplete at `d` and at `f`, and `y ∉ U` with `(y + U) ∩ P(d, f) = ∅` give
`|U| ≤ cm (capGraph S)`; `K = U ∩ ker ψ` for a functional with `ψ d = ψ f = 1`. -/
theorem card_le_cm_of_two_points [Finite V] {S U : Finset V} {d f y : V}
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U) (hdU : d ∈ U) (hfU : f ∈ U)
    (hd0 : d ≠ 0) (hf0 : f ≠ 0) (hdS : d ∉ S) (hfS : f ∉ S)
    (hTd : ∀ s ∈ S, s ∈ U → s + d ∉ S) (hTf : ∀ s ∈ S, s ∈ U → s + f ∉ S) (hyU : y ∉ U)
    (hP : ∀ u ∈ U, ¬ (u + y ∈ S ∧ u + y + d ∈ S ∧ u + y + f ∈ S ∧ u + y + d + f ∈ S)) :
    U.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  have hnot : d ∉ Submodule.span (ZMod 2) {d + f} := by
    intro h
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
    rcases zmod_two_cases a with h0 | h1
    · rw [h0, zero_smul] at ha
      exact hd0 ha.symm
    · have ha1 : a = 1 := by linear_combination h1 - c2
      rw [ha1, one_smul] at ha
      exact hf0 (add_left_cancel (by rw [add_zero]; exact ha))
  obtain ⟨ψ, hψ, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  have hψd : ψ d = 1 := by
    rcases zmod_two_cases (ψ d) with h | h
    · exact absurd h hψ
    · linear_combination h - c2
  have hψdf : ψ (d + f) = 0 :=
    LinearMap.mem_ker.1 (hker (Submodule.mem_span_singleton_self (d + f)))
  have hψf : ψ f = 1 := by
    rw [← add_add_self_left d f, map_add, hψd, hψdf, add_zero]
  set K := U.filter fun x => ψ x = 0 with hKdef
  have hKU : ∀ x ∈ K, x ∈ U := fun x hx => (mem_filter.1 hx).1
  have hK0 : (0 : V) ∈ K := mem_filter.2 ⟨hU0, map_zero ψ⟩
  have hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K := by
    intro x hx z hz
    obtain ⟨hxU, hx0⟩ := mem_filter.1 hx
    obtain ⟨hzU, hz0⟩ := mem_filter.1 hz
    exact mem_filter.2 ⟨hUadd x hxU z hzU, by rw [map_add, hx0, hz0, add_zero]⟩
  have hnK : ∀ e, ψ e = 1 → e ∉ K := fun e he h => by
    have h' := (mem_filter.1 h).2
    rw [he] at h'
    exact one_ne_zero h'
  have hback : ∀ w e, e ∈ U → w + e ∈ U → w ∈ U := fun w e he h => by
    have h2 := hUadd _ h e he
    rwa [add_assoc, add_self_zmod_two, add_zero] at h2
  have h2K := two_mul_card_le_cm_of_two_directions (y := y) hKadd hdS hfS (hnK d hψd)
    (hnK f hψf) (fun h => hyU (hKU y h)) (fun h => hyU (hback y d hdU (hKU _ h)))
    (fun h => hyU (hback y f hfU (hKU _ h)))
    (fun h => hyU (hback y d hdU (hback (y + d) f hfU (hKU _ h))))
    (fun u hu h => hTd u h.1 (hKU u hu) h.2) (fun u hu h => hTf u h.1 (hKU u hu) h.2)
    (fun u hu => hP u (hKU u hu))
  have hcov : U ⊆ K ∪ K.image (fun x => x + d) := by
    intro x hx
    rcases zmod_two_cases (ψ x) with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
    · refine mem_union_right _ (mem_image.2 ⟨x + d, mem_filter.2 ⟨hUadd x hx d hdU, ?_⟩, ?_⟩)
      · rw [map_add, hψd]
        exact h
      · rw [add_assoc, add_self_zmod_two, add_zero]
  have h1 := card_le_card hcov
  have h2 := card_union_le K (K.image fun x => x + d)
  have h3 : (K.image fun x => x + d).card ≤ K.card := card_image_le
  omega

omit [Module (ZMod 2) V] in
/-- A translate of a set meets the set: `D ⊆ X`, `D + s ⊆ X` and `|X| < 2 |D|` give some `e ∈ D`
with `e + s ∈ D`. -/
theorem exists_mem_add_mem_of_card_lt {D X : Finset V} {s : V} (hDX : D ⊆ X)
    (hsX : ∀ e ∈ D, e + s ∈ X) (hlt : X.card < 2 * D.card) : ∃ e ∈ D, e + s ∈ D := by
  classical
  have hc : (D.image fun e => e + s).card = D.card :=
    card_image_of_injective _ (add_left_injective s)
  have hsub : D ∪ D.image (fun e => e + s) ⊆ X := union_subset hDX fun w hw => by
    obtain ⟨e, he, rfl⟩ := mem_image.1 hw
    exact hsX e he
  have h1 := card_le_card hsub
  have h2 := card_union_add_card_inter D (D.image fun e => e + s)
  obtain ⟨w, hw⟩ : (D ∩ D.image fun e => e + s).Nonempty := by
    rw [← card_pos]
    omega
  obtain ⟨hwD, hwD'⟩ := mem_inter.1 hw
  obtain ⟨e, he, rfl⟩ := mem_image.1 hwD'
  exact ⟨e, he, hwD⟩

/-- A sparse section: for a cap `S`, a subgroup `U` with `s ∈ S ∩ U`, `y ∉ U` and
`2 (1 + k + k²) < |U|`, `k = |S ∩ U|`, give `|U| ≤ cm (capGraph S)`. More than half of `U` are
points `e` where the section is incomplete, so `e` and `e + s` are two such points with sum
in `S`. -/
theorem card_le_cm_of_sparse_section [Finite V] [DecidableEq V] {S U : Finset V} {s y : V}
    (hcap : ∀ x ∈ S, ∀ z ∈ S, x + z ∉ S) (hU0 : (0 : V) ∈ U)
    (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U) (hs : s ∈ S) (hsU : s ∈ U) (hyU : y ∉ U)
    (hsp : 2 * (1 + (S ∩ U).card + (S ∩ U).card * (S ∩ U).card) < U.card) :
    U.card ≤ connectedMatchingNumber (capGraph S) := by
  set D := U.filter fun e => e ≠ 0 ∧ e ∉ S ∧ ∀ t ∈ S, t ∈ U → t + e ∉ S with hD
  have hcov : U ⊆ D ∪ ({0} ∪ (S ∩ U) ∪ ((S ∩ U) ×ˢ (S ∩ U)).image fun p => p.1 + p.2) := by
    intro e he
    by_cases h0 : e = 0
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_singleton.2 h0)))
    by_cases heS : e ∈ S
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨heS, he⟩)))
    by_cases hall : ∃ t ∈ S, t ∈ U ∧ t + e ∈ S
    · obtain ⟨t, ht, htU, hte⟩ := hall
      refine mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(t, t + e), ?_, ?_⟩))
      · exact mem_product.2 ⟨mem_inter.2 ⟨ht, htU⟩, mem_inter.2 ⟨hte, hUadd t htU e he⟩⟩
      · exact add_add_self_left t e
    · exact mem_union_left _ (mem_filter.2 ⟨he, h0, heS,
        fun t ht htU hte => hall ⟨t, ht, htU, hte⟩⟩)
  have hcard : U.card ≤ D.card + (1 + (S ∩ U).card + (S ∩ U).card * (S ∩ U).card) := by
    have h1 := card_le_card hcov
    have h2 := card_union_le D
      ({0} ∪ (S ∩ U) ∪ ((S ∩ U) ×ˢ (S ∩ U)).image fun p => p.1 + p.2)
    have h3 := card_union_le ({0} ∪ (S ∩ U)) (((S ∩ U) ×ˢ (S ∩ U)).image fun p => p.1 + p.2)
    have h4 := card_union_le ({0} : Finset V) (S ∩ U)
    have h5 : (((S ∩ U) ×ˢ (S ∩ U)).image fun p => p.1 + p.2).card ≤
        (S ∩ U).card * (S ∩ U).card := card_image_le.trans (card_product _ _).le
    rw [card_singleton] at h4
    generalize (S ∩ U).card * (S ∩ U).card = q at h5 ⊢
    omega
  have hDU : D ⊆ U := filter_subset _ U
  have hlt : U.card < 2 * D.card := by
    generalize (S ∩ U).card * (S ∩ U).card = q at hcard hsp
    omega
  obtain ⟨d, hdD, hdsD⟩ := exists_mem_add_mem_of_card_lt hDU
    (fun e he => hUadd e (hDU he) s hsU) hlt
  obtain ⟨hdU, hd0, hdS, hTd⟩ := mem_filter.1 hdD
  obtain ⟨hfU, hf0, hfS, hTf⟩ := mem_filter.1 hdsD
  have hdf : d + (d + s) ∈ S := by
    rw [add_add_self_left]
    exact hs
  exact card_le_cm_of_two_points hU0 hUadd hdU hfU hd0 hf0 hdS hfS hTd hTf hyU
    (fun u _ => not_plane_of_add_mem hcap hdf (u + y))

/-- A sparse section at index eight: `|V| = 8 |U|` gives `|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_sparse_section [Fintype V] [DecidableEq V] {S U : Finset V}
    {s : V} (hcap : ∀ x ∈ S, ∀ z ∈ S, x + z ∉ S) (hU0 : (0 : V) ∈ U)
    (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U) (hs : s ∈ S) (hsU : s ∈ U)
    (hU8 : Fintype.card V = 8 * U.card)
    (hsp : 2 * (1 + (S ∩ U).card + (S ∩ U).card * (S ∩ U).card) < U.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hpos : 0 < U.card := card_pos.2 ⟨0, hU0⟩
  obtain ⟨y, -, hyU⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [card_univ]; omega : U.card < (univ : Finset V).card)
  have h := card_le_cm_of_sparse_section hcap hU0 hUadd hs hsU hyU hsp
  omega

/-- A sparse section at index sixteen: for a cap `S`, `s ∈ S` and a subgroup `K` with
`4 |K| < |V|` and `2 (|K| + |S| + |S ∩ K| |S|) < |V|`, `2 |K| ≤ cm (capGraph S)`. More than half of
`V` are points `e ∉ K ∪ S` with `K ∩ T_e = ∅`; two of them, `d` and `d + s`, and a point `y`
off `K + {0, d, d + s, s}` carry the law of two directions. -/
theorem two_mul_card_le_cm_of_sparse_sixteenth [Fintype V] [DecidableEq V] {S K : Finset V}
    {s : V} (hcap : ∀ x ∈ S, ∀ z ∈ S, x + z ∉ S) (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K)
    (hs : s ∈ S) (hK4 : 4 * K.card < Fintype.card V)
    (hsp : 2 * (K.card + S.card + (S ∩ K).card * S.card) < Fintype.card V) :
    2 * K.card ≤ connectedMatchingNumber (capGraph S) := by
  set D := (univ : Finset V).filter fun e => e ∉ K ∧ e ∉ S ∧ ∀ u ∈ K, ¬ (u ∈ S ∧ u + e ∈ S)
    with hD
  have hcov : (univ : Finset V) ⊆ D ∪ (K ∪ S ∪ ((S ∩ K) ×ˢ S).image fun p => p.1 + p.2) := by
    intro e _
    by_cases heK : e ∈ K
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _ heK))
    by_cases heS : e ∈ S
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _ heS))
    by_cases hall : ∃ u ∈ K, u ∈ S ∧ u + e ∈ S
    · obtain ⟨u, huK, huS, hue⟩ := hall
      exact mem_union_right _ (mem_union_right _ (mem_image.2
        ⟨(u, u + e), mem_product.2 ⟨mem_inter.2 ⟨huS, huK⟩, hue⟩, add_add_self_left u e⟩))
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, heK, heS,
        fun u hu h => hall ⟨u, hu, h.1, h.2⟩⟩)
  have hcard : Fintype.card V ≤ D.card + (K.card + S.card + (S ∩ K).card * S.card) := by
    have h1 := card_le_card hcov
    have h2 := card_union_le D (K ∪ S ∪ ((S ∩ K) ×ˢ S).image fun p => p.1 + p.2)
    have h3 := card_union_le (K ∪ S) (((S ∩ K) ×ˢ S).image fun p => p.1 + p.2)
    have h4 := card_union_le K S
    have h5 : (((S ∩ K) ×ˢ S).image fun p => p.1 + p.2).card ≤ (S ∩ K).card * S.card :=
      card_image_le.trans (card_product _ _).le
    rw [card_univ] at h1
    generalize (S ∩ K).card * S.card = q at h5 ⊢
    omega
  have hlt : (univ : Finset V).card < 2 * D.card := by
    rw [card_univ]
    generalize (S ∩ K).card * S.card = q at hcard hsp
    omega
  obtain ⟨d, hdD, hdsD⟩ := exists_mem_add_mem_of_card_lt (subset_univ D)
    (fun e _ => mem_univ (e + s)) hlt
  obtain ⟨-, hdK, hdS, hTd⟩ := mem_filter.1 hdD
  obtain ⟨-, hfK, hfS, hTf⟩ := mem_filter.1 hdsD
  set W := K ∪ K.image (fun u => u + d) ∪ K.image (fun u => u + (d + s)) ∪
    K.image (fun u => u + (d + (d + s))) with hW
  have hWc : W.card ≤ 4 * K.card := by
    rw [hW]
    have h1 := card_union_le (K ∪ K.image (fun u => u + d) ∪ K.image (fun u => u + (d + s)))
      (K.image fun u => u + (d + (d + s)))
    have h2 := card_union_le (K ∪ K.image (fun u => u + d)) (K.image fun u => u + (d + s))
    have h3 := card_union_le K (K.image fun u => u + d)
    have i1 : (K.image fun u => u + d).card ≤ K.card := card_image_le
    have i2 : (K.image fun u => u + (d + s)).card ≤ K.card := card_image_le
    have i3 : (K.image fun u => u + (d + (d + s))).card ≤ K.card := card_image_le
    omega
  obtain ⟨y, -, hyW⟩ := exists_mem_notMem_of_card_lt_card
    (by rw [card_univ]; omega : W.card < (univ : Finset V).card)
  have hback : ∀ e w, w + e ∈ K → w ∈ K.image (fun u => u + e) := fun e w h =>
    mem_image.2 ⟨w + e, h, by rw [add_assoc, add_self_zmod_two, add_zero]⟩
  have hdf : d + (d + s) ∈ S := by
    rw [add_add_self_left]
    exact hs
  refine two_mul_card_le_cm_of_two_directions (y := y) hKadd hdS hfS hdK hfK
    (fun h => hyW (mem_union_left _ (mem_union_left _ (mem_union_left _ h))))
    (fun h => hyW (mem_union_left _ (mem_union_left _ (mem_union_right _ (hback d y h)))))
    (fun h => hyW (mem_union_left _ (mem_union_right _ (hback (d + s) y h))))
    (fun h => hyW (mem_union_right _ (hback (d + (d + s)) y (by rw [← add_assoc]; exact h))))
    hTd hTf (fun u _ => not_plane_of_add_mem hcap hdf (u + y))

/-- A sparse section at index sixteen: `|V| = 16 |K|` and `(|S ∩ K| + 1) |S| < 7 |K|` give
`|V| ≤ 8 cm`. -/
theorem card_le_eight_mul_cm_of_sparse_sixteenth [Fintype V] [DecidableEq V] {S K : Finset V}
    {s : V} (hcap : ∀ x ∈ S, ∀ z ∈ S, x + z ∉ S) (hK0 : (0 : V) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ z ∈ K, x + z ∈ K) (hs : s ∈ S) (hK16 : Fintype.card V = 16 * K.card)
    (hsp : ((S ∩ K).card + 1) * S.card < 7 * K.card) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hpos : 0 < K.card := card_pos.2 ⟨0, hK0⟩
  have e : ((S ∩ K).card + 1) * S.card = (S ∩ K).card * S.card + S.card := by ring
  rw [e] at hsp
  have h := two_mul_card_le_cm_of_sparse_sixteenth hcap hKadd hs (by omega) (by
    generalize (S ∩ K).card * S.card = q at hsp ⊢
    omega)
  omega

/-- The one-direction law on a coset `a + U`: its sums of two points are the points of `U`, so with
complete sections of index at most four it never applies at index at most eight. -/
theorem not_avoid_coset_of_section [DecidableEq V] {S U : Finset V} {m : ℕ} {d a : V}
    (hsec : ∀ H : Finset V, (0 : V) ∈ H → (∀ x ∈ H, ∀ z ∈ H, x + z ∈ H) → m ≤ 4 * H.card →
      ∀ e ∈ H, e ≠ 0 → e ∉ S → ∃ s ∈ S, s ∈ H ∧ s + e ∈ S)
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ x ∈ U, ∀ z ∈ U, x + z ∈ U) (hU : m ≤ 8 * U.card)
    (hdS : d ∉ S) (hdU : d ∉ U) :
    ¬ ∀ x ∈ U.image (fun u => u + a), ∀ x' ∈ U.image (fun u => u + a), x ≠ x' →
      ¬ (x + x' ∈ S ∧ x + x' + d ∈ S) := by
  intro h
  obtain ⟨t, ht, htU, htd⟩ := exists_mem_inter_of_section hsec hU0 hUadd hU hdU hdS
  have ht0 : t ≠ 0 := fun e => hdS (by rw [e, zero_add] at htd; exact htd)
  refine h (0 + a) (mem_image.2 ⟨0, hU0, rfl⟩) (t + a) (mem_image.2 ⟨t, htU, rfl⟩) ?_ ?_
  · intro e
    exact ht0 (add_right_cancel e).symm
  · rw [add_add_add_comm, add_self_zmod_two, add_zero, zero_add]
    exact ⟨ht, htd⟩

end HadwigerAndPlane
