import HadwigerAndPlane.CapSumsetStarts

set_option autoImplicit false

/-!
# The clique law with partners, and the cosets of index at most eight

For a finite
ZMod 2-module `V` and `S : Finset V`, the graph `capGraph S` joins distinct `x, y` with `x + y ∉ S`.

* `card_le_cm_of_partners`: if each `a ∈ A` has at most `Δ` elements `y ≠ a` of `A` with
  `a + y ∈ S` and `2 |A| + (Δ + 1) |S| ≤ |V|`, then `|A| ≤ cm (capGraph S)`: every `a` gets a
  partner off `A`, off the partners already taken, off `a + S` and off `y + S` for each such `y`.
* `card_le_cm_of_clique_partners`: the case `Δ = 0`, a clique `A` of `capGraph S` with
  `2 |A| + |S| ≤ |V|`.
* `two_pow_le_eight_mul_cm_of_subgroup`: a subgroup `U` with `2 ^ n ≤ 8 |U|` and
  `(|S ∩ U| + 1) |S| + 2 ^ (n - 2) ≤ 2 ^ n` gives `2 ^ n ≤ 8 cm`.
* `card_le_cm_of_coset_mul`: a coset `x + U ≠ U` with `|S ∩ (x + U)| (|S ∩ U| + 1) < |U|` gives
  `|U| ≤ cm`, by the coset law at a direction of `x + U` off `S` and off `(S ∩ U) + (S ∩ (x + U))`.
* For a cap with `8 cm + 4 < 2 ^ n`: `S` meets every coset of every subgroup of index at most eight
  (`exists_mem_coset_of_witness`), with the multiplicities above, and for `n ≥ 6` every such
  subgroup holds at least nine points of `S` (`nine_le_card_inter_of_witness`).

No enumeration: one partner at a time by a count against a union of translates.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- `y + (b + y) = b`. -/
theorem add_add_self_comm (y b : V) : y + (b + y) = b := by
  rw [add_comm b y, add_add_self_left]

/-- Partners taken one at a time: for every `B ⊆ A` there is `f` with `f a ∉ A`, `a + f a ∉ S` and
`f a + y ∉ S` for every `y ∈ A` with `y ≠ a` and `a + y ∈ S`, injective on `B`. -/
theorem exists_partners [Fintype V] [DecidableEq V] {S A : Finset V} {Δ : ℕ}
    (hΔ : ∀ a ∈ A, (A.filter fun y => y ≠ a ∧ a + y ∈ S).card ≤ Δ)
    (hV : 2 * A.card + (Δ + 1) * S.card ≤ Fintype.card V) :
    ∀ B ⊆ A, ∃ f : V → V, (∀ a ∈ B, f a ∉ A ∧ a + f a ∉ S ∧
      ∀ y ∈ A, y ≠ a → a + y ∈ S → f a + y ∉ S) ∧ Set.InjOn f B := by
  intro B
  induction B using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨id, fun a ha => absurd ha (notMem_empty a), fun a ha => absurd ha (notMem_empty a)⟩
  | insert a B haB ih =>
    intro hsub
    obtain ⟨f, hf, hinj⟩ := ih ((subset_insert a B).trans hsub)
    have haA : a ∈ A := hsub (mem_insert_self a B)
    have hB : B.card + 1 ≤ A.card := by
      have h := card_le_card hsub
      rwa [card_insert_of_notMem haB] at h
    set N := A.filter fun y => y ≠ a ∧ a + y ∈ S with hNdef
    set F : Finset V := A ∪ B.image f ∪ S.image (a + ·) ∪ N.biUnion fun y => S.image (y + ·)
      with hFdef
    have hNc : (N.biUnion fun y => S.image (y + ·)).card ≤ Δ * S.card := by
      calc (N.biUnion fun y => S.image (y + ·)).card
          ≤ ∑ y ∈ N, (S.image (y + ·)).card := card_biUnion_le
        _ ≤ ∑ _y ∈ N, S.card := sum_le_sum fun y _ => card_image_le
        _ = N.card * S.card := by rw [sum_const, smul_eq_mul]
        _ ≤ Δ * S.card := Nat.mul_le_mul_right _ (hΔ a haA)
    have hFc : F.card < Fintype.card V := by
      have h1 : F.card ≤ A.card + B.card + S.card + Δ * S.card := by
        calc F.card ≤ (A ∪ B.image f ∪ S.image (a + ·)).card +
              (N.biUnion fun y => S.image (y + ·)).card := card_union_le _ _
          _ ≤ (A ∪ B.image f).card + (S.image (a + ·)).card +
              (N.biUnion fun y => S.image (y + ·)).card :=
              Nat.add_le_add_right (card_union_le _ _) _
          _ ≤ A.card + (B.image f).card + S.card + Δ * S.card := by
              have := card_union_le A (B.image f)
              have : (S.image (a + ·)).card ≤ S.card := card_image_le
              omega
          _ ≤ A.card + B.card + S.card + Δ * S.card := by
              have : (B.image f).card ≤ B.card := card_image_le
              omega
      have hexp : (Δ + 1) * S.card = Δ * S.card + S.card := by ring
      omega
    obtain ⟨b, -, hbF⟩ := exists_mem_notMem_of_card_lt_card (s := F) (t := univ)
      (by rwa [card_univ])
    have hbA : b ∉ A := fun h => hbF (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    have hbB : b ∉ B.image f := fun h =>
      hbF (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    have hbS : a + b ∉ S := fun h =>
      hbF (mem_union_left _ (mem_union_right _ (mem_image.2 ⟨a + b, h, add_add_self_left a b⟩)))
    have hbY : ∀ y ∈ A, y ≠ a → a + y ∈ S → b + y ∉ S := fun y hy hya hay hby =>
      hbF (mem_union_right _ (mem_biUnion.2 ⟨y, mem_filter.2 ⟨hy, hya, hay⟩,
        mem_image.2 ⟨b + y, hby, add_add_self_comm y b⟩⟩))
    refine ⟨Function.update f a b, fun a' ha' => ?_, ?_⟩
    · rcases mem_insert.1 ha' with rfl | ha'B
      · rw [Function.update_self]
        exact ⟨hbA, hbS, hbY⟩
      · have hne : a' ≠ a := fun h => haB (h ▸ ha'B)
        rw [Function.update_of_ne hne]
        exact hf a' ha'B
    · intro x hx y hy hxy
      rw [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · have hne : y ≠ x := fun h => haB (h ▸ hy)
        rw [Function.update_self, Function.update_of_ne hne] at hxy
        exact absurd (mem_image.2 ⟨y, hy, hxy.symm⟩) hbB
      · have hne : x ≠ y := fun h => haB (h ▸ hx)
        rw [Function.update_self, Function.update_of_ne hne] at hxy
        exact absurd (mem_image.2 ⟨x, hx, hxy⟩) hbB
      · have hxa : x ≠ a := fun h => haB (h ▸ hx)
        have hya : y ≠ a := fun h => haB (h ▸ hy)
        rw [Function.update_of_ne hxa, Function.update_of_ne hya] at hxy
        exact hinj (mem_coe.2 hx) (mem_coe.2 hy) hxy

/-- The clique law with partners, with a defect: if each `a ∈ A` has at most `Δ` elements
`y ≠ a` of `A` with `a + y ∈ S` and `2 |A| + (Δ + 1) |S| ≤ |V|`, then
`|A| ≤ cm (capGraph S)`. -/
theorem card_le_cm_of_partners [Fintype V] [DecidableEq V] {S A : Finset V} {Δ : ℕ}
    (hΔ : ∀ a ∈ A, (A.filter fun y => y ≠ a ∧ a + y ∈ S).card ≤ Δ)
    (hV : 2 * A.card + (Δ + 1) * S.card ≤ Fintype.card V) :
    A.card ≤ connectedMatchingNumber (capGraph S) := by
  obtain ⟨f, hf, hinj⟩ := exists_partners hΔ hV A Subset.rfl
  have hne : ∀ a ∈ A, a ≠ f a := fun a ha h => (hf a ha).1 (h ▸ ha)
  refine card_le_connectedMatchingNumber_of_family A (fun a => ({a, f a} : Finset V))
    (fun a ha => card_pair (hne a ha)) (fun a ha => ?_) (fun a ha a' ha' haa' => ?_)
    (fun a ha a' ha' haa' => ?_)
  · rw [coe_pair]
    exact SimpleGraph.isClique_pair.2 fun _ => ⟨hne a ha, (hf a ha).2.1⟩
  · rw [disjoint_left]
    intro z hz hz'
    rw [mem_insert, mem_singleton] at hz hz'
    rcases hz with rfl | rfl <;> rcases hz' with h | h
    · exact haa' h
    · exact (hf a' ha').1 (h ▸ ha)
    · exact (hf a ha).1 (by rw [h]; exact ha')
    · exact haa' (hinj (mem_coe.2 ha) (mem_coe.2 ha') h)
  · by_cases h : a + a' ∈ S
    · refine ⟨f a, mem_insert_of_mem (mem_singleton_self _), a', mem_insert_self _ _,
        fun h' => (hf a ha).1 (by rw [h']; exact ha'), ?_⟩
      exact (hf a ha).2.2 a' ha' (Ne.symm haa') h
    · exact ⟨a, mem_insert_self _ _, a', mem_insert_self _ _, haa', h⟩

/-- The clique law with partners: a clique `A` of `capGraph S` (an independent set of the Cayley
graph of `S`) with `2 |A| + |S| ≤ |V|` gives `|A| ≤ cm (capGraph S)`. -/
theorem card_le_cm_of_clique_partners [Fintype V] {S A : Finset V}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → x + y ∉ S) (hV : 2 * A.card + S.card ≤ Fintype.card V) :
    A.card ≤ connectedMatchingNumber (capGraph S) := by
  classical
  refine card_le_cm_of_partners (Δ := 0) (fun a ha => ?_) (by simpa using hV)
  rw [Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
  exact fun y hy h => hA a ha y hy (Ne.symm h.1) h.2

omit [Module (ZMod 2) V] in
/-- A cap holds at most half of the space: `S` and `S + s` are disjoint for `s ∈ S`. -/
theorem two_mul_card_le_of_cap [Fintype V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) : 2 * S.card ≤ Fintype.card V := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · simp
  have hdisj : Disjoint S (S.image (· + s)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx'
    exact hcap y hy s hs hx
  have hcard : (S.image (· + s)).card = S.card :=
    card_image_of_injective _ (add_left_injective s)
  have h := card_le_univ (S ∪ S.image (· + s))
  rw [card_union_of_disjoint hdisj, hcard] at h
  omega

/-- A subgroup `U` of index at most eight with `(|S ∩ U| + 1) |S| + 2 ^ (n - 2) ≤ 2 ^ n` gives
`2 ^ n ≤ 8 cm`: a subset of `U` with `2 ^ (n - 3)` elements has defect at most `|S ∩ U|`. -/
theorem two_pow_le_eight_mul_cm_of_subgroup [Fintype V] [DecidableEq V] {S U : Finset V}
    {n : ℕ} (hn : 3 ≤ n) (hV : Fintype.card V = 2 ^ n) (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U)
    (hU : 2 ^ n ≤ 8 * U.card)
    (hS : ((S.filter fun s => s ∈ U).card + 1) * S.card + 2 ^ (n - 2) ≤ 2 ^ n) :
    2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h8 : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
  have h4 : 2 ^ (m + 3 - 2) = 2 * 2 ^ m := by
    rw [show m + 3 - 2 = m + 1 by omega]
    ring
  rw [h4] at hS
  rw [h8] at hU hV hS ⊢
  obtain ⟨A, hAU, hAc⟩ := exists_subset_card_eq (s := U) (n := 2 ^ m) (by omega)
  have hΔ : ∀ a ∈ A, (A.filter fun y => y ≠ a ∧ a + y ∈ S).card ≤
      (S.filter fun s => s ∈ U).card := fun a ha => by
    refine card_le_card_of_injOn (fun y => a + y) (fun y hy => ?_) (fun y _ z _ h => ?_)
    · rw [mem_coe, mem_filter] at hy
      rw [mem_coe, mem_filter]
      exact ⟨hy.2.2, hUadd a (hAU ha) y (hAU hy.1)⟩
    · exact add_left_cancel h
  have hcm := card_le_cm_of_partners hΔ (by rw [hV, hAc]; linarith)
  rw [hAc] at hcm
  omega

/-- A subgroup of index at most eight avoiding a cap gives `2 ^ n ≤ 8 cm`. -/
theorem two_pow_le_eight_mul_cm_of_avoid [Fintype V] {S U : Finset V} {n : ℕ}
    (hn : 3 ≤ n) (hV : Fintype.card V = 2 ^ n) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) (hU : 2 ^ n ≤ 8 * U.card)
    (hUS : ∀ u ∈ U, u ∉ S) : 2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S) := by
  classical
  have h0 : (S.filter fun s => s ∈ U).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun s hs hsU => hUS s hsU hs
  have h2 := two_mul_card_le_of_cap hcap
  refine two_pow_le_eight_mul_cm_of_subgroup hn hV hUadd hU ?_
  rw [h0, zero_add, one_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have h8 : 2 ^ (m + 3) = 8 * 2 ^ m := by ring
  have h4 : 2 ^ (m + 3 - 2) = 2 * 2 ^ m := by
    rw [show m + 3 - 2 = m + 1 by omega]
    ring
  rw [h4, h8]
  rw [hV, h8] at h2
  omega

/-- The coset law with a multiplicity: `x ∉ U` and `|S ∩ (x + U)| (|S ∩ U| + 1) < |U|` give
`|U| ≤ cm`; a direction `d ∈ x + U` off `S` and off `(S ∩ U) + (S ∩ (x + U))` has no `u ∈ U`
with `u, u + d ∈ S`. -/
theorem card_le_cm_of_coset_mul [Finite V] [DecidableEq V] {S U : Finset V} {x : V}
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ y ∈ U, ∀ z ∈ U, y + z ∈ U) (hx : x ∉ U)
    (hlt : (S.filter fun s => s + x ∈ U).card * ((S.filter fun s => s ∈ U).card + 1) <
      U.card) :
    U.card ≤ connectedMatchingNumber (capGraph S) := by
  set S0 := S.filter fun s => s ∈ U with hS0
  set Sx := S.filter fun s => s + x ∈ U with hSx
  set B : Finset V := Sx ∪ (S0 ×ˢ Sx).image fun p => p.1 + p.2 with hB
  have hBc : B.card < (U.image (· + x)).card := by
    have h1 : B.card ≤ Sx.card + S0.card * Sx.card := by
      calc B.card ≤ Sx.card + ((S0 ×ˢ Sx).image fun p => p.1 + p.2).card := card_union_le _ _
        _ ≤ Sx.card + (S0 ×ˢ Sx).card := Nat.add_le_add_left card_image_le _
        _ = Sx.card + S0.card * Sx.card := by rw [card_product]
    rw [card_image_of_injective _ (add_left_injective x)]
    have : Sx.card + S0.card * Sx.card = Sx.card * (S0.card + 1) := by ring
    omega
  obtain ⟨d, hdC, hdB⟩ := exists_mem_notMem_of_card_lt_card hBc
  obtain ⟨u0, hu0, rfl⟩ := mem_image.1 hdC
  refine card_le_cm_of_coset hU0 hUadd
    (fun hdS => hdB (mem_union_left _ (mem_filter.2 ⟨hdS, ?_⟩))) (fun hdU => hx ?_)
    (fun u hu h => hdB (mem_union_right _ (mem_image.2 ⟨(u, u + (u0 + x)),
      mem_product.2 ⟨mem_filter.2 ⟨h.1, hu⟩, mem_filter.2 ⟨h.2, ?_⟩⟩,
      add_add_self_left u _⟩)))
  · rw [add_assoc, add_self_zmod_two, add_zero]
    exact hu0
  · have h := hUadd _ hdU u0 hu0
    rwa [add_comm u0 x, add_assoc, add_self_zmod_two, add_zero] at h
  · rw [add_assoc, add_assoc, add_self_zmod_two, add_zero]
    exact hUadd u hu u0 hu0

/-- For a witness `8 cm + 4 < 2 ^ n`, every subgroup of index at most eight has
`2 ^ n < (|S ∩ U| + 1) |S| + 2 ^ (n - 2)`. -/
theorem lt_card_inter_mul_of_witness [Fintype V] [DecidableEq V] {S U : Finset V} {n : ℕ}
    (hn : 3 ≤ n) (hV : Fintype.card V = 2 ^ n) (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U)
    (hU : 2 ^ n ≤ 8 * U.card) (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n) :
    2 ^ n < ((S.filter fun s => s ∈ U).card + 1) * S.card + 2 ^ (n - 2) := by
  by_contra h
  have := two_pow_le_eight_mul_cm_of_subgroup (S := S) hn hV hUadd hU (by omega)
  omega

/-- For a witness, every coset `x + U ≠ U` of a subgroup of index at most eight has
`|U| ≤ |S ∩ (x + U)| (|S ∩ U| + 1)`. -/
theorem card_le_card_coset_mul_of_witness [Finite V] [DecidableEq V] {S U : Finset V} {x : V}
    {n : ℕ} (hU0 : (0 : V) ∈ U)
    (hUadd : ∀ y ∈ U, ∀ z ∈ U, y + z ∈ U) (hx : x ∉ U) (hU : 2 ^ n ≤ 8 * U.card)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n) :
    U.card ≤ (S.filter fun s => s + x ∈ U).card * ((S.filter fun s => s ∈ U).card + 1) := by
  by_contra h
  have := card_le_cm_of_coset_mul (S := S) hU0 hUadd hx (by omega)
  omega

/-- For a witness, every outer `d` outside a subgroup `U` of index at most eight has some
`u ∈ U` with `u, u + d ∈ S`. -/
theorem exists_mem_inter_of_witness [Finite V] {S U : Finset V} {d : V} {n : ℕ}
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ y ∈ U, ∀ z ∈ U, y + z ∈ U)
    (hdS : d ∉ S) (hdU : d ∉ U) (hU : 2 ^ n ≤ 8 * U.card)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n) :
    ∃ u ∈ U, u ∈ S ∧ u + d ∈ S := by
  by_contra h
  simp only [not_exists, not_and] at h
  have := card_le_cm_of_coset hU0 hUadd hdS hdU fun u hu h' => h u hu h'.1 h'.2
  omega

/-- A witness cap meets every coset of every subgroup of index at most eight. -/
theorem exists_mem_coset_of_witness [Fintype V] {S U : Finset V} {n : ℕ}
    (hn : 3 ≤ n) (hV : Fintype.card V = 2 ^ n) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hU0 : (0 : V) ∈ U) (hUadd : ∀ y ∈ U, ∀ z ∈ U, y + z ∈ U) (hU : 2 ^ n ≤ 8 * U.card)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n) (x : V) :
    ∃ s ∈ S, s + x ∈ U := by
  classical
  by_contra h
  simp only [not_exists, not_and] at h
  by_cases hx : x ∈ U
  · have := two_pow_le_eight_mul_cm_of_avoid hn hV hcap hUadd hU
      fun u hu huS => h u huS (hUadd u hu x hx)
    omega
  · have h0 : (S.filter fun s => s + x ∈ U).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun s hs => h s hs
    have hle := card_le_card_coset_mul_of_witness hU0 hUadd hx hU hlt
    rw [h0, zero_mul] at hle
    have := card_pos.2 ⟨0, hU0⟩
    omega

/-- For a witness with `n ≥ 6`, every subgroup of index at most eight holds at least nine points of
the cap: `64 |S| < 5 2 ^ n` and `2 ^ n < (|S ∩ U| + 1) |S| + 2 ^ (n - 2)`. -/
theorem nine_le_card_inter_of_witness [Fintype V] [DecidableEq V] {S U : Finset V} {n : ℕ}
    (hn : 6 ≤ n) (hV : Fintype.card V = 2 ^ n) (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hUadd : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U) (hU : 2 ^ n ≤ 8 * U.card)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n) :
    9 ≤ (S.filter fun s => s ∈ U).card := by
  have h1 := lt_card_inter_mul_of_witness (by omega) hV hUadd hU hlt
  have h2 := sixty_four_mul_card_lt_of_eight_mul_cm_add_four_lt hV hn hcap hlt
  by_contra h
  have hk : (S.filter fun s => s ∈ U).card + 1 ≤ 9 := by omega
  have hmul := Nat.mul_le_mul_right S.card hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by ring
  rw [show m + 2 - 2 = m by omega, h4] at h1
  rw [h4] at h2
  generalize ((S.filter fun s => s ∈ U).card + 1) * S.card = P at h1 hmul
  omega

end HadwigerAndPlane
