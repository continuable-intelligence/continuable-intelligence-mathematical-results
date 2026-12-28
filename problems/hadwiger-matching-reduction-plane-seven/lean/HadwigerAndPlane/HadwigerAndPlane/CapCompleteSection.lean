import HadwigerAndPlane.CapPeriodQuotient
import HadwigerAndPlane.CapCosetStarts

set_option autoImplicit false

/-!
# Complete caps, aperiodic caps and their sections by subgroups

For a cap `S` in a finite
ZMod 2-module `V` (no sum of two elements of `S` lies in `S`), `T_d = {s ∈ S | s + d ∈ S}`; a
direction `d` is outer when `d ≠ 0` and `d ∉ S`. The cap is complete when every nonzero vector
lies in `S` or in `S + S`, and aperiodic when `S + f ⊆ S` only for `f = 0`. A subgroup is a finset
with `0`, closed under `+`.

* `complete_iff_exists_add_mem`: `S` is complete iff `T_d` is nonempty for every outer `d`.
* `two_le_card_filter_of_complete`: in a complete set `|T_d| ≥ 2` for every outer `d`.
* `notMem_iff_exists_add_of_complete`: in a complete cap a nonzero vector lies outside `S` iff it
  lies in `S + S`.
* `aperiodic_iff_mem_three`: a complete cap is aperiodic iff every `f ≠ 0` lies in
  `3S = S + S + S`.
* `card_add_two_mul_le_mul_of_complete_in`: a set `S` inside a subgroup `H`, with `0 ∉ S` and `T_d`
  nonempty for every `d ∈ H` off `S ∪ {0}`, has `|S| + 2 (|H| - |S| - 1) ≤ |S|²`.
* `card_le_two_mul_cm_of_section` (section law): an outer `d` in a subgroup `H` with no
  `s ∈ S ∩ H` and `s + d ∈ S` gives `|H| ≤ 2 cm`: the pairs `{x, x + d}`, `x` in the half of `H`
  cut by a functional with value `1` at `d`, pairwise touch.
* `exists_add_mem_of_section`: if `8 cm + 4 < |V|`, every subgroup `H` with `|V| ≤ 4 |H|` cuts `S`
  in a set complete in `H`; `card_inter_add_two_mul_le_of_section` is its floor.
* `exists_section_complete_witness`: a cap with `8 cm + 4 < 2 ^ n` gives a complete aperiodic cap
  in a space of `2 ^ m` elements, `17 ≤ m ≤ n`, with `64 |S1| < 5 * 2 ^ m`, `8 cm + 4 < 2 ^ m`,
  density at least that of `S`, and every section by a subgroup of index at most `4` complete.
* `capBound_of_section_complete`: the bound `2 ^ n ≤ 8 cm` for all caps and all `n ≥ 3` follows
  from the bound for these caps.

No enumeration: the functional is chosen against one vector, every count is a double count or a
cover by two translates.
-/

namespace HadwigerAndPlane

open Finset

section Complete

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- A set is complete (every nonzero vector lies in `S` or in `S + S`) iff `T_d` is nonempty for
every outer direction `d`. -/
theorem complete_iff_exists_add_mem {S : Finset V} :
    (∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) ↔
      ∀ d : V, d ≠ 0 → d ∉ S → ∃ s ∈ S, s + d ∈ S := by
  constructor
  · intro h d hd0 hdS
    rcases h d hd0 with h | ⟨a, ha, b, hb, hab⟩
    · exact absurd h hdS
    · refine ⟨a, ha, ?_⟩
      rw [← hab, ← add_assoc, add_self_zmod_two, zero_add]
      exact hb
  · intro h x hx0
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · obtain ⟨s, hs, hsx⟩ := h x hx0 hxS
      exact Or.inr ⟨s, hs, s + x, hsx, add_add_self_left s x⟩

/-- A pair `s, s + d ∈ S` with `d ≠ 0` gives `|T_d| ≥ 2`. -/
theorem two_le_card_filter_of_mem [DecidableEq V] {S : Finset V} {d s : V} (hd0 : d ≠ 0)
    (hs : s ∈ S) (hsd : s + d ∈ S) : 2 ≤ (S.filter fun x => x + d ∈ S).card := by
  have hsub : ({s, s + d} : Finset V) ⊆ S.filter fun x => x + d ∈ S := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact mem_filter.2 ⟨hs, hsd⟩
    · rw [mem_singleton] at hx
      subst hx
      exact mem_filter.2 ⟨hsd, by rw [add_add_cancel_two]; exact hs⟩
  have h := card_le_card hsub
  rwa [card_pair (ne_add_of_ne_zero hd0 s)] at h

/-- In a complete set every outer direction `d` has `|T_d| ≥ 2`. -/
theorem two_le_card_filter_of_complete [DecidableEq V] {S : Finset V}
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) {d : V} (hd0 : d ≠ 0)
    (hdS : d ∉ S) : 2 ≤ (S.filter fun s => s + d ∈ S).card := by
  obtain ⟨s, hs, hsd⟩ := complete_iff_exists_add_mem.1 hcomp d hd0 hdS
  exact two_le_card_filter_of_mem hd0 hs hsd

omit [Module (ZMod 2) V] in
/-- In a complete cap a nonzero vector lies outside `S` iff it lies in `S + S`. -/
theorem notMem_iff_exists_add_of_complete {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) {x : V} (hx0 : x ≠ 0) :
    x ∉ S ↔ ∃ a ∈ S, ∃ b ∈ S, a + b = x := by
  constructor
  · intro hxS
    rcases hcomp x hx0 with h | h
    · exact absurd h hxS
    · exact h
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact hcap a ha b hb

/-- A complete cap has no nonzero period iff every nonzero `f` is a sum of three elements of
`S`. -/
theorem aperiodic_iff_mem_three {S : Finset V} (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hcomp : ∀ x : V, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) :
    (∀ f : V, (∀ s ∈ S, s + f ∈ S) → f = 0) ↔
      ∀ f : V, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f := by
  constructor
  · intro hap f hf0
    by_contra h
    exact hf0 (hap f (add_mem_of_complete_of_add_add_ne hcomp
      fun a ha b hb c hc habc => h ⟨a, ha, b, hb, c, hc, habc⟩))
  · intro h3 f hf
    by_contra hf0
    obtain ⟨a, ha, b, hb, c, hc, habc⟩ := h3 f hf0
    exact add_add_ne_of_add_mem hcap hf a ha b hb c hc habc

/-- Floor of a complete set inside a subgroup: `S ⊆ H`, `0 ∉ S` and `T_d` nonempty for every
`d ∈ H` off `S ∪ {0}` give `|S| + 2 (|H| - (|S| + 1)) ≤ |S|²`. -/
theorem card_add_two_mul_le_mul_of_complete_in [Finite V] {S H : Finset V}
    (hH0 : (0 : V) ∈ H) (hSH : S ⊆ H) (h0 : (0 : V) ∉ S)
    (hcomp : ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s + d ∈ S) :
    S.card + 2 * (H.card - (S.card + 1)) ≤ S.card * S.card := by
  classical
  have := Fintype.ofFinite V
  set P := insert (0 : V) S with hP
  have hPH : P ⊆ H := insert_subset hH0 hSH
  have hPc : P.card = S.card + 1 := card_insert_of_notMem h0
  have hD : (H \ P).card = H.card - (S.card + 1) := by
    rw [card_sdiff_of_subset hPH, hPc]
  have h0D : (0 : V) ∉ H \ P := fun h => (mem_sdiff.1 h).2 (mem_insert_self _ _)
  have hT0 : (S.filter fun s => s + 0 ∈ S) = S := by
    ext s
    simp only [add_zero, mem_filter, and_self]
  have h2 : ∀ d ∈ H \ P, 2 ≤ (S.filter fun s => s + d ∈ S).card := by
    intro d hd
    obtain ⟨hdH, hdP⟩ := mem_sdiff.1 hd
    have hd0 : d ≠ 0 := fun h => hdP (h ▸ mem_insert_self _ _)
    have hdS : d ∉ S := fun h => hdP (mem_insert_of_mem h)
    obtain ⟨s, hs, hsd⟩ := hcomp d hdH hd0 hdS
    exact two_le_card_filter_of_mem hd0 hs hsd
  calc S.card + 2 * (H.card - (S.card + 1))
      = (S.filter fun s => s + 0 ∈ S).card + ∑ _d ∈ H \ P, 2 := by
        rw [hT0, sum_const, smul_eq_mul, hD, mul_comm]
    _ ≤ (S.filter fun s => s + 0 ∈ S).card +
          ∑ d ∈ H \ P, (S.filter fun s => s + d ∈ S).card :=
        Nat.add_le_add_left (sum_le_sum h2) _
    _ = ∑ d ∈ insert 0 (H \ P), (S.filter fun s => s + d ∈ S).card :=
        (sum_insert (f := fun d => (S.filter fun s => s + d ∈ S).card) h0D).symm
    _ ≤ ∑ d : V, (S.filter fun s => s + d ∈ S).card := sum_le_sum_of_subset (subset_univ _)
    _ = S.card * S.card := sum_card_filter_add_mem S

/-- Section law: an outer direction `d` in a subgroup `H` with no `s ∈ S ∩ H` and `s + d ∈ S`
gives `|H| ≤ 2 cm (capGraph S)`. A functional `ψ` with `ψ d = 1` cuts the half `K = H ∩ ker ψ`;
`K` avoids `d` and `T_d`, so the pairs `{x, x + d}`, `x ∈ K`, pairwise touch. -/
theorem card_le_two_mul_cm_of_section [Finite V] {S H : Finset V} {d : V}
    (hH0 : (0 : V) ∈ H) (hHadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) (hdH : d ∈ H) (hd0 : d ≠ 0)
    (hdS : d ∉ S) (hT : ∀ s ∈ S, s ∈ H → s + d ∉ S) :
    H.card ≤ 2 * connectedMatchingNumber (capGraph S) := by
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨ψ, hψ, -⟩ := Submodule.exists_le_ker_of_notMem (K := ZMod 2) (p := ⊥)
    (v := d) (by simpa using hd0)
  have hψ1 : ψ d = 1 := by
    rcases zmod_two_cases (ψ d) with h | h
    · exact absurd h hψ
    · linear_combination h - c2
  set K := H.filter fun x => ψ x = 0 with hK
  have hK0 : (0 : V) ∈ K := mem_filter.2 ⟨hH0, map_zero ψ⟩
  have hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K := by
    intro x hx y hy
    obtain ⟨hxH, hx0⟩ := mem_filter.1 hx
    obtain ⟨hyH, hy0⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨hHadd x hxH y hyH, by rw [map_add, hx0, hy0, add_zero]⟩
  have hdK : d ∉ K := fun h => by
    have h' := (mem_filter.1 h).2
    rw [hψ1] at h'
    exact one_ne_zero h'
  have hTK : ∀ u ∈ K, ¬ (u ∈ S ∧ u + d ∈ S) := fun u hu h =>
    hT u h.1 (mem_filter.1 hu).1 h.2
  have hcm := card_le_cm_of_coset hK0 hKadd hdS hdK hTK
  have hcov : H ⊆ K ∪ K.image (fun x => x + d) := by
    intro x hx
    rcases zmod_two_cases (ψ x) with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hx, h⟩)
    · refine mem_union_right _ (mem_image.2 ⟨x + d, mem_filter.2 ⟨hHadd x hx d hdH, ?_⟩, ?_⟩)
      · rw [map_add, hψ1]
        exact h
      · exact add_add_cancel_two x d
  have h1 := card_le_card hcov
  have h2 := card_union_le K (K.image fun x => x + d)
  have h3 : (K.image fun x => x + d).card ≤ K.card := card_image_le
  omega

/-- If `8 cm + 4 < |V|`, every subgroup `H` with `|V| ≤ 4 |H|` cuts `S` in a set complete in `H`:
every outer `d ∈ H` has some `s ∈ S ∩ H` with `s + d ∈ S`. -/
theorem exists_add_mem_of_section [Fintype V] {S H : Finset V}
    (hH0 : (0 : V) ∈ H) (hHadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H)
    (hH : Fintype.card V ≤ 4 * H.card)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < Fintype.card V) :
    ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S := by
  intro d hdH hd0 hdS
  by_contra h
  have hT : ∀ s ∈ S, s ∈ H → s + d ∉ S := fun s hs hsH hsd => h ⟨s, hs, hsH, hsd⟩
  have hc := card_le_two_mul_cm_of_section hH0 hHadd hdH hd0 hdS hT
  omega

/-- The floor of a section: if `8 cm + 4 < |V|` and `|V| ≤ 4 |H|` for a subgroup `H`, then
`|S ∩ H| + 2 (|H| - (|S ∩ H| + 1)) ≤ |S ∩ H|²`. -/
theorem card_inter_add_two_mul_le_of_section [Fintype V] [DecidableEq V] {S H : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (hH0 : (0 : V) ∈ H)
    (hHadd : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) (hH : Fintype.card V ≤ 4 * H.card)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < Fintype.card V) :
    (S ∩ H).card + 2 * (H.card - ((S ∩ H).card + 1)) ≤ (S ∩ H).card * (S ∩ H).card := by
  have h0 : (0 : V) ∉ S := fun h => hcap 0 h 0 h (by rw [add_zero]; exact h)
  refine card_add_two_mul_le_mul_of_complete_in hH0 inter_subset_right
    (fun h => h0 (mem_inter.1 h).1) fun d hdH hd0 hdS => ?_
  have hdS' : d ∉ S := fun h => hdS (mem_inter.2 ⟨h, hdH⟩)
  obtain ⟨s, hs, hsH, hsd⟩ := exists_add_mem_of_section hH0 hHadd hH hlt d hdH hd0 hdS'
  exact ⟨s, mem_inter.2 ⟨hs, hsH⟩, mem_inter.2 ⟨hsd, hHadd s hsH d hdH⟩⟩

end Complete

/-- A cap with `8 cm + 4 < 2 ^ n` in a space of `2 ^ n` elements gives a complete cap `S1` in a
space of `2 ^ m` elements, `17 ≤ m ≤ n`, with every nonzero `f` in `3 S1` (no nonzero period),
`64 |S1| < 5 * 2 ^ m`, `8 cm (capGraph S1) + 4 < 2 ^ m`, density `2 ^ m |S| ≤ 2 ^ n |S1|`, and
`S1 ∩ H` complete in `H` for every subgroup `H` with `2 ^ m ≤ 4 |H|`. -/
theorem exists_section_complete_witness (n : ℕ) (X : Type) [AddCommGroup X]
    [Module (ZMod 2) X] [Fintype X] (hX : Fintype.card X = 2 ^ n) (S : Finset X)
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n) :
    ∃ m, 17 ≤ m ∧ m ≤ n ∧ ∃ (W : Type) (_ : AddCommGroup W) (_ : Module (ZMod 2) W)
      (_ : Fintype W), Fintype.card W = 2 ^ m ∧ ∃ S1 : Finset W,
      (∀ x ∈ S1, ∀ y ∈ S1, x + y ∉ S1) ∧
      (∀ x : W, x ≠ 0 → x ∈ S1 ∨ ∃ a ∈ S1, ∃ b ∈ S1, a + b = x) ∧
      (∀ f : W, f ≠ 0 → ∃ a ∈ S1, ∃ b ∈ S1, ∃ c ∈ S1, a + b + c = f) ∧
      64 * S1.card < 5 * 2 ^ m ∧ 8 * connectedMatchingNumber (capGraph S1) + 4 < 2 ^ m ∧
      2 ^ m * S.card ≤ 2 ^ n * S1.card ∧
      ∀ H : Finset W, (0 : W) ∈ H → (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) → 2 ^ m ≤ 4 * H.card →
        ∀ d ∈ H, d ≠ 0 → d ∉ S1 → ∃ s ∈ S1, s ∈ H ∧ s + d ∈ S1 := by
  obtain ⟨m, hm16, hmn, W, i1, i2, i3, hW, S1, h1, h2, h4, h5, h6, hd⟩ :=
    exists_aperiodic_witness n X hX S hcap hlt
  have hm : 17 ≤ m := by
    by_contra h
    exact not_eight_mul_cm_add_four_lt_of_le_sixteen hW (by omega) h1 h6
  refine ⟨m, hm, hmn, W, i1, i2, i3, hW, S1, h1, h2, (aperiodic_iff_mem_three h1 h2).1 h4, h5,
    h6, hd, fun H hH0 hHadd hH => ?_⟩
  exact exists_add_mem_of_section hH0 hHadd (by rw [hW]; exact hH) (by rw [hW]; exact h6)

/-- The bound `2 ^ n ≤ 8 cm` for every cap and every `n ≥ 3` follows from the bound for complete
caps with every nonzero `f` in `3S`, in dimensions `n ≥ 17`, with `64 |S| < 5 * 2 ^ n` and every
section by a subgroup of index at most `4` complete. -/
theorem capBound_of_section_complete
    (hsec : ∀ n, 17 ≤ n → ∀ (W : Type) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W],
      Fintype.card W = 2 ^ n → ∀ S : Finset W, (∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) →
      (∀ x : W, x ≠ 0 → x ∈ S ∨ ∃ a ∈ S, ∃ b ∈ S, a + b = x) →
      (∀ f : W, f ≠ 0 → ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a + b + c = f) →
      64 * S.card < 5 * 2 ^ n →
      (∀ H : Finset W, (0 : W) ∈ H → (∀ x ∈ H, ∀ y ∈ H, x + y ∈ H) → 2 ^ n ≤ 4 * H.card →
        ∀ d ∈ H, d ≠ 0 → d ∉ S → ∃ s ∈ S, s ∈ H ∧ s + d ∈ S) →
      2 ^ n ≤ 8 * connectedMatchingNumber (capGraph S)) :
    ∀ n, 3 ≤ n → CapBound n := by
  intro n hn3 W _ _ _ hW S hcap
  by_contra hlt0
  have h8 : 2 ^ n = 8 * 2 ^ (n - 3) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, Nat.add_sub_cancel' hn3]
  have hlt : 8 * connectedMatchingNumber (capGraph S) + 4 < 2 ^ n := by omega
  obtain ⟨m, hm, -, W1, i1, i2, i3, hW1, S1, h1, h2, h4, h5, h6, -, h7⟩ :=
    exists_section_complete_witness n W hW S hcap hlt
  have hb := hsec m hm W1 hW1 S1 h1 h2 h4 h5 h7
  omega

end HadwigerAndPlane
