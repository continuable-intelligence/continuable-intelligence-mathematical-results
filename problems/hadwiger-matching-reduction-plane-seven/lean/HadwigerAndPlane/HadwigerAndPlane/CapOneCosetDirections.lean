import HadwigerAndPlane.CapCosetDirections

set_option autoImplicit false

/-!
# Saturated caps: four directions in one coset of a subgroup of index 32

For `S : Finset V` in a finite ZMod 2-module `V`, `T_e = {a ∈ S | a + e ∈ S}` and
`P(d, e) = capPlanes S d e`.

* `exists_shift_off_two_cosets`: for a finite set `C` with `|C| · 2 |P| < |V|` some `x` has
  `c + x ∉ P` and `c + x + e ∉ P` for every `c ∈ C`.
* `exists_four_off_two_cosets`: with `6 |P| < |V|` there are `c : Fin 4 → V` with
  `c i + c j ∉ P ∪ (e + P)` for `i ≠ j`.
* `card_le_eight_mul_cm_of_one_coset`: four directions in one coset `d 0 + P` of a subgroup of
  index `32`, pairwise free of planes, with no point of `T_(d i)` in `P`, give `|V| ≤ 8 cm`: the
  cosets `c i + P` of `exists_four_off_two_cosets` meet the cross condition of
  `card_le_eight_mul_cm_of_four_cosets`.
* `card_le_card_filter_coset_add`: in one coset `δ + P` the directions `e ∉ S` with no point of
  `T_e` in `P` number at least `|P| - (|P ∩ S| + 1) |S ∩ (δ + P)|`.

No enumeration: three choices off a union of translates by a count, and one cover by a sumset.
-/

namespace HadwigerAndPlane

open Finset

open scoped Pointwise

section OneCosetDirections

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- For `|C| · 2 |P| < |V|` some `x` has `c + x ∉ P` and `c + x + e ∉ P` for every `c ∈ C`. -/
theorem exists_shift_off_two_cosets [Fintype V] {P C : Finset V} (e : V)
    (h : C.card * (2 * P.card) < Fintype.card V) :
    ∃ x : V, ∀ c ∈ C, c + x ∉ P ∧ c + x + e ∉ P := by
  classical
  obtain ⟨Y, hY⟩ : ∃ Y : Finset V,
      Y = C.biUnion fun c => P.image (fun p => c + p) ∪ P.image (fun p => c + e + p) := ⟨_, rfl⟩
  have hYc : Y.card ≤ C.card * (2 * P.card) := by
    rw [hY]
    refine card_biUnion_le.trans ?_
    have hle : ∀ c ∈ C,
        (P.image (fun p => c + p) ∪ P.image (fun p => c + e + p)).card ≤ 2 * P.card := by
      intro c _
      have h1 : (P.image fun p => c + p).card ≤ P.card := card_image_le
      have h2 : (P.image fun p => c + e + p).card ≤ P.card := card_image_le
      have h3 := card_union_le (P.image fun p => c + p) (P.image fun p => c + e + p)
      omega
    calc ∑ c ∈ C, (P.image (fun p => c + p) ∪ P.image (fun p => c + e + p)).card
        ≤ ∑ _c ∈ C, 2 * P.card := sum_le_sum hle
      _ = C.card * (2 * P.card) := by rw [sum_const, smul_eq_mul]
  have hF : Y.card < (univ : Finset V).card := by
    rw [card_univ]
    omega
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card hF
  refine ⟨x, fun c hc => ⟨fun h1 => hx ?_, fun h2 => hx ?_⟩⟩
  · rw [hY]
    exact mem_biUnion.2 ⟨c, hc, mem_union_left _ (mem_image.2 ⟨c + x, h1, add_add_self_left c x⟩)⟩
  · rw [hY]
    have hx' : c + e + (c + x + e) = x := by
      calc c + e + (c + x + e) = (c + c) + (e + e) + x := by abel
        _ = x := by rw [add_self_zmod_two, add_self_zmod_two, zero_add, zero_add]
    exact mem_biUnion.2 ⟨c, hc, mem_union_right _ (mem_image.2 ⟨c + x + e, h2, hx'⟩)⟩

/-- With `6 |P| < |V|` there are `c : Fin 4 → V` with `c i + c j ∉ P` and `c i + c j + e ∉ P` for
`i ≠ j`. -/
theorem exists_four_off_two_cosets [Fintype V] {P : Finset V} (e : V)
    (h : 6 * P.card < Fintype.card V) :
    ∃ c : Fin 4 → V, ∀ i j, i ≠ j → c i + c j ∉ P ∧ c i + c j + e ∉ P := by
  classical
  obtain ⟨x1, h1⟩ := exists_shift_off_two_cosets (C := {0}) (P := P) e (by
    rw [card_singleton]
    omega)
  have hc2 : ({0, x1} : Finset V).card ≤ 2 := card_le_two
  obtain ⟨x2, h2⟩ := exists_shift_off_two_cosets (C := {0, x1}) (P := P) e (by
    calc ({0, x1} : Finset V).card * (2 * P.card) ≤ 2 * (2 * P.card) :=
          Nat.mul_le_mul_right _ hc2
      _ < Fintype.card V := by omega)
  have hc3 : ({0, x1, x2} : Finset V).card ≤ 3 := card_le_three
  obtain ⟨x3, h3⟩ := exists_shift_off_two_cosets (C := {0, x1, x2}) (P := P) e (by
    calc ({0, x1, x2} : Finset V).card * (2 * P.card) ≤ 3 * (2 * P.card) :=
          Nat.mul_le_mul_right _ hc3
      _ < Fintype.card V := by omega)
  have f01 := h1 0 (mem_singleton_self _)
  have f02 := h2 0 (by simp)
  have f12 := h2 x1 (by simp)
  have f03 := h3 0 (by simp)
  have f13 := h3 x1 (by simp)
  have f23 := h3 x2 (by simp)
  refine ⟨![0, x1, x2, x3], fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [add_comm]

/-- Four directions in one coset `d 0 + P` of a subgroup of index `32` with `d 0 ∉ P`, pairwise
free of planes, with no point of `T_(d i)` in `P`, give `|V| ≤ 8 cm (capGraph S)`. -/
theorem card_le_eight_mul_cm_of_one_coset [Fintype V] [DecidableEq V] {S P : Finset V}
    (d : Fin 4 → V) (hP0 : (0 : V) ∈ P) (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P)
    (hV : Fintype.card V = 32 * P.card) (hd0P : d 0 ∉ P) (hdd : ∀ i, d i + d 0 ∈ P)
    (hdS : ∀ i, d i ∉ S) (hT : ∀ i, ∀ u ∈ P, ¬ (u ∈ S ∧ u + d i ∈ S))
    (hpl : ∀ i j, i ≠ j → capPlanes S (d i) (d j) = ∅) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) := by
  have hPpos : 0 < P.card := card_pos.2 ⟨0, hP0⟩
  have hdP : ∀ i, d i ∉ P := fun i h => hd0P (by
    have h' := hPadd _ h _ (hdd i)
    rwa [add_add_self_left] at h')
  obtain ⟨c, hc⟩ := exists_four_off_two_cosets (P := P) (d 0) (by omega)
  refine card_le_eight_mul_cm_of_four_cosets d c hP0 hPadd hV hdS hdP hT fun i j hij u hu => ?_
  obtain ⟨hc1, hc2⟩ := hc i j hij
  refine ⟨fun h => ?_, by rw [hpl i j hij]; exact notMem_empty _⟩
  have hcu : c i + c j = (c i + c j + u) + u := (add_add_cancel_two _ u).symm
  simp only [mem_insert, mem_singleton] at h
  rcases h with h | h | h | h
  · rw [h, zero_add] at hcu
    exact hc1 (hcu ▸ hu)
  · rw [h] at hcu
    apply hc2
    have e2 : c i + c j + d 0 = (d i + d 0) + u := by
      rw [hcu]
      abel
    rw [e2]
    exact hPadd _ (hdd i) _ hu
  · rw [h] at hcu
    apply hc2
    have e3 : c i + c j + d 0 = (d j + d 0) + u := by
      rw [hcu]
      abel
    rw [e3]
    exact hPadd _ (hdd j) _ hu
  · rw [h] at hcu
    apply hc1
    have e4 : (d i + d 0) + (d j + d 0) + u = d i + d j + u := by
      calc (d i + d 0) + (d j + d 0) + u = d i + d j + u + (d 0 + d 0) := by abel
        _ = d i + d j + u := by rw [add_self_zmod_two, add_zero]
    rw [hcu, ← e4]
    exact hPadd _ (hPadd _ (hdd i) _ (hdd j)) _ hu

/-- In one coset `δ + P` the directions `e ∉ S` with no point of `T_e` in `P` number at least
`|P| - (|P ∩ S| + 1) |S ∩ (δ + P)|`. -/
theorem card_le_card_filter_coset_add [Fintype V] [DecidableEq V] {S P : Finset V}
    (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) (δ : V) :
    P.card ≤ ((P.image fun p => δ + p).filter fun e =>
        e ∉ S ∧ ∀ u ∈ P, ¬ (u ∈ S ∧ u + e ∈ S)).card +
      ((P.filter fun u => u ∈ S).card + 1) * (S.filter fun s => s + δ ∈ P).card := by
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
  have h4 : ((P.filter fun u => u ∈ S) + S.filter fun s => s + δ ∈ P).card ≤
      (P.filter fun u => u ∈ S).card * (S.filter fun s => s + δ ∈ P).card := Finset.card_add_le
  rw [himg] at h1
  rw [add_mul, one_mul]
  generalize (P.filter fun u => u ∈ S).card * (S.filter fun s => s + δ ∈ P).card = M at h4 ⊢
  omega

end OneCosetDirections

end HadwigerAndPlane
