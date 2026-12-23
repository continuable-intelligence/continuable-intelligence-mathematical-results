import HadwigerAndPlane.CapSumAvoid

set_option autoImplicit false

/-!
# Size laws for caps: small caps by double counting, large caps by one direction

For a cap `S` (`0 ∉ S`, no sum of two elements in `S`) in a finite ZMod 2-module `V`, write
`T_d = S ∩ (S + d)`.

* `sum_card_filter_add_mem` (double count of sums): `∑_d |T_d| = |S|²`.
* `card_le_eight_mul_cm_add_two_of_small`: `|S|² + 7 |S| < 8 (|V| - 1)` gives
  `|V| ≤ 8 cm + 2` (the `d = 0` term is `|S|`, the terms `d ∈ S` vanish, so some outer `d` has
  `|T_d| ≤ 7`, and `card_le_eight_mul_cm_add_two_of_outer` applies).
* `card_le_two_mul_cm_of_cap`: one outer `d` gives `|S| ≤ 2 cm` (a functional `ψ` with
  `ψ d = 1` picks one element of each pair `{s, s + d} ⊆ S`; the chosen set has distinct sums
  outside `S` and `≠ d`, and `card_le_cm_of_sumAvoid` applies).

Together: a cap with `8 cm + 4 < |V|` satisfies `8 (|V| - 1) ≤ |S|² + 7 |S|`
and `4 |S| < |V| - 4`; the remaining case is the middle range between these bounds.
-/

namespace HadwigerAndPlane

open Finset

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

/-- Double count of sums: `∑_d |{s ∈ S | s + d ∈ S}| = |S|²`. -/
theorem sum_card_filter_add_mem [Fintype V] [DecidableEq V] (S : Finset V) :
    ∑ d : V, (S.filter fun s => s + d ∈ S).card = S.card * S.card := by
  have h : ∀ s : V, ((univ : Finset V).filter fun d => s + d ∈ S).card = S.card := by
    intro s
    refine card_bij (fun d _ => s + d) (fun d hd => (mem_filter.1 hd).2)
      (fun d1 _ d2 _ h => add_left_cancel h) (fun t ht => ⟨s + t, ?_, ?_⟩)
    · exact mem_filter.2 ⟨mem_univ _, by rw [add_add_self_left]; exact ht⟩
    · exact add_add_self_left s t
  calc ∑ d : V, (S.filter fun s => s + d ∈ S).card
      = ∑ d : V, ∑ s ∈ S, if s + d ∈ S then 1 else 0 := by simp only [card_filter]
    _ = ∑ s ∈ S, ∑ d : V, if s + d ∈ S then 1 else 0 := sum_comm
    _ = ∑ _s ∈ S, S.card := sum_congr rfl fun s _ => by rw [← card_filter]; exact h s
    _ = S.card * S.card := by rw [sum_const, smul_eq_mul]

/-- Small caps: `|S|² + 7 |S| < 8 (|V| - 1)` gives `|V| ≤ 8 cm + 2`. -/
theorem card_le_eight_mul_cm_add_two_of_small [Fintype V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) (h0 : (0 : V) ∉ S)
    (hsmall : S.card * S.card + 7 * S.card < 8 * (Fintype.card V - 1)) :
    Fintype.card V ≤ 8 * connectedMatchingNumber (capGraph S) + 2 := by
  classical
  by_contra hcon
  have hall : ∀ d : V, d ≠ 0 → d ∉ S → 8 ≤ (S.filter fun s => s + d ∈ S).card := by
    intro d hd0 hdS
    by_contra h
    exact hcon (card_le_eight_mul_cm_add_two_of_outer hd0 hdS (by omega))
  set P := insert (0 : V) S with hP
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset V) (fun d => d ∈ P)
    (fun d => (S.filter fun s => s + d ∈ S).card)
  have hfP : (univ : Finset V).filter (fun d => d ∈ P) = P := by
    ext d
    simp
  have hzero : ∀ d ∈ S, (S.filter fun s => s + d ∈ S).card = 0 := fun d hd => by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun s hs => hcap s hs d hd
  have hS0 : (S.filter fun s => s + 0 ∈ S) = S := by
    ext s
    simp only [mem_filter, add_zero, and_self]
  have hPsum : ∑ d ∈ P, (S.filter fun s => s + d ∈ S).card = S.card := by
    rw [hP, sum_insert h0, hS0, sum_eq_zero hzero, add_zero]
  have hO := card_nsmul_le_sum ((univ : Finset V).filter fun d => ¬ d ∈ P)
    (fun d => (S.filter fun s => s + d ∈ S).card) 8 fun d hd => by
      have hd' := (mem_filter.1 hd).2
      rw [hP, mem_insert, not_or] at hd'
      exact hall d hd'.1 hd'.2
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset V)) (fun d => d ∈ P)
  rw [hfP, card_univ] at hcard
  have hPc : P.card = S.card + 1 := by rw [hP, card_insert_of_notMem h0]
  rw [hfP, hPsum, sum_card_filter_add_mem] at hsplit
  rw [smul_eq_mul] at hO
  generalize S.card * S.card = Q at hsplit hsmall
  omega

/-- One outer direction bounds a cap by its touching matchings: `|S| ≤ 2 cm`. -/
theorem card_le_two_mul_cm_of_cap [Finite V] {S : Finset V}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S) {d : V} (hd0 : d ≠ 0) (hdS : d ∉ S) :
    S.card ≤ 2 * connectedMatchingNumber (capGraph S) := by
  classical
  have c2 : (2 : ZMod 2) = 0 := rfl
  obtain ⟨ψ, hψ, -⟩ := Submodule.exists_le_ker_of_notMem (K := ZMod 2) (p := ⊥)
    (v := d) (by simpa using hd0)
  have hψ1 : ψ d = 1 := by
    rcases zmod_two_cases (ψ d) with h | h
    · exact absurd h hψ
    · linear_combination h - c2
  set X := S.filter fun s => ψ s = 0 ∨ s + d ∉ S with hX
  have hXS : X ⊆ S := filter_subset _ _
  have hXcm : X.card ≤ connectedMatchingNumber (capGraph S) := by
    refine card_le_cm_of_sumAvoid hd0 hdS fun x hx y hy hxy => ⟨fun hsum => ?_,
      fun h => hcap x (hXS hx) y (hXS hy) h.1⟩
    have hy' : y = x + d := by rw [← hsum, add_add_self_left]
    have hx2 := (mem_filter.1 hx).2
    have hy2 := (mem_filter.1 hy).2
    have hyS := (mem_filter.1 hy).1
    have hxS := (mem_filter.1 hx).1
    have hψy : ψ y = ψ x + 1 := by rw [hy', map_add, hψ1]
    rcases zmod_two_cases (ψ x) with h | h
    · rcases hy2 with h' | h'
      · rw [hψy, h, zero_add] at h'
        exact one_ne_zero h'
      · rw [hy', add_assoc, add_self_zmod_two, add_zero] at h'
        exact h' hxS
    · rcases hx2 with h' | h'
      · rw [h'] at h
        exact one_ne_zero (by linear_combination h)
      · rw [hy'] at hyS
        exact h' hyS
  have hrest : S.filter (fun s => ¬ (ψ s = 0 ∨ s + d ∉ S)) ⊆ X.image fun s => s + d := by
    intro s hs
    obtain ⟨hsS, hs2⟩ := mem_filter.1 hs
    push Not at hs2
    refine mem_image.2 ⟨s + d, mem_filter.2 ⟨hs2.2, Or.inl ?_⟩, ?_⟩
    · rw [map_add, hψ1]
      rcases zmod_two_cases (ψ s) with h | h
      · exact absurd h hs2.1
      · exact h
    · rw [add_assoc, add_self_zmod_two, add_zero]
  have h1 := card_filter_add_card_filter_not (s := S) (fun s => ψ s = 0 ∨ s + d ∉ S)
  have h2 := card_le_card hrest
  have h3 : (X.image fun s => s + d).card ≤ X.card := card_image_le
  rw [← hX] at h1
  omega

end HadwigerAndPlane
