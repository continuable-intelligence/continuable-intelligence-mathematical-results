import HadwigerAndPlane.CapKernelAverage
import HadwigerAndPlane.CapTranslatedStart

set_option autoImplicit false

/-!
# The energy of a cap and dense cosets

For a cap `A` (no sum of two elements of `A` lies in `A`) in a finite ZMod 2-module `W`,
write `T_d = {a ∈ A | a + d ∈ A}`, `P(d, e) = {s ∈ A | s + d, s + e, s + d + e ∈ A}`,
`D = W \ (A ∪ {0})` (`outerPoints`), `e₂ = Σ_{d ∈ D} |T_d|`,
`e₄ = Σ_{d ∈ D} Σ_{e ∈ D \ {d}} |P(d, e)|` and `E_D = Σ_{d ∈ D} |T_d|²`.

* `sum_card_outer_eq_of_cap`: `e₂ = |A| |A| - |A|`.
* `sum_card_sq_outer_eq_of_cap`: `E_D = e₄ + 2 e₂`; the terms `e ∈ A` of
  `|T_d|² = Σ_e |P(d, e)|` vanish on a cap.
* `energy_condition_iff_kernel_condition_of_cap`: on a cap the premise of
  `card_le_four_mul_cm_of_energy` is equivalent to the premise of
  `card_le_four_mul_cm_of_kernel_average`.
* `not_kernel_condition_of_four_mul_cm_lt`, `not_energy_condition_of_four_mul_cm_lt`: a set
  with `4 cm < |W|` fails both premises at every `j`.
* `notMem_of_card_lt_two_mul_card_coset`: if a coset `{x | x + c ∈ K}` of a subgroup `K`
  holds more than `|K| / 2` points of a cap, then `K` misses the cap.
* `two_mul_card_inter_le_of_cap`: a cap holds at most half of every subgroup.
* `card_le_cm_of_card_lt_two_mul_card_coset`, `card_le_eight_mul_cm_of_dense_coset`: the
  coset law at such `K` gives `|K| ≤ cm`, and `|W| ≤ 8 cm` when `|W| ≤ 8 |K|`.

No enumeration: a split of a sum over `W` by membership, one translate inside a coset, and the
coset law.
-/

namespace HadwigerAndPlane

open Finset

section CapEnergy

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- For a cap, `e₂ = Σ_{d ∈ D} |T_d| = |A| |A| - |A|`: over all of `W` the sum is `|A|²`,
the term `d = 0` is `|A|` and the terms `d ∈ A` vanish. -/
theorem sum_card_outer_eq_of_cap {A : Finset W} (hcap : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) :
    ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card = A.card * A.card - A.card := by
  have htot := sum_card_filter_add_mem_eq A A
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset W)
    (fun d => d ≠ 0 ∧ d ∉ A) (fun d => (A.filter fun a => a + d ∈ A).card)
  have hout : (univ : Finset W).filter (fun d => d ≠ 0 ∧ d ∉ A) = outerPoints A := rfl
  have h0mem : (0 : W) ∈ (univ : Finset W).filter (fun d => ¬ (d ≠ 0 ∧ d ∉ A)) :=
    mem_filter.2 ⟨mem_univ _, fun h => h.1 rfl⟩
  have hz : (A.filter fun a => a + 0 ∈ A) = A := filter_true_of_mem fun a ha => by
    rw [add_zero]
    exact ha
  have hrest : ∑ d ∈ ((univ : Finset W).filter (fun d => ¬ (d ≠ 0 ∧ d ∉ A))).erase 0,
      (A.filter fun a => a + d ∈ A).card = 0 := by
    refine sum_eq_zero fun d hd => ?_
    have hd0 : d ≠ 0 := ne_of_mem_erase hd
    have hdA : d ∈ A := by
      by_contra hn
      exact (mem_filter.1 (mem_of_mem_erase hd)).2 ⟨hd0, hn⟩
    exact card_eq_zero.2 (filter_eq_empty_iff.2 fun a ha hadd => hcap a ha d hdA hadd)
  rw [hout, ← add_sum_erase _ _ h0mem, hz, hrest, add_zero] at hsplit
  omega

/-- For a cap, `E_D = e₄ + 2 e₂`: in `|T_d|² = Σ_e |P(d, e)|` the terms `e = 0` and
`e = d` are `|T_d|`, and a term `e ∈ A` vanishes, since `s, e ∈ A` gives `s + e ∉ A`. -/
theorem sum_card_sq_outer_eq_of_cap {A : Finset W} (hcap : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) :
    ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card ^ 2 =
      ∑ d ∈ outerPoints A, ∑ e ∈ (outerPoints A).erase d,
          (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card +
        2 * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : d ≠ 0 := (mem_outerPoints.1 hd).1
  have h0 : (0 : W) ∉ insert d ((outerPoints A).erase d) := fun h => by
    rcases mem_insert.1 h with h | h
    · exact hd0 h.symm
    · exact (mem_outerPoints.1 (mem_of_mem_erase h)).1 rfl
  have hd' : d ∉ (outerPoints A).erase d := fun h => ne_of_mem_erase h rfl
  have key : ∑ e ∈ insert 0 (insert d ((outerPoints A).erase d)),
        (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card =
      ∑ e : W, (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card := by
    refine sum_subset (subset_univ _) fun e _ he => ?_
    have he0 : e ≠ 0 := fun h => he (by rw [h]; exact mem_insert_self _ _)
    have hed : e ≠ d := fun h => he (by rw [h]; exact mem_insert_of_mem (mem_insert_self _ _))
    have heA : e ∈ A := by
      by_contra hn
      exact he (mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.2 ⟨hed, mem_outerPoints.2 ⟨he0, hn⟩⟩)))
    exact card_eq_zero.2 (filter_eq_empty_iff.2 fun s hs h => hcap s hs e heA h.2.1)
  rw [card_sq_eq_sum_card_plane, ← key, sum_insert h0, sum_insert hd', filter_plane_zero_eq,
    filter_plane_diag_eq]
  ring

/-- On a cap the energy premise of `card_le_four_mul_cm_of_energy` and the premise of
`card_le_four_mul_cm_of_kernel_average` are equivalent, at every `j`. -/
theorem energy_condition_iff_kernel_condition_of_cap {A : Finset W}
    (hcap : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) (j : ℕ) :
    ((∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card) *
          (2 ^ j + ((outerPoints A).card - 1)) +
        4 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card +
        2 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card ^ 2 <
      2 * (4 ^ j * (outerPoints A).card +
        2 ^ j * ((outerPoints A).card * ((outerPoints A).card - 1))) +
        2 * 2 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card) ↔
    ((∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card) *
          (2 ^ j + ((outerPoints A).card - 1)) +
        4 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card +
        2 ^ j * ∑ d ∈ outerPoints A, ∑ e ∈ (outerPoints A).erase d,
          (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card <
      2 * (4 ^ j * (outerPoints A).card +
        2 ^ j * ((outerPoints A).card * ((outerPoints A).card - 1)))) := by
  have shift : ∀ K R t s : ℕ,
      K + 2 ^ j * (s + 2 * t) < R + 2 * 2 ^ j * t ↔ K + 2 ^ j * s < R := by
    intro K R t s
    rw [show K + 2 ^ j * (s + 2 * t) = K + 2 ^ j * s + 2 * 2 ^ j * t by ring]
    exact add_lt_add_iff_right _
  rw [sum_card_sq_outer_eq_of_cap hcap]
  exact shift _ _ _ _

/-- A set with `4 cm (capGraph A) < |W|` fails the premise of
`card_le_four_mul_cm_of_kernel_average` at every `j`. -/
theorem not_kernel_condition_of_four_mul_cm_lt {A : Finset W}
    (hlt : 4 * connectedMatchingNumber (capGraph A) < Fintype.card W) (j : ℕ) :
    ¬ ((∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card) *
          (2 ^ j + ((outerPoints A).card - 1)) +
        4 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card +
        2 ^ j * ∑ d ∈ outerPoints A, ∑ e ∈ (outerPoints A).erase d,
          (A.filter fun s => s + d ∈ A ∧ s + e ∈ A ∧ s + d + e ∈ A).card <
      2 * (4 ^ j * (outerPoints A).card +
        2 ^ j * ((outerPoints A).card * ((outerPoints A).card - 1)))) := fun h => by
  have := card_le_four_mul_cm_of_kernel_average A j h
  omega

/-- A set with `4 cm (capGraph A) < |W|` fails the premise of
`card_le_four_mul_cm_of_energy` at every `j`. -/
theorem not_energy_condition_of_four_mul_cm_lt {A : Finset W}
    (hlt : 4 * connectedMatchingNumber (capGraph A) < Fintype.card W) (j : ℕ) :
    ¬ ((∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card) *
          (2 ^ j + ((outerPoints A).card - 1)) +
        4 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card +
        2 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card ^ 2 <
      2 * (4 ^ j * (outerPoints A).card +
        2 ^ j * ((outerPoints A).card * ((outerPoints A).card - 1))) +
        2 * 2 ^ j * ∑ d ∈ outerPoints A, (A.filter fun a => a + d ∈ A).card) := fun h => by
  have := card_le_four_mul_cm_of_energy A j h
  omega

end CapEnergy

section DenseCoset

variable {W : Type} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]

/-- If the coset `{x | x + c ∈ K}` of a subgroup `K` holds more than `|K| / 2` points of a
cap `A`, then `K` misses `A`: for `u ∈ A ∩ K` the part `X` of `A` in the coset and its
translate `X + u` are disjoint in the coset, since `x + (x + u) = u`. -/
theorem notMem_of_card_lt_two_mul_card_coset [Finite W] {A K : Finset W} {c : W}
    (hcap : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) (hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hdense : K.card < 2 * (A.filter fun x => x + c ∈ K).card) : ∀ u ∈ K, u ∉ A := by
  intro u huK huA
  have : Fintype W := Fintype.ofFinite W
  have hC : ((univ : Finset W).filter fun x => x + c ∈ K).card = K.card := by
    refine card_bij (fun x _ => x + c) (fun x hx => (mem_filter.1 hx).2)
      (fun x _ y _ h => add_right_cancel h) (fun k hk => ⟨k + c, ?_, ?_⟩)
    · exact mem_filter.2 ⟨mem_univ _, by rw [add_assoc, add_self_zmod_two, add_zero]; exact hk⟩
    · rw [add_assoc, add_self_zmod_two, add_zero]
  have hsub : (A.filter fun x => x + c ∈ K) ∪
      (A.filter fun x => x + c ∈ K).image (fun x => x + u) ⊆
      (univ : Finset W).filter fun x => x + c ∈ K := by
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [show x + u + c = x + c + u by abel]
      exact hKadd _ (mem_filter.1 hx).2 u huK
  have hdisj : Disjoint (A.filter fun x => x + c ∈ K)
      ((A.filter fun x => x + c ∈ K).image fun x => x + u) := by
    rw [disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, hxy⟩ := mem_image.1 hy'
    have hsum : x + y = u := by rw [← hxy, ← add_assoc, add_self_zmod_two, zero_add]
    exact hcap x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 (by rw [hsum]; exact huA)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ (add_left_injective u), hC]
    at hcard
  omega

/-- A cap holds at most half of every subgroup: `2 |A ∩ K| ≤ |K|`. -/
theorem two_mul_card_inter_le_of_cap [Finite W] {A K : Finset W}
    (hcap : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) (hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K) :
    2 * (A.filter fun x => x ∈ K).card ≤ K.card := by
  by_contra h
  have hlt : K.card < 2 * (A.filter fun x => x ∈ K).card := not_le.1 h
  have hf : (A.filter fun x => x + 0 ∈ K) = A.filter fun x => x ∈ K :=
    filter_congr fun x _ => by rw [add_zero]
  have hno := notMem_of_card_lt_two_mul_card_coset (c := 0) hcap hKadd (by rw [hf]; exact hlt)
  have h0 : (A.filter fun x => x ∈ K).card = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx hxK => hno x hxK hx)
  omega

/-- The coset law at a subgroup with a dense coset: `|K| ≤ cm (capGraph A)` for every
`d ∉ K ∪ A`. -/
theorem card_le_cm_of_card_lt_two_mul_card_coset [Finite W] {A K : Finset W} {c d : W}
    (hcap : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) (hK0 : (0 : W) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hdense : K.card < 2 * (A.filter fun x => x + c ∈ K).card) (hdA : d ∉ A) (hdK : d ∉ K) :
    K.card ≤ connectedMatchingNumber (capGraph A) :=
  card_le_cm_of_coset hK0 hKadd hdA hdK fun u hu h =>
    notMem_of_card_lt_two_mul_card_coset hcap hKadd hdense u hu h.1

/-- A dense coset of a subgroup of index at most eight gives `|W| ≤ 8 cm (capGraph A)`. -/
theorem card_le_eight_mul_cm_of_dense_coset [Fintype W] {A K : Finset W} {c d : W}
    (hcap : ∀ x ∈ A, ∀ y ∈ A, x + y ∉ A) (hK0 : (0 : W) ∈ K)
    (hKadd : ∀ x ∈ K, ∀ y ∈ K, x + y ∈ K)
    (hdense : K.card < 2 * (A.filter fun x => x + c ∈ K).card) (hdA : d ∉ A) (hdK : d ∉ K)
    (h8 : Fintype.card W ≤ 8 * K.card) :
    Fintype.card W ≤ 8 * connectedMatchingNumber (capGraph A) := by
  have h := card_le_cm_of_card_lt_two_mul_card_coset hcap hK0 hKadd hdense hdA hdK
  omega

end DenseCoset

end HadwigerAndPlane
