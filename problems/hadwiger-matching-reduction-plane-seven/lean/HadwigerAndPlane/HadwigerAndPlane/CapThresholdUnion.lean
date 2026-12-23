import HadwigerAndPlane.CapWeight

set_option autoImplicit false

/-!
# Caps containing a threshold cap: a union class

If a cap `S` contains every vector of weight `> t`, then every `y ∈ S` has weight `≥ 2n - 2t - 1`:
for `w = wt y ≤ 2n - 2t - 2` the vector `x` equal to `1` off the support of `y` and on
`j = t + 1 - (n - w)` points of it has weight `> t`, and `x + y` has weight `n - j > t`, so
`x, y, x + y ∈ S`.

* `le_weight_of_threshold_subset`: the weight bound above.
* `two_pow_le_four_mul_cm_of_threshold_subset`: at the complete threshold `3t + 2 = 2n` the bound
  is `t + 1`, so `S ⊆ {wt > t}` and `two_pow_le_four_mul_cm_of_weight` gives `2ⁿ ≤ 4 cm`: a cap
  containing a complete threshold cap (in particular a union of such caps in several bases, read
  in the basis of one of them) is closed.
-/

namespace HadwigerAndPlane

open Finset

variable {n : ℕ}

/-- A cap containing all vectors of weight `> t` has all its weights `≥ 2n - 2t - 1`. -/
theorem le_weight_of_threshold_subset {t : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hT : ∀ x : Fin n → ZMod 2, t < (univ.filter fun i => x i ≠ 0).card → x ∈ S)
    (htn : t < n) {y : Fin n → ZMod 2} (hy : y ∈ S) :
    2 * n ≤ 2 * t + 1 + (univ.filter fun i => y i ≠ 0).card := by
  classical
  set A := univ.filter fun i => y i ≠ 0 with hAdef
  by_contra hlt
  push Not at hlt
  have hAn : A.card ≤ n := by
    have := card_le_univ A
    rwa [Fintype.card_fin] at this
  obtain ⟨J, hJA, hJ⟩ := exists_subset_card_eq (s := A) (n := t + 1 - (n - A.card)) (by omega)
  set x : Fin n → ZMod 2 := fun i => if i ∈ A then (if i ∈ J then 1 else 0) else 1 with hx
  have hyA : ∀ i, i ∉ A → y i = 0 := fun i hi => by
    by_contra h
    exact hi (mem_filter.2 ⟨mem_univ _, h⟩)
  have hsx : (univ \ A) ∪ J ⊆ univ.filter fun i => x i ≠ 0 := by
    intro i hi
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hi with h | h
    · simp [hx, (mem_sdiff.1 h).2]
    · simp [hx, hJA h, h]
  have hsxy : univ \ J ⊆ univ.filter fun i => (x + y) i ≠ 0 := by
    intro i hi
    have hiJ := (mem_sdiff.1 hi).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_cases hiA : i ∈ A
    · have hyi := (mem_filter.1 hiA).2
      simpa [hx, hiA, hiJ] using hyi
    · simp [hx, hiA, hyA i hiA]
  have hdisj : (univ \ A) ∩ J = ∅ :=
    eq_empty_of_forall_notMem fun i hi =>
      (mem_sdiff.1 (mem_inter.1 hi).1).2 (hJA (mem_inter.1 hi).2)
  have hc1 := card_union_add_card_inter (univ \ A) J
  rw [hdisj, card_empty, add_zero, card_sdiff_of_subset (subset_univ A), card_univ,
    Fintype.card_fin, hJ] at hc1
  have hc2 : (univ \ J).card = n - (t + 1 - (n - A.card)) := by
    rw [card_sdiff_of_subset (subset_univ J), card_univ, Fintype.card_fin, hJ]
  have e1 := card_le_card hsx
  have e2 := card_le_card hsxy
  have hxS : x ∈ S := hT x (by omega)
  have hxyS : x + y ∈ S := hT (x + y) (by omega)
  exact hcap x hxS y hy hxyS

/-- A cap containing a complete threshold cap (`3t + 2 = 2n`) is closed: `2ⁿ ≤ 4 cm`. -/
theorem two_pow_le_four_mul_cm_of_threshold_subset {t : ℕ} {S : Finset (Fin n → ZMod 2)}
    (hcap : ∀ x ∈ S, ∀ y ∈ S, x + y ∉ S)
    (hT : ∀ x : Fin n → ZMod 2, t < (univ.filter fun i => x i ≠ 0).card → x ∈ S)
    (ht1 : 1 ≤ t) (htn : t < n) (hcrit : 3 * t + 2 = 2 * n) :
    2 ^ n ≤ 4 * connectedMatchingNumber (capGraph S) :=
  two_pow_le_four_mul_cm_of_weight (fun s hs => by
    have := le_weight_of_threshold_subset hcap hT htn hs
    omega) ht1 htn (by omega)

end HadwigerAndPlane
