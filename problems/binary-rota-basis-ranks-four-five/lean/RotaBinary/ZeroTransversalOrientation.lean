import RotaBinary.CycleFramePivot

/-!
# The orientation law of a row of the weight-three stratum

A row `y : Fin 5 → Fin 5 → ZMod 2` of the weight-three stratum has two zeros in every vector,
`y k = twoZeroVec a b` (the edge `{a, b}` of a graph on the five columns); a zero transversal `τ`
(`y (τ c) c = 0`) gives every column `c` an edge at `c`, an orientation of the row. For two
zero transversals `τ, τ'` let `D` be the set of columns where they differ.

* `zeroTransversal_step`: for `c ∈ D`, `y (τ' c) = twoZeroVec c o` with `o ≠ c` and `τ o = τ' c`:
  the edge `τ'` gives to `c` is the edge `τ` gives to its other end.
* `zeroTransversal_derangement`: `φ = τ⁻¹ ∘ τ'` maps `D` into `D` without fixed points.
* `zeroTransversal_sum_diff`: `∑ c ∈ D, y (τ' c)` is `#D` in every coordinate.
* `zeroTransversal_eq_or_odd_diff`: for an independent row, `τ = τ'` or `#D` is odd.
* `eq_of_sum_eq_of_linearIndependent`: subset sums of an independent family over `𝔽₂` are injective.
* **`zeroTransversal_at_most_two`**: an independent weight-three row has at most two zero
  transversals (of any three, two coincide); the two orientations differ exactly on one odd set, the
  cycle of the row.

## decide sites

Closed equations in `ZMod 2` (`0 = 1 + 1 + 0`, `0 = 1 + 0 + 1`, `1 = 1 + 0 + 0`,
`(2 : ZMod 2) = 0`, `1 + 0 ≠ 0`, `0 + 1 ≠ 0`), one fixed object each.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

theorem zmod2_zero_eq_one_add_one_add_zero : (0 : ZMod 2) = 1 + 1 + 0 := by decide

theorem zmod2_zero_eq_one_add_zero_add_one : (0 : ZMod 2) = 1 + 0 + 1 := by decide

theorem zmod2_one_eq_one_add_zero_add_zero : (1 : ZMod 2) = 1 + 0 + 0 := by decide

theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

/-- A two-zero vector as `1 + e c + e o`. -/
theorem twoZeroVec_apply {c o : Fin 5} (h : c ≠ o) (t : Fin 5) :
    twoZeroVec c o t = 1 + (if t = c then 1 else 0) + (if t = o then 1 else 0) := by
  by_cases h1 : t = c
  · have h2 : t ≠ o := by rw [h1]; exact h
    rw [if_pos h1, if_neg h2, twoZeroVec_eq_zero_iff.2 (Or.inl h1)]
    exact zmod2_zero_eq_one_add_one_add_zero
  · by_cases h2 : t = o
    · rw [if_neg h1, if_pos h2, twoZeroVec_eq_zero_iff.2 (Or.inr h2)]
      exact zmod2_zero_eq_one_add_zero_add_one
    · rw [if_neg h1, if_neg h2, twoZeroVec_of_ne h1 h2]
      exact zmod2_one_eq_one_add_zero_add_zero

section Orient

variable (y : Fin 5 → Fin 5 → ZMod 2)

/-- **Step.** On `D` the edge `τ'` gives to `c` is the edge `τ` gives to its other end. -/
theorem zeroTransversal_step (hW : ∀ k, ∃ a b, a ≠ b ∧ y k = twoZeroVec a b)
    {τ τ' : Equiv.Perm (Fin 5)} (hτ : ∀ c, y (τ c) c = 0) (hτ' : ∀ c, y (τ' c) c = 0)
    {c : Fin 5} (hc : τ c ≠ τ' c) :
    ∃ o, o ≠ c ∧ y (τ' c) = twoZeroVec c o ∧ τ o = τ' c := by
  obtain ⟨a, b, hab, hy⟩ := hW (τ' c)
  have h0 := hτ' c
  rw [hy] at h0
  obtain ⟨o, hoc, he⟩ := twoZeroVec_eq_of_apply_eq_zero hab h0
  refine ⟨o, hoc, hy.trans he, ?_⟩
  obtain ⟨c', h1⟩ : ∃ c', τ c' = τ' c := ⟨τ.symm (τ' c), Equiv.apply_symm_apply _ _⟩
  have h2 := hτ c'
  rw [h1, hy, he, twoZeroVec_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · rw [h2] at h1
    exact absurd h1 hc
  · rw [← h2]
    exact h1

/-- **The map `φ = τ⁻¹ ∘ τ'` on `D`.** -/
theorem zeroTransversal_derangement (hW : ∀ k, ∃ a b, a ≠ b ∧ y k = twoZeroVec a b)
    {τ τ' : Equiv.Perm (Fin 5)} (hτ : ∀ c, y (τ c) c = 0) (hτ' : ∀ c, y (τ' c) c = 0)
    {c : Fin 5} (hc : τ c ≠ τ' c) :
    τ (τ.symm (τ' c)) ≠ τ' (τ.symm (τ' c)) ∧ τ.symm (τ' c) ≠ c ∧
      y (τ' c) = twoZeroVec c (τ.symm (τ' c)) := by
  obtain ⟨o, hoc, hy, ho⟩ := zeroTransversal_step y hW hτ hτ' hc
  have hoe : τ.symm (τ' c) = o := by rw [← ho, Equiv.symm_apply_apply]
  rw [hoe]
  refine ⟨?_, hoc, hy⟩
  rw [ho]
  exact fun h => hoc (τ'.injective h).symm

/-- **Sum over `D`.** -/
theorem zeroTransversal_sum_diff (hW : ∀ k, ∃ a b, a ≠ b ∧ y k = twoZeroVec a b)
    {τ τ' : Equiv.Perm (Fin 5)} (hτ : ∀ c, y (τ c) c = 0) (hτ' : ∀ c, y (τ' c) c = 0) :
    ∑ c ∈ univ.filter (fun c => τ c ≠ τ' c), y (τ' c) =
      fun _ => ((univ.filter fun c => τ c ≠ τ' c).card : ZMod 2) := by
  set D := univ.filter fun c => τ c ≠ τ' c with hD
  have hinj : Function.Injective fun c => τ.symm (τ' c) :=
    fun a b h => τ'.injective (τ.symm.injective h)
  have himg : D.image (fun c => τ.symm (τ' c)) = D := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) (card_image_of_injective D hinj).ge
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    exact mem_filter.2 ⟨mem_univ _, (zeroTransversal_derangement y hW hτ hτ' (mem_filter.1 hc).2).1⟩
  funext t
  rw [Finset.sum_apply]
  have hsum : ∑ c ∈ D, y (τ' c) t = ∑ c ∈ D, (1 + (if t = c then (1 : ZMod 2) else 0) +
      (if t = τ.symm (τ' c) then 1 else 0)) := by
    refine sum_congr rfl fun c hc => ?_
    have hk := zeroTransversal_derangement y hW hτ hτ' (mem_filter.1 hc).2
    rw [hk.2.2, twoZeroVec_apply hk.2.1.symm]
  have h3 : ∑ c ∈ D, (if t = τ.symm (τ' c) then (1 : ZMod 2) else 0) =
      ∑ c ∈ D, (if t = c then 1 else 0) := by
    conv_rhs => rw [← himg]
    rw [sum_image hinj.injOn]
  rw [hsum, sum_add_distrib, sum_add_distrib, h3, sum_const, nsmul_eq_mul, mul_one, add_assoc,
    CharTwo.add_self_eq_zero, add_zero]

/-- **Odd difference.** -/
theorem zeroTransversal_eq_or_odd_diff (hy : LinearIndependent (ZMod 2) y)
    (hW : ∀ k, ∃ a b, a ≠ b ∧ y k = twoZeroVec a b)
    {τ τ' : Equiv.Perm (Fin 5)} (hτ : ∀ c, y (τ c) c = 0) (hτ' : ∀ c, y (τ' c) c = 0) :
    (∀ c, τ c = τ' c) ∨ Odd (univ.filter fun c => τ c ≠ τ' c).card := by
  set D := univ.filter fun c => τ c ≠ τ' c with hD
  by_cases hodd : Odd D.card
  · exact Or.inr hodd
  left
  obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.1 hodd
  have hs := zeroTransversal_sum_diff y hW hτ hτ'
  have hz : ∑ k ∈ D.image τ', y k = 0 := by
    rw [sum_image τ'.injective.injOn, hs, hr]
    funext t
    simp only [Pi.zero_apply, Nat.cast_add]
    exact CharTwo.add_self_eq_zero _
  intro c
  by_contra hc
  have hcD : c ∈ D := mem_filter.2 ⟨mem_univ _, hc⟩
  have h1 := linearIndependent_iff'.1 hy (D.image τ') (fun _ => 1) (by simpa using hz)
    (τ' c) (mem_image_of_mem _ hcD)
  exact one_ne_zero h1

/-- **Subset sums of an independent family over `𝔽₂` are injective.** -/
theorem eq_of_sum_eq_of_linearIndependent (hy : LinearIndependent (ZMod 2) y) {S T : Finset (Fin 5)}
    (h : ∑ k ∈ S, y k = ∑ k ∈ T, y k) : S = T := by
  have key := Fintype.linearIndependent_iff.1 hy
    (fun k => (if k ∈ S then 1 else 0) + (if k ∈ T then 1 else 0)) (by
      simp only [add_smul, ite_smul, one_smul, zero_smul, sum_add_distrib, sum_ite_mem,
        univ_inter]
      rw [h]
      exact CharTwo.add_self_eq_zero _)
  ext k
  have hk := key k
  by_cases hs : k ∈ S <;> by_cases ht : k ∈ T
  · exact iff_of_true hs ht
  · rw [if_pos hs, if_neg ht] at hk
    exact absurd hk (by decide)
  · rw [if_neg hs, if_pos ht] at hk
    exact absurd hk (by decide)
  · exact iff_of_false hs ht

/-- **At most two orientations.** An independent weight-three row has at most two zero
transversals. -/
theorem zeroTransversal_at_most_two (hy : LinearIndependent (ZMod 2) y)
    (hW : ∀ k, ∃ a b, a ≠ b ∧ y k = twoZeroVec a b)
    {τ τ' τ'' : Equiv.Perm (Fin 5)} (hτ : ∀ c, y (τ c) c = 0) (hτ' : ∀ c, y (τ' c) c = 0)
    (hτ'' : ∀ c, y (τ'' c) c = 0) : τ = τ' ∨ τ = τ'' ∨ τ' = τ'' := by
  by_cases h1 : τ = τ'
  · exact Or.inl h1
  by_cases h2 : τ = τ''
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  have hJ : ∀ τ₂ : Equiv.Perm (Fin 5), (∀ c, y (τ₂ c) c = 0) → τ ≠ τ₂ →
      ∑ k ∈ (univ.filter fun c => τ c ≠ τ₂ c).image τ, y k = fun _ => 1 := by
    intro τ₂ hτ₂ hne
    have hf : (univ.filter fun c => τ₂ c ≠ τ c) = univ.filter fun c => τ c ≠ τ₂ c :=
      filter_congr fun c _ => ne_comm
    have hs := zeroTransversal_sum_diff y hW hτ₂ hτ
    rw [hf] at hs
    rw [sum_image τ.injective.injOn, hs]
    rcases zeroTransversal_eq_or_odd_diff y hy hW hτ hτ₂ with he | ho
    · exact absurd (Equiv.ext he) hne
    · obtain ⟨r, hr⟩ := ho
      funext t
      rw [hr]
      push_cast
      rw [zmod2_two_eq_zero, zero_mul, zero_add]
  have hD : (univ.filter fun c => τ c ≠ τ' c) = univ.filter fun c => τ c ≠ τ'' c :=
    Finset.image_injective τ.injective
      (eq_of_sum_eq_of_linearIndependent y hy ((hJ τ' hτ' h1).trans (hJ τ'' hτ'' h2).symm))
  have hU : ∀ c, ∀ d, τ d ≠ τ' d → d ≠ c → y (τ d) c = 0 → τ d = τ' c := by
    intro c d hd hdc hz
    obtain ⟨e, he⟩ : ∃ e, τ' e = τ d := ⟨τ'.symm (τ d), Equiv.apply_symm_apply _ _⟩
    have hed : e ≠ d := by
      rintro rfl
      exact hd he.symm
    have heD : τ e ≠ τ' e := by
      rw [he]
      exact fun h => hed (τ.injective h)
    obtain ⟨o, -, hyo, ho⟩ := zeroTransversal_step y hW hτ hτ' heD
    have hod : o = d := τ.injective (ho.trans he)
    rw [he, hod] at hyo
    rw [hyo, twoZeroVec_eq_zero_iff] at hz
    rcases hz with hz | hz
    · rw [hz, he]
    · exact absurd hz.symm hdc
  refine Equiv.ext fun c => ?_
  by_cases hc : τ c ≠ τ' c
  · have hc2 : τ c ≠ τ'' c := by
      have hm : c ∈ univ.filter fun c => τ c ≠ τ' c := mem_filter.2 ⟨mem_univ _, hc⟩
      rw [hD] at hm
      exact (mem_filter.1 hm).2
    have hp := zeroTransversal_derangement y hW hτ hτ'' hc2
    have hdD : τ (τ.symm (τ'' c)) ≠ τ' (τ.symm (τ'' c)) := by
      have hm : τ.symm (τ'' c) ∈ univ.filter fun c => τ c ≠ τ'' c :=
        mem_filter.2 ⟨mem_univ _, hp.1⟩
      rw [← hD] at hm
      exact (mem_filter.1 hm).2
    have h3 := hU c (τ.symm (τ'' c)) hdD hp.2.1
      (by rw [Equiv.apply_symm_apply]; exact hτ'' c)
    rw [Equiv.apply_symm_apply] at h3
    exact h3.symm
  · have hc1 : τ c = τ' c := not_not.1 hc
    have hc2 : τ c = τ'' c := by
      by_contra h
      have hm : c ∈ univ.filter fun c => τ c ≠ τ'' c := mem_filter.2 ⟨mem_univ _, h⟩
      rw [← hD] at hm
      exact (mem_filter.1 hm).2 hc1
    rw [← hc1, hc2]

end Orient

end RotaBinary
