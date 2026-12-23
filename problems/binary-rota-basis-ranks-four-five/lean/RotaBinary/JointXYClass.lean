import RotaBinary.DerYCriterion
import RotaBinary.PivotN

/-!
# The class criterion of a Y-column

A Y-column is read
through the classes of its entries in `V ⧸ P`.

* `jointXY_not_le_iff_sup` (J1, any field): a subspace `S` of codimension one misses `P` iff
  `S ⊔ P = ⊤`.
* **`jointXY_not_le_iff_span`** (J1): for `S = span X` of codimension one, `¬ P ≤ S` iff the
  classes `mkQ '' X` span `V ⧸ P`.
* **`jointXY_span_eq_top_iff`** (J2, over `𝔽₂`): in a space of dimension two a set spans iff it
  holds two distinct nonzero vectors. Over `𝔽₄` this is false (`x` and `ω x`): the law tells
  `𝔽₂` from `𝔽₄`.
* **`jointXY_nu_ne_zero_iff`** (J3): at `N = 5`, for an independent column `c` and a flat `P` of
  dimension three, the restricted normal `ν_c` is nonzero iff the column holds two entries of
  distinct nonzero classes.
* **`jointXY_card_le_two`**, **`jointXY_good_ycols`** (J3, the Y-side bound): a column with
  `ν_c ≠ 0` holds at most two entries of `P`; in a good placement (`derY_free_iff`) every
  Y-column `2, 3, 4` does. With the pivot row placing one vector of `P` in each Y-column, at most
  one Y-entry of the other rows per Y-column lies in `P`.

## decide sites

None. `fin_cases` only on an index of `Fin 2` (a family of constant size); the two scalars of a pair
relation are split by `zmod_two_zero_or_one` (PivotN.lean).
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

section General

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- (J1) A subspace of codimension one does not contain `P` iff together with `P` it spans. -/
theorem jointXY_not_le_iff_sup {S P : Submodule K V} (hS : finrank K S + 1 = finrank K V) :
    ¬ P ≤ S ↔ S ⊔ P = ⊤ := by
  constructor
  · intro h
    have hlt : S < S ⊔ P :=
      lt_of_le_of_ne le_sup_left fun e => h (le_sup_right.trans e.symm.le)
    have h1 := Submodule.finrank_lt_finrank_of_lt hlt
    have h2 := Submodule.finrank_le (S ⊔ P)
    apply Submodule.eq_top_of_finrank_eq
    omega
  · intro h hle
    rw [sup_eq_left.2 hle] at h
    have h1 := finrank_top K V
    rw [← h] at h1
    omega

/-- (J1) For `S = span X` of codimension one, `S` misses `P` iff the classes of `X` span
`V ⧸ P`. -/
theorem jointXY_not_le_iff_span {P : Submodule K V} (X : Set V)
    (hS : finrank K (span K X) + 1 = finrank K V) :
    ¬ P ≤ span K X ↔ span K (P.mkQ '' X) = ⊤ := by
  rw [jointXY_not_le_iff_sup hS, ← Submodule.map_span, Submodule.map_mkQ_eq_top, sup_comm]

end General

section Two

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]

omit [FiniteDimensional (ZMod 2) W] in
/-- Two distinct nonzero vectors over `𝔽₂` are independent. -/
theorem jointXY_pair_indep {u v : W} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    LinearIndependent (ZMod 2) ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  rcases zmod_two_zero_or_one s with rfl | rfl <;> rcases zmod_two_zero_or_one t with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · rw [zero_smul, one_smul, zero_add] at hst
    exact absurd hst hv
  · rw [zero_smul, one_smul, add_zero] at hst
    exact absurd hst hu
  · rw [one_smul, one_smul] at hst
    have h2 : u = -v := eq_neg_of_add_eq_zero_left hst
    rw [ZModModule.neg_eq_self] at h2
    exact absurd h2 huv

/-- (J2) In a space of dimension two over `𝔽₂`, a set spans iff it holds two distinct nonzero
vectors. -/
theorem jointXY_span_eq_top_iff (hW : finrank (ZMod 2) W = 2) (T : Set W) :
    span (ZMod 2) T = ⊤ ↔ ∃ u ∈ T, ∃ v ∈ T, u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    by_cases h0 : ∃ u ∈ T, u ≠ 0
    · obtain ⟨u, hu, hu0⟩ := h0
      have hle : span (ZMod 2) T ≤ (ZMod 2) ∙ u := span_le.2 fun t ht => by
        by_cases ht0 : t = 0
        · rw [ht0]
          exact zero_mem _
        · rw [hne u hu t ht hu0 ht0]
          exact mem_span_singleton_self t
      rw [h] at hle
      have h1 := Submodule.finrank_mono hle
      rw [finrank_top, hW, finrank_span_singleton hu0] at h1
      omega
    · push Not at h0
      have hle : span (ZMod 2) T ≤ ⊥ := span_le.2 fun t ht => by
        rw [h0 t ht]
        exact zero_mem _
      rw [h] at hle
      have h1 := Submodule.finrank_mono hle
      rw [finrank_top, hW, finrank_bot] at h1
      omega
  · rintro ⟨u, hu, v, hv, hu0, hv0, huv⟩
    have hli := jointXY_pair_indep hu0 hv0 huv
    have hle : span (ZMod 2) (Set.range ![u, v]) ≤ span (ZMod 2) T :=
      span_mono (Set.range_subset_iff.2 fun i => by fin_cases i <;> simpa)
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card hli, Fintype.card_fin] at h1
    have h2 := Submodule.finrank_le (span (ZMod 2) T)
    apply Submodule.eq_top_of_finrank_eq
    omega

end Two

/-- (J3) At `N = 5`: for an independent column `c` and a flat `P` of dimension three, the
restricted normal is nonzero iff the column holds two entries of distinct nonzero classes. -/
theorem jointXY_nu_ne_zero_iff (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (σ : Fin 4 → Equiv.Perm (Fin 5))
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hdim : finrank (ZMod 2) P = 3) (c : Fin 5)
    (hind : LinearIndependent (ZMod 2) fun i => A i (σ i c)) :
    derYNu P (columnNormal A σ c) ≠ 0 ↔
      ∃ i j, P.mkQ (A i (σ i c)) ≠ 0 ∧ P.mkQ (A j (σ j c)) ≠ 0 ∧
        P.mkQ (A i (σ i c)) ≠ P.mkQ (A j (σ j c)) := by
  have hS : finrank (ZMod 2) (span (ZMod 2) (Set.range fun i => A i (σ i c))) + 1 =
      finrank (ZMod 2) (Fin 5 → ZMod 2) := by
    rw [finrank_span_eq_card hind, Fintype.card_fin, Module.finrank_fin_fun]
  have hQ : finrank (ZMod 2) ((Fin 5 → ZMod 2) ⧸ P) = 2 := by
    have h := Submodule.finrank_quotient_add_finrank P
    rw [hdim, Module.finrank_fin_fun] at h
    omega
  rw [show columnNormal A σ c = normal fun i => A i (σ i c) from rfl,
    derYNu_ne_zero_iff hind P, jointXY_not_le_iff_span _ hS, jointXY_span_eq_top_iff hQ]
  constructor
  · rintro ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, ⟨_, ⟨j, rfl⟩, rfl⟩, hu, hv, huv⟩
    exact ⟨i, j, hu, hv, huv⟩
  · rintro ⟨i, j, hu, hv, huv⟩
    exact ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, ⟨_, ⟨j, rfl⟩, rfl⟩, hu, hv, huv⟩

open Classical in
/-- (J3, the Y-side bound) A column with a nonzero restricted normal holds at most two entries of
`P`. -/
theorem jointXY_card_le_two (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (σ : Fin 4 → Equiv.Perm (Fin 5))
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2)) (hdim : finrank (ZMod 2) P = 3) (c : Fin 5)
    (hind : LinearIndependent (ZMod 2) fun i => A i (σ i c))
    (hν : derYNu P (columnNormal A σ c) ≠ 0) :
    (Finset.univ.filter fun i => A i (σ i c) ∈ P).card ≤ 2 := by
  obtain ⟨i, j, hi, hj, hij⟩ := (jointXY_nu_ne_zero_iff A σ P hdim c hind).1 hν
  have hi' : A i (σ i c) ∉ P := fun h => hi ((Submodule.Quotient.mk_eq_zero P).2 h)
  have hj' : A j (σ j c) ∉ P := fun h => hj ((Submodule.Quotient.mk_eq_zero P).2 h)
  have hji : j ≠ i := fun e => hij (by rw [e])
  have hsub : (Finset.univ.filter fun k => A k (σ k c) ∈ P) ⊆ (Finset.univ.erase i).erase j := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_erase, Finset.mem_erase]
    refine ⟨fun e => ?_, fun e => ?_, Finset.mem_univ k⟩
    · subst e
      exact hj' hk.2
    · subst e
      exact hi' hk.2
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i)]
  simp

open Classical in
/-- (J3) In a good placement at a flat `P = S₀ ⊓ S₁` of dimension three, every Y-column `2, 3, 4`
holds two entries of distinct nonzero classes and at most two entries of `P`. -/
theorem jointXY_good_ycols (A : Fin 4 → Fin 5 → Fin 5 → ZMod 2) (σ : Fin 4 → Equiv.Perm (Fin 5))
    (P : Submodule (ZMod 2) (Fin 5 → ZMod 2))
    (hind : ∀ c, LinearIndependent (ZMod 2) fun i => A i (σ i c))
    (hP : span (ZMod 2) (Set.range fun i => A i (σ i 0)) ⊓
      span (ZMod 2) (Set.range fun i => A i (σ i 1)) = P)
    (hdim : finrank (ZMod 2) P = 3) (hgood : LinearIndependent (ZMod 2) (columnNormal A σ))
    (c : Fin 5) (hc : c = 2 ∨ c = 3 ∨ c = 4) :
    (∃ i j, P.mkQ (A i (σ i c)) ≠ 0 ∧ P.mkQ (A j (σ j c)) ≠ 0 ∧
        P.mkQ (A i (σ i c)) ≠ P.mkQ (A j (σ j c))) ∧
      (Finset.univ.filter fun i => A i (σ i c) ∈ P).card ≤ 2 := by
  obtain ⟨h2, h3, h4, -⟩ := (derY_free_iff A σ P hind hP hdim).1 hgood
  have hν : derYNu P (columnNormal A σ c) ≠ 0 := by
    rcases hc with rfl | rfl | rfl
    · exact h2
    · exact h3
    · exact h4
  exact ⟨(jointXY_nu_ne_zero_iff A σ P hdim c (hind c)).1 hν,
    jointXY_card_le_two A σ P hdim c (hind c) hν⟩

end RotaBinary
