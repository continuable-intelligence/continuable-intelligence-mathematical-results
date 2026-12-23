import Mathlib
import RotaBinary.ColumnRado

/-!
# The X-column at an admissible flat: what a Rado failure forces

An X-column holds a fixed entry `h ≠ 0` of
the pivot row and one candidate of each other row; the candidates of a row `v` are its vectors in
the kernel of the column form, `v '' s` for a set `s` of indices. By `columnRado`
(ColumnRado.lean) the column exists iff seven rank conditions hold modulo the line of `h`.

* **`finrank_span_mkQ_add_one`** (any field): `finrank (span (mkQ '' S)) + 1 =
  finrank (span S ⊔ K ∙ h)` for `h ≠ 0`; so a Rado condition fails at `m` iff a subspace
  `W ∋ h` of dimension at most `m` holds all candidates (`rado_cond_iff_sup`).
* `finrank_span_image_finset`, `finrank_sup_span_singleton`: an independent row spans
  `card s` dimensions on `s`; adding `h` off a subspace adds one dimension.
* **`card_le_of_rado_fail`** (any field): if the condition fails at `m` on a union containing
  the candidates `v '' s` of an independent row, then `card s ≤ m`, and `card s + 1 ≤ m` when
  `h` is off `span (v '' s)`.
* **`eq_of_rado_fail_one`** (over `𝔽₂`): a row with at least one candidate (admissibility) that
  fails the condition at `m = 1` has exactly one candidate, and it is `h` itself (a vector
  common to the row and the pivot row). Over `𝔽₄` only `h ∈ 𝔽₄ˣ • v k` would follow.
* **`card_zero_three`** (over `𝔽₂`): for two forms `α, β` and any family `v`, the zero counts
  of `α`, `β`, `α + β` add up to `card ι + 2 · #{α = 0 ∧ β = 0}`; per vector
  `[x = 0] + [y = 0] + [x + y = 0] = 1 + 2 [x = 0 ∧ y = 0]` in `ZMod 2`, false over `𝔽₄`
  (`x = 1`, `y = ω`). So a row of a basis of `𝔽₂⁵` has at least five candidates over the
  three columns through a codimension-two flat.

The rank identity is field-uniform (a tool); `eq_of_rado_fail_one` and `card_zero_three` tell
`𝔽₂` from `𝔽₄`.

## decide sites

Two, both on fixed objects of constant size, independent of every parameter:
`zero_count_two`, the identity `[x = 0] + [y = 0] + [x + y = 0] = 1 + 2 [x = 0 ∧ y = 0]` for
all `x y : ZMod 2`, closed by `decide` on the four-element object `ZMod 2 × ZMod 2`; and in
`eq_of_rado_fail_one` the fact `∀ x : ZMod 2, x = 0 ∨ x = 1`, closed by `decide` on `ZMod 2`.
-/

set_option autoImplicit false

open Module

namespace RotaBinary

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **Rank modulo a line.** For `h ≠ 0`, the images of `S` modulo `K ∙ h` span one dimension
less than `S` together with `h`. -/
theorem finrank_span_mkQ_add_one [FiniteDimensional K V] {h : V} (hh : h ≠ 0) (S : Set V) :
    finrank K (Submodule.span K ((K ∙ h).mkQ '' S)) + 1 =
      finrank K ↥(Submodule.span K S ⊔ K ∙ h) := by
  let U : Submodule K V := Submodule.span K S ⊔ K ∙ h
  let f : U →ₗ[K] V ⧸ K ∙ h := (K ∙ h).mkQ ∘ₗ U.subtype
  have hrange : LinearMap.range f = Submodule.span K ((K ∙ h).mkQ '' S) := by
    rw [LinearMap.range_comp, Submodule.range_subtype, Submodule.span_image,
      Submodule.map_sup, Submodule.mkQ_map_self, sup_bot_eq]
  have hker : LinearMap.ker f = (K ∙ h).comap U.subtype := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hle : K ∙ h ≤ U := le_sup_right
  have h1 : finrank K (LinearMap.ker f) = 1 := by
    rw [hker, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq, finrank_span_singleton hh]
  have key := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, h1] at key
  exact key

/-- A Rado condition modulo the line of `h` read in `V`: `m` dimensions modulo `h` are
`m + 1` dimensions with `h`. -/
theorem rado_cond_iff_sup [FiniteDimensional K V] {h : V} (hh : h ≠ 0) (S : Set V) (m : ℕ) :
    m ≤ finrank K (Submodule.span K ((K ∙ h).mkQ '' S)) ↔
      m + 1 ≤ finrank K ↥(Submodule.span K S ⊔ K ∙ h) := by
  rw [← finrank_span_mkQ_add_one hh S]
  omega

/-- An independent family spans `card s` dimensions on a finite set `s` of indices. -/
theorem finrank_span_image_finset {ι : Type*} {v : ι → V} (hv : LinearIndependent K v)
    (s : Finset ι) : finrank K (Submodule.span K (v '' (s : Set ι))) = s.card := by
  have himg : v '' (s : Set ι) = Set.range (fun i : s => v i) := by
    ext x
    simp
  rw [himg]
  have key := finrank_span_eq_card (hv.comp (fun i : s => (i : ι)) Subtype.val_injective)
  rw [Fintype.card_coe] at key
  exact key

/-- Adding a vector off a subspace adds one dimension. -/
theorem finrank_sup_span_singleton [FiniteDimensional K V] (W : Submodule K V) {h : V}
    (hh : h ≠ 0) (hW : h ∉ W) : finrank K ↥(W ⊔ K ∙ h) = finrank K W + 1 := by
  have hd : W ⊓ K ∙ h = ⊥ :=
    disjoint_iff.mp ((Submodule.disjoint_span_singleton' hh).mpr hW)
  have key := Submodule.finrank_sup_add_finrank_inf_eq W (K ∙ h)
  rw [hd, finrank_bot, finrank_span_singleton hh] at key
  omega

/-- **What a Rado failure forces on a row.** If the condition fails at `m` on a union `S` that
contains the candidates `v '' s` of an independent row, the row has at most `m` candidates,
and at most `m - 1` when `h` is off their span. -/
theorem card_le_of_rado_fail [FiniteDimensional K V] {h : V} (hh : h ≠ 0) {ι : Type*}
    {v : ι → V} (hv : LinearIndependent K v) (s : Finset ι) {S : Set V}
    (hsS : v '' (s : Set ι) ⊆ S) {m : ℕ}
    (hfail : finrank K (Submodule.span K ((K ∙ h).mkQ '' S)) < m) :
    s.card ≤ m ∧ (h ∉ Submodule.span K (v '' (s : Set ι)) → s.card + 1 ≤ m) := by
  have hS := finrank_span_mkQ_add_one (K := K) hh S
  have hmono : Submodule.span K (v '' (s : Set ι)) ⊔ K ∙ h ≤ Submodule.span K S ⊔ K ∙ h :=
    sup_le_sup_right (Submodule.span_mono hsS) _
  have h1 := Submodule.finrank_mono hmono
  have h2 := Submodule.finrank_mono
    (le_sup_left : Submodule.span K (v '' (s : Set ι)) ≤ _ ⊔ K ∙ h)
  rw [finrank_span_image_finset hv s] at h2
  refine ⟨by omega, fun hout => ?_⟩
  have h3 := finrank_sup_span_singleton (Submodule.span K (v '' (s : Set ι))) hh hout
  rw [finrank_span_image_finset hv s] at h3
  omega

end Field

section Two

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- **A single failing row (the entry of `𝔽₂`).** A row with at least one candidate whose
candidates fail the Rado condition at `m = 1` has exactly one candidate, equal to `h`. -/
theorem eq_of_rado_fail_one [FiniteDimensional (ZMod 2) V] {h : V} (hh : h ≠ 0) {ι : Type*}
    {v : ι → V} (hv : LinearIndependent (ZMod 2) v) (s : Finset ι) (hne : s.Nonempty)
    (hfail : finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((ZMod 2 ∙ h).mkQ '' (v '' (s : Set ι)))) < 1) :
    ∃ k, s = {k} ∧ v k = h := by
  obtain ⟨hle, hout⟩ := card_le_of_rado_fail hh hv s subset_rfl hfail
  have hpos := hne.card_pos
  have hin : h ∈ Submodule.span (ZMod 2) (v '' (s : Set ι)) := by
    by_contra hc
    have := hout hc
    omega
  obtain ⟨k, rfl⟩ := (Finset.card_eq_one (s := s)).mp (by omega)
  refine ⟨k, rfl, ?_⟩
  rw [Finset.coe_singleton, Set.image_singleton] at hin
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hin
  have hc1 : c = 1 := by
    rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) c with h0 | h0
    · rw [h0, zero_smul] at hc
      exact absurd hc.symm hh
    · exact h0
  rw [hc1, one_smul] at hc
  exact hc

/-- The zero count of three values `x, y, x + y` in `ZMod 2` (decide site: the fixed
four-element object `ZMod 2 × ZMod 2`). -/
theorem zero_count_two (x y : ZMod 2) :
    ((if x = 0 then 1 else 0) + (if y = 0 then 1 else 0) + (if x + y = 0 then 1 else 0) : ℕ) =
      1 + 2 * (if x = 0 ∧ y = 0 then 1 else 0) := by
  revert x y
  decide

/-- **Candidates over the three columns of a flat (the count of `𝔽₂`).** For two forms `α, β`
and any finite family `v`, the zero counts of `α`, `β` and `α + β` add up to
`card ι + 2 · #{k | α (v k) = 0 ∧ β (v k) = 0}`. -/
theorem card_zero_three {ι : Type*} [Fintype ι] (v : ι → V) (α β : Module.Dual (ZMod 2) V) :
    (Finset.univ.filter fun k => α (v k) = 0).card +
        (Finset.univ.filter fun k => β (v k) = 0).card +
        (Finset.univ.filter fun k => (α + β) (v k) = 0).card =
      Fintype.card ι + 2 * (Finset.univ.filter fun k => α (v k) = 0 ∧ β (v k) = 0).card := by
  rw [show Fintype.card ι = ∑ _k : ι, 1 by simp]
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib, LinearMap.add_apply]
  exact Finset.sum_congr rfl fun k _ => zero_count_two _ _

end Two

end RotaBinary
