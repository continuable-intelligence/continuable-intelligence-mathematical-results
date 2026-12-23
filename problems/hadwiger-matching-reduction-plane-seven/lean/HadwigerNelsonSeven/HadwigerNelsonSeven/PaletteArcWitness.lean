import Mathlib
import HadwigerNelsonSeven.PaletteTransport

set_option autoImplicit false

/-!
# The palette relations on an arc do not decide the arc case of palette transport (data level)

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.3, Lemma 5.5.
`palette_transport_tau_false` refutes palettes that are binary for one pair `{i+, i−}` at almost
every direction. Its arc form asks binarity only on an arc `J` of directions at `x` and on
`τ(J)` at `y`, keeping (5.7) and the two transport relations at every direction. Here that arc
form is shown to be satisfiable for every `0 < d ≤ 1/40`, with singleton palettes (so the
five-label bound is trivial): a contradiction on an arc needs an input at the level of the
colouring, beyond these relations between palettes as data.

The witness, with `J = (0, 3π/10)` (shorter than `κ = π/3`) and `i+ = 0`, `i− = 1`:

- `arcPx s = {0}` on `J` and the alternating palette of `2`, `3` elsewhere.
- `arcPy d t = {1}` where `α− d t ∈ J` and the alternating palette of `4`, `5` elsewhere.

The labels at `x` lie in `{0, 2, 3}` and those at `y` in `{1, 4, 5}`, so both transport
relations hold at every direction; (5.7) at `y` uses the slope bound `alphaMinus_sub_ge` (two
directions `κ` apart have `α−` values at least `3π/10` apart, so not both in `J`).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Real

/-- The palette at `x` of the arc witness. -/
noncomputable def arcPx (s : ℝ) : Finset (Fin 6) :=
  if s ∈ Set.Ioo 0 (3 * π / 10) then {0} else altPalette 2 3 s

/-- The palette at `y` of the arc witness. -/
noncomputable def arcPy (d t : ℝ) : Finset (Fin 6) :=
  if alphaMinus d t ∈ Set.Ioo 0 (3 * π / 10) then {1} else altPalette 4 5 t

theorem altPalette_eq (ip im : Fin 6) (s : ℝ) :
    altPalette ip im s = {ip} ∨ altPalette ip im s = {im} := by
  unfold altPalette
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem arcPx_subset (s : ℝ) : arcPx s ⊆ {0, 2, 3} := by
  unfold arcPx
  split_ifs
  · simp
  · rcases altPalette_eq 2 3 s with h | h <;> rw [h] <;> simp

theorem arcPy_subset (d t : ℝ) : arcPy d t ⊆ {1, 4, 5} := by
  unfold arcPy
  split_ifs
  · simp
  · rcases altPalette_eq 4 5 t with h | h <;> rw [h] <;> simp

theorem arcPx_card (s : ℝ) : (arcPx s).card = 1 := by
  unfold arcPx
  split_ifs
  · exact Finset.card_singleton _
  · rcases altPalette_eq 2 3 s with h | h <;> rw [h] <;> exact Finset.card_singleton _

theorem arcPy_card (d t : ℝ) : (arcPy d t).card = 1 := by
  unfold arcPy
  split_ifs
  · exact Finset.card_singleton _
  · rcases altPalette_eq 4 5 t with h | h <;> rw [h] <;> exact Finset.card_singleton _

/-- The two palettes never share a label (labels `{0, 2, 3}` against `{1, 4, 5}`; `decide` on
this one fixed pair of finsets of `Fin 6`). -/
theorem arcPx_disjoint_arcPy (d s t : ℝ) : Disjoint (arcPx s) (arcPy d t) := by
  have h0 : Disjoint ({0, 2, 3} : Finset (Fin 6)) {1, 4, 5} := by decide
  exact Finset.disjoint_of_subset_left (arcPx_subset s)
    (Finset.disjoint_of_subset_right (arcPy_subset d t) h0)

theorem zero_not_mem_altPalette (s : ℝ) : (0 : Fin 6) ∉ altPalette 2 3 s := by
  rcases altPalette_eq 2 3 s with h | h <;> rw [h] <;> simp

theorem one_not_mem_altPalette (t : ℝ) : (1 : Fin 6) ∉ altPalette 4 5 t := by
  rcases altPalette_eq 4 5 t with h | h <;> rw [h] <;> simp

theorem mem_arcPx_zero (s : ℝ) : 0 ∈ arcPx s ↔ s ∈ Set.Ioo 0 (3 * π / 10) := by
  unfold arcPx
  split_ifs with h
  · simp [h]
  · exact iff_of_false (zero_not_mem_altPalette s) h

/-- Two directions `κ = π/3` apart are not both in `J = (0, 3π/10)`. -/
theorem not_mem_arc_and_shift {s : ℝ} (h1 : s ∈ Set.Ioo 0 (3 * π / 10))
    (h2 : s + π / 3 ∈ Set.Ioo 0 (3 * π / 10)) : False := by
  have := pi_pos
  linarith [h1.1, h2.2]

/-- (5.7) at `x` for the arc witness, at every direction. -/
theorem arcPx_disjoint_shift (s : ℝ) : Disjoint (arcPx s) (arcPx (s + π / 3)) := by
  unfold arcPx
  split_ifs with h1 h2 h2
  · exact (not_mem_arc_and_shift h1 h2).elim
  · exact Finset.disjoint_singleton_left.mpr (zero_not_mem_altPalette _)
  · exact Finset.disjoint_singleton_right.mpr (zero_not_mem_altPalette _)
  · exact altPalette_disjoint_shift (by simp) s

/-- (5.7) at `y` for the arc witness, at every direction: the slope bound of `α−`. -/
theorem arcPy_disjoint_shift {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (t : ℝ) :
    Disjoint (arcPy d t) (arcPy d (t + π / 3)) := by
  unfold arcPy
  split_ifs with h1 h2 h2
  · have hs := alphaMinus_sub_ge hd0 hd (by linarith [pi_pos] : t ≤ t + π / 3)
    linarith [h1.1, h2.2]
  · exact Finset.disjoint_singleton_left.mpr (one_not_mem_altPalette _)
  · exact Finset.disjoint_singleton_right.mpr (one_not_mem_altPalette _)
  · exact altPalette_disjoint_shift (by simp) t

/-- Binarity of `arcPy` on `τ(J)`: the condition `α− d t ∈ J` holds at `t = τ s`, `s ∈ J`. -/
theorem arcPy_binary_on_tau {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) {s : ℝ}
    (hs : s ∈ Set.Ioo 0 (3 * π / 10)) :
    (arcPy d (transportTau d s) ∩ {0, 1}).Nonempty := by
  have hc : alphaMinus d (transportTau d s) ∈ Set.Ioo 0 (3 * π / 10) := by
    rw [alphaMinus_transportTau hd0 hd]
    exact hs
  unfold arcPy
  rw [if_pos hc]
  exact ⟨1, by simp⟩

/-- **The arc form of palette transport at the data level is satisfiable.** For every `0 < d ≤ 1/40`
there are singleton palettes `Px`, `Py` and an arc `J` of positive measure with `{s | 0 ∈ Px s}`
measurable, `Px` binary for `{0, 1}` on `J`, `Py` binary where `α− d t ∈ J` (which contains `τ(J)`),
(5.7) at both centres and both transport relations of Lemma 5.2 (3) along `τ = transportTau d` and
`H = transportH d`. -/
theorem palette_transport_arc_data_satisfiable :
    ∀ d : ℝ, 0 < d → d ≤ 1 / 40 →
      ∃ (Px Py : ℝ → Finset (Fin 6)) (J : Set ℝ), MeasurableSet J ∧ 0 < volume J ∧
        (∀ s, (Px s).card = 1 ∧ (Py s).card = 1) ∧ MeasurableSet {s | 0 ∈ Px s} ∧
        (∀ᵐ s, s ∈ J → (Px s ∩ {0, 1}).Nonempty) ∧
        (∀ᵐ t, alphaMinus d t ∈ J → (Py t ∩ {0, 1}).Nonempty) ∧
        (∀ᵐ s, Disjoint (Px s) (Px (s + π / 3))) ∧
        (∀ᵐ t, Disjoint (Py t) (Py (t + π / 3))) ∧
        (∀ᵐ s, Disjoint (Px s) (Py (transportTau d s))) ∧
        (∀ᵐ s, Disjoint (Px (transportH d s)) (Py (transportTau d s))) := by
  intro d hd0 hd
  refine ⟨arcPx, arcPy d, Set.Ioo 0 (3 * π / 10), measurableSet_Ioo, ?_,
    fun s => ⟨arcPx_card s, arcPy_card d s⟩, ?_, ?_, ?_,
    Filter.Eventually.of_forall arcPx_disjoint_shift,
    Filter.Eventually.of_forall (arcPy_disjoint_shift hd0.le hd),
    Filter.Eventually.of_forall fun s => arcPx_disjoint_arcPy d s _,
    Filter.Eventually.of_forall fun s => arcPx_disjoint_arcPy d _ _⟩
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith [pi_pos])
  · have hset : {s | 0 ∈ arcPx s} = Set.Ioo 0 (3 * π / 10) := Set.ext mem_arcPx_zero
    rw [hset]
    exact measurableSet_Ioo
  · refine Filter.Eventually.of_forall fun s hs => ?_
    unfold arcPx
    rw [if_pos hs]
    exact ⟨0, by simp⟩
  · refine Filter.Eventually.of_forall fun t ht => ?_
    unfold arcPy
    rw [if_pos ht]
    exact ⟨1, by simp⟩

end HadwigerNelsonSeven
