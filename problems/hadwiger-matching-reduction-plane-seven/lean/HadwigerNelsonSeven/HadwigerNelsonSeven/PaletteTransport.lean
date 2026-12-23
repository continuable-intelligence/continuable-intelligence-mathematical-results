import Mathlib
import HadwigerNelsonSeven.TransportMaps

set_option autoImplicit false

/-!
# Palette transport at the data level

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.3:

> Call a center `x` binary for `{i+, i−}` if `Px(e) ∩ {i+, i−} ≠ ∅` for almost every `e ∈ S`. The
> exclusion (5.7) makes this intersection a singleton almost everywhere. [...] it satisfies
> `sx(t + κ) = −sx(t)` for almost every `t`. (5.8) [...] It follows that
> `Py(e^{it}) ∩ Px(e^{iα±(t)}) = ∅` for almost every `t`. Both binary selections belong to the
> same fixed pair of labels. Consequently, `sx(α+(t)) = sx(α−(t)) = −sy(t)` for almost every `t`.
> [...] `sx` is invariant almost everywhere under `H`. [...] `sx(Fj(t)) = sx(t)` almost everywhere.

Here the palettes are data, as in `PaletteCTE`: `Px Py : ℝ → Finset (Fin 6)` on the real line
of angles (Lebesgue measure), with `x = 0`, `y = d`. The parameter is the direction `s` at `x`
(the parametrisation of `TransportMaps`): `H s = transportF d s + 2κ` is the second direction at
`x` and `τ s` the direction at `y` with `y + e^{iτ s} = x + e^{is} + e^{iH s}`
(`transport_identity`). The two relations of Lemma 5.2 (3) are then `Px s ∩ Py (τ s) = ∅` and
`Px (H s) ∩ Py (τ s) = ∅` almost everywhere, and the source's identity `H ∘ α− = α+` is not used:
the source's parameter `t` at `y` is replaced by `s = α−(t)`, and the relation for `α+(t)`
becomes the one for `H s`.
Of `τ` only one property is used: preimages of null sets are null (`NullPreimage τ`).

- `NullPreimage`, `ae_comp_of_nullPreimage`, `nullPreimage_of_le_mul_abs` (an antilipschitz map:
  Hausdorff measure `μH[1] = volume`), `nullPreimage_add_const`, `nullPreimage_transportH`.
- `antiperiodic_of_binary`: binary and (5.7) at `x` give (5.8) for `A = {s | i+ ∈ Px s}`.
- `transportH_invariant_of_binary`: binary at `x` and `y` with the two relations give
  `H s ∈ A ↔ s ∈ A` almost everywhere.
- `shift_int_mul`: (5.8) gives `v + nκ ∈ A ↔ (v ∈ A ↔ Even n)` a.e. for every integer `n`.
- `sixMap_invariant_of_transportH`: then `sixMap d j t ∈ A ↔ t ∈ A` a.e. for every `j`.
- `palette_transport_false`: for `0 < d ≤ 1/40` these data are contradictory, by
  `not_exists_sixMap_invariant_antiperiodic` (Lemma 5.5 with palettes as data).
-/

namespace HadwigerNelsonSeven

open MeasureTheory Real

/-- Preimages of Lebesgue-null sets are null. -/
def NullPreimage (f : ℝ → ℝ) : Prop :=
  ∀ N : Set ℝ, volume N = 0 → volume (f ⁻¹' N) = 0

theorem ae_comp_of_nullPreimage {f : ℝ → ℝ} (hf : NullPreimage f) {p : ℝ → Prop}
    (h : ∀ᵐ y, p y) : ∀ᵐ x, p (f x) := by
  rw [ae_iff] at h ⊢
  exact hf _ h

theorem nullPreimage_comp {f g : ℝ → ℝ} (hf : NullPreimage f) (hg : NullPreimage g) :
    NullPreimage (f ∘ g) := fun N hN => hg _ (hf N hN)

theorem nullPreimage_id : NullPreimage id := fun _ hN => hN

theorem nullPreimage_add_const (c : ℝ) : NullPreimage (fun t => t + c) := fun N hN => by
  rw [measure_preimage_add_right]
  exact hN

/-- A map with `c |x − y| ≤ |f x − f y|`, `c > 0`, pulls null sets back to null sets. -/
theorem nullPreimage_of_le_mul_abs {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x y, c * |x - y| ≤ |f x - f y|) : NullPreimage f := by
  intro N hN
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) f := by
    refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hc.le)]
    have := hf x y
    rw [le_inv_mul_iff₀ hc]
    exact this
  have h := hanti.hausdorffMeasure_preimage_le zero_le_one N
  rw [hausdorffMeasure_real, ENNReal.rpow_one, hN, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

/-- The second direction `H s = F s + 2κ` at `x`. -/
noncomputable def transportH (d s : ℝ) : ℝ := transportF d s + 2 * (π / 3)

/-- In reduced form, consumed: `H` pulls null sets back to null sets. -/
theorem nullPreimage_transportH {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    NullPreimage (transportH d) := by
  refine nullPreimage_of_le_mul_abs (c := 9 / 10) (by norm_num) fun x y => ?_
  unfold transportH
  rcases le_total x y with hxy | hxy
  · have h := transportF_sub_ge d hd0 hd hxy
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm,
      abs_of_nonneg (by linarith)]
    linarith
  · have h := transportF_sub_ge d hd0 hd hxy
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith

theorem mem_or_mem_of_inter_pair {P : Finset (Fin 6)} {ip im : Fin 6}
    (h : (P ∩ {ip, im}).Nonempty) : ip ∈ P ∨ im ∈ P := by
  obtain ⟨i, hi⟩ := h
  rw [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with ⟨hiP, rfl | rfl⟩
  · exact Or.inl hiP
  · exact Or.inr hiP

/-- Binary and (5.7) at `x` give (5.8) for `A = {s | i+ ∈ Px s}`. -/
theorem antiperiodic_of_binary {Px : ℝ → Finset (Fin 6)} {ip im : Fin 6}
    (hbx : ∀ᵐ s, (Px s ∩ {ip, im}).Nonempty)
    (h57 : ∀ᵐ s, Disjoint (Px s) (Px (s + π / 3))) :
    ∀ᵐ s, (s + π / 3 ∈ {s | ip ∈ Px s} ↔ s ∉ {s | ip ∈ Px s}) := by
  have hb' := ae_comp_of_nullPreimage (nullPreimage_add_const (π / 3)) hbx
  filter_upwards [hbx, hb', h57] with s h1 h2 h3
  have h1 := mem_or_mem_of_inter_pair h1
  have h2 := mem_or_mem_of_inter_pair h2
  have hd := Finset.disjoint_left.mp h3
  constructor
  · intro hp hs
    exact hd hs hp
  · intro hs
    rcases h1 with h1 | h1
    · exact absurd h1 hs
    · rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 (hd h1)

/-- Binary at `x` and `y` with the two transport relations give `H s ∈ A ↔ s ∈ A` a.e. -/
theorem transportH_invariant_of_binary {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40)
    {Px Py : ℝ → Finset (Fin 6)} {τ : ℝ → ℝ} (hτ : NullPreimage τ) {ip im : Fin 6}
    (hbx : ∀ᵐ s, (Px s ∩ {ip, im}).Nonempty) (hby : ∀ᵐ t, (Py t ∩ {ip, im}).Nonempty)
    (htr1 : ∀ᵐ s, Disjoint (Px s) (Py (τ s)))
    (htr2 : ∀ᵐ s, Disjoint (Px (transportH d s)) (Py (τ s))) :
    ∀ᵐ s, (transportH d s ∈ {s | ip ∈ Px s} ↔ s ∈ {s | ip ∈ Px s}) := by
  have hbH := ae_comp_of_nullPreimage (nullPreimage_transportH hd0 hd) hbx
  have hbτ := ae_comp_of_nullPreimage hτ hby
  filter_upwards [hbx, hbH, hbτ, htr1, htr2] with s h1 h2 h3 h4 h5
  have h1 := mem_or_mem_of_inter_pair h1
  have h2 := mem_or_mem_of_inter_pair h2
  have h3 := mem_or_mem_of_inter_pair h3
  have h4 := Finset.disjoint_right.mp h4
  have h5 := Finset.disjoint_right.mp h5
  rcases h3 with h3 | h3
  · exact iff_of_false (h5 h3) (h4 h3)
  · have a1 : ip ∈ Px s := h1.resolve_right (h4 h3)
    have a2 : ip ∈ Px (transportH d s) := h2.resolve_right (h5 h3)
    exact iff_of_true a2 a1

/-- (5.8) for a set gives `v + nκ ∈ A ↔ (v ∈ A ↔ Even n)` a.e., for every integer `n`. -/
theorem shift_int_mul {A : Set ℝ} (h58 : ∀ᵐ s, (s + π / 3 ∈ A ↔ s ∉ A)) (n : ℤ) :
    ∀ᵐ v, (v + (n : ℝ) * (π / 3) ∈ A ↔ (v ∈ A ↔ Even n)) := by
  have hnat : ∀ m : ℕ, ∀ᵐ v, (v + (m : ℝ) * (π / 3) ∈ A ↔ (v ∈ A ↔ Even m)) := by
    intro m
    induction m with
    | zero => exact Filter.Eventually.of_forall fun v => by simp
    | succ m ih =>
      have h' := ae_comp_of_nullPreimage (nullPreimage_add_const ((m : ℝ) * (π / 3))) h58
      filter_upwards [ih, h'] with v h1 h2
      have e : v + ((m + 1 : ℕ) : ℝ) * (π / 3) = v + (m : ℝ) * (π / 3) + π / 3 := by
        push_cast; ring
      rw [e, h2, Nat.even_add_one]
      tauto
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa [Int.even_coe_nat] using hnat m
  · have h' := ae_comp_of_nullPreimage (nullPreimage_add_const (-((m : ℝ) * (π / 3)))) (hnat m)
    filter_upwards [h'] with v h
    have e1 : v + -((m : ℝ) * (π / 3)) + (m : ℝ) * (π / 3) = v := by ring
    have e2 : v + (((-(m : ℤ)) : ℤ) : ℝ) * (π / 3) = v + -((m : ℝ) * (π / 3)) := by
      push_cast; ring
    rw [e1] at h
    rw [e2, even_neg, Int.even_coe_nat]
    tauto

/-- `H`-invariance and (5.8) give the invariance under each of the six maps. -/
theorem sixMap_invariant_of_transportH {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) {A : Set ℝ}
    (h58 : ∀ᵐ s, (s + π / 3 ∈ A ↔ s ∉ A))
    (hH : ∀ᵐ s, (transportH d s ∈ A ↔ s ∈ A)) (j : Fin 6) :
    ∀ᵐ t, (sixMap d j t ∈ A ↔ t ∈ A) := by
  set c : ℝ := ((j : ℕ) : ℝ) * (π / 3) with hc
  have hg : NullPreimage (fun t => transportH d (t + -c)) :=
    nullPreimage_comp (f := transportH d) (g := fun t => t + -c)
      (nullPreimage_transportH hd0 hd) (nullPreimage_add_const (-c))
  have ha := ae_comp_of_nullPreimage hg (shift_int_mul h58 (((j : ℕ) : ℤ) - 2))
  have hb := ae_comp_of_nullPreimage (nullPreimage_add_const (-c)) hH
  have hc' := shift_int_mul h58 (-(((j : ℕ) : ℤ)))
  filter_upwards [ha, hb, hc'] with t h1 h2 h3
  have e1 : sixMap d j t = transportH d (t + -c) + ((((j : ℕ) : ℤ) - 2 : ℤ) : ℝ) * (π / 3) := by
    simp only [sixMap, transportH, hc]
    push_cast; ring_nf
  have e2 : t + (((-(((j : ℕ) : ℤ))) : ℤ) : ℝ) * (π / 3) = t + -c := by
    rw [hc]; push_cast; ring
  rw [e2] at h3
  rw [e1, h1, h2, h3]
  have hev : Even (((j : ℕ) : ℤ) - 2) ↔ Even (-(((j : ℕ) : ℤ))) := by
    rw [even_neg, Int.even_sub]
    simp
  rw [hev]
  tauto

/-- **At the data level.** For `0 < d ≤ 1/40`, no palettes `Px`, `Py` at the centres `x = 0`,
`y = d` (on the real line of angles) are binary for one pair `{i+, i−}`, satisfy (5.7) at `x` and
the two relations of Lemma 5.2 (3) along a map `τ` that pulls null sets back to null sets, with
`{s | i+ ∈ Px s}` measurable (Lemma 5.5 with palettes as data). -/
theorem palette_transport_false {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 40)
    (Px Py : ℝ → Finset (Fin 6)) (τ : ℝ → ℝ) (hτ : NullPreimage τ) (ip im : Fin 6)
    (hmeas : MeasurableSet {s | ip ∈ Px s})
    (hbx : ∀ᵐ s, (Px s ∩ {ip, im}).Nonempty) (hby : ∀ᵐ t, (Py t ∩ {ip, im}).Nonempty)
    (h57 : ∀ᵐ s, Disjoint (Px s) (Px (s + π / 3)))
    (htr1 : ∀ᵐ s, Disjoint (Px s) (Py (τ s)))
    (htr2 : ∀ᵐ s, Disjoint (Px (transportH d s)) (Py (τ s))) : False := by
  have h58 := antiperiodic_of_binary hbx h57
  have hH := transportH_invariant_of_binary hd0.le hd hτ hbx hby htr1 htr2
  exact not_exists_sixMap_invariant_antiperiodic hd0 hd
    ⟨_, hmeas, h58, sixMap_invariant_of_transportH hd0.le hd h58 hH⟩

/-- Non-vacuity: all data of `palette_transport_false` other than (5.7) hold at once (constant
palettes `{i+}` at `x` and `{i−}` at `y`, `τ = id`). -/
theorem palette_transport_data_satisfiable_but_exclusion (d : ℝ) {ip im : Fin 6} (hpm : ip ≠ im) :
    ∃ (Px Py : ℝ → Finset (Fin 6)) (τ : ℝ → ℝ), NullPreimage τ ∧
      MeasurableSet {s | ip ∈ Px s} ∧ (∀ᵐ s, (Px s ∩ {ip, im}).Nonempty) ∧
      (∀ᵐ t, (Py t ∩ {ip, im}).Nonempty) ∧ (∀ᵐ s, Disjoint (Px s) (Py (τ s))) ∧
      ∀ᵐ s, Disjoint (Px (transportH d s)) (Py (τ s)) := by
  refine ⟨fun _ => {ip}, fun _ => {im}, id, nullPreimage_id, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · exact Filter.Eventually.of_forall fun _ => ⟨ip, by simp⟩
  · exact Filter.Eventually.of_forall fun _ => ⟨im, by simp⟩
  · exact Filter.Eventually.of_forall fun _ => Finset.disjoint_singleton.mpr hpm
  · exact Filter.Eventually.of_forall fun _ => Finset.disjoint_singleton.mpr hpm

/-- The alternating palette: `{i+}` on the arcs `[kκ, (k + 1)κ)` with `k` even, `{i−}` otherwise. -/
noncomputable def altPalette (ip im : Fin 6) (s : ℝ) : Finset (Fin 6) :=
  if Even ⌊s / (π / 3)⌋ then {ip} else {im}

theorem altPalette_disjoint_shift {ip im : Fin 6} (hpm : ip ≠ im) (s : ℝ) :
    Disjoint (altPalette ip im s) (altPalette ip im (s + π / 3)) := by
  have hflip : ⌊(s + π / 3) / (π / 3)⌋ = ⌊s / (π / 3)⌋ + 1 := by
    rw [add_div, div_self (by positivity), Int.floor_add_one]
  unfold altPalette
  rw [hflip]
  by_cases h : Even ⌊s / (π / 3)⌋
  · have h' : ¬ Even (⌊s / (π / 3)⌋ + 1) := by rw [Int.even_add_one]; exact not_not.mpr h
    rw [if_pos h, if_neg h']
    exact Finset.disjoint_singleton.mpr hpm
  · have h' : Even (⌊s / (π / 3)⌋ + 1) := by rw [Int.even_add_one]; exact h
    rw [if_neg h, if_pos h']
    exact Finset.disjoint_singleton.mpr (Ne.symm hpm)

theorem altPalette_inter_nonempty (ip im : Fin 6) (s : ℝ) :
    (altPalette ip im s ∩ {ip, im}).Nonempty := by
  unfold altPalette
  split_ifs
  · exact ⟨ip, by simp⟩
  · exact ⟨im, by simp⟩

/-- Non-vacuity: all data of `palette_transport_false` other than the second transport relation
hold at once (the alternating palette at `x`, its rotation by `κ` at `y`, `τ = id`). -/
theorem palette_transport_data_satisfiable_but_transport {ip im : Fin 6} (hpm : ip ≠ im) :
    ∃ (Px Py : ℝ → Finset (Fin 6)) (τ : ℝ → ℝ), NullPreimage τ ∧
      MeasurableSet {s | ip ∈ Px s} ∧ (∀ᵐ s, (Px s ∩ {ip, im}).Nonempty) ∧
      (∀ᵐ t, (Py t ∩ {ip, im}).Nonempty) ∧ (∀ᵐ s, Disjoint (Px s) (Px (s + π / 3))) ∧
      ∀ᵐ s, Disjoint (Px s) (Py (τ s)) := by
  refine ⟨altPalette ip im, fun t => altPalette ip im (t + π / 3), id, nullPreimage_id, ?_,
    Filter.Eventually.of_forall fun s => altPalette_inter_nonempty ip im s,
    Filter.Eventually.of_forall fun t => altPalette_inter_nonempty ip im (t + π / 3),
    Filter.Eventually.of_forall fun s => altPalette_disjoint_shift hpm s,
    Filter.Eventually.of_forall fun s => altPalette_disjoint_shift hpm s⟩
  have hset : {s | ip ∈ altPalette ip im s} = (fun s : ℝ => ⌊s / (π / 3)⌋) ⁻¹' {n | Even n} := by
    ext s
    change ip ∈ altPalette ip im s ↔ Even ⌊s / (π / 3)⌋
    unfold altPalette
    split_ifs with h
    · simp [h]
    · simp [h, hpm]
  rw [hset]
  exact (measurable_id.div_const _).floor (Set.to_countable _).measurableSet

/-- The source's `α−` in the parametrisation by the direction `t` at `y`: since
`cos (t + π) = −cos t`, `sin (t + π) = −sin t`, the closed form `transportF d (t + π) − 4κ` is
`t + arctan (−d sin t / (1 + d cos t)) − arccos (|d + e^{it}| / 2)` (`alphaMinus_eq`), the real form
of `Θd(t) − arccos (|d + e^{it}|/2)` with
`Im log (1 + d e^{−it}) = arctan (−d sin t / (1 + d cos t))`. -/
noncomputable def alphaMinus (d t : ℝ) : ℝ := transportF d (t + π) - 4 * (π / 3)

theorem alphaMinus_eq (d t : ℝ) : alphaMinus d t =
    t + Real.arctan (-(d * Real.sin t) / (1 + d * Real.cos t)) -
      Real.arccos (√(1 + 2 * d * Real.cos t + d ^ 2) / 2) := by
  unfold alphaMinus transportF transportP
  rw [Real.sin_add_pi, Real.cos_add_pi]
  have h1 : d * -Real.sin t / (1 - d * -Real.cos t) = -(d * Real.sin t) / (1 + d * Real.cos t) := by
    ring
  have h2 : 1 - 2 * d * -Real.cos t + d ^ 2 = 1 + 2 * d * Real.cos t + d ^ 2 := by ring
  rw [h1, h2]
  ring

theorem alphaMinus_lipschitz {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    LipschitzWith (3 / 2) (alphaMinus d) := by
  refine LipschitzWith.of_dist_le_mul fun t u => ?_
  have h := (transportF_lipschitz d hd0 hd).dist_le_mul (t + π) (u + π)
  simp only [alphaMinus, Real.dist_eq] at h ⊢
  rw [show transportF d (t + π) - 4 * (π / 3) - (transportF d (u + π) - 4 * (π / 3)) =
    transportF d (t + π) - transportF d (u + π) by ring]
  rw [show t + π - (u + π) = t - u by ring] at h
  exact_mod_cast h

theorem alphaMinus_sub_ge {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) {t u : ℝ} (htu : t ≤ u) :
    9 / 10 * (u - t) ≤ alphaMinus d u - alphaMinus d t := by
  have h := transportF_sub_ge d hd0 hd (by linarith : t + π ≤ u + π)
  unfold alphaMinus
  linarith

theorem alphaMinus_surjective {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    Function.Surjective (alphaMinus d) := by
  refine (alphaMinus_lipschitz hd0 hd).continuous.surjective ?_ ?_
  · refine Filter.tendsto_atTop_atTop.mpr fun b => ⟨max 0 (10 / 9 * (b - alphaMinus d 0)), ?_⟩
    intro a ha
    have h0 := le_of_max_le_left ha
    have h1 := le_of_max_le_right ha
    have := alphaMinus_sub_ge hd0 hd h0
    linarith
  · refine Filter.tendsto_atBot_atBot.mpr fun b => ⟨min 0 (10 / 9 * (b - alphaMinus d 0)), ?_⟩
    intro a ha
    have h0 := le_trans ha (min_le_left _ _)
    have h1 := le_trans ha (min_le_right _ _)
    have := alphaMinus_sub_ge hd0 hd h0
    linarith

/-- The direction at `y` as a function of the direction at `x`: a right inverse of `α−`. -/
noncomputable def transportTau (d : ℝ) : ℝ → ℝ := Function.invFun (alphaMinus d)

theorem alphaMinus_transportTau {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) (s : ℝ) :
    alphaMinus d (transportTau d s) = s :=
  Function.invFun_eq (alphaMinus_surjective hd0 hd s)

/-- `τ` pulls null sets back to null sets: `τ⁻¹ N ⊆ α− '' N` and `α−` is Lipschitz. -/
theorem nullPreimage_transportTau {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 1 / 40) :
    NullPreimage (transportTau d) := by
  intro N hN
  have hsub : transportTau d ⁻¹' N ⊆ alphaMinus d '' N := fun s hs =>
    ⟨transportTau d s, hs, alphaMinus_transportTau hd0 hd s⟩
  have h := (alphaMinus_lipschitz hd0 hd).hausdorffMeasure_image_le zero_le_one N
  rw [hausdorffMeasure_real, ENNReal.rpow_one, hN, mul_zero] at h
  exact measure_mono_null hsub (nonpos_iff_eq_zero.mp h)

/-- **At the data level with the direction map in closed form**: `palette_transport_false` with
`τ = transportTau d` (a right inverse of `α−`), no hypothesis on `τ`. -/
theorem palette_transport_tau_false {d : ℝ} (hd0 : 0 < d) (hd : d ≤ 1 / 40)
    (Px Py : ℝ → Finset (Fin 6)) (ip im : Fin 6) (hmeas : MeasurableSet {s | ip ∈ Px s})
    (hbx : ∀ᵐ s, (Px s ∩ {ip, im}).Nonempty) (hby : ∀ᵐ t, (Py t ∩ {ip, im}).Nonempty)
    (h57 : ∀ᵐ s, Disjoint (Px s) (Px (s + π / 3)))
    (htr1 : ∀ᵐ s, Disjoint (Px s) (Py (transportTau d s)))
    (htr2 : ∀ᵐ s, Disjoint (Px (transportH d s)) (Py (transportTau d s))) : False :=
  palette_transport_false hd0 hd Px Py (transportTau d) (nullPreimage_transportTau hd0.le hd) ip im
    hmeas hbx hby h57 htr1 htr2

end HadwigerNelsonSeven
