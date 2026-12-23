import HadwigerNelsonSeven.K2cModel

set_option autoImplicit false

/-!
# The properness ladder of the local model

Here it is the proposition `M1PrimeRung s a`: some six-colouring keeps the band labels `a` (labels
of the triple `A`) on the band region and separates the pair family
`(N_η × ℝ²) ∪ (ℝ² × N_η) ∪ (U⁺ × U⁺) ∪ (B(0, s) × B(0, s))`. The step `s = 0` is `m1prime_model`.
The threshold of the ladder is `s* = sup {s | ∀ a, M1PrimeRung s a}`.

- `m1PrimeRung_anti`: the ladder is downward closed in `s`, so `s*` is a threshold.
- `m1PrimeRung_half`: the step `s = 1/2` holds with the local colouring itself: the open disk of
  radius `1/2` contains no unit pair. Hence `s* ≥ 1/2`.
-/

namespace HadwigerNelsonSeven

def M1PrimeRung (s : ℝ) (a : Plane → Fin 3) : Prop :=
  ∃ c : Plane → Fin 6,
    (∀ w ∈ bandRegion, c w = Fin.castAdd 3 (a w)) ∧
    ∀ p q : Plane, dist p q = 1 →
      (p ∈ NEta ∨ q ∈ NEta ∨ (p ∈ UPlus ∧ q ∈ UPlus) ∨ (dist p 0 < s ∧ dist q 0 < s)) →
        c p ≠ c q

/-- The ladder is downward closed. -/
theorem m1PrimeRung_anti {s s' : ℝ} (hss : s ≤ s') {a : Plane → Fin 3}
    (h : M1PrimeRung s' a) : M1PrimeRung s a := by
  obtain ⟨c, hband, hsep⟩ := h
  refine ⟨c, hband, fun p q hpq hfam => hsep p q hpq ?_⟩
  rcases hfam with h | h | h | ⟨hp, hq⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨hp.trans_le hss, hq.trans_le hss⟩))

/-- The step `s = 1/2`: the local model already separates all unit pairs inside `B(0, 1/2)`, since
there are none. -/
theorem m1PrimeRung_half (a : Plane → Fin 3) : M1PrimeRung (1 / 2) a := by
  obtain ⟨c, hband, hsep⟩ := m1prime_model a
  refine ⟨c, hband, fun p q hpq hfam => ?_⟩
  rcases hfam with h | h | h | ⟨hp, hq⟩
  · exact hsep p q hpq (Or.inl h)
  · exact hsep p q hpq (Or.inr (Or.inl h))
  · exact hsep p q hpq (Or.inr (Or.inr h))
  · exfalso
    have := dist_triangle_right p q 0
    linarith

end HadwigerNelsonSeven
