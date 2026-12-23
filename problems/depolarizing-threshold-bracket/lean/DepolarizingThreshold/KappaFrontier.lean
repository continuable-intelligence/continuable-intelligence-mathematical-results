import DepolarizingThreshold.KappaLaw

/-! The kappa law fails below the one-use frontier.

`KappaLaw p` gives `DualBlochLaw p` (`dualBlochLaw_of_kappaLaw`), hence `BlochLaw p`
(`blochLaw_of_dualBlochLaw`), hence `3(2 - √2)/8 ≤ p` (`quarterFrontier_le_of_blochLaw`, the
one-use law). So the kappa law fails at every `p ∈ [0, 3(2 - √2)/8)` (`not_kappaLaw_of_lt`), and
the question "`KappaLaw p₀` at one `p₀ ∈ [0, 1/4)`" is the same as "`KappaLaw p₀` at one
`p₀ ∈ [3(2 - √2)/8, 1/4)`" (`exists_kappaLaw_iff`). The hypotheses `0 ≤ p ≤ 1` are data;
`KappaLaw p` is the subject of the implication (satisfiability witness `kappaLaw_threeQuarter`).

Decide sites: none. `fin_cases` sites: none. `omega` sites: none. -/

set_option autoImplicit false

namespace DepolarizingThreshold

/-- The kappa law lies on or above the one-use frontier `3(2 - √2)/8`. -/
theorem kappaLaw_frontier {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (h : KappaLaw p) :
    3 * (2 - Real.sqrt 2) / 8 ≤ p :=
  quarterFrontier_le_of_blochLaw h0 h1 (blochLaw_of_dualBlochLaw (dualBlochLaw_of_kappaLaw h))

/-- The kappa law fails below the frontier: one formula for every `p < 3(2 - √2)/8`. -/
theorem not_kappaLaw_of_lt {p : ℝ} (h0 : 0 ≤ p) (hlt : p < 3 * (2 - Real.sqrt 2) / 8) :
    ¬ KappaLaw p := fun h => by
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h1 : p ≤ 1 := by nlinarith [Real.sqrt_nonneg 2]
  exact absurd (kappaLaw_frontier h0 h1 h) (not_le.mpr hlt)

/-- A kappa law below `1/4` is a kappa law in
`[3(2 - √2)/8, 1/4)`. -/
theorem exists_kappaLaw_iff :
    (∃ p₀ : ℝ, 0 ≤ p₀ ∧ p₀ < 1 / 4 ∧ KappaLaw p₀) ↔
      ∃ p₀ : ℝ, 3 * (2 - Real.sqrt 2) / 8 ≤ p₀ ∧ p₀ < 1 / 4 ∧ KappaLaw p₀ := by
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  constructor
  · rintro ⟨p₀, h0, h1, h⟩
    exact ⟨p₀, kappaLaw_frontier h0 (by linarith) h, h1, h⟩
  · rintro ⟨p₀, h0, h1, h⟩
    exact ⟨p₀, by linarith, h1, h⟩

end DepolarizingThreshold
