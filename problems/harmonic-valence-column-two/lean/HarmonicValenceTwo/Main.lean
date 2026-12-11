import HarmonicValenceTwo.Lines

set_option autoImplicit false

/-!
# Main theorem: Wilmshurst's value `3n` is attained in the column `m = 2`

For every `n ≥ 3` the polynomials `p = ε z^n + q`, `q = (w²/4) z² + w z + 1/2`,
`w = exp(iπ/(8n))`, of degrees `n` and `2`, give a finite zero set of `p + conj q` with at least
`3n` points, for every `ε` close to `0` of a suitable sign. Odd `n`: three zeros on each of the `n`
lines. Even `n`: two zeros on each line and two more on each good line (`ε(−1)^j a_j < 0`); the
sign of `ε` is the majority sign of `(−1)^j a_j`, so at least `n/2` lines are good.
-/

namespace HarmonicValenceTwo

open Polynomial Filter Topology

/-- The hypothesis telescope of `main` is satisfiable (`n = 3`). -/
theorem hyp_telescope : ∃ n : ℕ, ∃ (_ : 3 ≤ n), True := ⟨3, le_rfl, trivial⟩

/-- Column `m = 2`: `N(n, 2) ≥ 3n` for every `n ≥ 3`. -/
theorem main : Statement := by
  intro n hn
  have hw : wilmshurst n 2 = 3 * n := by unfold wilmshurst; omega
  rw [hw]
  have hev := eventually_lines n hn
  have hc : ∀ j, (-1 : ℝ) ^ j * lineA n j ≠ 0 := fun j =>
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (lineA_ne_zero n j (by omega))
  rcases Nat.even_or_odd n with heven | hodd
  · set P := (Finset.range n).filter (fun j => 0 < (-1 : ℝ) ^ j * lineA n j) with hP
    set N := (Finset.range n).filter (fun j => ¬ 0 < (-1 : ℝ) ^ j * lineA n j) with hN
    have hPN : P.card + N.card = n := by
      rw [hP, hN, Finset.card_filter_add_card_filter_not, Finset.card_range]
    by_cases hbig : n ≤ 2 * P.card
    · -- `ε < 0`: the lines with `(−1)^j a_j > 0` are good
      have hmono : 𝓝[<] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_lt hx
      obtain ⟨ε, hlines, hεneg⟩ := ((hev.filter_mono hmono).and self_mem_nhdsWithin).exists
      have hεneg' : ε < 0 := hεneg
      have hgood : ∀ j ∈ P, ε * (-1) ^ j * lineA n j < 0 := by
        intro j hj
        rw [mul_assoc]
        exact mul_neg_of_neg_of_pos hεneg' (Finset.mem_filter.mp hj).2
      obtain ⟨hp, hq, hfin, -, hcount⟩ := valence_lower n hn ε hεneg'.ne hlines P
        (Finset.filter_subset _ _) hgood
      exact ⟨pPoly n ε, qPoly n, hp, hq, hfin, by have := hcount heven; omega⟩
    · -- `ε > 0`: the lines with `(−1)^j a_j < 0` are good
      have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ fun x hx => ne_of_gt hx
      obtain ⟨ε, hlines, hεpos⟩ := ((hev.filter_mono hmono).and self_mem_nhdsWithin).exists
      have hεpos' : 0 < ε := hεpos
      have hgood : ∀ j ∈ N, ε * (-1) ^ j * lineA n j < 0 := by
        intro j hj
        rw [mul_assoc]
        have h1 := (Finset.mem_filter.mp hj).2
        have h2 : (-1 : ℝ) ^ j * lineA n j < 0 := lt_of_le_of_ne (not_lt.mp h1) (hc j)
        exact mul_neg_of_pos_of_neg hεpos' h2
      obtain ⟨hp, hq, hfin, -, hcount⟩ := valence_lower n hn ε hεpos'.ne' hlines N
        (Finset.filter_subset _ _) hgood
      exact ⟨pPoly n ε, qPoly n, hp, hq, hfin, by have := hcount heven; omega⟩
  · obtain ⟨ε, hlines, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    obtain ⟨hp, hq, hfin, hcount, -⟩ := valence_lower n hn ε hε hlines ∅
      (Finset.empty_subset _) (by simp)
    exact ⟨pPoly n ε, qPoly n, hp, hq, hfin, hcount hodd⟩

end HarmonicValenceTwo
