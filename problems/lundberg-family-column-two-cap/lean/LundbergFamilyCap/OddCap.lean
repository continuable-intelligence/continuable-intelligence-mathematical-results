import LundbergFamilyCap.Main

set_option autoImplicit false

/-!
# Odd `n` and all `n` (extra theorems; `Statement` is unchanged)

For odd `n ≥ 3` the second derivative `e n(n−1) u^{n−2} + 2a` of the line polynomial is strictly
monotone (`n − 2` odd), so it has at most one real root and the line polynomial at most three
(`card_roots_linePoly_le_three_of_odd`). With `ncard_zeroSet_le_sum` every member of the family
has at most `3n` zeros (`cap_odd`). Together with `main`: every member with `n ≥ 3` has at most
`capValue n` zeros (`cap_all`); `capValue n = 3n` unless `n ≡ 2 (mod 4)`.
-/

namespace LundbergFamilyCap

open Polynomial HarmonicValenceTwo

/-- For odd `n ≥ 3` the line polynomial has at most three distinct real roots. -/
theorem card_roots_linePoly_le_three_of_odd (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) (e a b c : ℝ)
    (he : e ≠ 0) : (linePoly n e a b c).roots.toFinset.card ≤ 3 := by
  set g := linePoly n e a b c
  have hodd2 : Odd (n - 1 - 1) := by
    obtain ⟨k, hk⟩ := hodd
    exact ⟨k - 1, by omega⟩
  have hc : e * n * (n - 1 : ℕ) ≠ 0 := by
    have h1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero (mul_ne_zero he h0) h1
  have hinj : Function.Injective (fun u : ℝ => e * n * (n - 1 : ℕ) * u ^ (n - 1 - 1)) := by
    intro x y h
    simp only at h
    exact hodd2.strictMono_pow.injective (mul_left_cancel₀ hc h)
  have h2 : (derivative (derivative g)).roots.toFinset.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hx0 := eval_eq_zero_of_mem_roots_toFinset hx
    have hy0 := eval_eq_zero_of_mem_roots_toFinset hy
    rw [eval_derivative_two_linePoly] at hx0 hy0
    apply hinj
    simp only
    linarith
  have r1 := card_roots_toFinset_le_derivative g
  have r2 := card_roots_toFinset_le_derivative (derivative g)
  omega

/-- Odd `n ≥ 3`: every member of the family has at most `3n` zeros. -/
theorem cap_odd (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) (ε : ℝ) (hε : ε ≠ 0) (α β γ : ℂ) :
    (zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard ≤ 3 * n := by
  refine (ncard_zeroSet_le_sum n hn ε hε α β γ).trans ?_
  have he : ∀ j : ℕ, ε * (-1 : ℝ) ^ j ≠ 0 := fun j =>
    mul_ne_zero hε (pow_ne_zero _ (by norm_num))
  have := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) =>
    card_roots_linePoly_le_three_of_odd n hn hodd (ε * (-1) ^ j) (2 * (α * dir n j ^ 2).re)
      (2 * (β * dir n j).re) (2 * γ.re) (he j)
  simpa [famLine, mul_comm] using this

/-- All `n ≥ 3`: every member `εz^n + q + conj q` (`ε ≠ 0`, `α ≠ 0`) has at most `capValue n`
zeros. -/
theorem cap_all (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (α β γ : ℂ) (hε : ε ≠ 0) (hα : α ≠ 0) :
    (zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard ≤ capValue n := by
  rcases Nat.even_or_odd n with hev | hodd
  · have hfin : (zeroSet (familyP n ε α β γ) (familyQ α β γ)).Finite :=
      (Finset.finite_toSet (lineZeros n ε α β γ)).subset
        (zeroSet_subset_lineZeros n hn ε hε α β γ)
    exact main n hn (Nat.even_iff.mp hev) ε α β γ hε hα hfin
  · refine (cap_odd n hn hodd ε hε α β γ).trans ?_
    have h4 : n % 4 ≠ 2 := by
      obtain ⟨k, hk⟩ := hodd
      omega
    unfold capValue wilmshurst
    rw [if_neg h4]
    omega

end LundbergFamilyCap
