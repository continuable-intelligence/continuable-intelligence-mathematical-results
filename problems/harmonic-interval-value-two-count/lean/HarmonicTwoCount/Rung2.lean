import HarmonicTwoCount.Main

/-!
# Finiteness at the value `2` reduced to one Diophantine set

For a far solution with convergent index `n` and `d = gcd (2a - 1) (2b + 1)`, the exact identity
`d² = err · (m + fpart n)` (`m = 2 n + 3`) and `err_sharp` give
`|d² - (sinh 2 / 6)(m + fpart n)| ≤ 21636 (m + 2) / Q (n+1)` (`far_square_window`): the number
`(sinh 2 / 6) / qual n` lies within a superexponentially small distance of the square `d²`.
Since far out the index determines the solution (`far_eq`), the finiteness of the set
`rung2Set` of indices with such a square implies that there are only finitely many solutions
(`solutions_finite_of_rung2`). The finiteness of `rung2Set` is a statement about
`sinh 2 / 6` and the convergents of `coth 1` alone; whether it holds is the next question.
-/

set_option autoImplicit false

namespace HarmonicTwoCount

open HarmonicIntervalTwo (P Q ratio err err_bounds bigA le_nine_mul)

/-- The indices `n` for which `(sinh 2 / 6) · (2 n + 3 + fpart n)` is within
`21636 (2 n + 5) / Q (n+1)` of the square of a natural number. -/
def rung2Set : Set ℕ :=
  {n | ∃ d : ℕ, |(d : ℝ) ^ 2 - Real.sinh 2 / 6 * ((2 * n + 3 : ℝ) + fpart n)|
    ≤ 21636 * ((2 * n + 3 : ℝ) + 2) / Q (n + 1)}

/-- The square window of a far solution. -/
theorem far_square_window {x : ℕ × ℕ} {n : ℕ} (hx : x ∈ solutions) (ha : bigA ≤ x.1)
    (hc : IsConvAt x n) :
    |(divisor x : ℝ) ^ 2 - Real.sinh 2 / 6 * ((2 * n + 3 : ℝ) + fpart n)|
      ≤ 21636 * ((2 * n + 3 : ℝ) + 2) / Q (n + 1) := by
  have hq := err_eq_qual hx ha hc.1 hc.2
  have hlen := length_eq hx.1 hx.2.1
  obtain ⟨h1, hab, k, hk0, hk⟩ := hx
  have hs := err_sharp ha hab hk0 hk
  have hb := le_nine_mul h1 hab hk
  have hex := quality_exact n
  have hf0 := fpart_nonneg n
  have hf2 := fpart_le_two n
  have hQ := Q_succ_pos n
  have haR : (0 : ℝ) < x.1 := by
    have : 0 < x.1 := by omega
    exact_mod_cast this
  have haq : (Q (n + 1) : ℝ) ≤ 9 * x.1 := by
    have h2 : ((ratio x.1 x.2).den : ℤ) ≤ (x.2 + 1 - x.1 : ℕ) := by
      rw [hlen]
      push_cast
      exact le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast divisor_pos ⟨h1, hab, k, hk0, hk⟩)
    have h3 : x.2 + 1 - x.1 ≤ 9 * x.1 := by omega
    have h4 : Q (n + 1) ≤ 9 * (x.1 : ℤ) := by
      rw [← hc.1]
      exact h2.trans (by exact_mod_cast h3)
    exact_mod_cast h4
  have hd : (divisor x : ℝ) ^ 2 = err x.1 x.2 * ((2 * n + 3 : ℝ) + fpart n) := by
    rw [hq, mul_assoc, mul_comm (qual n), hex, mul_one]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [hd, ← limitErr_eq, ← sub_mul, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ (2 * n + 3 : ℝ) + fpart n by linarith)]
  have h5 : 2404 / (x.1 : ℝ) ≤ 21636 / Q (n + 1) := by
    rw [div_le_div_iff₀ haR hQ]
    linarith
  calc _ ≤ 21636 / Q (n + 1) * ((2 * n + 3 : ℝ) + 2) :=
        mul_le_mul (hs.trans h5) (by linarith) (by positivity) (by positivity)
    _ = 21636 * ((2 * n + 3 : ℝ) + 2) / Q (n + 1) := by ring

/-- **The reduction.** If `rung2Set` is finite, the value `2` is reached by only finitely
many intervals, for every greatest common divisor. -/
theorem solutions_finite_of_rung2 (h : rung2Set.Finite) : solutions.Finite := by
  set F : Set (ℕ × ℕ) := {x | x ∈ solutions ∧ x ∉ nearSet 32} with hF
  have hfar : ∀ x ∈ F, bigA ≤ x.1 := fun x hx => by
    by_contra h'
    push Not at h'
    exact hx.2 ⟨hx.1, Or.inl h'⟩
  have hdata : ∀ x : ℕ × ℕ, ∃ n : ℕ, x ∈ F → IsConvAt x n ∧ 32 ≤ n := fun x => by
    by_cases hx : x ∈ F
    · obtain ⟨n, hn⟩ := far_conv hx.1 (hfar x hx)
      refine ⟨n, fun _ => ⟨hn, ?_⟩⟩
      by_contra hlt
      push Not at hlt
      exact hx.2 ⟨hx.1, Or.inr ⟨n, hlt, hn⟩⟩
    · exact ⟨0, fun h' => absurd h' hx⟩
  choose n hn using hdata
  have hmap : Set.MapsTo n F rung2Set := fun x hx =>
    ⟨divisor x, far_square_window hx.1 (hfar x hx) (hn x hx).1⟩
  have hinj : Set.InjOn n F := fun x hx z hz hxz =>
    far_eq hx.1 hz.1 (hfar x hx) (hfar z hz) (hn x hx).1 (hxz ▸ (hn z hz).1) (hn x hx).2
  have hFfin : F.Finite := Set.Finite.of_injOn hmap hinj h
  refine ((nearSet_finite 32).union hFfin).subset fun x hx => ?_
  by_cases h' : x ∈ nearSet 32
  · exact Or.inl h'
  · exact Or.inr ⟨hx, h'⟩

end HarmonicTwoCount
