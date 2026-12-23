import LundbergFamilyCap.Statement
import LundbergFamilyCap.Line
import HarmonicValenceTwo.Lines

set_option autoImplicit false

/-!
# The zeros lie on `n` lines; the count `|Z| ≤ 2n + 2G`

For `h = εz^n + q + conj q` the imaginary part is `ε Im z^n`, so every zero lies on one of the
`n` lines `z = u ω_j`, `ω_j = exp(iπj/n)` (Lundberg, arXiv:2201.00788v2, Sec. 4.1; the copied
`HarmonicValenceTwo.exists_line`). On the line `j` the function `h` is the real polynomial
`famLine n ε α β γ j = ε(−1)^j u^n + a_j u² + b_j u + c` with `a_j = 2 Re(α ω_j²)`,
`b_j = 2 Re(β ω_j)`, `c = 2 Re γ` (`eval_on_line`), whose leading coefficient is `ε(−1)^j ≠ 0`.

* `ncard_zeroSet_le_sum`: `|Z| ≤ Σ_{j<n} #roots(famLine j)` (the point `0`, when it is a zero,
  is counted at least once).
* `ncard_zeroSet_le_count`: with the line bound on every line,
  `|Z| ≤ 2n + 2 · #{j < n : ε(−1)^j a_j < 0}`.
-/

namespace LundbergFamilyCap

open Polynomial ComplexConjugate Complex HarmonicValenceTwo

/-- The real polynomial carried by the line `j`. -/
noncomputable def famLine (n : ℕ) (ε : ℝ) (α β γ : ℂ) (j : ℕ) : ℝ[X] :=
  linePoly n (ε * (-1) ^ j) (2 * (α * dir n j ^ 2).re) (2 * (β * dir n j).re) (2 * γ.re)

/-- (Lundberg Sec. 4.1.) On the line `u ↦ u ω_j` the harmonic polynomial is the real
polynomial `famLine`. -/
theorem eval_on_famLine (n : ℕ) (hn : n ≠ 0) (ε : ℝ) (α β γ : ℂ) (u : ℝ) (j : ℕ) :
    (familyP n ε α β γ).eval (↑u * dir n j) + conj ((familyQ α β γ).eval (↑u * dir n j)) =
      ↑((famLine n ε α β γ j).eval u) := by
  have hq : (familyQ α β γ).eval (↑u * dir n j) =
      ↑(u ^ 2) * (α * dir n j ^ 2) + ↑u * (β * dir n j) + γ := by
    simp only [familyQ, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    push_cast
    ring
  have hp : (familyP n ε α β γ).eval (↑u * dir n j) =
      ↑ε * (↑u * dir n j) ^ n + (familyQ α β γ).eval (↑u * dir n j) := by
    simp [familyP]
  rw [hp, add_assoc, Complex.add_conj, hq, famLine, eval_linePoly, mul_pow, dir_pow n j hn]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  push_cast
  ring

theorem famLine_ne_zero (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : ε ≠ 0) (α β γ : ℂ) (j : ℕ) :
    famLine n ε α β γ j ≠ 0 :=
  linePoly_ne_zero_of_lead n hn _ _ _ _ (mul_ne_zero hε (pow_ne_zero _ (by norm_num)))

/-- The points of the `n` lines carried by real roots of the line polynomials. -/
noncomputable def lineZeros (n : ℕ) (ε : ℝ) (α β γ : ℂ) : Finset ℂ :=
  (Finset.range n).biUnion
    (fun j => (famLine n ε α β γ j).roots.toFinset.image (fun u : ℝ => (u : ℂ) * dir n j))

/-- Every zero lies on one of the `n` lines, at a real root of its line polynomial. -/
theorem zeroSet_subset_lineZeros (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : ε ≠ 0) (α β γ : ℂ) :
    zeroSet (familyP n ε α β γ) (familyQ α β γ) ⊆ ↑(lineZeros n ε α β γ) := by
  have hn0 : n ≠ 0 := by omega
  intro z hz
  simp only [zeroSet, Set.mem_ofPred_eq] at hz
  have hline : ∃ j < n, ∃ u : ℝ, z = ↑u * dir n j := by
    by_cases hz0 : z = 0
    · exact ⟨0, by omega, 0, by rw [hz0, Complex.ofReal_zero, zero_mul]⟩
    · have him : (z ^ n).im = 0 := by
        have hp : (familyP n ε α β γ).eval z = ↑ε * z ^ n + (familyQ α β γ).eval z := by
          simp [familyP]
        rw [hp, add_assoc, Complex.add_conj] at hz
        have := congrArg Complex.im hz
        simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero,
          Complex.zero_im] at this
        exact (mul_eq_zero.mp this).resolve_left hε
      exact exists_line n hn0 z hz0 him
  obtain ⟨j, hj, u, rfl⟩ := hline
  rw [eval_on_famLine n hn0] at hz
  have hu : (famLine n ε α β γ j).eval u = 0 := by exact_mod_cast hz
  simp only [lineZeros, Finset.coe_biUnion, Finset.coe_range, Set.mem_iUnion, Finset.coe_image,
    Set.mem_image, Finset.mem_coe, Set.mem_Iio]
  refine ⟨j, hj, u, ?_, rfl⟩
  rw [Multiset.mem_toFinset, mem_roots (famLine_ne_zero n hn ε hε α β γ j)]
  exact hu

/-- Count form: `|Z| ≤ Σ_{j<n} #roots(famLine j)`. -/
theorem ncard_zeroSet_le_sum (n : ℕ) (hn : 3 ≤ n) (ε : ℝ) (hε : ε ≠ 0) (α β γ : ℂ) :
    (zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard ≤
      ∑ j ∈ Finset.range n, (famLine n ε α β γ j).roots.toFinset.card := by
  calc (zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard
      ≤ (↑(lineZeros n ε α β γ) : Set ℂ).ncard :=
        Set.ncard_le_ncard (zeroSet_subset_lineZeros n hn ε hε α β γ) (Finset.finite_toSet _)
    _ = (lineZeros n ε α β γ).card := Set.ncard_coe_finset _
    _ ≤ ∑ j ∈ Finset.range n,
          ((famLine n ε α β γ j).roots.toFinset.image (fun u : ℝ => (u : ℂ) * dir n j)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range n, (famLine n ε α β γ j).roots.toFinset.card :=
        Finset.sum_le_sum fun j _ => Finset.card_image_le

/-- On the line `j`: at most `2`, and `4` when `ε(−1)^j a_j < 0`. -/
theorem card_roots_famLine_le (n : ℕ) (hn : 4 ≤ n) (hev : Even n) (ε : ℝ) (hε : ε ≠ 0)
    (α β γ : ℂ) (j : ℕ) :
    (famLine n ε α β γ j).roots.toFinset.card ≤
      2 + 2 * (if ε * (-1) ^ j * (2 * (α * dir n j ^ 2).re) < 0 then 1 else 0) := by
  have he : ε * (-1 : ℝ) ^ j ≠ 0 := mul_ne_zero hε (pow_ne_zero _ (by norm_num))
  split_ifs with h
  · exact card_roots_linePoly_le_four n hn _ _ _ _ he
  · exact card_roots_linePoly_le_two n hn hev _ _ _ _ he (not_lt.mp h)

/-- `|Z| ≤ 2n + 2G`, `G = #{j < n : ε(−1)^j a_j < 0}`. -/
theorem ncard_zeroSet_le_count (n : ℕ) (hn : 4 ≤ n) (hev : Even n) (ε : ℝ) (hε : ε ≠ 0)
    (α β γ : ℂ) :
    (zeroSet (familyP n ε α β γ) (familyQ α β γ)).ncard ≤
      2 * n + 2 * ∑ j ∈ Finset.range n,
        (if ε * (-1) ^ j * (2 * (α * dir n j ^ 2).re) < 0 then 1 else 0) := by
  refine (ncard_zeroSet_le_sum n (by omega) ε hε α β γ).trans ?_
  refine (Finset.sum_le_sum fun j _ => card_roots_famLine_le n hn hev ε hε α β γ j).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp [mul_comm]

end LundbergFamilyCap
