import ExactGapFamilyTwo.Family

/-!
# The envelope law of the recursion

For the constant `next d m γ` of the recursive step `R_succ` (Lemma 4 of Ambainis, Iraids and
Nagaj) the envelope `γ ≤ 2 / (m - 2 + d²)` is carried from `m - 2` to `m` for every gap
`d ≥ 2` and every `m ≥ 2 d²`.

With `a = d²` and `g = γ / (1 - γ)` the hypothesis gives `g (m - 4 + a) ≤ 2`, and after the
positive factor `(m + a)(m - 4 + a)(m² - d²)²` the claim is `N ≥ 0` for the numerator
`N = 2 (m - 4 + a)(m² - d²)² - 2 m² (m - 2)² (m + a) - d⁴ (m + a)(m - 4 + a)`.
At `d = 2 + u`, `m = 2 d² + t` the numerator is a polynomial in `(t, u)` with 24 terms and
no negative coefficient (constant term `768`), so `N ≥ 0` (`env_num_nonneg`).
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

/-- The numerator of `2 / (m + d²) - next d m (2 / (m - 2 + d²))` is nonnegative for every
`d ≥ 2` and `m ≥ 2 d²`: at `d = 2 + u`, `m = 2 d² + t` it is a polynomial in `(t, u)` with
nonnegative coefficients. -/
theorem env_num_nonneg {d m : ℕ} (hd : 2 ≤ d) (hm : 2 * d ^ 2 ≤ m) :
    0 ≤ 2 * ((m : ℝ) - 4 + (d : ℝ) ^ 2) * ((m : ℝ) ^ 2 - (d : ℝ) ^ 2) ^ 2 -
      2 * (m : ℝ) ^ 2 * ((m : ℝ) - 2) ^ 2 * ((m : ℝ) + (d : ℝ) ^ 2) -
      (d : ℝ) ^ 4 * ((m : ℝ) + (d : ℝ) ^ 2) * ((m : ℝ) - 4 + (d : ℝ) ^ 2) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hP : (0 : ℝ) ≤ 7 * (u : ℝ) ^ 8 + 26 * (t : ℝ) * (u : ℝ) ^ 6 + 112 * (u : ℝ) ^ 7 +
      19 * (t : ℝ) ^ 2 * (u : ℝ) ^ 4 + 312 * (t : ℝ) * (u : ℝ) ^ 5 + 770 * (u : ℝ) ^ 6 +
      4 * (t : ℝ) ^ 3 * (u : ℝ) ^ 2 + 152 * (t : ℝ) ^ 2 * (u : ℝ) ^ 3 +
      1502 * (t : ℝ) * (u : ℝ) ^ 4 + 2968 * (u : ℝ) ^ 5 + 16 * (t : ℝ) ^ 3 * (u : ℝ) +
      416 * (t : ℝ) ^ 2 * (u : ℝ) ^ 2 + 3696 * (t : ℝ) * (u : ℝ) ^ 3 + 6992 * (u : ℝ) ^ 4 +
      8 * (t : ℝ) ^ 3 + 448 * (t : ℝ) ^ 2 * (u : ℝ) + 4848 * (t : ℝ) * (u : ℝ) ^ 2 +
      10240 * (u : ℝ) ^ 3 + 144 * (t : ℝ) ^ 2 + 3136 * (t : ℝ) * (u : ℝ) +
      8992 * (u : ℝ) ^ 2 + 736 * (t : ℝ) + 4224 * (u : ℝ) + 768 := by positivity
  push_cast
  linear_combination hP

/-- **The envelope step**: the envelope `γ ≤ 2 / (m - 2 + d²)` passes through one step of the
recursion to `next d m γ ≤ 2 / (m + d²)`, for every gap `d ≥ 2` and every `m ≥ 2 d²`. -/
theorem next_le_envelope : ∀ d : ℕ, 2 ≤ d → ∀ m : ℕ, 2 * d ^ 2 ≤ m → ∀ γ : ℝ, 0 ≤ γ →
    γ ≤ 2 / ((m : ℝ) - 2 + (d : ℝ) ^ 2) → next d m γ ≤ 2 / ((m : ℝ) + (d : ℝ) ^ 2) := by
  intro d hd m hm γ h0 h1
  have hN := env_num_nonneg hd hm
  have hD : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : 2 * (d : ℝ) ^ 2 ≤ m := by exact_mod_cast hm
  have hD2 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hp2 : (0 : ℝ) < (m : ℝ) - 2 + (d : ℝ) ^ 2 := by linarith
  have hp4 : (0 : ℝ) < (m : ℝ) - 4 + (d : ℝ) ^ 2 := by linarith
  have hpa : (0 : ℝ) < (m : ℝ) + (d : ℝ) ^ 2 := by linarith
  have h1' : γ * ((m : ℝ) - 2 + (d : ℝ) ^ 2) ≤ 2 := (le_div_iff₀ hp2).1 h1
  have hγ1 : γ < 1 := by nlinarith
  have hg0 : 0 ≤ γ / (1 - γ) := div_nonneg h0 (by linarith)
  have hg : γ / (1 - γ) * ((m : ℝ) - 4 + (d : ℝ) ^ 2) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  have hQ : (0 : ℝ) < ((m : ℝ) ^ 2 - (d : ℝ) ^ 2) ^ 2 := by
    have : (d : ℝ) ^ 2 < (m : ℝ) ^ 2 := by nlinarith
    have : (m : ℝ) ^ 2 - (d : ℝ) ^ 2 ≠ 0 := by linarith
    positivity
  rw [next, div_le_div_iff₀ hQ hpa]
  have h3 := mul_le_mul_of_nonneg_left hg
    (show (0 : ℝ) ≤ (m : ℝ) ^ 2 * ((m : ℝ) - 2) ^ 2 * ((m : ℝ) + (d : ℝ) ^ 2) by positivity)
  have key : ((m : ℝ) ^ 2 * ((m : ℝ) - 2) ^ 2 * (γ / (1 - γ)) + (d : ℝ) ^ 4) *
      ((m : ℝ) + (d : ℝ) ^ 2) * ((m : ℝ) - 4 + (d : ℝ) ^ 2) ≤
      2 * ((m : ℝ) ^ 2 - (d : ℝ) ^ 2) ^ 2 * ((m : ℝ) - 4 + (d : ℝ) ^ 2) := by
    linear_combination h3 + hN
  exact le_of_mul_le_mul_right key hp4

end ExactGapFamilyTwo
