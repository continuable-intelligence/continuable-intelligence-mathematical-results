import Mathlib

set_option autoImplicit false

/-!
# Diophantine condition

An irrational number that is not a Liouville number satisfies `κ / j ^ ν ≤ |i - lam * j|` for all
integers `i` and all `j ≥ 1`, with some `κ > 0` and `ν`; for `lam = √2 - 1` one may take `ν = 1`.
-/

namespace BarrierDegreeMargin

theorem exists_diophantine {lam : ℝ} (hirr : Irrational lam) (hL : ¬ Liouville lam) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∃ ν : ℕ, ∀ i : ℤ, ∀ j : ℕ, 1 ≤ j →
      κ / (j : ℝ) ^ ν ≤ |i - lam * j| := by
  unfold Liouville at hL
  push Not at hL
  obtain ⟨n, hn⟩ := hL
  set κ := min (Int.fract lam) (1 - Int.fract lam) with hκ
  have hf1 := Int.fract_lt_one lam
  have hf0 : 0 < Int.fract lam :=
    lt_of_le_of_ne (Int.fract_nonneg lam) fun h => by
      have h2 := Int.self_sub_floor lam
      rw [← h] at h2
      exact hirr ⟨⌊lam⌋, by push_cast; linarith⟩
  have hκ0 : 0 < κ := lt_min hf0 (by linarith)
  have hκ1 : κ ≤ 1 := (min_le_left _ _).trans hf1.le
  refine ⟨κ, hκ0, hκ1, n, fun i j hj => ?_⟩
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  rcases Nat.lt_or_ge 1 j with h | h
  · have hne : lam ≠ (i : ℝ) / ((j : ℤ) : ℝ) := by
      intro h
      exact hirr ⟨(i : ℚ) / (j : ℚ), by rw [h]; push_cast; rfl⟩
    have h1 := hn i j (by exact_mod_cast h) hne
    rw [Int.cast_natCast] at h1
    have h2 : |i - lam * j| = |lam - i / j| * j := by
      rw [← abs_of_pos hj0, ← abs_mul, abs_of_pos hj0, abs_sub_comm]
      congr 1
      field_simp
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [h2]
    calc κ / (j : ℝ) ^ n ≤ 1 / (j : ℝ) ^ n := by gcongr
      _ ≤ |lam - i / j| := h1
      _ ≤ |lam - i / j| * j := le_mul_of_one_le_right (abs_nonneg _) hj1
  · have hj' : j = 1 := le_antisymm h hj
    subst hj'
    simp only [Nat.cast_one, one_pow, div_one, mul_one]
    rw [hκ]
    have e := Int.self_sub_floor lam
    rcases le_or_gt i ⌊lam⌋ with hi | hi
    · have hi' : (i : ℝ) ≤ ⌊lam⌋ := by exact_mod_cast hi
      refine (min_le_left _ _).trans ?_
      rw [abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    · have hi' : (⌊lam⌋ : ℝ) + 1 ≤ i := by exact_mod_cast hi
      refine (min_le_right _ _).trans ?_
      exact le_trans (by linarith) (le_abs_self _)

theorem irrational_sqrt_two_sub_one : Irrational (√2 - 1) := by
  simpa using irrational_sqrt_two.sub_intCast 1

theorem not_liouville_sqrt_two_sub_one : ¬ Liouville (√2 - 1) := by
  intro h
  refine h.transcendental ?_
  have h1 : IsAlgebraic ℤ (√2 : ℝ) := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C 2, ?_, ?_⟩
    · exact Polynomial.X_pow_sub_C_ne_zero (by norm_num) 2
    · rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      simp
  exact h1.sub isAlgebraic_one

/-- The explicit condition for `√2 - 1`, with `ν = 1`. -/
theorem diophantine_sqrt_two_sub_one (i : ℤ) (j : ℕ) (hj : 1 ≤ j) :
    (1 / 4) / (j : ℝ) ≤ |i - (√2 - 1) * j| := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hs2 : √2 ≤ 3 / 2 := by nlinarith
  set u : ℝ := i - (√2 - 1) * j with hu
  have hu' : u = ((i + j : ℤ) : ℝ) - √2 * j := by rw [hu]; push_cast; ring
  have hprod : u * (u + 2 * √2 * j) = (((i + j) ^ 2 - 2 * j ^ 2 : ℤ) : ℝ) := by
    rw [hu']; push_cast; linear_combination (-(j : ℝ) ^ 2) * hs
  have hne : ((i + j) ^ 2 - 2 * (j : ℤ) ^ 2 : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hprod
    have hirr := irrational_sqrt_two.mul_natCast (m := j) (by omega)
    rcases mul_eq_zero.1 hprod with h | h
    · exact hirr ⟨((i + j : ℤ) : ℚ), by
        rw [hu'] at h; push_cast at h ⊢; linarith⟩
    · exact hirr ⟨((-(i + j) : ℤ) : ℚ), by
        rw [hu'] at h; push_cast at h ⊢; linarith⟩
  have hone : (1 : ℝ) ≤ |u * (u + 2 * √2 * j)| := by
    rw [hprod]; exact_mod_cast Int.one_le_abs hne
  rw [abs_mul] at hone
  rw [div_le_iff₀ (by linarith)]
  have h2 : |u + 2 * √2 * j| ≤ |u| + 3 * j := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * √2 * (j : ℝ))]
    nlinarith
  have h0 := abs_nonneg u
  rcases le_or_gt 1 |u| with h | h
  · nlinarith
  · have h3 : |u| * |u + 2 * √2 * j| ≤ |u| * (4 * j) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    linarith

end BarrierDegreeMargin
