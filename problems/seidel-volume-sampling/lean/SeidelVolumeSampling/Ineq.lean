import Mathlib

/-!
# Four inequalities for `a ≥ b ≥ c ≥ d > 0`

With `a = b + w`, `b = c + v`, `c = d + u` every inequality becomes a polynomial with nonnegative
coefficients in `d, u, v, w`.
-/

set_option autoImplicit false

namespace SeidelVolumeSampling

/-- The first elementary symmetric polynomial of four numbers. -/
def s1 (a b c d : ℝ) : ℝ := a + b + c + d

/-- The second elementary symmetric polynomial of four numbers. -/
def s2 (a b c d : ℝ) : ℝ := a * b + a * c + a * d + b * c + b * d + c * d

variable {a b c d k : ℝ}

theorem s2_pos (hd : 0 < d) (hcd : d ≤ c) (hbc : c ≤ b) (hab : b ≤ a) : 0 < s2 a b c d := by
  have : 0 < c := by linarith
  have : 0 < b := by linarith
  have : 0 < a := by linarith
  unfold s2
  positivity

theorem ineq_zero (hd : 0 < d) (hcd : d ≤ c) (hbc : c ≤ b) (hab : b ≤ a) (hk : k ≤ 0.382) :
    0 < a * s1 a b c d - k * s2 a b c d := by
  have h1 := mul_le_mul_of_nonneg_right hk (s2_pos hd hcd hbc hab).le
  refine lt_of_lt_of_le (b := a * s1 a b c d - 0.382 * s2 a b c d) ?_ (by linarith)
  unfold s1 s2
  obtain ⟨u, rfl⟩ := exists_add_of_le hcd
  obtain ⟨v, rfl⟩ := exists_add_of_le hbc
  obtain ⟨w, rfl⟩ := exists_add_of_le hab
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hw : 0 ≤ w := by linarith
  ring_nf
  positivity

theorem ineq_one (hd : 0 < d) (hcd : d ≤ c) (hbc : c ≤ b) (hab : b ≤ a) (hk : 0.381 ≤ k) :
    a * d * s1 a b c d ≤ (a + d) * (k * s2 a b c d) := by
  have h1 := mul_le_mul_of_nonneg_right hk (s2_pos hd hcd hbc hab).le
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ a + d by linarith)
  refine le_trans ?_ h2
  unfold s1 s2
  obtain ⟨u, rfl⟩ := exists_add_of_le hcd
  obtain ⟨v, rfl⟩ := exists_add_of_le hbc
  obtain ⟨w, rfl⟩ := exists_add_of_le hab
  have hu : 0 ≤ u := by linarith
  have hv : 0 ≤ v := by linarith
  have hw : 0 ≤ w := by linarith
  have h3 : 0 ≤ d * (0.37 * w - 0.7 * d) ^ 2 := by positivity
  refine le_of_sub_nonneg (h3.trans (le_of_sub_nonneg ?_))
  ring_nf
  positivity

theorem ineq_two (hd : 0 < d) (hcd : d ≤ c) (hbc : c ≤ b) (hab : b ≤ a) {E : ℝ}
    (h : a * b * s1 a b c d ≤ (a + b) * E) : (a + b) * (c + d) ≤ 2 * E := by
  have hm : 0 < a + b := by linarith
  have h2 : (a + b) * ((a + b) * (c + d)) ≤ (a + b) * (2 * E) := by
    have h3 : 0 ≤ 2 * (a * b * s1 a b c d) - (a + b) * ((a + b) * (c + d)) := by
      unfold s1
      obtain ⟨u, rfl⟩ := exists_add_of_le hcd
      obtain ⟨v, rfl⟩ := exists_add_of_le hbc
      obtain ⟨w, rfl⟩ := exists_add_of_le hab
      have hu : 0 ≤ u := by linarith
      have hv : 0 ≤ v := by linarith
      have hw : 0 ≤ w := by linarith
      ring_nf
      positivity
    linarith
  exact le_of_mul_le_mul_left h2 hm

/-- A function affine in `k` that is nonnegative at two points is nonnegative between them. -/
theorem affine_nonneg {A B : ℝ} (h1 : 0.381 ≤ k) (h2 : k ≤ 0.382) (hA : 0 ≤ A + 0.381 * B)
    (hB : 0 ≤ A + 0.382 * B) : 0 ≤ A + k * B := by
  have := mul_nonneg (sub_nonneg.mpr h2) hA
  have := mul_nonneg (sub_nonneg.mpr h1) hB
  nlinarith

theorem ineq_three (hd : 0 < d) (hcd : d ≤ c) (hbc : c ≤ b) (hab : b ≤ a) (h1 : 0.381 ≤ k)
    (h2 : k ≤ 0.382) (hk : k ^ 2 = 3 * k - 1) :
    a * c * (b + d) * s1 a b c d - k * s2 a b c d * (s2 a b c d + a * c - b * d) +
      (k * s2 a b c d) ^ 2 ≤ 0 := by
  have key : 0 ≤ (s2 a b c d ^ 2 - a * c * (b + d) * s1 a b c d) +
      k * (s2 a b c d * (a * c - b * d) - 2 * s2 a b c d ^ 2) := by
    apply affine_nonneg h1 h2
    all_goals
      unfold s1 s2
      obtain ⟨u, rfl⟩ := exists_add_of_le hcd
      obtain ⟨v, rfl⟩ := exists_add_of_le hbc
      obtain ⟨w, rfl⟩ := exists_add_of_le hab
      have hu : 0 ≤ u := by linarith
      have hv : 0 ≤ v := by linarith
      have hw : 0 ≤ w := by linarith
      ring_nf
      positivity
  rw [mul_pow, hk]
  linarith

theorem ineq_four (hd : 0 < d) (hcd : d ≤ c) (hbc : c ≤ b) (hab : b ≤ a) (h1 : 0.381 ≤ k)
    (h2 : k ≤ 0.382) (hk : k ^ 2 = 3 * k - 1) :
    (s2 a b c d - c * (b + d) - 2 * (k * s2 a b c d)) *
      (a * s1 a b c d - k * s2 a b c d) ≤ a * (k * s2 a b c d) * (a - c) := by
  have key : 0 ≤ (2 * s2 a b c d ^ 2 - (s2 a b c d - c * (b + d)) * (a * s1 a b c d)) +
      k * (a * s2 a b c d * (a - c) + (s2 a b c d - c * (b + d)) * s2 a b c d +
        2 * s2 a b c d * (a * s1 a b c d) - 6 * s2 a b c d ^ 2) := by
    apply affine_nonneg h1 h2
    all_goals
      unfold s1 s2
      obtain ⟨u, rfl⟩ := exists_add_of_le hcd
      obtain ⟨v, rfl⟩ := exists_add_of_le hbc
      obtain ⟨w, rfl⟩ := exists_add_of_le hab
      have hu : 0 ≤ u := by linarith
      have hv : 0 ≤ v := by linarith
      have hw : 0 ≤ w := by linarith
      ring_nf
      positivity
  have he : 2 * (k * s2 a b c d) * (k * s2 a b c d) = 2 * (3 * k - 1) * s2 a b c d ^ 2 := by
    rw [← hk]
    ring
  linarith [he]

/-- The parameter of the explicit orthogonal matrix. -/
theorem exists_split (hd : 0 < d) (hcd : d ≤ c) (hbc : c ≤ b) (hab : b ≤ a) (h1 : 0.381 ≤ k)
    (h2 : k ≤ 0.382) (hk : k ^ 2 = 3 * k - 1) :
    ∃ p, d ≤ p ∧ p ≤ b ∧ p * a * s1 a b c d ≤ (p + a) * (k * s2 a b c d) ∧
      (b + d - p) * c * s1 a b c d ≤ (b + d - p + c) * (k * s2 a b c d) ∧
      a * c + b * d + p * c + (b + d - p) * a ≤ 2 * (k * s2 a b c d) := by
  have hc : 0 < c := by linarith
  have hb : 0 < b := by linarith
  have ha : 0 < a := by linarith
  have hE : 0 < k * s2 a b c d := mul_pos (by linarith) (s2_pos hd hcd hbc hab)
  have hN := ineq_zero hd hcd hbc hab h2
  have hi1 := ineq_one hd hcd hbc hab h1
  have hi3 := ineq_three hd hcd hbc hab h1 h2 hk
  have hi4 := ineq_four hd hcd hbc hab h1 h2 hk
  have hs1 : s1 a b c d = a + b + c + d := rfl
  have hs2 : s2 a b c d = a * b + a * c + a * d + b * c + b * d + c * d := rfl
  set E := k * s2 a b c d
  have hs1p : 0 < s1 a b c d := by rw [hs1]; positivity
  rcases le_total (b * (a * s1 a b c d - E)) (a * E) with h | h
  · have hA : a * b * s1 a b c d ≤ (a + b) * E := by linarith
    refine ⟨b, by linarith, le_rfl, by linarith, ?_, ?_⟩
    · rw [add_sub_cancel_left]
      have hm : d * c * (a + b) ≤ a * b * (c + d) := by
        nlinarith [mul_le_mul hbc hcd hd.le hb.le, mul_pos hc hd, mul_pos hb hc, mul_pos ha hb,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbc hd.le) ha.le,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcd.trans (hbc.trans hab)) hc.le)
            hb.le,
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbc.trans hab) hd.le) hb.le]
      have h3 := mul_le_mul_of_nonneg_right hm hs1p.le
      have h4 := mul_le_mul_of_nonneg_left hA (show 0 ≤ c + d by linarith)
      refine le_of_mul_le_mul_left ?_ (show 0 < a + b by linarith)
      linarith
    · rw [add_sub_cancel_left]
      have := ineq_two hd hcd hbc hab hA
      linarith
  · set N := a * s1 a b c d - E with hNdef
    have hp : a * E / N * N = a * E := div_mul_cancel₀ _ hN.ne'
    set p := a * E / N
    refine ⟨p, ?_, ?_, ?_, ?_, ?_⟩
    · refine le_of_mul_le_mul_right ?_ hN
      rw [hp]
      linarith
    · exact le_of_mul_le_mul_right (by rw [hp]; exact h) hN
    · have : a * s1 a b c d = N + E := by rw [hNdef]; ring
      rw [mul_assoc, this, mul_add, hp]
      linarith
    · refine le_of_mul_le_mul_right ?_ hN
      have hq : (b + d - p) * N = (b + d) * N - a * E := by rw [sub_mul, hp]
      have : s1 a b c d * (a * c * (b + d) * s1 a b c d -
          E * (s2 a b c d + a * c - b * d) + E ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hs1p.le hi3
      have e1 : (b + d - p) * c * s1 a b c d * N = ((b + d) * N - a * E) * (c * s1 a b c d) := by
        rw [← hq]; ring
      have e2 : (b + d - p + c) * E * N = ((b + d) * N - a * E) * E + c * E * N := by
        rw [← hq]; ring
      rw [e1, e2, hNdef]
      rw [hs2, hs1] at this
      rw [hs1]
      linarith
    · refine le_of_mul_le_mul_right ?_ hN
      have hq : (b + d - p) * N = (b + d) * N - a * E := by rw [sub_mul, hp]
      have e1 : (a * c + b * d + p * c + (b + d - p) * a) * N =
          (a * c + b * d) * N + c * (a * E) + a * ((b + d) * N - a * E) := by
        rw [← hq, ← hp]; ring
      rw [e1]
      rw [hs2] at hi4
      linarith

end SeidelVolumeSampling
