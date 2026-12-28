import ZarembaSeven.Glue

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The concatenation lift at the prime seven.

For words `u`, `g` the denominator of `u ++ g` is
`(mat u).q * (mat g).q + (mat u).b * (mat g).a`, and `(mat u).b` is prime to `(mat u).q`
because `det (mat u) = ± 1`. If `7 ^ k` divides the denominators of `u` and of `u ++ g`, it
divides `(mat g).a`, the numerator of `g` (`concat_lift`); for nonempty words with positive
letters the denominator of `u ++ g` then exceeds `den u * 7 ^ k`. Hence in a word whose
denominator is `7 ^ n` every proper prefix and every proper suffix has a denominator `d` with
`7 ^ k ∣ d → 2 * k + 1 ≤ n` (`prefix_valuation`, `suffix_valuation`): a word of level `k`
enters a word of a higher level only through a junction in the middle, from `k` to
`2 * k + 1` at least, never by appending a word on one side.

Decide sites: none. -/

theorem mat_append_q (u g : List ℕ) :
    (mat (u ++ g)).q = (mat u).q * (mat g).q + (mat u).b * (mat g).a := by
  rw [mat_append]; rfl

theorem isCoprime_mat_b_q (u : List ℕ) : IsCoprime (mat u).b (mat u).q := by
  have h := det_mat u
  simp only [det] at h
  rcases neg_one_pow_eq_or ℤ u.length with e | e <;> rw [e] at h
  · exact ⟨-(mat u).a, (mat u).s, by linear_combination h⟩
  · exact ⟨(mat u).a, -(mat u).s, by linear_combination -h⟩

/-- The concatenation lift: if `7 ^ k` divides the denominators of `u` and of `u ++ g`, it
divides the numerator `(mat g).a` of `g`. -/
theorem concat_lift (u g : List ℕ) (k : ℕ) (hu : (7 : ℤ) ^ k ∣ (mat u).q)
    (hw : (7 : ℤ) ^ k ∣ (mat (u ++ g)).q) : (7 : ℤ) ^ k ∣ (mat g).a := by
  rw [mat_append_q] at hw
  have h1 : (7 : ℤ) ^ k ∣ (mat u).b * (mat g).a := by
    have := dvd_sub hw (dvd_mul_of_dvd_left hu (mat g).q)
    simpa using this
  have hc : IsCoprime ((7 : ℤ) ^ k) (mat u).b :=
    ((isCoprime_mat_b_q u).of_isCoprime_of_dvd_right hu).symm
  exact hc.dvd_of_dvd_mul_left h1

theorem den_eq_mat_q (w : List ℕ) : (den w : ℤ) = (mat w).q := (mat_den w).1.symm

theorem one_le_mat_a (g : List ℕ) (hg0 : g ≠ []) (hg : Pos g) : 1 ≤ (mat g).a := by
  rcases g with _ | ⟨x, l⟩
  · exact absurd rfl hg0
  · have e : (mat (x :: l)).a = (mat l).q := rfl
    rw [e]
    rcases l with _ | ⟨y, m⟩
    · simp [mat]
    · obtain ⟨h1, h2, -⟩ := mat_bounds (y :: m) (List.cons_ne_nil _ _)
        fun z hz => hg z (List.mem_cons_of_mem _ hz)
      linarith

/-- In a word of denominator `7 ^ n` with positive letters, a proper prefix whose denominator
is divisible by `7 ^ k` has `2 * k + 1 ≤ n`. -/
theorem prefix_valuation (u g : List ℕ) (hu0 : u ≠ []) (hg0 : g ≠ []) (hu : Pos u) (hg : Pos g)
    (n k : ℕ) (hw : den (u ++ g) = 7 ^ n) (hk : 7 ^ k ∣ den u) : 2 * k + 1 ≤ n := by
  obtain ⟨bu1, buq, -, -, -⟩ := mat_bounds u hu0 hu
  obtain ⟨-, -, sg0, sga, agq⟩ := mat_bounds g hg0 hg
  have ag1 := one_le_mat_a g hg0 hg
  have hq : ((7 : ℤ) ^ n) = (mat u).q * (mat g).q + (mat u).b * (mat g).a := by
    rw [← mat_append_q, ← den_eq_mat_q, hw]; push_cast; ring
  have hku : (7 : ℤ) ^ k ∣ (mat u).q := by rw [← den_eq_mat_q]; exact_mod_cast hk
  have hqu : (7 : ℤ) ^ k ≤ (mat u).q := Int.le_of_dvd (by linarith) hku
  have hkn : k ≤ n := by
    by_contra hle
    have hlt : n < k := not_le.mp hle
    have h1 : (7 : ℤ) ^ n < 7 ^ k := pow_lt_pow_right₀ (by norm_num) hlt
    nlinarith
  have hkw : (7 : ℤ) ^ k ∣ (mat (u ++ g)).q := by
    rw [← den_eq_mat_q, hw]; push_cast; exact pow_dvd_pow 7 hkn
  have hga : (7 : ℤ) ^ k ≤ (mat g).a :=
    Int.le_of_dvd (by linarith) (concat_lift u g k hku hkw)
  have h7 : (0 : ℤ) < 7 ^ k := by positivity
  have hlt : (7 : ℤ) ^ (2 * k) < 7 ^ n := by
    rw [hq, show 2 * k = k + k by ring, pow_add]
    nlinarith
  have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℤ) < 7)).mp hlt
  omega

theorem den_reverse (w : List ℕ) : den w.reverse = den w := by
  have h : (den w.reverse : ℤ) = den w := by
    rw [den_eq_mat_q, den_eq_mat_q, mat_reverse]; rfl
  exact_mod_cast h

/-- In a word of denominator `7 ^ n` with positive letters, a proper suffix whose denominator
is divisible by `7 ^ k` has `2 * k + 1 ≤ n`. -/
theorem suffix_valuation (g u : List ℕ) (hu0 : u ≠ []) (hg0 : g ≠ []) (hu : Pos u) (hg : Pos g)
    (n k : ℕ) (hw : den (g ++ u) = 7 ^ n) (hk : 7 ^ k ∣ den u) : 2 * k + 1 ≤ n := by
  refine prefix_valuation u.reverse g.reverse (by simpa using hu0) (by simpa using hg0)
    (fun x hx => hu x (List.mem_reverse.mp hx)) (fun x hx => hg x (List.mem_reverse.mp hx)) n k
    ?_ (by rw [den_reverse]; exact hk)
  rw [← List.reverse_append, den_reverse, hw]

end ZarembaSeven
