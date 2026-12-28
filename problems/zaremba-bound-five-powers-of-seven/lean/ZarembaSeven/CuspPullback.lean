import ZarembaSeven.PrefixValuation

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The cusp of the projective line modulo a power of seven, read along a word.

For words `w`, `g` the denominator of `w ++ g` pairs the row `(q, b)` of `mat w` with the
column `(den g, num g)` of `mat g`. The adjugate of `mat w` gives the column of `g` from the
column of `w ++ g` (`suffix_column`): when `N` divides `den (w ++ g)`, the column of `g` is
`λ (-b, q)` modulo `N` with `λ` prime to `N` (`suffix_column_cusp`), the point of the
projective line modulo `N` that `mat w` carries to the cusp `(0 : 1)`.

A one-sided extension of a word of denominator `j 7 ^ (a - 1)` never has the denominator `7 ^ a`
for `a ≥ 2` (`one_sided_ascent_empty`): by the concatenation lift a proper prefix or suffix of a
word of denominator `7 ^ a` whose denominator is divisible by `7 ^ k` has `2 k + 1 ≤ a`.

An insertion of a word `u` between `x` and `y` that keeps a divisor `N` of both denominators
makes the row of `x` a zero modulo `N` of the binary quadratic form of `mat u`, the form whose
zeros are the rows fixed by `mat u` (`middle_row_form`); modulo seven the characteristic
polynomial of `mat u` then has a root (`form_root_mod_seven`). For one letter `k` it is
`t ^ 2 - k t - 1`, without a root modulo seven at `k = 1, 3, 4` (`one_letter_ascent_empty`).

Decide sites: three, in `one_letter_char_no_root`, one fixed polynomial over `ZMod 7` each. -/

theorem pos_of_letters {w : List ℕ} (h : Letters w) : Pos w := fun x hx => (h x hx).1

theorem ne_nil_of_seven_dvd_den (w : List ℕ) (k : ℕ) (hk : 1 ≤ k) (h : 7 ^ k ∣ den w) :
    w ≠ [] := by
  rintro rfl
  have h1 : 7 ^ k ∣ 1 := by simpa [den] using h
  have h2 := Nat.le_of_dvd one_pos h1
  have h3 : 7 ^ 1 ≤ 7 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  omega

/-- A one-sided extension of a word whose denominator is divisible by `7 ^ k` never has the
denominator `7 ^ a` with `1 ≤ a ≤ 2 k`. -/
theorem den_append_ne_pow_seven (w u : List ℕ) (hw : Pos w) (hu : Pos u) (hu0 : u ≠ [])
    (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ 2 * k) (hd : 7 ^ k ∣ den w) : den (w ++ u) ≠ 7 ^ a := by
  intro h
  have hw0 : w ≠ [] := ne_nil_of_seven_dvd_den w k (by omega) hd
  have := prefix_valuation w u hw0 hu0 hw hu a k h hd
  omega

/-- The same on the left side. -/
theorem den_prepend_ne_pow_seven (u w : List ℕ) (hw : Pos w) (hu : Pos u) (hu0 : u ≠ [])
    (a k : ℕ) (ha : 1 ≤ a) (hak : a ≤ 2 * k) (hd : 7 ^ k ∣ den w) : den (u ++ w) ≠ 7 ^ a := by
  intro h
  have hw0 : w ≠ [] := ne_nil_of_seven_dvd_den w k (by omega) hd
  have := suffix_valuation u w hw0 hu0 hw hu a k h hd
  omega

/-- A word of denominator `j 7 ^ (a - 1)` with letters one to five, extended on either side by a
nonempty word with letters one to five, never has the denominator `7 ^ a` when `a ≥ 2`. -/
theorem one_sided_ascent_empty (a j : ℕ) (ha : 2 ≤ a) (w u : List ℕ) (hw : Letters w)
    (hu : Letters u) (hu0 : u ≠ []) (hd : den w = j * 7 ^ (a - 1)) :
    den (w ++ u) ≠ 7 ^ a ∧ den (u ++ w) ≠ 7 ^ a := by
  have hk : 7 ^ (a - 1) ∣ den w := by rw [hd]; exact Dvd.intro_left j rfl
  exact ⟨den_append_ne_pow_seven w u (pos_of_letters hw) (pos_of_letters hu) hu0 a (a - 1)
      (by omega) (by omega) hk,
    den_prepend_ne_pow_seven u w (pos_of_letters hw) (pos_of_letters hu) hu0 a (a - 1)
      (by omega) (by omega) hk⟩

theorem isCoprime_mat_q_a (w : List ℕ) : IsCoprime (mat w).q (mat w).a := by
  have h := det_mat w
  simp only [det] at h
  rcases neg_one_pow_eq_or ℤ w.length with e | e <;> rw [e] at h
  · exact ⟨(mat w).s, -(mat w).b, by linear_combination h⟩
  · exact ⟨-(mat w).s, (mat w).b, by linear_combination -h⟩

/-- The column of a suffix from the column of the whole word, through the adjugate of the
prefix. -/
theorem suffix_column (w g : List ℕ) :
    (mat g).q =
        (-1) ^ w.length * ((mat w).s * (mat (w ++ g)).q - (mat w).b * (mat (w ++ g)).a) ∧
      (mat g).a =
        (-1) ^ w.length * ((mat w).q * (mat (w ++ g)).a - (mat w).a * (mat (w ++ g)).q) := by
  have h := det_mat w
  simp only [det] at h
  have h2 : ((-1 : ℤ) ^ w.length) ^ 2 = 1 := by
    rcases neg_one_pow_eq_or ℤ w.length with e | e <;> rw [e] <;> norm_num
  rw [mat_append]
  simp only [mul]
  constructor
  · linear_combination (-(-1 : ℤ) ^ w.length * (mat g).q) * h + (-(mat g).q) * h2
  · linear_combination (-(-1 : ℤ) ^ w.length * (mat g).a) * h + (-(mat g).a) * h2

/-- Modulo a divisor `N` of the denominator of `w ++ g` the column of `g` is `λ (-b, q)` for
the row `(q, b)` of `mat w`, with `λ = (-1) ^ |w| num (w ++ g)` prime to `N`. -/
theorem suffix_column_cusp (w g : List ℕ) (N : ℤ) (hN : N ∣ (mat (w ++ g)).q) :
    N ∣ (mat g).q + (-1) ^ w.length * (mat (w ++ g)).a * (mat w).b ∧
    N ∣ (mat g).a - (-1) ^ w.length * (mat (w ++ g)).a * (mat w).q ∧
    IsCoprime ((-1) ^ w.length * (mat (w ++ g)).a) N := by
  obtain ⟨h1, h2⟩ := suffix_column w g
  refine ⟨?_, ?_, ?_⟩
  · have e : (mat g).q + (-1) ^ w.length * (mat (w ++ g)).a * (mat w).b
        = (-1) ^ w.length * (mat w).s * (mat (w ++ g)).q := by rw [h1]; ring
    rw [e]; exact Dvd.dvd.mul_left hN _
  · have e : (mat g).a - (-1) ^ w.length * (mat (w ++ g)).a * (mat w).q
        = -((-1) ^ w.length * (mat w).a) * (mat (w ++ g)).q := by rw [h2]; ring
    rw [e]; exact Dvd.dvd.mul_left hN _
  · have hc : IsCoprime (mat (w ++ g)).a N :=
      (isCoprime_mat_q_a (w ++ g)).symm.of_isCoprime_of_dvd_right hN
    exact IsCoprime.mul_left (isCoprime_one_left.neg_left.pow_left) hc

/-- The binary quadratic form of a matrix `[[q, b], [a, s]]` on a row `(p₁, p₂)`: the
determinant of the row and its image under the matrix. -/
def rowForm (U : Mat) (p₁ p₂ : ℤ) : ℤ := U.b * p₁ ^ 2 + (U.s - U.q) * p₁ * p₂ - U.a * p₂ ^ 2

/-- An insertion of `u` between `x` and `y` that keeps a divisor `N` of the denominators
makes the row of `x` a zero of the form of `mat u` modulo `N`. -/
theorem middle_row_form (x u y : List ℕ) (N : ℤ) (h1 : N ∣ (mat (x ++ y)).q)
    (h2 : N ∣ (mat (x ++ u ++ y)).q) : N ∣ rowForm (mat u) (mat x).q (mat x).b := by
  obtain ⟨α, β, hab⟩ := isCoprime_mat_q_a y
  rw [mat_append] at h1
  rw [mat_append, mat_append] at h2
  simp only [mul] at h1 h2
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  refine ⟨(α * ((mat x).q * (mat u).b + (mat x).b * (mat u).s)
      - β * ((mat x).q * (mat u).q + (mat x).b * (mat u).a)) * c₁
      + (β * (mat x).q - α * (mat x).b) * c₂, ?_⟩
  simp only [rowForm]
  linear_combination (-((mat u).b * (mat x).q ^ 2 + ((mat u).s - (mat u).q) * (mat x).q * (mat x).b
      - (mat u).a * (mat x).b ^ 2)) * hab
    + (α * ((mat x).q * (mat u).b + (mat x).b * (mat u).s)
      - β * ((mat x).q * (mat u).q + (mat x).b * (mat u).a)) * hc₁
    + (β * (mat x).q - α * (mat x).b) * hc₂

/-- From the level `a - 1` to the level `a` by an insertion: the row of the prefix is a zero
of the form of the inserted word modulo `7 ^ (a - 1)`. -/
theorem middle_ascent_form (a j : ℕ) (x u y : List ℕ) (hd : den (x ++ y) = j * 7 ^ (a - 1))
    (h : den (x ++ u ++ y) = 7 ^ a) :
    (7 : ℤ) ^ (a - 1) ∣ rowForm (mat u) (mat x).q (mat x).b := by
  refine middle_row_form x u y _ ?_ ?_
  · rw [← den_eq_mat_q, hd]; push_cast; exact Dvd.intro_left _ rfl
  · rw [← den_eq_mat_q, h]; push_cast; exact pow_dvd_pow 7 (Nat.sub_le a 1)

/-- A zero modulo seven of the form of `U` on a row prime to seven gives a root modulo seven of
the characteristic polynomial of `U`. -/
theorem form_root_mod_seven (U : Mat) (p₁ p₂ : ℤ) (hp : IsCoprime p₁ p₂)
    (h : (7 : ℤ) ∣ rowForm U p₁ p₂) :
    ∃ t : ZMod 7, t ^ 2 - ((U.q + U.s : ℤ) : ZMod 7) * t + ((det U : ℤ) : ZMod 7) = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have h0 : ((rowForm U p₁ p₂ : ℤ) : ZMod 7) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mpr (by exact_mod_cast h)
  obtain ⟨α, β, hab⟩ := hp
  have h1 : ((α * p₁ + β * p₂ : ℤ) : ZMod 7) = 1 := by rw [hab]; simp
  simp only [rowForm] at h0
  simp only [det]
  push_cast at h0 h1 ⊢
  by_cases hp1 : (p₁ : ZMod 7) = 0
  · have hp2 : (p₂ : ZMod 7) ≠ 0 := by
      intro h2
      rw [hp1, h2] at h1
      simp at h1
    rw [hp1] at h0
    have hUa : (U.a : ZMod 7) = 0 := by
      have e : (U.a : ZMod 7) * (p₂ : ZMod 7) ^ 2 = 0 := by linear_combination -h0
      rcases mul_eq_zero.mp e with e | e
      · exact e
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp e) hp2
    refine ⟨(U.q : ZMod 7), ?_⟩
    rw [hUa]; ring
  · obtain ⟨z, hz⟩ : ∃ z : ZMod 7, (p₂ : ZMod 7) = z * p₁ :=
      ⟨p₂ * (p₁ : ZMod 7)⁻¹, by rw [_root_.mul_assoc, inv_mul_cancel₀ hp1, mul_one]⟩
    rw [hz] at h0
    have hq : (U.b : ZMod 7) + ((U.s : ZMod 7) - U.q) * z - U.a * z ^ 2 = 0 := by
      have e : (p₁ : ZMod 7) ^ 2 * ((U.b : ZMod 7) + ((U.s : ZMod 7) - U.q) * z - U.a * z ^ 2)
          = 0 := by linear_combination h0
      rcases mul_eq_zero.mp e with e | e
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp e) hp1
      · exact e
    refine ⟨(U.q : ZMod 7) + U.a * z, ?_⟩
    linear_combination (-(U.a : ZMod 7)) * hq

/-- From the level `a - 1` to the level `a`, `a ≥ 2`, by an insertion of `u`: the
characteristic polynomial of `mat u` has a root modulo seven. -/
theorem middle_ascent_root (a j : ℕ) (ha : 2 ≤ a) (x u y : List ℕ)
    (hd : den (x ++ y) = j * 7 ^ (a - 1)) (h : den (x ++ u ++ y) = 7 ^ a) :
    ∃ t : ZMod 7, t ^ 2 - (((mat u).q + (mat u).s : ℤ) : ZMod 7) * t
      + ((det (mat u) : ℤ) : ZMod 7) = 0 := by
  have hf := middle_ascent_form a j x u y hd h
  have h7 : (7 : ℤ) ∣ rowForm (mat u) (mat x).q (mat x).b :=
    (dvd_pow_self 7 (by omega : a - 1 ≠ 0)).trans hf
  exact form_root_mod_seven (mat u) _ _ (isCoprime_mat_b_q x).symm h7

/-- The characteristic polynomials of one letter `1`, `3`, `4` have no root modulo seven.
Decide sites: three, one fixed polynomial over `ZMod 7` each. -/
theorem one_letter_char_no_root :
    (∀ t : ZMod 7, t ^ 2 - 1 * t - 1 ≠ 0) ∧ (∀ t : ZMod 7, t ^ 2 - 3 * t - 1 ≠ 0) ∧
      (∀ t : ZMod 7, t ^ 2 - 4 * t - 1 ≠ 0) :=
  ⟨by decide, by decide, by decide⟩

/-- A word of denominator `7 ^ a`, `a ≥ 2`, is never one letter `1`, `3` or `4` inserted
anywhere into a word of denominator `j 7 ^ (a - 1)`. -/
theorem one_letter_ascent_empty (a j k : ℕ) (ha : 2 ≤ a) (hk : k = 1 ∨ k = 3 ∨ k = 4)
    (x y : List ℕ) (hd : den (x ++ y) = j * 7 ^ (a - 1)) : den (x ++ [k] ++ y) ≠ 7 ^ a := by
  intro h
  obtain ⟨t, ht⟩ := middle_ascent_root a j ha x [k] y hd h
  have e : mat [k] = ⟨k, 1, 1, 0⟩ := by ext <;> simp [mat]
  rw [e] at ht
  simp only [det] at ht
  obtain ⟨n₁, n₃, n₄⟩ := one_letter_char_no_root
  rcases hk with rfl | rfl | rfl <;> push_cast at ht
  · exact n₁ t (by linear_combination ht)
  · exact n₃ t (by linear_combination ht)
  · exact n₄ t (by linear_combination ht)

end ZarembaSeven
