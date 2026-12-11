import DualMeanValueTwo.RowThree

set_option autoImplicit false

/-!
# The modulus split for every pair

With `x = 1 - v`, `ζ = 1 - 1/v` and a diameter `D > 1`: `|x|² ≥ D Re x ⟺ |ζ|² ≤ D/(D-1) Re ζ`.
So the key inequality at `(k, m)` follows from `Re S_{k,m} ≥ 0` on the disk with diameter
`[0, D/(D-1)]` (tilted Fejér step, convexity criterion `conv_of_inner`, explicit choice `conv_of_a`)
and `|1 + S_{m,k}| ≥ 1` on the disk with diameter `[0, D]` (`key_of_split`). `statement_of_split`
and `statement_of_B` reduce `Statement` to the modulus bound for `k ≥ 4`, `m ≥ k + 2`.
-/

namespace DualMeanValueTwo

open Finset Complex

lemma tilt_nonneg (k m : ℕ) (R : ℝ) (hR : 0 ≤ R) (j : ℕ) : 0 ≤ tilt k m R j := by
  unfold tilt; positivity

/-- The ratio of consecutive tilted coefficients. -/
lemma tilt_succ (k m : ℕ) (R : ℝ) (j : ℕ) :
    tilt k m R (j + 1) = tilt k m R j * (R * ((m : ℝ) - j) / ((k : ℝ) + m - j)) := by
  rcases lt_or_ge j m with hj | hj
  · have h1 := Nat.choose_succ_right_eq m j
    have h2 := Nat.choose_succ_right_eq (k + m) j
    have c1 : ((m.choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1) = (m.choose j : ℝ) * ((m : ℝ) - j) := by
      rw [← Nat.cast_sub hj.le]; exact_mod_cast h1
    have c2 : (((k + m).choose (j + 1) : ℕ) : ℝ) * ((j : ℝ) + 1)
        = ((k + m).choose j : ℝ) * ((k : ℝ) + m - j) := by
      have : ((k : ℝ) + m - j) = ((k + m - j : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; exact_mod_cast h2
    have p1 : (0 : ℝ) < ((k + m).choose j : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have p2 : (0 : ℝ) < ((k + m).choose (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have p3 : (0 : ℝ) < (k : ℝ) + m - j := by
      have : (j : ℝ) < m := by exact_mod_cast hj
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    unfold tilt
    rw [pow_succ]
    have e1 : (m.choose (j + 1) : ℝ) = (m.choose j : ℝ) * ((m : ℝ) - j) / ((j : ℝ) + 1) := by
      field_simp; linarith [c1]
    have e2 : ((k + m).choose (j + 1) : ℝ)
        = ((k + m).choose j : ℝ) * ((k : ℝ) + m - j) / ((j : ℝ) + 1) := by
      field_simp; linarith [c2]
    rw [e1, e2]
    field_simp
  · rcases eq_or_lt_of_le hj with h | h
    · subst h
      rw [tilt_eq_zero k m R (m + 1) (by omega)]
      simp
    · rw [tilt_eq_zero k m R (j + 1) (by omega), tilt_eq_zero k m R j h, zero_mul]

/-- Tilted convexity criterion (all `k ≥ 2`, all `m`): the second differences of the tilted
coefficients are nonnegative as soon as
`(L + k)(L + k - 1) - 2 R L (L + k - 1) + R² L (L - 1) ≥ 0` for `0 ≤ L ≤ m - 1`. -/
theorem conv_of_inner (k m : ℕ) (hk : 2 ≤ k) (R : ℝ) (hR : 0 ≤ R)
    (hinner : ∀ L : ℝ, 0 ≤ L → L ≤ (m : ℝ) - 1 →
      0 ≤ (L + k) * (L + k - 1) - 2 * R * L * (L + k - 1) + R ^ 2 * L * (L - 1))
    (b : ℕ) : 0 ≤ tilt k m R (b + 1) - 2 * tilt k m R (b + 2) + tilt k m R (b + 3) := by
  rcases lt_or_ge b m with hb | hb
  · rw [show b + 3 = (b + 2) + 1 by ring, tilt_succ k m R (b + 2),
      show b + 2 = (b + 1) + 1 by ring, tilt_succ k m R (b + 1)]
    set e := tilt k m R (b + 1) with he
    have he0 : 0 ≤ e := tilt_nonneg k m R hR _
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hbR : (b : ℝ) + 1 ≤ m := by exact_mod_cast hb
    set L : ℝ := (m : ℝ) - 1 - b with hL
    have hL0 : 0 ≤ L := by rw [hL]; linarith
    have hLm : L ≤ (m : ℝ) - 1 := by rw [hL]; linarith [(Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
    have d1 : (k : ℝ) + m - ((b + 1 : ℕ) : ℝ) = L + k := by rw [hL]; push_cast; ring
    have d2 : (k : ℝ) + m - ((b + 1 + 1 : ℕ) : ℝ) = L + k - 1 := by rw [hL]; push_cast; ring
    have n1 : (m : ℝ) - ((b + 1 : ℕ) : ℝ) = L := by rw [hL]; push_cast; ring
    have n2 : (m : ℝ) - ((b + 1 + 1 : ℕ) : ℝ) = L - 1 := by rw [hL]; push_cast; ring
    rw [d1, d2, n1, n2]
    have q1 : 0 < L + k := by linarith
    have q2 : 0 < L + k - 1 := by linarith
    have key : e - 2 * (e * (R * L / (L + k)))
        + e * (R * L / (L + k)) * (R * (L - 1) / (L + k - 1))
        = e * (((L + k) * (L + k - 1) - 2 * R * L * (L + k - 1) + R ^ 2 * L * (L - 1))
          / ((L + k) * (L + k - 1))) := by
      field_simp
    rw [key]
    exact mul_nonneg he0 (div_nonneg (hinner L hL0 hLm) (by positivity))
  · rw [tilt_eq_zero k m R _ (by omega), tilt_eq_zero k m R _ (by omega),
      tilt_eq_zero k m R _ (by omega)]
    norm_num

/-- The split: if `Re S_{k,m} ≥ 0` on the disk with diameter `[0, D/(D-1)]` (through the tilted
convexity) and `|1 + S_{m,k}| ≥ 1` on the disk with diameter `[0, D]`, the key inequality holds at
every `v`. -/
theorem key_of_split (k m : ℕ) (D : ℝ) (hD : 1 < D)
    (hA : ∀ b, 0 ≤ tilt k m (D / (D - 1)) (b + 1) - 2 * tilt k m (D / (D - 1)) (b + 2)
      + tilt k m (D / (D - 1)) (b + 3))
    (hB : ∀ x : ℂ, Complex.normSq x ≤ D * x.re → 1 ≤ ‖1 + shiftedS m k x‖) (v : ℂ) :
    KeyAt k m v := by
  unfold KeyAt
  by_cases hd : Complex.normSq (1 - v) ≤ D * (1 - v).re
  · exact Or.inr (hB (1 - v) hd)
  · left
    rw [not_le] at hd
    have hv : v ≠ 0 := by
      rintro rfl
      simp at hd
      linarith
    have hn : 0 < Complex.normSq v := Complex.normSq_pos.mpr hv
    have hn' : Complex.normSq v = v.re * v.re + v.im * v.im := Complex.normSq_apply v
    have hd' : D * (1 - v.re) < Complex.normSq v - 2 * v.re + 1 := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im] at hd
      rw [hn']; nlinarith
    have hζ : Complex.normSq (1 - v⁻¹) ≤ D / (D - 1) * (1 - v⁻¹).re := by
      rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.inv_re, Complex.inv_im,
        Complex.one_re, Complex.one_im]
      set n := Complex.normSq v
      have e : (1 - v.re / n) * (1 - v.re / n) + (0 - -v.im / n) * (0 - -v.im / n)
          = 1 - 2 * (v.re / n) + (v.re * v.re + v.im * v.im) / (n * n) := by ring
      have e2 : (v.re * v.re + v.im * v.im) / (n * n) = 1 / n := by
        rw [← hn']; field_simp
      rw [e, e2]
      have hm1 : (0 : ℝ) < D - 1 := by linarith
      have key : D / (D - 1) * (1 - v.re / n) - (1 - 2 * (v.re / n) + 1 / n)
          = ((n - 2 * v.re + 1) - D * (1 - v.re)) / ((D - 1) * n) := by
        field_simp; ring
      have : 0 ≤ ((n - 2 * v.re + 1) - D * (1 - v.re)) / ((D - 1) * n) :=
        div_nonneg (by linarith) (by positivity)
      linarith
    have hre := re_shiftedS_nonneg_tilted k m _ (div_pos (by linarith) (by linarith)) hA _ hζ
    calc (1 : ℝ) ≤ (1 + shiftedS k m (1 - v⁻¹)).re := by
          rw [Complex.add_re, Complex.one_re]; linarith
      _ ≤ ‖1 + shiftedS k m (1 - v⁻¹)‖ := Complex.re_le_norm _

/-- The reduction of `Statement` to the split for `k ≥ 4`, `m ≥ k + 2` (all other pairs are closed:
`min ≤ 2`, `|k - m| ≤ 1`, `min = 3`). -/
theorem statement_of_split
    (H : ∀ k m : ℕ, 4 ≤ k → k + 2 ≤ m → ∃ D : ℝ, 1 < D ∧
      (∀ b, 0 ≤ tilt k m (D / (D - 1)) (b + 1) - 2 * tilt k m (D / (D - 1)) (b + 2)
        + tilt k m (D / (D - 1)) (b + 3)) ∧
      (∀ x : ℂ, Complex.normSq x ≤ D * x.re → 1 ≤ ‖1 + shiftedS m k x‖)) : Statement := by
  refine statement_of_key fun k m hk hm v _ _ => (?_ : KeyAt k m v)
  by_cases h2 : k ≤ 2 ∨ m ≤ 2
  · exact key_of_min_le_two k m hk hm h2 v
  by_cases hc : k ≤ m + 1 ∧ m ≤ k + 1
  · exact key_of_close k m hc.1 hc.2 v
  by_cases h3 : k = 3
  · subst h3; exact key_three m (by omega) v
  by_cases h3' : m = 3
  · subst h3'; exact key_swap k 3 v (key_three k (by omega) v⁻¹)
  rcases Nat.lt_or_ge (k + 1) m with hkm | hkm
  · obtain ⟨D, hD, hA, hB⟩ := H k m (by omega) hkm
    exact key_of_split k m D hD hA hB v
  · obtain ⟨D, hD, hA, hB⟩ := H m k (by omega) (by omega)
    exact key_swap k m v (key_of_split m k D hD hA hB v⁻¹)

/-- The tilted convexity at `R = 1 + a/(m-1)` from one inequality at the end point `L = m - 1`:
`a ≤ k` and `a² - 2ka - a²/(m-1) + k(k-1) ≥ 0`. -/
theorem conv_of_a (k m : ℕ) (hk : 2 ≤ k) (hm : 2 ≤ m) (a : ℝ) (ha : 0 < a) (hak : a ≤ k)
    (hend : 0 ≤ a ^ 2 - 2 * k * a - a ^ 2 / ((m : ℝ) - 1) + k * (k - 1)) (b : ℕ) :
    0 ≤ tilt k m (1 + a / ((m : ℝ) - 1)) (b + 1) - 2 * tilt k m (1 + a / ((m : ℝ) - 1)) (b + 2)
      + tilt k m (1 + a / ((m : ℝ) - 1)) (b + 3) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  refine conv_of_inner k m hk _ (by positivity) ?_ b
  intro L hL0 hLm
  set ε := a / ((m : ℝ) - 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεm : ε * ((m : ℝ) - 1) = a := by rw [hε]; field_simp
  have hend' :
      0 ≤ ε ^ 2 * ((m : ℝ) - 1) ^ 2 - (2 * k * ε + ε ^ 2) * ((m : ℝ) - 1) + k * (k - 1) := by
    have e1 : ε ^ 2 * ((m : ℝ) - 1) ^ 2 = a ^ 2 := by rw [← hεm]; ring
    have e2 : (2 * k * ε + ε ^ 2) * ((m : ℝ) - 1) = 2 * k * a + a ^ 2 / ((m : ℝ) - 1) := by
      rw [hε]; field_simp
    rw [e1, e2]; linarith
  have hexp : (L + k) * (L + k - 1) - 2 * (1 + ε) * L * (L + k - 1) + (1 + ε) ^ 2 * L * (L - 1)
      = ε ^ 2 * L ^ 2 - (2 * k * ε + ε ^ 2) * L + k * (k - 1) := by ring
  rw [hexp]
  have hdiff : ε ^ 2 * L ^ 2 - (2 * k * ε + ε ^ 2) * L
      - (ε ^ 2 * ((m : ℝ) - 1) ^ 2 - (2 * k * ε + ε ^ 2) * ((m : ℝ) - 1))
      = (((m : ℝ) - 1) - L) * (2 * k * ε + ε ^ 2 - ε ^ 2 * (L + ((m : ℝ) - 1))) := by ring
  have hfac : 0 ≤ 2 * k * ε + ε ^ 2 - ε ^ 2 * (L + ((m : ℝ) - 1)) := by
    have h1 : ε ^ 2 * (L + ((m : ℝ) - 1)) ≤ 2 * ε * a := by
      rw [← hεm]; nlinarith [mul_nonneg (mul_nonneg hε0 hε0) (sub_nonneg.mpr hLm)]
    nlinarith [mul_le_mul_of_nonneg_left hak (by positivity : (0 : ℝ) ≤ 2 * ε)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hLm) hfac]

/-- The reduction of `Statement` to one modulus bound: for every `k ≥ 4`, `m ≥ k + 2` some
`0 < a ≤ k` with `a² - 2ka - a²/(m-1) + k(k-1) ≥ 0` has `|1 + S_{m,k}(x)| ≥ 1` on the closed disk
with diameter `[0, 1 + (m-1)/a]`. -/
theorem statement_of_B
    (H : ∀ k m : ℕ, 4 ≤ k → k + 2 ≤ m → ∃ a : ℝ, 0 < a ∧ a ≤ k ∧
      0 ≤ a ^ 2 - 2 * k * a - a ^ 2 / ((m : ℝ) - 1) + k * (k - 1) ∧
      ∀ x : ℂ, Complex.normSq x ≤ (1 + ((m : ℝ) - 1) / a) * x.re → 1 ≤ ‖1 + shiftedS m k x‖) :
    Statement := by
  refine statement_of_split fun k m hk hkm => ?_
  obtain ⟨a, ha, hak, hend, hB⟩ := H k m hk hkm
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast (by omega : 2 ≤ m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hpos : 0 < ((m : ℝ) - 1) / a := by positivity
  refine ⟨1 + ((m : ℝ) - 1) / a, by linarith, ?_, hB⟩
  have hne : (m : ℝ) - 1 ≠ 0 := hm1.ne'
  have hane : a ≠ 0 := ha.ne'
  have hR : (1 + ((m : ℝ) - 1) / a) / (1 + ((m : ℝ) - 1) / a - 1) = 1 + a / ((m : ℝ) - 1) := by
    rw [show 1 + ((m : ℝ) - 1) / a - 1 = ((m : ℝ) - 1) / a by ring]
    field_simp
    ring
  rw [hR]
  exact conv_of_a k m (by omega) (by omega) a ha hak hend

end DualMeanValueTwo

