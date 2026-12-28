import ZarembaSeven.FoldJunctionGap

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Every fraction near the fold value of the large member in the open left cell `(2, 4)`.

In the left cell `(2, 4)` the value `b_V / q_V`, `q_V = 2 N · 7 ^ 4`, `N = 2 · 7 ^ 9 + 1`, is
`ρ + 7 / (8 N)` with `ρ = m / (8 · 7 ^ 4)`, `m = 2 b_U + 7 ^ 4`. Let `k / d` be the neighbour of `ρ`
with `m d - 8 · 7 ^ 4 k = -1`. Every fraction `P / R` is the image of a fraction `P' / R'` under the
unimodular map `R = d R' - 8 · 7 ^ 4 P'`, `P = k R' - m P'`, and then
`4 (b_V R - P q_V) = 7 ^ 5 R - N R'` exactly. So the gap of a word with letters at most five reads
`7 R |7 ^ 5 R - N R'| ≥ 8 N · 7 ^ 4` for every coprime `(R', P')`: one inequality for the
prefix of `ρ`, both junctions, the middle value `(d - 4802) / (8 · 7 ^ 4)` and the tail. Near
`R = 4802 R'` it is the gap of the middle value.

* `fold_inverse_residues`: `d ≡ 5 (mod 8)` and `2 b_U d ≡ -1 (mod 7 ^ 4)`, so `d` is fixed by
  `b_U mod 7 ^ 4`.
* `fold_fraction_row`: `4 (b_V R - P q_V) = 7 ^ 5 R - N R'`.
* `fold_fraction_gap`: no word with letters at most five has the value `b_V / q_V` when
  `7 R |7 ^ 5 R - N R'| < 8 N · 7 ^ 4` for one coprime `(R', P')` with `R ≥ 1`.
* `fold_middle_gap`: the same for `1 ≤ R' ≤ 7 ^ 4` and `R' |(d - 4802) R' - 8 · 7 ^ 4 P'| ≤ 1700`.
* `left_two_four_fraction_law`, `left_two_four_middle_law`: the two laws for the large member of a
  point of the left cell `(2, 4)`.
* `quarter_point_fold_window`, `quarter_point_not_letters`: `b_U = 3601` (`m = 4 · 7 ^ 4 - 1`,
  `d = 4 · 7 ^ 4 + 1`) meets `b_U ≡ 1 (mod 4)`, `b_U ≤ 6001` and `6754 ≤ d ≤ 17256`, and the middle
  law at `P' / R' = 1 / 4` excludes it. -/

/-- The inverse `d` of `-(2 b_U + 7 ^ 4)` modulo `8 · 7 ^ 4` has `d ≡ 5 (mod 8)` and
`2 b_U d ≡ -1 (mod 7 ^ 4)` when `b_U ≡ 1 (mod 4)`. -/
theorem fold_inverse_residues (bU d k : ℤ) (hb : bU % 4 = 1)
    (hdk : (2 * bU + 2401) * d - 19208 * k = -1) :
    d % 8 = 5 ∧ (2401 : ℤ) ∣ 2 * bU * d + 1 := by
  refine ⟨?_, ⟨8 * k - d, by linear_combination hdk⟩⟩
  obtain ⟨t, rfl⟩ := int_one_mod_four_witness bU hb
  have h2 : 8 * (t * d) + 2403 * d - 19208 * k = -1 := by linear_combination hdk
  generalize t * d = z at h2
  omega

/-- The row of a fraction in the coordinates of the neighbour `k / d` of `ρ`:
`4 (b_V R - P q_V) = 7 ^ 5 R - N R'` with `R = d R' - 8 · 7 ^ 4 P'`, `P = k R' - m P'`. -/
theorem fold_fraction_row (bU bV d k R' P' : ℤ)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hdk : (2 * bU + 7 ^ 4) * d - 8 * 7 ^ 4 * k = -1) :
    4 * (bV * (d * R' - 8 * 7 ^ 4 * P') -
        (k * R' - (2 * bU + 7 ^ 4) * P') * (2 * (2 * 7 ^ 9 + 1) * 7 ^ 4)) =
      7 ^ 5 * (d * R' - 8 * 7 ^ 4 * P') - (2 * 7 ^ 9 + 1) * R' := by
  have h8 : (8 * 7 ^ 4 : ℤ) * (4 * (bV * (d * R' - 8 * 7 ^ 4 * P') -
        (k * R' - (2 * bU + 7 ^ 4) * P') * (2 * (2 * 7 ^ 9 + 1) * 7 ^ 4))) =
      8 * 7 ^ 4 * (7 ^ 5 * (d * R' - 8 * 7 ^ 4 * P') - (2 * 7 ^ 9 + 1) * R') := by
    linear_combination (4 * (d * R' - 8 * 7 ^ 4 * P')) * hV +
      (8 * 7 ^ 4 * (2 * 7 ^ 9 + 1) * R') * hdk
  exact mul_left_cancel₀ (by norm_num) h8

/-- The gap of a word with letters at most five in the coordinates of the neighbour `k / d` of `ρ`:
one coprime `(R', P')` with `R = d R' - 8 · 7 ^ 4 P' ≥ 1` and
`7 R |7 ^ 5 R - N R'| < 8 N · 7 ^ 4` excludes the value `b_V / q_V`. -/
theorem fold_fraction_gap (bU bV d k R' P' : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV)
    (hdk : (2 * bU + 7 ^ 4) * d - 8 * 7 ^ 4 * k = -1) (hcop : IsCoprime R' P')
    (hR : 1 ≤ d * R' - 8 * 7 ^ 4 * P')
    (hne : 7 ^ 5 * (d * R' - 8 * 7 ^ 4 * P') - (2 * 7 ^ 9 + 1) * R' ≠ 0)
    (h : 7 * (d * R' - 8 * 7 ^ 4 * P') *
        |7 ^ 5 * (d * R' - 8 * 7 ^ 4 * P') - (2 * 7 ^ 9 + 1) * R'| <
      8 * (2 * 7 ^ 9 + 1) * 7 ^ 4) : False := by
  have hrow := fold_fraction_row bU bV d k R' P' hV hdk
  obtain ⟨u, v, huv⟩ := hcop
  have hco : IsCoprime (d * R' - 8 * 7 ^ 4 * P') (k * R' - (2 * bU + 7 ^ 4) * P') :=
    ⟨-u * (2 * bU + 7 ^ 4) - v * k, u * (8 * 7 ^ 4) + v * d, by
      linear_combination huv - (u * R' + v * P') * hdk⟩
  generalize hX : bV * (d * R' - 8 * 7 ^ 4 * P') -
      (k * R' - (2 * bU + 7 ^ 4) * P') * (2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) = X at hrow
  have habs : |7 ^ 5 * (d * R' - 8 * 7 ^ 4 * P') - (2 * 7 ^ 9 + 1) * R'| = 4 * |X| := by
    rw [← hrow, abs_mul]
    norm_num
  rw [habs] at h
  apply letters_gap w hw (d * R' - 8 * 7 ^ 4 * P') (k * R' - (2 * bU + 7 ^ 4) * P') hR hco
  · rw [ha, hq, hX]
    intro h0
    apply hne
    rw [← hrow, h0, mul_zero]
  · rw [ha, hq, hX]
    generalize d * R' - 8 * 7 ^ 4 * P' = R at h ⊢
    linarith

/-- The middle form of the gap: for `1 ≤ R' ≤ 7 ^ 4` and
`R' |(d - 4802) R' - 8 · 7 ^ 4 P'| ≤ 1700` no word with letters at most five has the value
`b_V / q_V`. -/
theorem fold_middle_gap (bU bV d k R' P' : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV)
    (hdk : (2 * bU + 7 ^ 4) * d - 8 * 7 ^ 4 * k = -1) (hcop : IsCoprime R' P')
    (h1 : 1 ≤ R') (h2 : R' ≤ 2401)
    (h3 : R' * |(d - 4802) * R' - 8 * 7 ^ 4 * P'| ≤ 1700) : False := by
  have hRD : d * R' - 8 * 7 ^ 4 * P' = ((d - 4802) * R' - 8 * 7 ^ 4 * P') + 4802 * R' := by ring
  have hND : 7 ^ 5 * (d * R' - 8 * 7 ^ 4 * P') - (2 * 7 ^ 9 + 1) * R' =
      7 ^ 5 * ((d - 4802) * R' - 8 * 7 ^ 4 * P') - R' := by ring
  generalize hD : (d - 4802) * R' - 8 * 7 ^ 4 * P' = D at hRD hND h3
  have ha0 : 0 ≤ |D| := abs_nonneg D
  have hlo : -|D| ≤ D := neg_abs_le D
  have hhi : D ≤ |D| := le_abs_self D
  have haR : |D| ≤ 1700 := by
    have := mul_le_mul_of_nonneg_right h1 ha0
    linarith
  apply fold_fraction_gap bU bV d k R' P' w hw hV hq ha hdk hcop
  · rw [hRD]
    linarith
  · rw [hND]
    intro h0
    have hR' : R' = 7 ^ 5 * D := by linarith
    rcases le_or_gt D 0 with hD0 | hD0
    · linarith
    · have hD1 := Int.add_one_le_iff.mpr hD0
      linarith
  · rw [hND, hRD]
    have hb1 : |7 ^ 5 * D - R'| ≤ 7 ^ 5 * |D| + R' :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hb2 : D + 4802 * R' ≤ |D| + 4802 * R' := by linarith
    have hm := mul_le_mul hb2 hb1 (abs_nonneg _) (by linarith)
    have e1 : |D| * |D| ≤ 1700 * 1700 := mul_le_mul haR haR ha0 (by norm_num)
    have e2 : R' * R' ≤ 2401 * 2401 := mul_le_mul h2 h2 (by linarith) (by norm_num)
    have key : 7 * ((|D| + 4802 * R') * (7 ^ 5 * |D| + R')) < 8 * (2 * 7 ^ 9 + 1) * 7 ^ 4 := by
      linarith [e1, e2, h3]
    have h7 : 7 * (D + 4802 * R') * |7 ^ 5 * D - R'| =
        7 * ((D + 4802 * R') * |7 ^ 5 * D - R'|) := by ring
    rw [h7]
    linarith [hm, key]

/-- If the large member `V = ⟨σ_v 7 ^ 4, b_V, a_V, s_V⟩` of a point of the left cell `(2, 4)` is a
word with letters at most five, then every `d` with `(2 b_U + 7 ^ 4) d ≡ -1 (mod 8 · 7 ^ 4)` and
every coprime `(R', P')` with `R = d R' - 8 · 7 ^ 4 P' ≥ 1`, `7 ^ 5 R ≠ N R'` have
`7 R |7 ^ 5 R - N R'| ≥ 8 N · 7 ^ 4`. -/
theorem left_two_four_fraction_law (sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v : ℤ)
    (h : LeftCutPoint 2 4 1 2 1 sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v)
    (V : List ℕ) (hVL : Letters V) (hVm : mat V = ⟨sv * 7 ^ 4, bV, aV, sV⟩) :
    ∀ d k R' P' : ℤ, (2 * bU + 2401) * d - 19208 * k = -1 → IsCoprime R' P' →
      1 ≤ d * R' - 8 * 7 ^ 4 * P' →
      7 ^ 5 * (d * R' - 8 * 7 ^ 4 * P') - (2 * 7 ^ 9 + 1) * R' ≠ 0 →
      8 * (2 * 7 ^ 9 + 1) * 7 ^ 4 ≤ 7 * (d * R' - 8 * 7 ^ 4 * P') *
        |7 ^ 5 * (d * R' - 8 * 7 ^ 4 * P') - (2 * 7 ^ 9 + 1) * R'| := by
  obtain ⟨hsv, -, -⟩ :=
    left_two_four_connector sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v h
  obtain ⟨hrow, -⟩ :=
    left_two_four_reverse sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v h
  have hwL : Letters V.reverse := fun y hy => hVL y (List.mem_reverse.mp hy)
  have hwm : mat V.reverse = ⟨sv * 7 ^ 4, aV, bV, sV⟩ := by
    rw [mat_reverse, hVm]
    rfl
  have hq : (mat V.reverse).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4 := by
    simp [hwm, hsv]
  have ha : (mat V.reverse).a = bV := by
    simp [hwm]
  intro d k R' P' hdk hcop hR hne
  by_contra hlt
  exact fold_fraction_gap bU bV d k R' P' V.reverse hwL hrow hq ha (by linear_combination hdk)
    hcop hR hne (not_le.mp hlt)

/-- If the large member `V` of a point of the left cell `(2, 4)` is a word with letters at most
five, then the middle value `(d - 4802) / (8 · 7 ^ 4)` keeps every fraction `P' / R'` with
`1 ≤ R' ≤ 7 ^ 4` at distance: `R' |(d - 4802) R' - 19208 P'| > 1700`. -/
theorem left_two_four_middle_law (sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v : ℤ)
    (h : LeftCutPoint 2 4 1 2 1 sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v)
    (V : List ℕ) (hVL : Letters V) (hVm : mat V = ⟨sv * 7 ^ 4, bV, aV, sV⟩) :
    ∀ d k R' P' : ℤ, (2 * bU + 2401) * d - 19208 * k = -1 → IsCoprime R' P' → 1 ≤ R' →
      R' ≤ 2401 → 1700 < R' * |(d - 4802) * R' - 19208 * P'| := by
  obtain ⟨hsv, -, -⟩ :=
    left_two_four_connector sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v h
  obtain ⟨hrow, -⟩ :=
    left_two_four_reverse sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v h
  have hwL : Letters V.reverse := fun y hy => hVL y (List.mem_reverse.mp hy)
  have hwm : mat V.reverse = ⟨sv * 7 ^ 4, aV, bV, sV⟩ := by
    rw [mat_reverse, hVm]
    rfl
  have hq : (mat V.reverse).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4 := by
    simp [hwm, hsv]
  have ha : (mat V.reverse).a = bV := by
    simp [hwm]
  intro d k R' P' hdk hcop h1 h2
  by_contra hle
  exact fold_middle_gap bU bV d k R' P' V.reverse hwL hrow hq ha (by linear_combination hdk)
    hcop h1 h2 (by rw [show (8 : ℤ) * 7 ^ 4 = 19208 by norm_num]; exact not_lt.mp hle)

/-- The point `b_U = 3601` (`m = 4 · 7 ^ 4 - 1`, `d = 4 · 7 ^ 4 + 1`, `k = 2 · 7 ^ 4`) meets
`b_U ≡ 1 (mod 4)`, `b_U ≤ 6001` and `6754 ≤ d ≤ 17256`. -/
theorem quarter_point_fold_window :
    (3601 : ℤ) % 4 = 1 ∧ (3601 : ℤ) ≤ 6001 ∧
      (2 * 3601 + 2401) * 9605 - 19208 * 4802 = (-1 : ℤ) ∧ 6754 ≤ (9605 : ℤ) ∧
      (9605 : ℤ) ≤ 17256 := by
  norm_num

/-- At `b_U = 3601` no word with letters at most five has the value `b_V / q_V`: the middle value
`4803 / 19208` is within `1 / 19208` of `1 / 4`. -/
theorem quarter_point_not_letters (bV : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * 3601 + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV) : False :=
  fold_middle_gap 3601 bV 9605 4802 4 1 w hw hV hq ha (by norm_num) ⟨1, -3, by norm_num⟩
    (by norm_num) (by norm_num) (by norm_num)

end ZarembaSeven
