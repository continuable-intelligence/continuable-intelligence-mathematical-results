import ZarembaSeven.HeckeLetters
import ZarembaSeven.ConvergentCut

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The two fold junctions of the large member in the open left cell `(2, 4)`.

In the left cell `(2, 4)` the junction row fixes `σ_v = 2 N`, `(x, e) = (1, -1)` and
`8 · 7 ^ 4 b_V = (2 · 7 ^ 4 m + 1) N - 1` with `m = 2 b_U + 7 ^ 4`, `N = 2 · 7 ^ 9 + 1`, that is
`b_V / q_V = ρ + 7 / (8 N)` with `ρ = m / (8 · 7 ^ 4)`. The value `b_V / q_V` is the fold of `ρ`
with the constant `4` followed by the fold with the constant `8 / 7`; at each junction the value
comes close to one fraction, and a word with letters at most five keeps every other fraction
`p / q` at distance at least `1 / (7 q ^ 2)`.

* `letters_gap`: a word with letters at most five has `q_w ≤ 7 q |a_w q - p q_w|` for every
  fraction `p / q` in lowest terms other than its value.
* `left_two_four_connector`, `left_two_four_reverse`: in the left cell `(2, 4)`, `σ_v = 2 N`,
  `(x, e) = (1, -1)`, the value of `b_V` and `b_U ≡ 1 (mod 4)`.
* `fold_tail_gap`: the second junction; for `b_U = 4 t + 1`, `1501 ≤ t ≤ 2057`, the
  fraction `p₂ / q₂` with `q₂ = 2 · 7 ^ 4 (13 · 7 ^ 4 - 2 b_U) + 1` has
  `7 q₂ |b_V q₂ - p₂ q_V| < q_V`.
* `fold_dual_gap_neg`, `fold_dual_gap_pos`: the first junction; for
  `m h - 8 · 7 ^ 4 k = ∓ 1` with `1 ≤ h ≤ 6753`, resp. `1 ≤ h ≤ 1951`, the fraction `k / h`
  has `7 h |b_V h - k q_V| < q_V`.
* `left_two_four_fold_law`: if the large member `V` of a point of the left cell `(2, 4)` is
  a word with letters at most five then `b_U ≡ 1 (mod 4)`, `b_U ≤ 6001` and the inverse `d`
  of `-m` modulo `8 · 7 ^ 4` lies in `[6754, 17256]`.
* `hecke_pair_large_not_letters`: the large member of the point of `left_hecke_letters` is not a
  word with letters at most five. -/

/-- A word with letters at most five keeps every fraction `p / q` in lowest terms other than its
value at distance at least `1 / (7 q ^ 2)`: `q_w ≤ 7 q |a_w q - p q_w|`. -/
theorem letters_gap (w : List ℕ) (hw : Letters w) (q p : ℤ) (hq : 1 ≤ q) (hcop : IsCoprime q p)
    (hD : (mat w).a * q - p * (mat w).q ≠ 0)
    (h : 7 * q * |(mat w).a * q - p * (mat w).q| < (mat w).q) : False := by
  have hpos : Pos w := fun y hy => (hw y hy).1
  have hD1 : 1 ≤ |(mat w).a * q - p * (mat w).q| := Int.one_le_abs hD
  have h2 : 2 * q * |(mat w).a * q - p * (mat w).q| < (mat w).q := by nlinarith
  obtain ⟨w₁, w₂, rfl, hq₁, hp₁⟩ := legendre_prefix w hpos q p hq hcop h2
  rcases eq_or_ne w₂ [] with hw₂ | hw₂
  · subst hw₂
    rw [List.append_nil, hq₁, hp₁] at hD
    exact hD (by ring)
  · have hL₂ : Letters w₂ := fun y hy => hw y (List.mem_append_right _ hy)
    have hP₁ : Pos w₁ := fun y hy => hpos y (List.mem_append_left _ hy)
    have h6 := col_le_six w₂ hw₂ hL₂
    obtain ⟨-, hbq⟩ := b_le_q w₁ hP₁
    have ha2 : 0 ≤ (mat w₂).a := by
      rw [(mat_den w₂).2]
      positivity
    have hdet := det_mat_unit w₁
    simp only [det] at hdet
    rw [hq₁, hp₁] at hdet
    rw [hq₁] at hbq
    rw [mat_append] at h
    simp only [mul] at h
    rw [hq₁, hp₁] at h
    have hE : (p * (mat w₂).q + (mat w₁).s * (mat w₂).a) * q -
        p * (q * (mat w₂).q + (mat w₁).b * (mat w₂).a) =
        (mat w₂).a * (q * (mat w₁).s - p * (mat w₁).b) := by ring
    rw [hE] at h
    have habs : |(mat w₂).a * (q * (mat w₁).s - p * (mat w₁).b)| = (mat w₂).a := by
      rcases hdet with hd | hd <;> rw [hd] <;> simp [abs_of_nonneg ha2]
    rw [habs] at h
    have hq0 : (0 : ℤ) ≤ q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h6 hq0, mul_le_mul_of_nonneg_right hbq ha2]

/-- An odd integer is `2 c + 1`. -/
theorem int_odd_witness (b : ℤ) (h : b % 2 = 1) : ∃ c, b = 2 * c + 1 :=
  ⟨b / 2, by omega⟩

/-- An integer `≡ 1 (mod 4)` is `4 t + 1`. -/
theorem int_one_mod_four_witness (b : ℤ) (h : b % 4 = 1) : ∃ t, b = 4 * t + 1 :=
  ⟨b / 4, by omega⟩

/-- The value of `b_V` and its parity force `b_U ≡ 1 (mod 4)`. -/
theorem residue_of_reverse_row (bU bV : ℤ)
    (h1 : 19208 * bV = (4802 * (2 * bU + 2401) + 1) * 80707215 - 1) (h2 : bV % 2 = 1) :
    bU % 4 = 1 := by
  obtain ⟨c, rfl⟩ := int_odd_witness bV h2
  have h3 : (9604 : ℤ) * (3 * bU - 4 * (c - 20176803 * bU - 24222255002) + 1) = 9604 * 0 := by
    linear_combination (-1 : ℤ) * h1
  have h4 := mul_left_cancel₀ (by norm_num : (9604 : ℤ) ≠ 0) h3
  clear h1 h2 h3
  generalize c - 20176803 * bU - 24222255002 = z at h4
  omega

/-- `7 ^ 5` does not divide `2 · 7 ^ 9 + 1`. -/
theorem seven_pow_five_mul_ne (h : ℤ) (hD : (4 : ℤ) * 0 = 7 ^ 5 * h - (2 * 7 ^ 9 + 1)) : False := by
  norm_num at hD
  omega

/-- From `6001 < 4 t + 1 ≤ 8232`: `1501 ≤ t ≤ 2057`. -/
theorem four_mul_add_one_bounds (t : ℤ) (h1 : 6001 < 4 * t + 1) (h2 : 4 * t + 1 ≤ 8232) :
    1501 ≤ t ∧ t ≤ 2057 := by
  omega

/-- In the left cell `(2, 4)` the junction row and the windows give `σ_v = 2 N` and
`(x, e) = (1, -1)`. -/
theorem left_two_four_connector (sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v : ℤ)
    (h : LeftCutPoint 2 4 1 2 1 sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v) :
    sv = 2 * (2 * 7 ^ 9 + 1) ∧ x = 1 ∧ e = -1 := by
  simp only [LeftCutPoint] at h
  obtain ⟨h1, -, -, -, hx, hq, -, -, -, hη, -, -, -, -, hb0, hb1, hb2, hc0, hc1, hc2, -⟩ := h
  have hsv : sv = 2 * (2 * 7 ^ 9 + 1) := by linarith
  subst hsv
  clear h1
  have he : e = 1 ∨ e = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_neg_one (v := dV * dW) (by linear_combination hη)
  simp only [junctionMat, junction, Mat.mul, Mat.tr] at hq
  norm_num at hq hb1 hb2 hc1 hc2
  rcases he with rfl | rfl
  · exfalso
    norm_num at hq
    linarith
  · norm_num at hq
    exact ⟨rfl, le_antisymm (by linarith) hx, rfl⟩

/-- In the left cell `(2, 4)`: `8 · 7 ^ 4 b_V = (2 · 7 ^ 4 (2 b_U + 7 ^ 4) + 1) N - 1`, i.e.
`b_V / q_V = (2 b_U + 7 ^ 4) / (8 · 7 ^ 4) + 7 / (8 N)`, and `b_U ≡ 1 (mod 4)`. -/
theorem left_two_four_reverse (sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v : ℤ)
    (h : LeftCutPoint 2 4 1 2 1 sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v) :
    8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1 ∧ bU % 4 = 1 := by
  obtain ⟨hsv, hx, he⟩ :=
    left_two_four_connector sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v h
  simp only [LeftCutPoint] at h
  obtain ⟨-, -, hV, -, -, hq, -, -, -, hη, -⟩ := h
  subst hsv hx he
  simp only [junctionMat, junction, Mat.mul, Mat.tr] at hq
  have hrow : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1 := by
    linear_combination (-2 : ℤ) * hq
  refine ⟨hrow, ?_⟩
  have hdV : dV = 1 ∨ dV = -1 :=
    Int.eq_one_or_neg_one_of_mul_eq_one (v := dW) (by linear_combination -hη)
  simp only [det] at hV
  have hodd : bV % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one bV with h0 | h0
    · exfalso
      obtain ⟨c, hc⟩ : (2 : ℤ) ∣ bV := Int.dvd_of_emod_eq_zero h0
      have h2 : (2 : ℤ) ∣ dV := ⟨(2 * 7 ^ 9 + 1) * 7 ^ 4 * sV - aV * c, by rw [← hV, hc]; ring⟩
      rcases hdV with hd | hd <;> rw [hd] at h2 <;> norm_num at h2
    · exact h0
  exact residue_of_reverse_row bU bV (by linear_combination hrow) hodd

/-- The second junction: for `b_U = 4 t + 1` with `1501 ≤ t ≤ 2057` no word with letters at
most five has the value `b_V / q_V`. -/
theorem fold_tail_gap (t bV : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (8 * t + 2403) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV)
    (hlo : 1501 ≤ t) (hhi : t ≤ 2057) : False := by
  have hD : bV * (4802 * (31211 - 8 * t) + 1) -
      (-16 * t ^ 2 + 57616 * t + 18750010) * (2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) = 2 * t - 3601 := by
    have h8 : (8 * 7 ^ 4 : ℤ) * (bV * (4802 * (31211 - 8 * t) + 1) -
        (-16 * t ^ 2 + 57616 * t + 18750010) * (2 * (2 * 7 ^ 9 + 1) * 7 ^ 4)) =
        8 * 7 ^ 4 * (2 * t - 3601) := by
      linear_combination (4802 * (31211 - 8 * t) + 1) * hV
    exact mul_left_cancel₀ (by norm_num) h8
  apply letters_gap w hw (4802 * (31211 - 8 * t) + 1) (-16 * t ^ 2 + 57616 * t + 18750010)
  · linarith
  · exact ⟨16 * t ^ 2 - 19200 * t - 7210803, -(38416 * t - 57638407), by ring⟩
  · rw [ha, hq, hD]
    omega
  · rw [ha, hq, hD]
    rcases le_or_gt t 1800 with ht | ht
    · rw [abs_of_nonpos (by linarith)]
      have e1 : (0 : ℤ) ≤ -(2 * t - 3601) := by linarith
      have e2 : 4802 * (31211 - 8 * t) + 1 ≤ 92212807 := by linarith
      have e3 : -(2 * t - 3601) ≤ 599 := by linarith
      have hm := mul_le_mul e2 e3 e1 (by norm_num)
      norm_num
      nlinarith [hm]
    · rw [abs_of_pos (by linarith)]
      have e1 : (0 : ℤ) ≤ 2 * t - 3601 := by linarith
      have e2 : 4802 * (31211 - 8 * t) + 1 ≤ 80688007 := by linarith
      have e3 : 2 * t - 3601 ≤ 513 := by linarith
      have hm := mul_le_mul e2 e3 e1 (by norm_num)
      norm_num
      nlinarith [hm]

/-- The first junction, the inverse of `-m`: for `m h - 8 · 7 ^ 4 k = -1` with `1 ≤ h ≤ 6753` no
word with letters at most five has the value `b_V / q_V`. -/
theorem fold_dual_gap_neg (bU bV h k : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV)
    (hhk : (2 * bU + 7 ^ 4) * h - 8 * 7 ^ 4 * k = -1) (h1 : 1 ≤ h) (h2 : h ≤ 6753) : False := by
  have hD : 4 * (bV * h - k * (2 * (2 * 7 ^ 9 + 1) * 7 ^ 4)) = 7 ^ 5 * h - (2 * 7 ^ 9 + 1) := by
    have h8 : (2 * 7 ^ 4 : ℤ) * (4 * (bV * h - k * (2 * (2 * 7 ^ 9 + 1) * 7 ^ 4))) =
        2 * 7 ^ 4 * (7 ^ 5 * h - (2 * 7 ^ 9 + 1)) := by
      linear_combination h * hV + (2 * 7 ^ 4 * (2 * 7 ^ 9 + 1)) * hhk
    exact mul_left_cancel₀ (by norm_num) h8
  apply letters_gap w hw h k h1 ⟨-(2 * bU + 7 ^ 4), 8 * 7 ^ 4, by linear_combination -hhk⟩
  · rw [ha, hq]
    intro h0
    rw [h0] at hD
    exact seven_pow_five_mul_ne h hD
  · rw [ha, hq]
    have key : 7 * h * |7 ^ 5 * h - (2 * 7 ^ 9 + 1)| < 8 * (2 * 7 ^ 9 + 1) * 7 ^ 4 := by
      rcases le_or_gt h 4802 with hh | hh
      · rw [abs_of_neg (by linarith)]
        nlinarith [sq_nonneg ((2 * 7 ^ 9 + 1) - 2 * 7 ^ 5 * h)]
      · rw [abs_of_pos (by linarith)]
        have e1 : (0 : ℤ) ≤ 7 ^ 5 * h - (2 * 7 ^ 9 + 1) := by linarith
        have e3 : 7 ^ 5 * h - (2 * 7 ^ 9 + 1) ≤ 7 ^ 5 * 6753 - (2 * 7 ^ 9 + 1) := by linarith
        have hm := mul_le_mul h2 e3 e1 (by norm_num)
        nlinarith [hm]
    rw [← hD, abs_mul] at key
    norm_num at key ⊢
    nlinarith [key]

/-- The first junction, the inverse of `m`: for `m h - 8 · 7 ^ 4 k = 1` with `1 ≤ h ≤ 1951` no
word with letters at most five has the value `b_V / q_V`. -/
theorem fold_dual_gap_pos (bU bV h k : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV)
    (hhk : (2 * bU + 7 ^ 4) * h - 8 * 7 ^ 4 * k = 1) (h1 : 1 ≤ h) (h2 : h ≤ 1951) : False := by
  have hD : 4 * (bV * h - k * (2 * (2 * 7 ^ 9 + 1) * 7 ^ 4)) = 7 ^ 5 * h + (2 * 7 ^ 9 + 1) := by
    have h8 : (2 * 7 ^ 4 : ℤ) * (4 * (bV * h - k * (2 * (2 * 7 ^ 9 + 1) * 7 ^ 4))) =
        2 * 7 ^ 4 * (7 ^ 5 * h + (2 * 7 ^ 9 + 1)) := by
      linear_combination h * hV + (2 * 7 ^ 4 * (2 * 7 ^ 9 + 1)) * hhk
    exact mul_left_cancel₀ (by norm_num) h8
  apply letters_gap w hw h k h1 ⟨2 * bU + 7 ^ 4, -(8 * 7 ^ 4), by linear_combination hhk⟩
  · rw [ha, hq]
    intro h0
    rw [h0] at hD
    linarith
  · rw [ha, hq]
    have key : 7 * h * |7 ^ 5 * h + (2 * 7 ^ 9 + 1)| < 8 * (2 * 7 ^ 9 + 1) * 7 ^ 4 := by
      rw [abs_of_pos (by linarith)]
      have e1 : (0 : ℤ) ≤ 7 ^ 5 * h + (2 * 7 ^ 9 + 1) := by linarith
      have e3 : 7 ^ 5 * h + (2 * 7 ^ 9 + 1) ≤ 7 ^ 5 * 1951 + (2 * 7 ^ 9 + 1) := by linarith
      have hm := mul_le_mul h2 e3 e1 (by norm_num)
      nlinarith [hm]
    rw [← hD, abs_mul] at key
    norm_num at key ⊢
    nlinarith [key]

/-- If the large member `V = ⟨σ_v 7 ^ 4, b_V, a_V, s_V⟩` of a point of the left cell `(2, 4)`
is a word with letters at most five, then `b_U ≡ 1 (mod 4)`, `b_U ≤ 6001`, and every `d` with
`(2 b_U + 7 ^ 4) d ≡ -1 (mod 8 · 7 ^ 4)`, `1 ≤ d < 8 · 7 ^ 4`, lies in `[6754, 17256]`. -/
theorem left_two_four_fold_law (sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v : ℤ)
    (h : LeftCutPoint 2 4 1 2 1 sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v)
    (V : List ℕ) (hVL : Letters V) (hVm : mat V = ⟨sv * 7 ^ 4, bV, aV, sV⟩) :
    bU % 4 = 1 ∧ bU ≤ 6001 ∧ ∀ d k : ℤ, (2 * bU + 2401) * d - 19208 * k = -1 → 1 ≤ d →
      d < 19208 → 6754 ≤ d ∧ d ≤ 17256 := by
  obtain ⟨hsv, -, -⟩ :=
    left_two_four_connector sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v h
  obtain ⟨hrow, hres⟩ :=
    left_two_four_reverse sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v h
  have hwin : bU ≤ 8232 := by
    simp only [LeftCutPoint] at h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hb2, -⟩ := h
    norm_num at hb2
    linarith
  have hwL : Letters V.reverse := fun y hy => hVL y (List.mem_reverse.mp hy)
  have hwm : mat V.reverse = ⟨sv * 7 ^ 4, aV, bV, sV⟩ := by
    rw [mat_reverse, hVm]
    rfl
  have hq : (mat V.reverse).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4 := by
    simp [hwm, hsv]
  have ha : (mat V.reverse).a = bV := by
    simp [hwm]
  refine ⟨hres, ?_, ?_⟩
  · rcases le_or_gt bU 6001 with hle | hc
    · exact hle
    · exfalso
      obtain ⟨t, rfl⟩ := int_one_mod_four_witness bU hres
      obtain ⟨hlo, hhi⟩ := four_mul_add_one_bounds t hc hwin
      exact fold_tail_gap t bV V.reverse hwL (by linear_combination hrow) hq ha hlo hhi
  · intro d k hdk h1 h2
    constructor
    · rcases le_or_gt 6754 d with hle | hc
      · exact hle
      · exact (fold_dual_gap_neg bU bV d k V.reverse hwL hrow hq ha (by linear_combination hdk)
          h1 (by linarith)).elim
    · rcases le_or_gt d 17256 with hle | hc
      · exact hle
      · exact (fold_dual_gap_pos bU bV (19208 - d) (2 * bU + 2401 - k) V.reverse hwL hrow hq ha
          (by linear_combination -hdk) (by linarith) (by linarith)).elim

/-- The large member `V = ⟨161414430 · 7 ^ 4, 219745573843, 285622853093, 161949112480⟩` of the
point of `left_hecke_letters` (`b_U = 4245`) is not a word with letters at most five: with
`m = 10891`, `10891 · 1485 - 19208 · 842 = -1` and `1485 ≤ 6753`. -/
theorem hecke_pair_large_not_letters (V : List ℕ) (hVL : Letters V)
    (hVm : mat V = ⟨161414430 * 7 ^ 4, 219745573843, 285622853093, 161949112480⟩) : False := by
  have hwL : Letters V.reverse := fun y hy => hVL y (List.mem_reverse.mp hy)
  have hwm : mat V.reverse = ⟨161414430 * 7 ^ 4, 285622853093, 219745573843, 161949112480⟩ := by
    rw [mat_reverse, hVm]
    rfl
  exact fold_dual_gap_neg 4245 219745573843 1485 842 V.reverse hwL (by norm_num)
    (by simp [hwm]) (by simp [hwm]) (by norm_num) (by norm_num) (by norm_num)

end ZarembaSeven
