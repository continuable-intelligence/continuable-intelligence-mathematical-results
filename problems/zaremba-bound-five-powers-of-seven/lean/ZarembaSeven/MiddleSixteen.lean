import ZarembaSeven.FoldFractionGap

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The middle law of the fold value modulo sixteen, read on the continuants of a word of `7 ^ 4`.

In the open left cell `(2, 4)` the middle gap (`fold_middle_gap`) keeps the middle value
`(d - 4802) / (8 · 7 ^ 4)` away from every fraction `P' / R'` with `R' ≤ 7 ^ 4`. Let
`γ` be a word with `q_γ = 7 ^ 4` and `b_γ ≡ b_U (mod 7 ^ 4)`, `ε = det γ`. Then
`2 d ≡ ε a_γ (mod 7 ^ 4)`; with `2 d = ε a_γ + 7 ^ 4 (L + 4)` one has
`L ≡ 6 - ε a_γ (mod 16)`, and a fraction `p / q` with `16 ∣ L q + ε p` is the image of
`(R', P') = (q, (L q + ε p) / 16)`, where `2 ((d - 4802) R' - 8 · 7 ^ 4 P') = ε (a_γ q - 7 ^ 4 p)`.

* `middle_sixteen_gap`: one such fraction with `q |a_γ q - 7 ^ 4 p| ≤ 3400` excludes the value.
* `middle_eight_gap`: the grade `R' = 2 q`, `L q + ε p = 8 P` with `P` odd,
  `q |a_γ q - 7 ^ 4 p| ≤ 850`.
* `fold_middle_residue`: `2 d = ε a_γ + 7 ^ 4 (L + 4)` and `L = 6 - ε a_γ + 16 t`.
* `sixteen_dvd_of_unit_mul`, `eight_mul_of_unit_mul`: the identity carried through a unit.
* `middle_split_identity`: for `γ = W ++ c :: τ`,
  `det (c :: τ) (L q_W + ε a_W) = 6 b_τ - (6 b_γ + 1) q_τ + 16 Z`.
* `cut_inverse_rows`: `q_W det (c :: τ) = q_γ b_τ - b_γ q_τ` and
  `a_W det (c :: τ) = a_γ b_τ - s_γ q_τ`.
* `middle_sixteen_continuant`: every cut `γ = W ++ c :: τ` of a word with positive letters has
  `16 ∤ 6 b_τ - (6 b_γ + 1) q_τ`, and `8 ∤ 6 b_τ - (6 b_γ + 1) q_τ` when `c ≥ 3`.
* `middle_sixteen_convergent`: no convergent `a_W / q_W`, `q_W < 7 ^ 4`, has `16 ∣ L q_W + ε a_W`.
* `left_two_four_sixteen_law`: the law for the large member of a point of the left cell `(2, 4)`.
-/

/-- A fraction `p / q`, `1 ≤ q ≤ 7 ^ 4`, with `16 ∣ L q + ε p` and `q |a q - 7 ^ 4 p| ≤ 3400`
excludes the value `b_V / q_V` when `2 d = ε a + 7 ^ 4 (L + 4)`. -/
theorem middle_sixteen_gap (bU bV d k a ε L q p : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV)
    (hdk : (2 * bU + 7 ^ 4) * d - 8 * 7 ^ 4 * k = -1) (hε : ε * ε = 1)
    (hL : 2 * d = ε * a + 7 ^ 4 * (L + 4)) (hcop : IsCoprime q p) (h1 : 1 ≤ q)
    (h2 : q ≤ 7 ^ 4) (h16 : (16 : ℤ) ∣ L * q + ε * p)
    (hD : q * |a * q - 7 ^ 4 * p| ≤ 3400) : False := by
  obtain ⟨P, hP⟩ := h16
  obtain ⟨u, v, huv⟩ := hcop
  have hco : IsCoprime q P :=
    ⟨u - v * ε * L, 16 * v * ε, by linear_combination huv - v * ε * hP + v * p * hε⟩
  have hX : 2 * ((d - 4802) * q - 8 * 7 ^ 4 * P) = ε * (a * q - 7 ^ 4 * p) := by
    linear_combination q * hL + 2401 * hP
  have hε' : ε = 1 ∨ ε = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hε
  have habs : |2 * ((d - 4802) * q - 8 * 7 ^ 4 * P)| = |a * q - 7 ^ 4 * p| := by
    rw [hX]
    rcases hε' with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, abs_neg]
  rw [abs_mul, abs_two] at habs
  generalize hY : (d - 4802) * q - 8 * 7 ^ 4 * P = Y at habs
  have h2' : q ≤ 2401 := by
    have e : (7 : ℤ) ^ 4 = 2401 := by norm_num
    linarith
  apply fold_middle_gap bU bV d k q P w hw hV hq ha hdk hco h1 h2'
  rw [hY]
  have e : q * (2 * |Y|) = 2 * (q * |Y|) := by ring
  rw [← habs, e] at hD
  linarith

/-- The grade `R' = 2 q` of the middle gap: `L q + ε p = 8 P` with `P` odd, `2 q ≤ 7 ^ 4` and
`q |a q - 7 ^ 4 p| ≤ 850` exclude the value `b_V / q_V`. -/
theorem middle_eight_gap (bU bV d k a ε L q p P : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV)
    (hdk : (2 * bU + 7 ^ 4) * d - 8 * 7 ^ 4 * k = -1) (hε : ε * ε = 1)
    (hL : 2 * d = ε * a + 7 ^ 4 * (L + 4)) (hcop : IsCoprime q p) (h1 : 1 ≤ q)
    (h2 : 2 * q ≤ 7 ^ 4) (hP : L * q + ε * p = 8 * P) (hodd : P % 2 = 1)
    (hD : q * |a * q - 7 ^ 4 * p| ≤ 850) : False := by
  obtain ⟨u, v, huv⟩ := hcop
  have hco1 : IsCoprime q P :=
    ⟨u - v * ε * L, 8 * v * ε, by linear_combination huv - v * ε * hP + v * p * hε⟩
  obtain ⟨t, ht⟩ := int_odd_witness P hodd
  have hco2 : IsCoprime (2 : ℤ) P := ⟨-t, 1, by rw [ht]; ring⟩
  have hco : IsCoprime (2 * q) P := IsCoprime.mul_left hco2 hco1
  have hX : (d - 4802) * (2 * q) - 8 * 7 ^ 4 * P = ε * (a * q - 7 ^ 4 * p) := by
    linear_combination q * hL + 2401 * hP
  have hε' : ε = 1 ∨ ε = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hε
  have habs : |(d - 4802) * (2 * q) - 8 * 7 ^ 4 * P| = |a * q - 7 ^ 4 * p| := by
    rw [hX]
    rcases hε' with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, abs_neg]
  have h2' : 2 * q ≤ 2401 := by
    have e : (7 : ℤ) ^ 4 = 2401 := by norm_num
    linarith
  apply fold_middle_gap bU bV d k (2 * q) P w hw hV hq ha hdk hco (by linarith) h2'
  rw [habs]
  have e : 2 * q * |a * q - 7 ^ 4 * p| = 2 * (q * |a * q - 7 ^ 4 * p|) := by ring
  rw [e]
  linarith

/-- For a word `γ` with `q_γ = 7 ^ 4` and `b_γ ≡ b_U (mod 7 ^ 4)`, `ε = det γ`:
`2 d = ε a_γ + 7 ^ 4 (L + 4)` and `L = 6 - ε a_γ + 16 t` for some integers `L`, `t`. -/
theorem fold_middle_residue (bU d k : ℤ) (γ : List ℕ) (hb : bU % 4 = 1)
    (hdk : (2 * bU + 2401) * d - 19208 * k = -1) (hγ : (mat γ).q = 7 ^ 4)
    (hB : (7 ^ 4 : ℤ) ∣ (mat γ).b - bU) :
    ∃ L t : ℤ, 2 * d = det (mat γ) * (mat γ).a + 7 ^ 4 * (L + 4) ∧
      L = 6 - det (mat γ) * (mat γ).a + 16 * t := by
  obtain ⟨hd8, hd7⟩ := fold_inverse_residues bU d k hb hdk
  have hεu := det_mat_unit γ
  have hεε : det (mat γ) * det (mat γ) = 1 := by
    rcases hεu with h | h <;> rw [h] <;> norm_num
  have hdet : det (mat γ) = 7 ^ 4 * (mat γ).s - (mat γ).a * (mat γ).b := by
    simp only [det]
    rw [hγ]
  generalize det (mat γ) = ε at hεε hdet ⊢
  generalize (mat γ).a = a at hdet ⊢
  generalize (mat γ).b = b at hdet hB
  generalize (mat γ).s = s at hdet
  obtain ⟨x, hx⟩ := hB
  obtain ⟨y, hy⟩ := hd7
  have hcop : IsCoprime ((7 : ℤ) ^ 4) b :=
    ⟨ε * s, -(ε * a), by linear_combination hεε - ε * hdet⟩
  have hmul : (7 ^ 4 : ℤ) ∣ (2 * d - ε * a) * b :=
    ⟨2 * d * x + y - ε * s, by linear_combination 2 * d * hx + hy - ε * hdet + hεε⟩
  obtain ⟨M, hM⟩ := IsCoprime.dvd_of_dvd_mul_right hcop hmul
  generalize ε * a = e at hM ⊢
  have h16 : (16 : ℤ) ∣ M - 10 + e := by omega
  obtain ⟨t, ht⟩ := h16
  exact ⟨M - 4, t, by linear_combination hM, by linear_combination ht⟩

/-- The identity of a cut `γ = W ++ c :: τ` in the entries: with `δ = det (c :: τ)`,
`q_W δ = q_γ b_τ - b_γ q_τ`, `a_W δ = a_γ b_τ - s_γ q_τ`, `q_γ = 7 ^ 4`, `ε = det γ`,
`ε ^ 2 = 1` and `L = 6 - ε a_γ + 16 t`:
`δ (L q_W + ε a_W) = 6 b_τ - (6 b_γ + 1) q_τ + 16 Z`. -/
theorem middle_split_identity (q1 a1 qg bg ag sg δ s2 a2 ε L t : ℤ)
    (F1 : q1 * δ = qg * s2 - bg * a2) (F2 : a1 * δ = ag * s2 - sg * a2) (hq : qg = 7 ^ 4)
    (hε : ε = qg * sg - ag * bg) (hεε : ε * ε = 1) (hL : L = 6 - ε * ag + 16 * t) :
    δ * (L * q1 + ε * a1) = 6 * s2 - (6 * bg + 1) * a2 +
      16 * (900 * s2 - 150 * ε * ag * s2 + 150 * ε * sg * a2 + t * (7 ^ 4 * s2 - bg * a2)) := by
  subst hq hL
  linear_combination (6 - ε * ag + 16 * t) * F1 + ε * F2 + a2 * ε * hε - a2 * hεε

/-- A unit `δ` with `δ Y = X + 16 Z` carries `16 ∣ X` to `16 ∣ Y`. -/
theorem sixteen_dvd_of_unit_mul (δ X Y Z : ℤ) (hdd : δ * δ = 1) (hid : δ * Y = X + 16 * Z)
    (h : (16 : ℤ) ∣ X) : (16 : ℤ) ∣ Y := by
  obtain ⟨m, hm⟩ := h
  exact ⟨δ * (m + Z), by linear_combination -Y * hdd + δ * hid + δ * hm⟩

/-- A unit `δ` with `δ Y = X + 16 Z` carries `8 ∣ X` to `Y = 8 P`. -/
theorem eight_mul_of_unit_mul (δ X Y Z : ℤ) (hdd : δ * δ = 1) (hid : δ * Y = X + 16 * Z)
    (h : (8 : ℤ) ∣ X) : ∃ P, Y = 8 * P := by
  obtain ⟨m, hm⟩ := h
  exact ⟨δ * (m + 2 * Z), by linear_combination -Y * hdd + δ * hid + δ * hm⟩

/-- The rows of the inverse of the tail at a cut `γ = W ++ c :: τ`:
`q_W det (c :: τ) = q_γ b_τ - b_γ q_τ` and `a_W det (c :: τ) = a_γ b_τ - s_γ q_τ`. -/
theorem cut_inverse_rows (W τ : List ℕ) (c : ℕ) :
    (mat W).q * det (mat (c :: τ)) =
        (mat (W ++ c :: τ)).q * (mat τ).b - (mat (W ++ c :: τ)).b * (mat τ).q ∧
      (mat W).a * det (mat (c :: τ)) =
        (mat (W ++ c :: τ)).a * (mat τ).b - (mat (W ++ c :: τ)).s * (mat τ).q := by
  have hm : mat (c :: τ) =
      ⟨c * (mat τ).q + (mat τ).a, c * (mat τ).b + (mat τ).s, (mat τ).q, (mat τ).b⟩ := rfl
  rw [mat_append, hm]
  simp only [mul, det]
  constructor <;> ring

/-- The law on the continuants of a word `γ` of `7 ^ 4` with `b_γ ≡ b_U (mod 7 ^ 4)`: if no word
with letters at most five has the value `b_V / q_V` excluded by the middle gap, then every cut
`γ = W ++ c :: τ` has `16 ∤ 6 b_τ - (6 b_γ + 1) q_τ`, and `8 ∤ 6 b_τ - (6 b_γ + 1) q_τ` when
`c ≥ 3`. -/
theorem middle_sixteen_continuant (bU bV d k : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV) (hb : bU % 4 = 1)
    (hdk : (2 * bU + 2401) * d - 19208 * k = -1) (W τ : List ℕ) (c : ℕ)
    (hP : Pos (W ++ c :: τ)) (hγ : (mat (W ++ c :: τ)).q = 7 ^ 4)
    (hB : (7 ^ 4 : ℤ) ∣ (mat (W ++ c :: τ)).b - bU) :
    ¬ (16 : ℤ) ∣ 6 * (mat τ).b - (6 * (mat (W ++ c :: τ)).b + 1) * (mat τ).q ∧
      (3 ≤ c → ¬ (8 : ℤ) ∣ 6 * (mat τ).b - (6 * (mat (W ++ c :: τ)).b + 1) * (mat τ).q) := by
  obtain ⟨L, t, hL, hLt⟩ := fold_middle_residue bU d k (W ++ c :: τ) hb hdk hγ hB
  have hdk' : (2 * bU + 7 ^ 4) * d - 8 * 7 ^ 4 * k = -1 := by linear_combination hdk
  have hPW : Pos W := fun x hx => hP x (List.mem_append_left _ hx)
  have hPc : Pos (c :: τ) := fun x hx => hP x (List.mem_append_right _ hx)
  have hPt : Pos τ := fun x hx => hPc x (List.mem_cons_of_mem _ hx)
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hPc c List.mem_cons_self
  obtain ⟨hrow, hqrow⟩ := prefix_rows W (c :: τ)
  have hq1 := one_le_mat_q W hPW
  have hqt := one_le_mat_q τ hPt
  obtain ⟨hb1, -⟩ := b_le_q W hPW
  have hat : 0 ≤ (mat τ).a := by
    rw [(mat_den τ).2]
    positivity
  have hcopW : IsCoprime (mat W).q (mat W).a := (a_coprime_q W).symm
  have hδ := det_mat_unit W
  have hεε : det (mat (W ++ c :: τ)) * det (mat (W ++ c :: τ)) = 1 := by
    rcases det_mat_unit (W ++ c :: τ) with h | h <;> rw [h] <;> norm_num
  have hdd : det (mat (c :: τ)) * det (mat (c :: τ)) = 1 := by
    rcases det_mat_unit (c :: τ) with h | h <;> rw [h] <;> norm_num
  obtain ⟨F1, F2⟩ := cut_inverse_rows W τ c
  have hid := middle_split_identity (mat W).q (mat W).a (mat (W ++ c :: τ)).q
    (mat (W ++ c :: τ)).b (mat (W ++ c :: τ)).a (mat (W ++ c :: τ)).s (det (mat (c :: τ)))
    (mat τ).b (mat τ).q (det (mat (W ++ c :: τ))) L t F1 F2 hγ rfl hεε hLt
  have ha2 : (mat (c :: τ)).a = (mat τ).q := rfl
  have hq2 : (mat (c :: τ)).q = c * (mat τ).q + (mat τ).a := rfl
  rw [ha2] at hrow
  rw [ha2, hq2, hγ] at hqrow
  rw [hγ] at hrow
  have hrow' : (mat (W ++ c :: τ)).a * (mat W).q - 7 ^ 4 * (mat W).a =
      det (mat W) * (mat τ).q := by
    linear_combination hrow
  have habs : |(mat (W ++ c :: τ)).a * (mat W).q - 7 ^ 4 * (mat W).a| = (mat τ).q := by
    rw [hrow']
    have h0 : (0 : ℤ) ≤ (mat τ).q := by linarith
    rcases hδ with h | h <;> rw [h]
    · rw [one_mul, abs_of_nonneg h0]
    · rw [neg_one_mul, abs_neg, abs_of_nonneg h0]
  have e1 : 0 ≤ (mat W).q * (((c : ℤ) - 1) * (mat τ).q + (mat τ).a) :=
    mul_nonneg (by linarith) (by nlinarith)
  have e2 : 0 ≤ (mat W).b * (mat τ).q := mul_nonneg hb1 (by linarith)
  have hprod : (mat W).q * (mat τ).q ≤ 7 ^ 4 := by nlinarith
  have hq1le : (mat W).q ≤ 7 ^ 4 := by nlinarith
  have hD : (mat W).q * |(mat (W ++ c :: τ)).a * (mat W).q - 7 ^ 4 * (mat W).a| ≤ 3400 := by
    rw [habs]
    norm_num at hprod ⊢
    linarith
  have hgap16 : ¬ (16 : ℤ) ∣ L * (mat W).q + det (mat (W ++ c :: τ)) * (mat W).a :=
    fun h16 => middle_sixteen_gap bU bV d k (mat (W ++ c :: τ)).a (det (mat (W ++ c :: τ))) L
      (mat W).q (mat W).a w hw hV hq ha hdk' hεε hL hcopW hq1 hq1le h16 hD
  refine ⟨fun h16 => hgap16 (sixteen_dvd_of_unit_mul _ _ _ _ hdd hid h16), fun hc3 h8 => ?_⟩
  obtain ⟨P, hPe⟩ := eight_mul_of_unit_mul _ _ _ _ hdd hid h8
  rcases Int.emod_two_eq_zero_or_one P with h0 | h1'
  · obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero h0
    exact hgap16 ⟨r, by rw [hPe, hr]; ring⟩
  · have hc3' : (3 : ℤ) ≤ c := by exact_mod_cast hc3
    have e4 : 0 ≤ ((c : ℤ) - 3) * (mat τ).q := mul_nonneg (by linarith) (by linarith)
    have e3 : 0 ≤ (mat W).q * (((c : ℤ) - 3) * (mat τ).q + (mat τ).a) :=
      mul_nonneg (by linarith) (by linarith)
    have hprod3 : 3 * ((mat W).q * (mat τ).q) ≤ 7 ^ 4 := by linarith
    have hqq : (mat W).q ≤ (mat W).q * (mat τ).q := le_mul_of_one_le_right (by linarith) hqt
    have h2q : 2 * (mat W).q ≤ 7 ^ 4 := by linarith
    have hD8 : (mat W).q * |(mat (W ++ c :: τ)).a * (mat W).q - 7 ^ 4 * (mat W).a| ≤ 850 := by
      rw [habs]
      norm_num at hprod3 ⊢
      linarith
    exact middle_eight_gap bU bV d k (mat (W ++ c :: τ)).a (det (mat (W ++ c :: τ))) L
      (mat W).q (mat W).a P w hw hV hq ha hdk' hεε hL hcopW hq1 h2q hPe h1' hD8

/-- The convergent form: with `2 d = det γ a_γ + 7 ^ 4 (L + 4)`, no prefix `W` of `γ = W ++ c :: τ`
(a convergent `a_W / q_W` of `a_γ / 7 ^ 4` with `q_W < 7 ^ 4`) has `16 ∣ L q_W + det γ a_W`. -/
theorem middle_sixteen_convergent (bU bV d k : ℤ) (w : List ℕ) (hw : Letters w)
    (hV : 8 * 7 ^ 4 * bV = (2 * 7 ^ 4 * (2 * bU + 7 ^ 4) + 1) * (2 * 7 ^ 9 + 1) - 1)
    (hq : (mat w).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4) (ha : (mat w).a = bV) (hb : bU % 4 = 1)
    (hdk : (2 * bU + 2401) * d - 19208 * k = -1) (W τ : List ℕ) (c : ℕ)
    (hP : Pos (W ++ c :: τ)) (hγ : (mat (W ++ c :: τ)).q = 7 ^ 4)
    (hB : (7 ^ 4 : ℤ) ∣ (mat (W ++ c :: τ)).b - bU) (L : ℤ)
    (hL : 2 * d = det (mat (W ++ c :: τ)) * (mat (W ++ c :: τ)).a + 7 ^ 4 * (L + 4)) :
    ¬ (16 : ℤ) ∣ L * (mat W).q + det (mat (W ++ c :: τ)) * (mat W).a := by
  intro h16
  obtain ⟨L', t, hL', hLt⟩ := fold_middle_residue bU d k (W ++ c :: τ) hb hdk hγ hB
  have hLL : L' = L := by linarith
  subst hLL
  have hεε : det (mat (W ++ c :: τ)) * det (mat (W ++ c :: τ)) = 1 := by
    rcases det_mat_unit (W ++ c :: τ) with h | h <;> rw [h] <;> norm_num
  obtain ⟨F1, F2⟩ := cut_inverse_rows W τ c
  have hid := middle_split_identity (mat W).q (mat W).a (mat (W ++ c :: τ)).q
    (mat (W ++ c :: τ)).b (mat (W ++ c :: τ)).a (mat (W ++ c :: τ)).s (det (mat (c :: τ)))
    (mat τ).b (mat τ).q (det (mat (W ++ c :: τ))) L' t F1 F2 hγ rfl hεε hLt
  apply (middle_sixteen_continuant bU bV d k w hw hV hq ha hb hdk W τ c hP hγ hB).1
  obtain ⟨m, hm⟩ := h16
  generalize 900 * (mat τ).b - 150 * det (mat (W ++ c :: τ)) * (mat (W ++ c :: τ)).a * (mat τ).b +
      150 * det (mat (W ++ c :: τ)) * (mat (W ++ c :: τ)).s * (mat τ).q +
      t * (7 ^ 4 * (mat τ).b - (mat (W ++ c :: τ)).b * (mat τ).q) = Z at hid
  exact ⟨det (mat (c :: τ)) * m - Z, by linear_combination det (mat (c :: τ)) * hm - hid⟩

/-- If the large member `V = ⟨σ_v 7 ^ 4, b_V, a_V, s_V⟩` of a point of the left cell `(2, 4)` is a
word with letters at most five, then for every `d` with `(2 b_U + 7 ^ 4) d ≡ -1 (mod 8 · 7 ^ 4)`
and every word `γ = W ++ c :: τ` with positive letters, `q_γ = 7 ^ 4` and
`b_γ ≡ b_U (mod 7 ^ 4)`: `16 ∤ 6 b_τ - (6 b_γ + 1) q_τ`, and `8 ∤ 6 b_τ - (6 b_γ + 1) q_τ`
when `c ≥ 3`. -/
theorem left_two_four_sixteen_law (sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v : ℤ)
    (h : LeftCutPoint 2 4 1 2 1 sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v)
    (V : List ℕ) (hVL : Letters V) (hVm : mat V = ⟨sv * 7 ^ 4, bV, aV, sV⟩) :
    ∀ d k : ℤ, (2 * bU + 2401) * d - 19208 * k = -1 → ∀ (W τ : List ℕ) (c : ℕ),
      Pos (W ++ c :: τ) → (mat (W ++ c :: τ)).q = 7 ^ 4 →
      (7 ^ 4 : ℤ) ∣ (mat (W ++ c :: τ)).b - bU →
      ¬ (16 : ℤ) ∣ 6 * (mat τ).b - (6 * (mat (W ++ c :: τ)).b + 1) * (mat τ).q ∧
        (3 ≤ c → ¬ (8 : ℤ) ∣ 6 * (mat τ).b - (6 * (mat (W ++ c :: τ)).b + 1) * (mat τ).q) := by
  obtain ⟨hsv, -, -⟩ :=
    left_two_four_connector sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v h
  obtain ⟨hrow, hb⟩ :=
    left_two_four_reverse sv x e ε dU dV dW bU aU sU bV aV sV aW bW sW n p' u v h
  have hwL : Letters V.reverse := fun y hy => hVL y (List.mem_reverse.mp hy)
  have hwm : mat V.reverse = ⟨sv * 7 ^ 4, aV, bV, sV⟩ := by
    rw [mat_reverse, hVm]
    rfl
  have hq : (mat V.reverse).q = 2 * (2 * 7 ^ 9 + 1) * 7 ^ 4 := by
    simp [hwm, hsv]
  have ha : (mat V.reverse).a = bV := by
    simp [hwm]
  intro d k hdk W τ c hP hγ hB
  exact middle_sixteen_continuant bU bV d k V.reverse hwL hrow hq ha hb hdk W τ c hP hγ hB

end ZarembaSeven
