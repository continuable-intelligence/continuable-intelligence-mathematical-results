import ZarembaSeven.NearCut

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The window of the band at the level `18` and `a = 4`, and the near cut of its smaller side.

* `band_four_side`, `band_four_core`: the integer law. If `e A d_V + B d_W = Q K` with units
  `e`, `d_V`, `d_W`, `K ≠ 0`, `147456 < Q`, `s ^ 2 Q < A B ≤ 12 s ^ 2 Q`, `2 ≤ s ≤ 4`, and `S`
  is the smaller of `A`, `B`, then `s ^ 2 ≤ S |K| ≤ 12 s ^ 2`.
* `band_four_window`: for a translate pair at the level `18` whose upper member is the square
  of a word of `7 ^ 9` and whose lower member, a word with letters from one to five, is a
  junction of two words of the level `4`, the smaller side `S` of `σ_u`, `s σ_v` has
  `s ^ 2 ≤ S |K| ≤ 12 s ^ 2`.
* `band_four_near`: the near cut of that side in the unreduced form `g = 1`:
  `W = W₁ ++ k :: W₂` with `S 7 ^ 4 = α q_j + β q_{j - 1}`, `|α| ≤ |β| ≤ S |K| ≤ 12 s ^ 2` and
  `|β| q_{W₂} + |α| a_{W₂} = |K| 7 ^ 4`.

Decide sites: none. -/

/-- The integer law of one side: `1 ≤ S ≤ L`, `|L - S| ≤ Q |K|` in the form `L ≤ Q |K| + S`,
`Q |K| ≤ L + S`, `|K| ≥ 1`, `147456 < Q` and `s ^ 2 Q < S L ≤ 12 s ^ 2 Q` with `2 ≤ s ≤ 4` give
`s ^ 2 ≤ S |K| ≤ 12 s ^ 2`. -/
theorem band_four_side (S L K Q s : ℤ) (hS1 : 1 ≤ S) (hSL : S ≤ L) (hQ : 147456 < Q)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hK1 : 1 ≤ |K|) (hup : Q * |K| ≤ L + S)
    (hdn : L ≤ Q * |K| + S) (hlo : s ^ 2 * Q < S * L) (hhi : S * L ≤ 12 * s ^ 2 * Q) :
    s ^ 2 ≤ S * |K| ∧ S * |K| ≤ 12 * s ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  have hS0 : 0 ≤ S := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℤ, X = S * |K| := ⟨_, rfl⟩
  have hSX : S * (Q * |K|) = Q * X := by rw [hX]; ring
  have h1 : S * (Q * |K|) ≤ S * (L + S) := mul_le_mul_of_nonneg_left hup hS0
  have h2 : S * L ≤ S * (Q * |K| + S) := mul_le_mul_of_nonneg_left hdn hS0
  rw [hSX] at h1
  rw [mul_add, hSX] at h2
  have hSS : S * S ≤ S * L := mul_le_mul_of_nonneg_left hSL hS0
  have hs16 : s ^ 2 ≤ 16 := by nlinarith
  have hcrude : Q * X ≤ Q * (24 * s ^ 2) := by nlinarith
  have hX24 : X ≤ 24 * s ^ 2 := le_of_mul_le_mul_left hcrude hQ0
  have hSX1 : S ≤ X := by
    rw [hX]
    have h := mul_le_mul_of_nonneg_left hK1 hS0
    linarith
  have hSq : S * S < Q := by nlinarith
  rw [← hX]
  constructor
  · have h3 : Q * s ^ 2 < Q * (X + 1) := by nlinarith
    have h4 : s ^ 2 < X + 1 := lt_of_mul_lt_mul_left h3 hQ0.le
    linarith
  · have h3 : Q * X < Q * (12 * s ^ 2 + 1) := by nlinarith
    have h4 : X < 12 * s ^ 2 + 1 := lt_of_mul_lt_mul_left h3 hQ0.le
    linarith

/-- The integer law of the band window: if `e A d_V + B d_W = Q K` with units `e`, `d_V`, `d_W`,
`A, B ≥ 1`, `K ≠ 0`, `147456 < Q`, `s ^ 2 Q < A B ≤ 12 s ^ 2 Q` and `2 ≤ s ≤ 4`, then the
smaller side `S` of `A`, `B` has `s ^ 2 ≤ S |K| ≤ 12 s ^ 2`. -/
theorem band_four_core (A B S K e dV dW s Q : ℤ) (hA : 1 ≤ A) (hB : 1 ≤ B) (hQ : 147456 < Q)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (he : e = 1 ∨ e = -1) (hdV : dV = 1 ∨ dV = -1)
    (hdW : dW = 1 ∨ dW = -1) (h : e * A * dV + B * dW = Q * K) (hK : K ≠ 0)
    (hlo : s ^ 2 * Q < A * B) (hhi : A * B ≤ 12 * s ^ 2 * Q) (hS : S = A ∨ S = B)
    (hSA : S ≤ A) (hSB : S ≤ B) : s ^ 2 ≤ S * |K| ∧ S * |K| ≤ 12 * s ^ 2 := by
  have hQ0 : 0 ≤ Q := by linarith
  obtain ⟨h1, h2⟩ := cut_value_sides A B Q K e dV dW (by linarith) (by linarith) hQ0 he hdV hdW h
  have h3 : Q * |K| ≤ A + B := by
    have hQK : Q * |K| = |Q * K| := by rw [abs_mul, abs_of_nonneg hQ0]
    rw [hQK, ← h, abs_le]
    rcases he with rfl | rfl <;> rcases hdV with rfl | rfl <;> rcases hdW with rfl | rfl <;>
      constructor <;> linarith
  have hK1 : 1 ≤ |K| := Int.one_le_abs hK
  rcases hS with hSA' | hSB'
  · rw [hSA'] at hSB ⊢
    exact band_four_side A B K Q s hA hSB hQ hs2 hs4 hK1 (by linarith) h2 hlo hhi
  · rw [hSB'] at hSA ⊢
    exact band_four_side B A K Q s hB hSA hQ hs2 hs4 hK1 (by linarith) h1 (by linarith)
      (by linarith)

/-- The window of the band at the level `18` and `a = 4`: for a translate pair whose upper member
is the square of a word of `7 ^ 9` and whose lower member `r`, a word with letters from one to
five, is a junction of two words of the level `4`, the smaller side `S` of `σ_u`, `s σ_v` has
`s ^ 2 ≤ S |K| ≤ 12 s ^ 2`. -/
theorem band_four_window (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε K S : ℤ)
    (hrL : Letters r) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18) (hs2 : 2 ≤ s)
    (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1) (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18)
    (hw : den w = 7 ^ 9) (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u)
    (hv : Letters v) (hqu : den u = su * 7 ^ 4) (hqv : den v = sv * 7 ^ 4) (hx : 1 ≤ x)
    (he : e = 1 ∨ e = -1) (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - 4))
    (hS : S = su ∨ S = s * sv) (hSu : S ≤ su) (hSv : S ≤ s * sv) :
    (s : ℤ) ^ 2 ≤ S * |K| ∧ S * |K| ≤ 12 * (s : ℤ) ^ 2 := by
  have hqp' : den p = 7 ^ (2 * 9) := by simpa using hqp
  have hqr' : den r = s * 7 ^ (2 * 9) := by simpa using hqr
  have hb' : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * 9) := by simpa using hb
  obtain ⟨hcut, -⟩ := mixed_left_row 9 4 (by norm_num) p r w u v s su sv z x e ε hqp' hqr' hb'
    hw hp hqu hqv hr
  rw [← hK] at hcut
  have hK0 : K ≠ 0 := cut_value_ne_zero_eighteen 4 (by norm_num) (by norm_num) p r w u v s su sv
    z x e ε K hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr hK
  obtain ⟨hqU, hsu1, -, -, -⟩ := level_word_facts 4 (by norm_num) u su hu hqu
  obtain ⟨hqV, hsv1, -, -, -⟩ := level_word_facts 4 (by norm_num) v sv hv hqv
  have hqR : (mat r).q = (s : ℤ) * 7 ^ 18 := mat_q_of_den hqr
  have hqU2 : 2 ≤ (mat u).q := by rw [hqU]; nlinarith
  have hqV2 : 2 ≤ (mat v).q := by rw [hqV]; nlinarith
  have hu0 : u ≠ [] := by
    rintro rfl
    simp [mat] at hqU2
  have hv0 : v ≠ [] := by
    rintro rfl
    simp [mat] at hqV2
  have hup := junction_letters_upper u v r x e hu hv hrL hqU2 hqV2 hx he hr
  have hwin := junction_letters_window u v r x e hu hv hrL hu0 hv0 hx he hr
  rw [hqR, hqU, hqV] at hup hwin
  have hs0 : (0 : ℤ) < s := by exact_mod_cast (show 0 < s by omega)
  have hP1 : (s : ℤ) * 7 ^ 9 < su * sv := by
    have e1 : (7 : ℤ) * ((su : ℤ) * 7 ^ 4 * ((sv : ℤ) * 7 ^ 4)) = 7 ^ 9 * ((su : ℤ) * sv) := by
      ring
    have e2 : (s : ℤ) * 7 ^ 18 = 7 ^ 9 * ((s : ℤ) * 7 ^ 9) := by ring
    rw [e1, e2] at hup
    exact lt_of_mul_lt_mul_left hup (by positivity)
  have hP2 : (su : ℤ) * sv ≤ 12 * ((s : ℤ) * 7 ^ 9) := by
    have e1 : (7 : ℤ) * ((su : ℤ) * 7 ^ 4 * ((sv : ℤ) * 7 ^ 4)) = 7 ^ 9 * ((su : ℤ) * sv) := by
      ring
    have e2 : (12 : ℤ) * ((s : ℤ) * 7 ^ 18) = 7 ^ 9 * (12 * ((s : ℤ) * 7 ^ 9)) := by ring
    rw [e1, e2] at hwin
    exact le_of_mul_le_mul_left hwin (by positivity)
  have hlo : (s : ℤ) ^ 2 * 7 ^ 9 < su * (s * sv) := by
    have h := mul_lt_mul_of_pos_left hP1 hs0
    linarith
  have hhi : (su : ℤ) * (s * sv) ≤ 12 * (s : ℤ) ^ 2 * 7 ^ 9 := by
    have h := mul_le_mul_of_nonneg_left hP2 hs0.le
    linarith
  have hB1 : (1 : ℤ) ≤ (s : ℤ) * sv := by nlinarith
  exact band_four_core su (s * sv) S K e (det (mat v)) (det (mat w)) s (7 ^ 9) hsu1 hB1
    (by norm_num) (by exact_mod_cast hs2) (by exact_mod_cast hs4) he (det_mat_unit v)
    (det_mat_unit w) hcut hK0 hlo hhi hS hSu hSv

/-- The near cut of the smaller side at the level `18` and `a = 4`: under the hypotheses of
`band_four_window` with `W` a word with letters from one to five, `s ^ 2 ≤ S |K| ≤ 12 s ^ 2`,
the side identity `S a_W - n 7 ^ 5 = t K` holds with `t = ± 1`, and `W = W₁ ++ k :: W₂` with
`S 7 ^ 4 = α q_{W₁ ++ [k]} + β q_{W₁}`, `n = α a_{W₁ ++ [k]} + β a_{W₁}`, `β ≠ 0`, `α β ≤ 0`,
`|α| ≤ |β| ≤ S |K|` and `|β| q_{W₂} + |α| a_{W₂} = |K| 7 ^ 4`. -/
theorem band_four_near (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε K S : ℤ)
    (hwL : Letters w) (hrL : Letters r) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18) (hw : den w = 7 ^ 9)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ 4) (hqv : den v = sv * 7 ^ 4) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v))
    (hK : K = s * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - 4))
    (hS : S = su ∨ S = s * sv) (hSu : S ≤ su) (hSv : S ≤ s * sv) :
    (s : ℤ) ^ 2 ≤ S * |K| ∧ S * |K| ≤ 12 * (s : ℤ) ^ 2 ∧
      ∃ n t : ℤ, (t = 1 ∨ t = -1) ∧ S * (mat w).a - n * 7 ^ (9 - 4) = t * K ∧
        ∃ (w₁ : List ℕ) (k : ℕ) (w₂ : List ℕ) (α β : ℤ), w = w₁ ++ k :: w₂ ∧
          S * 7 ^ 4 = α * (mat (w₁ ++ [k])).q + β * (mat w₁).q ∧
          n = α * (mat (w₁ ++ [k])).a + β * (mat w₁).a ∧ β ≠ 0 ∧ α * β ≤ 0 ∧ |α| ≤ |β| ∧
          |β| ≤ S * |K| ∧ |β| * (mat w₂).q + |α| * (mat w₂).a = |K| * 7 ^ 4 := by
  obtain ⟨hlo, hhi⟩ := band_four_window p r w u v s su sv z x e ε K S hrL hqp hqr hs2 hs4 hε hb
    hw hp hu hv hqu hqv hx he hr hK hS hSu hSv
  have hqp' : den p = 7 ^ (2 * 9) := by simpa using hqp
  have hqr' : den r = s * 7 ^ (2 * 9) := by simpa using hqr
  have hb' : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * 9) := by simpa using hb
  have hK0 : K ≠ 0 := cut_value_ne_zero_eighteen 4 (by norm_num) (by norm_num) p r w u v s su sv
    z x e ε K hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr hK
  have hK1 : 1 ≤ |K| := Int.one_le_abs hK0
  obtain ⟨-, hsu1, -, -, -⟩ := level_word_facts 4 (by norm_num) u su hu hqu
  obtain ⟨-, hsv1, -, -, -⟩ := level_word_facts 4 (by norm_num) v sv hv hqv
  have hs1 : (1 : ℤ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hS1 : 1 ≤ S := by
    rcases hS with h | h
    · rw [h]; exact hsu1
    · rw [h]; nlinarith
  have hS0 : 0 ≤ S := by linarith
  have hs4' : (s : ℤ) ≤ 4 := by exact_mod_cast hs4
  have hSK : S ≤ S * |K| := by
    have h := mul_le_mul_of_nonneg_left hK1 hS0
    linarith
  have hs16 : (s : ℤ) ^ 2 ≤ 16 := by nlinarith
  have hqc : S * 7 ^ 4 < 7 ^ 9 := by
    have h192 : S ≤ 192 := by linarith
    norm_num
    linarith
  have hqw : (mat w).q = 7 ^ 9 := by rw [(mat_den w).1, hw]; push_cast
  obtain ⟨n, t, ht, hid⟩ : ∃ n t : ℤ, (t = 1 ∨ t = -1) ∧
      S * (mat w).a - n * 7 ^ (9 - 4) = t * K := by
    rcases hS with hS' | hS'
    · obtain ⟨n, hid, -⟩ := left_convergent_cut 9 4 (by norm_num) (by norm_num) p r w u v s su sv
        z x e ε K hwL hu hqp' hqr' hb' hw hp hqu hqv hr hK
      refine ⟨n, det (mat r) * det (mat u) * det (mat w), ?_, by rw [hS']; exact hid⟩
      rcases det_mat_unit r with h1 | h1 <;> rcases det_mat_unit u with h2 | h2 <;>
        rcases det_mat_unit w with h3 | h3 <;> norm_num [h1, h2, h3]
    · obtain ⟨hid, -⟩ := right_convergent_cut 9 4 (by norm_num) (by norm_num) w v s sv ε K hwL hv
        (by omega) hw hqv hK
      exact ⟨s * (mat v).a - ε * sv * 7 ^ 4, 1, Or.inl rfl, by rw [hS']; linear_combination hid⟩
  obtain ⟨w₁, k, w₂, α, β, h1, h2, h3, h4, h5, h6, h7, h8⟩ := near_cut_nine_four w hwL hqw S n K t
    1 (S * 7 ^ 4) n hS1 ht hid le_rfl (by ring) (by ring) hqc
  rw [one_pow, mul_one] at h8
  rw [one_mul] at h7
  exact ⟨hlo, hhi, n, t, ht, hid, w₁, k, w₂, α, β, h1, h2, h3, h4, h5, h6, h8, h7⟩

end ZarembaSeven
