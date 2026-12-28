import ZarembaSeven.ConnectorOneMerge

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Translate pairs at an even level whose upper member is a square and whose lower member is a
junction at a lower level.

A translate pair at the level `2 c` is a word `p` of `7 ^ (2 c)` and a word `r` of `s 7 ^ (2 c)`,
`s ∈ {2, 3, 4}`, with `b_r = s b_p + ε 7 ^ (2 c)`, `ε = ± 1`. Let `p` be the square
`W [[z, -1], [1, 0]] Wᵀ` of a word `W` of `Q = 7 ^ c` and `r` the junction `U [[x, e], [1, 0]] Vᵀ`
of two words with letters from one to five and denominators `σ_u 7 ^ a`, `σ_v 7 ^ a`, `1 ≤ a ≤ c`.

* The square entry is exact, `b_p = Q (z a_W) - det W`. The end row of `r`
  (`junctionMat_end_right`) divided by `7 ^ a` is the cut identity
  `e σ_u det V + s σ_v det W = Q (s z a_W σ_v + ε Q σ_v - s a_V 7 ^ (c - a))` (`mixed_cut_core`).
* The cut value `e σ_u det V + s σ_v det W` is never zero: zero forces `σ_u = s σ_v` and
  `s 7 ^ (c - a) ∣ σ_v`, against the window `13 σ_u σ_v ≤ 42 s 7 ^ (2 c - 2 a)` of the row of
  `r.q`. So `7 ^ c ≤ σ_u + s σ_v` at every level `a` (`mixed_square_cut_law`).
* When `c + 3 ≤ 2 a` the window gives `σ_u + s σ_v ≤ s σ_u σ_v + 1 < 7 ^ c`: no such pair
  (`mixed_square_junction_pair_empty`, `mixed_square_pairs_empty`); at the level `18` this
  excludes the junctions at the levels `a = 6, 7, 8, 9` (`mixed_square_pairs_eighteen_empty`).

Decide sites: none. -/

/-- The integer law of a cut at the level `a`: with `Q = T R` (`T = 7 ^ a`, `R = 7 ^ (c - a)`),
the row of `r.q` divided by `T`, its windows, the end row divided by `T` and the exact square
entry `P_b = Q A - d_W` (`A = z a_W`, `s A` prime to `R`) give the window
`13 σ_u σ_v ≤ 42 s R ^ 2`, the cut identity and a nonzero cut value. -/
theorem mixed_cut_core (Q T R s ε e dW dV su sv x A aV Bu Bv Pb : ℤ) (hT : 0 < T) (hR : 0 < R)
    (hQ : Q = T * R) (hs2 : 2 ≤ s) (hsQ : IsCoprime s Q) (hAR : IsCoprime (s * A) R)
    (hε : ε = 1 ∨ ε = -1) (he : e = 1 ∨ e = -1) (hdW : dW = 1 ∨ dW = -1)
    (hdV : dV = 1 ∨ dV = -1) (hsu : 1 ≤ su) (hsv : 1 ≤ sv) (hx : 1 ≤ x)
    (hPb : Pb = Q * A - dW) (wu : su * T ≤ 6 * Bu) (wv0 : 0 ≤ Bv) (wv : 7 * Bv ≤ 6 * (sv * T))
    (hRow : x * su * sv * T + Bu * sv + e * su * Bv = s * Q * R)
    (hEnd : (s * Pb + ε * Q ^ 2) * sv = s * aV * Q * R + e * su * dV) :
    13 * (su * sv) ≤ 42 * s * R ^ 2 ∧
      e * su * dV + s * sv * dW = Q * (s * A * sv + ε * Q * sv - s * aV * R) ∧
      e * su * dV + s * sv * dW ≠ 0 := by
  have a1 : sv * (su * T) ≤ sv * (6 * Bu) := mul_le_mul_of_nonneg_left wu (by omega)
  have a2 : su * (7 * Bv) ≤ su * (6 * (sv * T)) := mul_le_mul_of_nonneg_left wv (by omega)
  have a3 : 0 ≤ su * Bv := mul_nonneg (by omega) wv0
  have a5 : 0 ≤ su * sv * T := mul_nonneg (mul_nonneg (by omega) (by omega)) hT.le
  have a4 : 0 ≤ (x - 1) * (su * sv * T) := mul_nonneg (by omega) a5
  have hwin : 13 * (su * sv) * T ≤ 42 * s * R ^ 2 * T := by
    calc 13 * (su * sv) * T ≤ 42 * (s * Q * R) := by rcases he with rfl | rfl <;> nlinarith
      _ = 42 * s * R ^ 2 * T := by rw [hQ]; ring
  have hP : 13 * (su * sv) ≤ 42 * s * R ^ 2 := le_of_mul_le_mul_right hwin hT
  have hid : e * su * dV + s * sv * dW = Q * (s * A * sv + ε * Q * sv - s * aV * R) := by
    linear_combination (-1 : ℤ) * hEnd + (s * sv) * hPb
  refine ⟨hP, hid, ?_⟩
  intro h0
  have hQ0 : 0 < Q := by rw [hQ]; exact mul_pos hT hR
  have hK : s * A * sv + ε * Q * sv - s * aV * R = 0 := by
    rw [h0] at hid
    exact (mul_eq_zero.1 hid.symm).resolve_left hQ0.ne'
  have hssv : 0 < s * sv := mul_pos (by omega) (by omega)
  have hsu_eq : su = s * sv := by
    rcases he with rfl | rfl <;> rcases hdV with rfl | rfl <;> rcases hdW with rfl | rfl <;>
      linarith
  have hsd : s ∣ sv := by
    have h1 : s ∣ Q * sv := by
      refine ⟨ε * (aV * R - A * sv), ?_⟩
      rcases hε with rfl | rfl
      · linear_combination hK
      · linear_combination (-1 : ℤ) * hK
    exact hsQ.dvd_of_dvd_mul_left h1
  have hRd : R ∣ sv := by
    have h1 : R ∣ s * A * sv := by
      refine ⟨s * aV - ε * T * sv, ?_⟩
      rw [hQ] at hK
      linear_combination hK
    exact hAR.symm.dvd_of_dvd_mul_left h1
  have hsRd : s * R ∣ sv := hAR.of_mul_left_left.mul_dvd hsd hRd
  have hle : s * R ≤ sv := Int.le_of_dvd (by omega) hsRd
  have h2R : 2 * R ≤ sv := by nlinarith
  have hsq : 2 * R * (2 * R) ≤ sv * sv := mul_le_mul h2R h2R (by omega) (by omega)
  have hs0 : 0 < s := by omega
  have hR2 : 0 < s * R ^ 2 := mul_pos hs0 (pow_pos hR 2)
  have hm : s * (2 * R * (2 * R)) ≤ s * (sv * sv) := mul_le_mul_of_nonneg_left hsq hs0.le
  rw [hsu_eq] at hP
  nlinarith

/-- A nonzero multiple of `Q` of the form `e σ_u d_V + s σ_v d_W` with signs `e, d_V, d_W = ± 1`
and `σ_u, s σ_v ≥ 0` has `Q ≤ σ_u + s σ_v`. -/
theorem cut_value_bound (Q s su sv e dV dW : ℤ) (hs : 0 ≤ s) (hsu : 0 ≤ su) (hsv : 0 ≤ sv)
    (he : e = 1 ∨ e = -1) (hdV : dV = 1 ∨ dV = -1) (hdW : dW = 1 ∨ dW = -1)
    (hd : Q ∣ e * su * dV + s * sv * dW) (hne : e * su * dV + s * sv * dW ≠ 0) :
    Q ≤ su + s * sv := by
  have h1 : Q ≤ |e * su * dV + s * sv * dW| :=
    Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs Q _).2 hd)
  have hssv : 0 ≤ s * sv := mul_nonneg hs hsv
  have h2 : |e * su * dV + s * sv * dW| ≤ su + s * sv := by
    rw [abs_le]
    rcases he with rfl | rfl <;> rcases hdV with rfl | rfl <;> rcases hdW with rfl | rfl <;>
      constructor <;> linarith
  linarith

/-- The window closes a cut: with `Q ≤ σ_u + s σ_v`, `13 σ_u σ_v ≤ 42 s R ^ 2`, `2 ≤ s ≤ 4` and
`672 R ^ 2 + 13 < 13 Q` there is no cut. -/
theorem mixed_window_false (Q R s su sv : ℤ) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hsu : 1 ≤ su)
    (hsv : 1 ≤ sv) (hQ : Q ≤ su + s * sv) (hP : 13 * (su * sv) ≤ 42 * s * R ^ 2)
    (hwin : 672 * R ^ 2 + 13 < 13 * Q) : False := by
  have hsum : su + s * sv ≤ s * (su * sv) + 1 := by
    have h := mul_nonneg (by omega : (0 : ℤ) ≤ su - 1) (by nlinarith : (0 : ℤ) ≤ s * sv - 1)
    nlinarith
  have hprod : s * (13 * (su * sv)) ≤ s * (42 * s * R ^ 2) :=
    mul_le_mul_of_nonneg_left hP (by omega)
  have hs16 : (16 - s ^ 2) * R ^ 2 ≥ 0 := mul_nonneg (by nlinarith) (sq_nonneg R)
  nlinarith

/-- The connector of a square of a word of `7 ^ c` with the denominator `7 ^ (2 c)` is one. -/
theorem square_connector_one (c : ℕ) (p w : List ℕ) (z : ℤ) (hqp : den p = 7 ^ (2 * c))
    (hw : den w = 7 ^ c) (hp : mat p = junctionMat (mat w) z (-1) (mat w)) : z = 1 := by
  have hqw : (mat w).q = 7 ^ c := by rw [(mat_den w).1, hw]; push_cast; rfl
  have h1 : (mat p).q = 7 ^ (2 * c) := by rw [(mat_den p).1, hqp]; push_cast; rfl
  rw [hp, junctionMat_q, hqw, two_mul, pow_add] at h1
  have h2 : (z - 1) * (7 ^ c * 7 ^ c) = 0 := by linear_combination h1
  have h3 : (7 : ℤ) ^ c * 7 ^ c ≠ 0 := by positivity
  have h4 := (mul_eq_zero.1 h2).resolve_right h3
  linarith

/-- The cut law of a square and a junction at the level `a`, `1 ≤ a ≤ c`: the window
`13 σ_u σ_v ≤ 42 s 7 ^ (2 (c - a))`, the divisibility `7 ^ c ∣ e σ_u det V + s σ_v det W`, the
nonvanishing of this cut value and the bound `7 ^ c ≤ σ_u + s σ_v`. -/
theorem mixed_square_cut_law (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (w u v : List ℕ) (su sv : ℕ)
    (z x e s ε : ℤ) (hz : IsCoprime z 7) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (he : e = 1 ∨ e = -1) (hx : 1 ≤ x) (hu : Letters u) (hv : Letters v) (hw : den w = 7 ^ c)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a)
    (hR : (junctionMat (mat u) x e (mat v)).q = s * 7 ^ (2 * c))
    (hT : (junctionMat (mat u) x e (mat v)).b =
      s * (junctionMat (mat w) z (-1) (mat w)).b + ε * 7 ^ (2 * c)) :
    13 * ((su : ℤ) * sv) ≤ 42 * s * (7 ^ (c - a)) ^ 2 ∧
      (7 : ℤ) ^ c ∣ e * su * det (mat v) + s * sv * det (mat w) ∧
      e * su * det (mat v) + s * sv * det (mat w) ≠ 0 ∧ (7 : ℤ) ^ c ≤ su + s * sv := by
  have hTpos : (0 : ℤ) < 7 ^ a := by positivity
  have hRpos : (0 : ℤ) < 7 ^ (c - a) := by positivity
  have hQ : (7 : ℤ) ^ c = 7 ^ a * 7 ^ (c - a) := by rw [← pow_add, Nat.add_sub_cancel' hac]
  have hQ2 : (7 : ℤ) ^ (2 * c) = 7 ^ c * 7 ^ c := by rw [two_mul, pow_add]
  have hqw : (mat w).q = 7 ^ c := by rw [(mat_den w).1, hw]; push_cast; rfl
  obtain ⟨hqU, hsu1, wu, -, -⟩ := level_word_facts a ha u su hu hqu
  obtain ⟨hqV, hsv1, -, wv0, wv⟩ := level_word_facts a ha v sv hv hqv
  have hs7 : IsCoprime s 7 := by
    have hs : s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hs with rfl | rfl | rfl <;> exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have hsQ : IsCoprime s (7 ^ c) := hs7.pow_right
  have haw7 : IsCoprime (mat w).a 7 := by
    have h := a_coprime_q w
    rw [hqw] at h
    exact h.of_isCoprime_of_dvd_right (dvd_pow_self 7 (by omega))
  have hAR : IsCoprime (s * (z * (mat w).a)) (7 ^ (c - a)) :=
    (hs7.mul_left (hz.mul_left haw7)).pow_right
  have hPb : (junctionMat (mat w) z (-1) (mat w)).b = 7 ^ c * (z * (mat w).a) - det (mat w) := by
    simp only [junctionMat_b, det, hqw]
    ring
  have hRow : x * su * sv * 7 ^ a + (mat u).b * sv + e * su * (mat v).b =
      s * 7 ^ c * 7 ^ (c - a) := by
    rw [junctionMat_q, hqU, hqV, hQ2] at hR
    have h2 : (7 : ℤ) ^ a * (x * su * sv * 7 ^ a + (mat u).b * sv + e * su * (mat v).b) =
        7 ^ a * (s * 7 ^ c * 7 ^ (c - a)) := by
      linear_combination hR + (s * 7 ^ c) * hQ
    exact mul_left_cancel₀ hTpos.ne' h2
  have hEnd : (s * (junctionMat (mat w) z (-1) (mat w)).b + ε * (7 ^ c) ^ 2) * sv =
      s * (mat v).a * 7 ^ c * 7 ^ (c - a) + e * su * det (mat v) := by
    have hE := junctionMat_end_right (mat u) (mat v) x e
    rw [hT, hR, hqU, hqV, hQ2] at hE
    have h2 : (7 : ℤ) ^ a * ((s * (junctionMat (mat w) z (-1) (mat w)).b + ε * (7 ^ c) ^ 2) * sv) =
        7 ^ a * (s * (mat v).a * 7 ^ c * 7 ^ (c - a) + e * su * det (mat v)) := by
      linear_combination hE + (s * (mat v).a * 7 ^ c) * hQ
    exact mul_left_cancel₀ hTpos.ne' h2
  obtain ⟨hP, hid, hne⟩ := mixed_cut_core (7 ^ c) (7 ^ a) (7 ^ (c - a)) s ε e (det (mat w))
    (det (mat v)) su sv x (z * (mat w).a) (mat v).a (mat u).b (mat v).b
    (junctionMat (mat w) z (-1) (mat w)).b hTpos hRpos hQ hs2 hsQ hAR hε he (det_mat_unit w)
    (det_mat_unit v) hsu1 hsv1 hx hPb wu wv0 wv hRow hEnd
  have hd : (7 : ℤ) ^ c ∣ e * su * det (mat v) + s * sv * det (mat w) := ⟨_, hid⟩
  exact ⟨hP, hd, hne, cut_value_bound _ s su sv e _ _ (by omega) (by omega) (by omega) he
    (det_mat_unit v) (det_mat_unit w) hd hne⟩

/-- No junction of two words with letters from one to five and denominators `σ_u 7 ^ a`,
`σ_v 7 ^ a`, `1 ≤ a ≤ c`, `c + 3 ≤ 2 a`, has the denominator `s 7 ^ (2 c)` and the upper right
entry `s b_p + ε 7 ^ (2 c)` for the square `p = W [[z, -1], [1, 0]] Wᵀ` of a word of `7 ^ c`
with `z` prime to seven. -/
theorem mixed_square_junction_pair_empty (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c)
    (hca : c + 3 ≤ 2 * a) (w u v : List ℕ) (su sv : ℕ) (z x e s ε : ℤ) (hz : IsCoprime z 7)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1) (he : e = 1 ∨ e = -1) (hx : 1 ≤ x)
    (hu : Letters u) (hv : Letters v) (hw : den w = 7 ^ c) (hqu : den u = su * 7 ^ a)
    (hqv : den v = sv * 7 ^ a) (hR : (junctionMat (mat u) x e (mat v)).q = s * 7 ^ (2 * c))
    (hT : (junctionMat (mat u) x e (mat v)).b =
      s * (junctionMat (mat w) z (-1) (mat w)).b + ε * 7 ^ (2 * c)) : False := by
  obtain ⟨hP, -, -, hQ⟩ := mixed_square_cut_law c a ha hac w u v su sv z x e s ε hz hs2 hs4 hε
    he hx hu hv hw hqu hqv hR hT
  obtain ⟨-, hsu1, -, -, -⟩ := level_word_facts a ha u su hu hqu
  obtain ⟨-, hsv1, -, -, -⟩ := level_word_facts a ha v sv hv hqv
  have h343 : (7 : ℤ) ^ 3 * (7 ^ (c - a)) ^ 2 ≤ 7 ^ c := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hR1 : (1 : ℤ) ≤ (7 ^ (c - a)) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have hwin : 672 * ((7 : ℤ) ^ (c - a)) ^ 2 + 13 < 13 * 7 ^ c := by
    norm_num at h343
    nlinarith
  exact mixed_window_false (7 ^ c) (7 ^ (c - a)) s su sv hs2 hs4 hsu1 hsv1 hQ hP hwin

/-- The cut law in the form of `fold_translate_iff`: for a translate pair at the level `2 c` whose
upper member is the square of a word of `7 ^ c` and whose lower member is a junction of two words
of the level `a`, `1 ≤ a ≤ c`, the cut value `e σ_u det V + s σ_v det W` is a nonzero multiple of
`7 ^ c`, `7 ^ c ≤ σ_u + s σ_v`, and `13 σ_u σ_v ≤ 42 s 7 ^ (2 (c - a))`. -/
theorem mixed_square_pair_cut (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε : ℤ) (hqp : den p = 7 ^ (2 * c)) (hqr : den r = s * 7 ^ (2 * c))
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c)) (hw : den w = 7 ^ c)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v)) :
    13 * ((su : ℤ) * sv) ≤ 42 * s * (7 ^ (c - a)) ^ 2 ∧
      (7 : ℤ) ^ c ∣ e * su * det (mat v) + s * sv * det (mat w) ∧
      e * su * det (mat v) + s * sv * det (mat w) ≠ 0 ∧ (7 : ℤ) ^ c ≤ su + s * sv := by
  have hz1 := square_connector_one c p w z hqp hw hp
  refine mixed_square_cut_law c a ha hac w u v su sv z x e s ε
    (by rw [hz1]; exact isCoprime_one_left) (by exact_mod_cast hs2) (by exact_mod_cast hs4) hε he
    hx hu hv hw hqu hqv ?_ ?_
  · rw [← hr]
    exact mat_q_of_den hqr
  · rw [← hr, ← hp]
    exact hb

/-- In the form of `fold_translate_iff`: no translate pair at the level `2 c` has the square of a
word of `7 ^ c` as its upper member and a junction of two words of the level `a` with letters from
one to five as its lower member, when `1 ≤ a ≤ c` and `c + 3 ≤ 2 a`. -/
theorem mixed_square_pairs_empty (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (hca : c + 3 ≤ 2 * a) :
    ¬ ∃ (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε : ℤ),
      oddOrb_shapedList p ∧ oddOrb_shapedList r ∧ den p = 7 ^ (2 * c) ∧
      den r = s * 7 ^ (2 * c) ∧ 2 ≤ s ∧ s ≤ 4 ∧ (ε = 1 ∨ ε = -1) ∧
      (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c) ∧
      den w = 7 ^ c ∧ mat p = junctionMat (mat w) z (-1) (mat w) ∧
      Letters u ∧ Letters v ∧ den u = su * 7 ^ a ∧ den v = sv * 7 ^ a ∧ 1 ≤ x ∧
      (e = 1 ∨ e = -1) ∧ mat r = junctionMat (mat u) x e (mat v) := by
  rintro ⟨p, r, w, u, v, s, su, sv, z, x, e, ε, -, -, hqp, hqr, hs2, hs4, hε, hb, hw, hp, hu, hv,
    hqu, hqv, hx, he, hr⟩
  have hz1 := square_connector_one c p w z hqp hw hp
  refine mixed_square_junction_pair_empty c a ha hac hca w u v su sv z x e s ε
    (by rw [hz1]; exact isCoprime_one_left) (by exact_mod_cast hs2) (by exact_mod_cast hs4) hε
    he hx hu hv hw hqu hqv ?_ ?_
  · rw [← hr]
    exact mat_q_of_den hqr
  · rw [← hr, ← hp]
    exact hb

/-- At the level `18`: for every translate pair whose upper member is the square of a word of
`7 ^ 9` and whose lower member is a junction of two words of the level `a`, `1 ≤ a ≤ 9`, the cut
value `e σ_u det V + s σ_v det W` is a nonzero multiple of `7 ^ 9` and `7 ^ 9 ≤ σ_u + s σ_v`. -/
theorem mixed_square_cut_eighteen (a : ℕ) (ha : 1 ≤ a) (h9 : a ≤ 9) (p r w u v : List ℕ)
    (s su sv : ℕ) (z x e ε : ℤ) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18) (hw : den w = 7 ^ 9)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u) (hv : Letters v)
    (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hr : mat r = junctionMat (mat u) x e (mat v)) :
    13 * ((su : ℤ) * sv) ≤ 42 * s * (7 ^ (9 - a)) ^ 2 ∧
      (7 : ℤ) ^ 9 ∣ e * su * det (mat v) + s * sv * det (mat w) ∧
      e * su * det (mat v) + s * sv * det (mat w) ≠ 0 ∧ (7 : ℤ) ^ 9 ≤ su + s * sv :=
  mixed_square_pair_cut 9 a ha h9 p r w u v s su sv z x e ε hqp hqr hs2 hs4 hε hb hw hp hu hv hqu
    hqv hx he hr

/-- At the level `18`: no translate pair has the square of a word of `7 ^ 9` as its upper member
and a junction of two words of the level `a`, `6 ≤ a ≤ 9`, with letters from one to five as its
lower member. -/
theorem mixed_square_pairs_eighteen_empty (a : ℕ) (h6 : 6 ≤ a) (h9 : a ≤ 9) :
    ¬ ∃ (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε : ℤ),
      oddOrb_shapedList p ∧ oddOrb_shapedList r ∧ den p = 7 ^ 18 ∧
      den r = s * 7 ^ 18 ∧ 2 ≤ s ∧ s ≤ 4 ∧ (ε = 1 ∨ ε = -1) ∧
      (mat r).b = s * (mat p).b + ε * 7 ^ 18 ∧
      den w = 7 ^ 9 ∧ mat p = junctionMat (mat w) z (-1) (mat w) ∧
      Letters u ∧ Letters v ∧ den u = su * 7 ^ a ∧ den v = sv * 7 ^ a ∧ 1 ≤ x ∧
      (e = 1 ∨ e = -1) ∧ mat r = junctionMat (mat u) x e (mat v) :=
  mixed_square_pairs_empty 9 a (by omega) h9 (by omega)

end ZarembaSeven
