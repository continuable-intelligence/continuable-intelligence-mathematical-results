import ZarembaSeven.MixedLevelFive

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The left end row of a translate pair whose upper member is a square.

A translate pair at the level `2 c` is a word `p` of `7 ^ (2 c)` and a word `r` of
`s 7 ^ (2 c)` with `b_r = s b_p + ε 7 ^ (2 c)`. Let `p` be the square `W [[z, -1], [1, 0]] Wᵀ`
of a word `W` of `Q = 7 ^ c` and `r` the junction `U [[x, e], [1, 0]] Vᵀ` of two words with
denominators `σ_u 7 ^ a`, `σ_v 7 ^ a`.

* `translate_forward_row`: for `det P = 1`, `R.q = s P.q`, `R.b = s P.b + ε P.q` the lower left
  entries obey `s R.a = det R · P.a + P.q κ`.
* `mixed_left_row`: the left end row of `r` (`junctionMat_end_left`) divided by `7 ^ a`, with the
  forward row, the exact square entry `a_p = Q z a_W + det W` and the cut identity
  `e σ_u det V + s σ_v det W = Q K`, is the left cut identity
  `det r σ_u a_W = s ^ 2 a_U 7 ^ (c - a) - Q κ σ_u + det U det W K` (`left_row_core`); modulo
  `7 ^ (c - a)` it reads `7 ^ (c - a) ∣ det r σ_u a_W - det U det W K` (`mixed_left_row_mod`).
* `left_row_numerator_unique`: two numerators in `[0, Q)` with the same row data are equal.
* `mixed_left_row_level_five`: at the level `18` and `a = 5` the window of `junction_letters_window`
  bounds `1 ≤ σ_u |K| ≤ 3` (`≤ 2` at `s = 3`).

Decide sites: none. -/

/-- The forward row of a translate pair: if `det P = 1`, `R.q = s P.q` and `R.b = s P.b + ε P.q`,
then `s R.a = det R · P.a + P.q κ` with `κ = s R.a P.s + ε R.a P.a - s R.s P.a`. -/
theorem translate_forward_row (P R : Mat) (s ε : ℤ) (hdet : det P = 1) (hq : R.q = s * P.q)
    (hb : R.b = s * P.b + ε * P.q) :
    s * R.a = det R * P.a + P.q * (s * R.a * P.s + ε * R.a * P.a - s * R.s * P.a) := by
  simp only [det] at hdet ⊢
  rw [hq, hb]
  linear_combination (-(s * R.a)) * hdet

/-- The determinant of a junction: `det (X [[x, e], [1, 0]] Yᵀ) = -e det X det Y`. -/
theorem det_junction_connector (X Y : Mat) (x e : ℤ) :
    det (junctionMat X x e Y) = -e * det X * det Y := by
  simp only [junctionMat, junction, mul, tr, det]
  ring

/-- The lower left entry of a square: `(X [[z, -1], [1, 0]] Xᵀ).a = X.q (z X.a) + det X`. -/
theorem square_forward_entry (X : Mat) (z : ℤ) :
    (junctionMat X z (-1) X).a = X.q * (z * X.a) + det X := by
  simp only [junctionMat, junction, mul, tr, det]
  ring

/-- The integer law of the left row: the left end row divided by `T` (`Q = T R`), the forward
row, the exact square entry and the cut identity give the left cut identity. -/
theorem left_row_core (Q R s κ K z A dW dU dV dr e su sv aU ra pa : ℤ) (hQ0 : 0 < Q)
    (hdW : dW * dW = 1) (hdr : dr = -e * dU * dV)
    (hL : su * ra = s * aU * Q * R + sv * dU) (hA : s * ra = dr * pa + Q ^ 2 * κ)
    (hPa : pa = Q * (z * A) + dW) (hcut : e * su * dV + s * sv * dW = Q * K) :
    dr * su * (z * A) = s ^ 2 * aU * R - Q * κ * su + dU * dW * K := by
  have h : Q * (dr * su * (z * A)) = Q * (s ^ 2 * aU * R - Q * κ * su + dU * dW * K) := by
    linear_combination (-su) * hA + s * hL - (s * sv * dU) * hdW + (dU * dW) * hcut -
      (su * dW) * hdr - (dr * su) * hPa
  exact mul_left_cancel₀ hQ0.ne' h

/-- The cut identity and the left cut identity of a translate pair at the level `2 c` whose upper
member is the square of a word of `7 ^ c` and whose lower member is a junction of two words of
the level `a ≤ c`: with `K = s a_W σ_v + ε 7 ^ c σ_v - s a_V 7 ^ (c - a)`,
`e σ_u det V + s σ_v det W = 7 ^ c K` and, for an integer `κ`,
`det r σ_u a_W = s ^ 2 a_U 7 ^ (c - a) - 7 ^ c κ σ_u + det U det W K`. -/
theorem mixed_left_row (c a : ℕ) (hac : a ≤ c) (p r w u v : List ℕ) (s su sv : ℕ)
    (z x e ε : ℤ) (hqp : den p = 7 ^ (2 * c)) (hqr : den r = s * 7 ^ (2 * c))
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c)) (hw : den w = 7 ^ c)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hqu : den u = su * 7 ^ a)
    (hqv : den v = sv * 7 ^ a) (hr : mat r = junctionMat (mat u) x e (mat v)) :
    e * su * det (mat v) + s * sv * det (mat w) =
        7 ^ c * (s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a)) ∧
      ∃ κ : ℤ, det (mat r) * su * (mat w).a =
        s ^ 2 * (mat u).a * 7 ^ (c - a) - 7 ^ c * κ * su +
          det (mat u) * det (mat w) *
            (s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a)) := by
  have hz1 := square_connector_one c p w z hqp hw hp
  subst hz1
  have hTpos : (0 : ℤ) < 7 ^ a := by positivity
  have hQpos : (0 : ℤ) < 7 ^ c := by positivity
  have hQ : (7 : ℤ) ^ c = 7 ^ a * 7 ^ (c - a) := by rw [← pow_add, Nat.add_sub_cancel' hac]
  have hQ2 : (7 : ℤ) ^ (2 * c) = 7 ^ c * 7 ^ c := by rw [two_mul, pow_add]
  have hqw : (mat w).q = 7 ^ c := by rw [(mat_den w).1, hw]; push_cast; rfl
  have hqP : (mat p).q = 7 ^ (2 * c) := by rw [(mat_den p).1, hqp]; push_cast; rfl
  have hqU : (mat u).q = (su : ℤ) * 7 ^ a := mat_q_of_den hqu
  have hqV : (mat v).q = (sv : ℤ) * 7 ^ a := mat_q_of_den hqv
  have hqR : (mat r).q = (s : ℤ) * 7 ^ (2 * c) := mat_q_of_den hqr
  have hdW : det (mat w) * det (mat w) = 1 := by
    rcases det_mat_unit w with h | h <;> rw [h] <;> norm_num
  have hdP : det (mat p) = 1 := by
    rw [hp, det_junctionMat]
    exact hdW
  have hdr : det (mat r) = -e * det (mat u) * det (mat v) := by
    rw [hr, det_junction_connector]
  have hF := translate_forward_row (mat p) (mat r) s ε hdP (by rw [hqR, hqP]) (by rw [hb, hqP])
  have hPb : (mat p).b = 7 ^ c * (mat w).a - det (mat w) := by
    rw [hp, junctionMat_b]
    simp only [det]
    rw [hqw]
    ring
  have hPa : (mat p).a = 7 ^ c * (1 * (mat w).a) + det (mat w) := by
    rw [hp, square_forward_entry, hqw]
  have hE := junctionMat_end_left (mat u) (mat v) x e
  rw [← hr, hqU, hqV, hqR, hQ2] at hE
  have hL : (su : ℤ) * (mat r).a =
      s * (mat u).a * 7 ^ c * 7 ^ (c - a) + sv * det (mat u) := by
    have h2 : (7 : ℤ) ^ a * (su * (mat r).a) =
        7 ^ a * (s * (mat u).a * 7 ^ c * 7 ^ (c - a) + sv * det (mat u)) := by
      linear_combination hE + (s * (mat u).a * 7 ^ c) * hQ
    exact mul_left_cancel₀ hTpos.ne' h2
  have hE2 := junctionMat_end_right (mat u) (mat v) x e
  rw [← hr, hb, hqU, hqV, hqR, hQ2] at hE2
  have hcut : e * su * det (mat v) + s * sv * det (mat w) =
      7 ^ c * (s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a)) := by
    have h2 : (7 : ℤ) ^ a * (e * su * det (mat v) + s * sv * det (mat w)) =
        7 ^ a * (7 ^ c * (s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a))) := by
      linear_combination (-1 : ℤ) * hE2 + (s * sv * 7 ^ a) * hPb - (s * (mat v).a * 7 ^ c) * hQ
    exact mul_left_cancel₀ hTpos.ne' h2
  refine ⟨hcut, s * (mat r).a * (mat p).s + ε * (mat r).a * (mat p).a - s * (mat r).s * (mat p).a,
    ?_⟩
  have hqP2 : (mat p).q = (7 ^ c) ^ 2 := by rw [hqP, hQ2]; ring
  have hA : (s : ℤ) * (mat r).a = det (mat r) * (mat p).a + (7 ^ c) ^ 2 *
      (s * (mat r).a * (mat p).s + ε * (mat r).a * (mat p).a - s * (mat r).s * (mat p).a) := by
    linear_combination hF +
      (s * (mat r).a * (mat p).s + ε * (mat r).a * (mat p).a - s * (mat r).s * (mat p).a) * hqP2
  have key := left_row_core (7 ^ c) (7 ^ (c - a)) s _ _ 1 (mat w).a (det (mat w))
    (det (mat u)) (det (mat v)) (det (mat r)) e su sv (mat u).a (mat r).a (mat p).a hQpos hdW hdr
    hL hA hPa hcut
  linear_combination key

/-- The left cut identity modulo `7 ^ (c - a)`: `7 ^ (c - a) ∣ det r σ_u a_W - det U det W K`. -/
theorem mixed_left_row_mod (c a : ℕ) (hac : a ≤ c) (p r w u v : List ℕ) (s su sv : ℕ)
    (z x e ε : ℤ) (hqp : den p = 7 ^ (2 * c)) (hqr : den r = s * 7 ^ (2 * c))
    (hb : (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c)) (hw : den w = 7 ^ c)
    (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hqu : den u = su * 7 ^ a)
    (hqv : den v = sv * 7 ^ a) (hr : mat r = junctionMat (mat u) x e (mat v)) :
    (7 : ℤ) ^ (c - a) ∣ det (mat r) * su * (mat w).a - det (mat u) * det (mat w) *
      (s * (mat w).a * sv + ε * 7 ^ c * sv - s * (mat v).a * 7 ^ (c - a)) := by
  obtain ⟨-, κ, hκ⟩ := mixed_left_row c a hac p r w u v s su sv z x e ε hqp hqr hb hw hp hqu hqv hr
  have hQ : (7 : ℤ) ^ c = 7 ^ a * 7 ^ (c - a) := by rw [← pow_add, Nat.add_sub_cancel' hac]
  refine ⟨s ^ 2 * (mat u).a - 7 ^ a * κ * su, ?_⟩
  linear_combination hκ - (κ * su) * hQ

/-- Two numerators in `[0, Q)` with the same left row data are equal: if `d = ± 1`, `1 ≤ σ_u`,
`d σ_u A = X - Q κ σ_u` and `d σ_u A' = X - Q κ' σ_u`, then `A = A'`. -/
theorem left_row_numerator_unique (Q d su A A' X κ κ' : ℤ) (hd : d = 1 ∨ d = -1)
    (hsu : 1 ≤ su) (hA0 : 0 ≤ A) (hAQ : A < Q) (hA0' : 0 ≤ A') (hAQ' : A' < Q)
    (h : d * su * A = X - Q * κ * su) (h' : d * su * A' = X - Q * κ' * su) : A = A' := by
  have h1 : su * (d * (A - A')) = su * (Q * (κ' - κ)) := by linear_combination h - h'
  have h2 : d * (A - A') = Q * (κ' - κ) := mul_left_cancel₀ (by omega) h1
  have h3 : A - A' = Q * (d * (κ' - κ)) := by
    rcases hd with rfl | rfl
    · linear_combination h2
    · linear_combination (-1 : ℤ) * h2
  have hQ : 0 < Q := by omega
  rcases lt_trichotomy (d * (κ' - κ)) 0 with hlt | heq | hgt
  · have h4 : Q * (d * (κ' - κ)) ≤ Q * (-1) := mul_le_mul_of_nonneg_left (by omega) hQ.le
    linarith
  · rw [heq, mul_zero] at h3
    linarith
  · have h4 : Q * 1 ≤ Q * (d * (κ' - κ)) := mul_le_mul_of_nonneg_left (by omega) hQ.le
    linarith

/-- At the level `18` and `a = 5`, for a translate pair whose upper member is the square of a
word of `7 ^ 9` and whose lower member `r`, a word with letters from one to five, is a junction of
two words of the level `5`: the cut value is `7 ^ 9 K` with `1 ≤ σ_u |K| ≤ 3` (`≤ 2` at
`s = 3`), and `det r σ_u a_W = s ^ 2 a_U 7 ^ 4 - 7 ^ 9 κ σ_u + det U det W K` for an integer `κ`. -/
theorem mixed_left_row_level_five (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε : ℤ)
    (hrL : Letters r) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18) (hs2 : 2 ≤ s)
    (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1) (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18)
    (hw : den w = 7 ^ 9) (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u)
    (hv : Letters v) (hqu : den u = su * 7 ^ 5) (hqv : den v = sv * 7 ^ 5) (hx : 1 ≤ x)
    (he : e = 1 ∨ e = -1) (hr : mat r = junctionMat (mat u) x e (mat v)) :
    ∃ K κ : ℤ, K ≠ 0 ∧ 1 ≤ (su : ℤ) * |K| ∧ (su : ℤ) * |K| ≤ 3 ∧
      (s = 3 → (su : ℤ) * |K| ≤ 2) ∧
      e * su * det (mat v) + s * sv * det (mat w) = 7 ^ 9 * K ∧
      det (mat r) * su * (mat w).a =
        s ^ 2 * (mat u).a * 7 ^ 4 - 7 ^ 9 * κ * su + det (mat u) * det (mat w) * K := by
  obtain ⟨hcut, κ, hκ⟩ := mixed_left_row 9 5 (by norm_num) p r w u v s su sv z x e ε hqp hqr hb
    hw hp hqu hqv hr
  obtain ⟨-, -, hne, -⟩ := mixed_square_cut_eighteen 5 (by norm_num) (by norm_num) p r w u v s su
    sv z x e ε hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr
  obtain ⟨-, hsmall⟩ := mixed_square_level_five p r w u v s su sv z x e ε hrL hqp hqr hs2 hs4 hε
    hb hw hp hu hv hqu hqv hx he hr
  obtain ⟨hqU, hsu1, -, -, -⟩ := level_word_facts 5 (by norm_num) u su hu hqu
  obtain ⟨hqV, hsv1, -, -, -⟩ := level_word_facts 5 (by norm_num) v sv hv hqv
  have hu0 : u ≠ [] := by
    rintro rfl
    simp [mat] at hqU
    nlinarith
  have hv0 : v ≠ [] := by
    rintro rfl
    simp [mat] at hqV
    nlinarith
  have hwin := junction_letters_window u v r x e hu hv hrL hu0 hv0 hx he hr
  have hqr' : (mat r).q = (s : ℤ) * 7 ^ 18 := mat_q_of_den hqr
  rw [hqU, hqV, hqr'] at hwin
  have hwin' : 7 * ((su : ℤ) * sv) ≤ 12 * s * 7 ^ 8 := by
    have h : (7 : ℤ) ^ 10 * (7 * ((su : ℤ) * sv)) ≤ 7 ^ 10 * (12 * s * 7 ^ 8) := by
      calc (7 : ℤ) ^ 10 * (7 * ((su : ℤ) * sv)) =
            7 * ((su : ℤ) * 7 ^ 5 * ((sv : ℤ) * 7 ^ 5)) := by ring
        _ ≤ 12 * ((s : ℤ) * 7 ^ 18) := hwin
        _ = (7 : ℤ) ^ 10 * (12 * (s : ℤ) * 7 ^ 8) := by ring
    exact le_of_mul_le_mul_left h (by positivity)
  obtain ⟨K, hK⟩ : ∃ K : ℤ,
      K = (s : ℤ) * (mat w).a * sv + ε * 7 ^ 9 * sv - s * (mat v).a * 7 ^ (9 - 5) := ⟨_, rfl⟩
  rw [← hK] at hcut hκ
  have h74 : (7 : ℤ) ^ (9 - 5) = 7 ^ 4 := by norm_num
  rw [h74] at hκ
  have hK0 : K ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcut
    exact hne hcut
  have hsu3 : (su : ℤ) ≤ 3 := by
    rcases hsmall with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hsu2 : s = 3 → (su : ℤ) ≤ 2 := by
    intro h3
    rcases hsmall with ⟨-, h⟩ | ⟨h4, -⟩ <;> omega
  have habs : (7 : ℤ) ^ 9 * |K| ≤ su + s * sv := by
    have h1 : |e * su * det (mat v) + s * sv * det (mat w)| ≤ su + s * sv := by
      rw [abs_le]
      have hsv0 : (0 : ℤ) ≤ s * sv := by positivity
      rcases he with rfl | rfl <;> rcases det_mat_unit v with h | h <;>
        rcases det_mat_unit w with h' | h' <;> rw [h, h'] <;> constructor <;> linarith
    rw [hcut, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 7 ^ 9)] at h1
    exact h1
  have hK1 : 1 ≤ |K| := Int.one_le_abs hK0
  have hM1 : 1 ≤ (su : ℤ) * |K| := one_le_mul_of_one_le_of_one_le hsu1 hK1
  have hX : (su : ℤ) * (7 ^ 9 * |K|) ≤ su * (su + s * sv) :=
    mul_le_mul_of_nonneg_left habs (by positivity)
  have hY : (s : ℤ) * (7 * (su * sv)) ≤ s * (12 * s * 7 ^ 8) :=
    mul_le_mul_of_nonneg_left hwin' (by positivity)
  have hsq : (su : ℤ) * su ≤ 3 * 3 := mul_le_mul hsu3 hsu3 (by positivity) (by norm_num)
  have hs16 : (s : ℤ) * s ≤ 4 * 4 := by
    have h4 : (s : ℤ) ≤ 4 := by exact_mod_cast hs4
    exact mul_le_mul h4 h4 (by positivity) (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = (su : ℤ) * |K| := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (s : ℤ) * (su * sv) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℤ, S = (s : ℤ) * s := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = (su : ℤ) * su := ⟨_, rfl⟩
  have e1 : (su : ℤ) * (7 ^ 9 * |K|) = 40353607 * M := by rw [hM]; ring
  have e2 : (su : ℤ) * (su + s * sv) = P + N := by rw [hN, hP]; ring
  have e3 : (s : ℤ) * (7 * (su * sv)) = 7 * N := by rw [hN]; ring
  have e4 : (s : ℤ) * (12 * s * 7 ^ 8) = 69177612 * S := by rw [hS]; ring
  rw [e1, e2] at hX
  rw [e3, e4] at hY
  rw [← hS] at hs16
  rw [← hP] at hsq
  have hM3 : M ≤ 3 := by omega
  have hM2 : s = 3 → M ≤ 2 := by
    intro h3
    have hS9 : S = 9 := by rw [hS, h3]; norm_num
    omega
  refine ⟨K, κ, hK0, hM1, by rw [← hM]; exact hM3, fun h3 => by rw [← hM]; exact hM2 h3, hcut,
    hκ⟩

/-- The integer law of the connector of a junction at the level five, with `e = 1`: the row
`x σ_u σ_v 7 ^ 5 + B_u σ_v + σ_u B_v = s 7 ^ 13`, the windows `σ_u 7 ^ 5 ≤ 6 B_u`,
`σ_v 7 ^ 5 ≤ 6 B_v`, the cut bound `7 ^ 9 ≤ σ_u + s σ_v`, `1 ≤ σ_u ≤ 3` and `2 ≤ s ≤ 4` give
`s = 4`, `σ_u = 1`, `x = 1` and `σ_u + s σ_v < 2 7 ^ 9`. -/
theorem level_five_plus_core (x su sv Bu Bv s : ℤ) (hx : 1 ≤ x) (hsu1 : 1 ≤ su) (hsu3 : su ≤ 3)
    (hsv : 1 ≤ sv) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hBu : su * 7 ^ 5 ≤ 6 * Bu)
    (hBv : sv * 7 ^ 5 ≤ 6 * Bv) (hcut : 7 ^ 9 ≤ su + s * sv)
    (hrow : x * su * sv * 7 ^ 5 + Bu * sv + 1 * su * Bv = s * 7 ^ 13) :
    s = 4 ∧ su = 1 ∧ x = 1 ∧ su + s * sv < 2 * 7 ^ 9 := by
  have p1 : su * 7 ^ 5 * sv ≤ 6 * Bu * sv := mul_le_mul_of_nonneg_right hBu (by omega)
  have p2 : su * (sv * 7 ^ 5) ≤ su * (6 * Bv) := mul_le_mul_of_nonneg_left hBv (by omega)
  rcases (show x = 1 ∨ 2 ≤ x by omega) with rfl | hx2
  · norm_num at hcut hrow p1 p2 ⊢
    interval_cases s <;> interval_cases su <;>
      first | (exfalso; linarith) | exact ⟨rfl, rfl, by linarith⟩
  · have p5 : 2 * sv ≤ x * sv := mul_le_mul_of_nonneg_right hx2 (by omega)
    exfalso
    norm_num at hcut hrow p1 p2
    interval_cases s <;> interval_cases su <;> nlinarith

/-- The integer law of the connector of a junction at the level five, with `e = -1` and
`x ≥ 2`: the row `x σ_u σ_v 7 ^ 5 + B_u σ_v - σ_u B_v = s 7 ^ 13`, the windows
`σ_u 7 ^ 5 ≤ 6 B_u`, `7 B_v ≤ 6 σ_v 7 ^ 5`, the cut bound `7 ^ 9 ≤ σ_u + s σ_v`, `1 ≤ σ_u ≤ 3`
and `2 ≤ s ≤ 4` give `s = 4`, `σ_u = 1`, `x = 2` and `σ_u + s σ_v < 2 7 ^ 9`. -/
theorem level_five_minus_core (x su sv Bu Bv s : ℤ) (hx : 2 ≤ x) (hsu1 : 1 ≤ su)
    (hsu3 : su ≤ 3) (hsv : 1 ≤ sv) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hBu : su * 7 ^ 5 ≤ 6 * Bu)
    (hBv' : 7 * Bv ≤ 6 * (sv * 7 ^ 5)) (hcut : 7 ^ 9 ≤ su + s * sv)
    (hrow : x * su * sv * 7 ^ 5 + Bu * sv + -1 * su * Bv = s * 7 ^ 13) :
    s = 4 ∧ su = 1 ∧ x = 2 ∧ su + s * sv < 2 * 7 ^ 9 := by
  have p1 : su * 7 ^ 5 * sv ≤ 6 * Bu * sv := mul_le_mul_of_nonneg_right hBu (by omega)
  have p3 : su * (7 * Bv) ≤ su * (6 * (sv * 7 ^ 5)) := mul_le_mul_of_nonneg_left hBv' (by omega)
  rcases (show x = 2 ∨ 3 ≤ x by omega) with rfl | hx3
  · norm_num at hcut hrow p1 p3 ⊢
    interval_cases s <;> interval_cases su <;>
      first | (exfalso; linarith) | exact ⟨rfl, rfl, by linarith⟩
  · have p5 : 3 * sv ≤ x * sv := mul_le_mul_of_nonneg_right hx3 (by omega)
    exfalso
    norm_num at hcut hrow p1 p3
    interval_cases s <;> interval_cases su <;> nlinarith

/-- At the level `18` and `a = 5`, when the connector of the junction is not the fold with
`x = 1` (that is `e = 1` or `x ≥ 2`): `s = 4`, `σ_u = 1`, `x = 1` for `e = 1` and
`x = 2` for `e = -1`, the cut value is `± 7 ^ 9`, and the numerator of `W` obeys
`det r a_W = 16 a_U 7 ^ 4 - 7 ^ 9 κ + det U det W K` with `K = ± 1`, so
`7 ^ 4 ∣ det r a_W - det U det W K`. -/
theorem mixed_left_row_level_five_connector (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε : ℤ)
    (hrL : Letters r) (hqp : den p = 7 ^ 18) (hqr : den r = s * 7 ^ 18) (hs2 : 2 ≤ s)
    (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1) (hb : (mat r).b = s * (mat p).b + ε * 7 ^ 18)
    (hw : den w = 7 ^ 9) (hp : mat p = junctionMat (mat w) z (-1) (mat w)) (hu : Letters u)
    (hv : Letters v) (hqu : den u = su * 7 ^ 5) (hqv : den v = sv * 7 ^ 5) (hx : 1 ≤ x)
    (he : e = 1 ∨ e = -1) (hr : mat r = junctionMat (mat u) x e (mat v))
    (hcon : e = 1 ∨ 2 ≤ x) :
    s = 4 ∧ su = 1 ∧ ((e = 1 ∧ x = 1) ∨ (e = -1 ∧ x = 2)) ∧
      ∃ K κ : ℤ, (K = 1 ∨ K = -1) ∧
        e * su * det (mat v) + s * sv * det (mat w) = 7 ^ 9 * K ∧
        det (mat r) * su * (mat w).a =
          s ^ 2 * (mat u).a * 7 ^ 4 - 7 ^ 9 * κ * su + det (mat u) * det (mat w) * K ∧
        (7 : ℤ) ^ 4 ∣ det (mat r) * su * (mat w).a - det (mat u) * det (mat w) * K := by
  obtain ⟨K, κ, hK0, -, -, -, hcut, hκ⟩ := mixed_left_row_level_five p r w u v s su sv z x e ε
    hrL hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr
  obtain ⟨-, -, -, hQ⟩ := mixed_square_cut_eighteen 5 (by norm_num) (by norm_num) p r w u v s su
    sv z x e ε hqp hqr hs2 hs4 hε hb hw hp hu hv hqu hqv hx he hr
  obtain ⟨-, hsmall⟩ := mixed_square_level_five p r w u v s su sv z x e ε hrL hqp hqr hs2 hs4 hε
    hb hw hp hu hv hqu hqv hx he hr
  obtain ⟨hqU, hsu1, wu, -, -⟩ := level_word_facts 5 (by norm_num) u su hu hqu
  obtain ⟨hqV, hsv1, wv, -, wv'⟩ := level_word_facts 5 (by norm_num) v sv hv hqv
  have hsu3 : (su : ℤ) ≤ 3 := by
    rcases hsmall with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  have hRow : x * su * sv * 7 ^ 5 + (mat u).b * sv + e * su * (mat v).b = s * 7 ^ 13 := by
    have h1 := mat_q_of_den hqr
    rw [hr, junctionMat_q, hqU, hqV] at h1
    have h2 : (7 : ℤ) ^ 5 * (x * su * sv * 7 ^ 5 + (mat u).b * sv + e * su * (mat v).b) =
        7 ^ 5 * (s * 7 ^ 13) := by
      linear_combination h1
    exact mul_left_cancel₀ (by positivity) h2
  have hs2' : (2 : ℤ) ≤ s := by exact_mod_cast hs2
  have hs4' : (s : ℤ) ≤ 4 := by exact_mod_cast hs4
  have hmain : (s : ℤ) = 4 ∧ (su : ℤ) = 1 ∧ ((e = 1 ∧ x = 1) ∨ (e = -1 ∧ x = 2)) ∧
      (su : ℤ) + s * sv < 2 * 7 ^ 9 := by
    rcases he with rfl | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := level_five_plus_core x su sv (mat u).b (mat v).b s hx hsu1 hsu3
        hsv1 hs2' hs4' wu wv hQ hRow
      exact ⟨h1, h2, Or.inl ⟨rfl, h3⟩, h4⟩
    · have hx2 : 2 ≤ x := by
        rcases hcon with h | h
        · norm_num at h
        · exact h
      obtain ⟨h1, h2, h3, h4⟩ := level_five_minus_core x su sv (mat u).b (mat v).b s hx2 hsu1
        hsu3 hsv1 hs2' hs4' wu wv' hQ hRow
      exact ⟨h1, h2, Or.inr ⟨rfl, h3⟩, h4⟩
  obtain ⟨hs, hsu, hxe, hlt⟩ := hmain
  have habs : (7 : ℤ) ^ 9 * |K| ≤ su + s * sv := by
    have h1 : |e * su * det (mat v) + s * sv * det (mat w)| ≤ su + s * sv := by
      rw [abs_le]
      have hsv0 : (0 : ℤ) ≤ s * sv := by positivity
      have hsu0 : (0 : ℤ) ≤ su := by positivity
      rcases he with rfl | rfl <;> rcases det_mat_unit v with h | h <;>
        rcases det_mat_unit w with h' | h' <;> rw [h, h'] <;> constructor <;> linarith
    rw [hcut, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 7 ^ 9)] at h1
    exact h1
  have hK1 : |K| = 1 := by
    have h1 : 1 ≤ |K| := Int.one_le_abs hK0
    have h2 : |K| < 2 := by
      by_contra h
      have h3 : (7 : ℤ) ^ 9 * 2 ≤ 7 ^ 9 * |K| :=
        mul_le_mul_of_nonneg_left (not_lt.1 h) (by positivity)
      linarith
    omega
  have hKpm : K = 1 ∨ K = -1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.1 hK1 with h | h
    · exact Or.inl h
    · exact Or.inr h
  refine ⟨by exact_mod_cast hs, by exact_mod_cast hsu, hxe, K, κ, hKpm, hcut, hκ, ?_⟩
  refine ⟨s ^ 2 * (mat u).a - 7 ^ 5 * κ * su, ?_⟩
  linear_combination hκ

end ZarembaSeven
