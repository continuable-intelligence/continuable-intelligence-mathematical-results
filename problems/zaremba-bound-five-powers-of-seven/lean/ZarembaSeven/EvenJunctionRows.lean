import ZarembaSeven.SquareTranslatePairs
import ZarembaSeven.PrefixValuation

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Translate pairs at an even level whose both members split at the half level.

Let `P = W₁ [[y, e'], [1, 0]] W₂ᵀ` and `R = U [[x, e], [1, 0]] Vᵀ` be junctions of words with
letters from one to five and denominators `t₁ Q`, `t₂ Q`, `σ_u Q`, `σ_v Q`, `Q = 7 ^ c`, `c ≥ 3`,
with `P.q = Q ^ 2`, `R.q = s Q ^ 2` and `R.b = s P.b + ε Q ^ 2`, `s ∈ {2, 3, 4}`, `ε = ± 1`. The
end rows of both junctions (`junctionMat_end_right`) eliminate `P.b` and leave
`e det V σ_u t₂ - e' det W₂ s σ_v t₁ = Q (s σ_v a_W₂ + ε Q σ_v t₂ - s a_V t₂)`, whose left side the
windows bound by `180 < Q`. So the balance `σ_u t₂ = s σ_v t₁`, the sign law
`e det V = e' det W₂` and the descent row `s σ_v a_W₂ + ε Q σ_v t₂ = s a_V t₂` hold; with
`s ∣ σ_v t₂` and parity only three rows of cofactors remain (`even_junction_rows`). In the two rows
with `σ_v = 1` the reversed words of `V` and `W₂` form a translate pair one level down
(`even_junction_descent`).

Decide sites: none. -/

/-- The table of cofactors: under the windows, the balance, the divisibility `s ∣ σ_v t₂`, the
descent row (with `E = ε Q` odd) and parity, three rows remain. A case split over the bounds
`t₁, t₂, σ_v ≤ 3`, `2 ≤ s ≤ 4`, which do not depend on the level. -/
theorem even_rows_table (t₁ t₂ su sv s a₂ aV E : ℤ) (ht₁ : 1 ≤ t₁) (ht₁3 : t₁ ≤ 3)
    (ht₂ : 1 ≤ t₂) (ht₂3 : t₂ ≤ 3) (hsv : 1 ≤ sv) (hsv3 : sv ≤ 3) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hwp : 13 * (t₁ * t₂) ≤ 42) (hwr : 13 * (su * sv) ≤ 42 * s) (hb : su * t₂ = s * sv * t₁)
    (hsd : s ∣ sv * t₂) (hrow : s * sv * a₂ + E * sv * t₂ = s * aV * t₂) (pE : E % 2 = 1)
    (pa₂ : t₂ % 2 = 1 ∨ a₂ % 2 = 1) (paV : sv % 2 = 1 ∨ aV % 2 = 1) :
    (t₁ = 1 ∧ t₂ = 2 ∧ s = 2 ∧ su = 1 ∧ sv = 1) ∨ (t₁ = 1 ∧ t₂ = 3 ∧ s = 3 ∧ su = 1 ∧ sv = 1) ∨
      (t₁ = 1 ∧ t₂ = 3 ∧ s = 3 ∧ su = 3 ∧ sv = 3) := by
  interval_cases t₁ <;> interval_cases t₂ <;> interval_cases sv <;> interval_cases s <;> omega

/-- The integer law of two members split at the half level: the three rows of cofactors
`(t₁, t₂, s, σ_u, σ_v)`, the sign law and the descent row. -/
theorem even_rows_core (Q s ε e e' d₂ dV t₁ t₂ su sv y x Pb a₂ aV B₁ B₂ Bu Bv : ℤ)
    (hQ : 180 < Q) (hQ2 : ¬ (2 : ℤ) ∣ Q) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hsQ : IsCoprime s Q)
    (hε : ε = 1 ∨ ε = -1) (he : e = 1 ∨ e = -1) (he' : e' = 1 ∨ e' = -1)
    (hd₂ : d₂ = 1 ∨ d₂ = -1) (hdV : dV = 1 ∨ dV = -1) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hsu : 1 ≤ su) (hsv : 1 ≤ sv) (hy : 1 ≤ y) (hx : 1 ≤ x)
    (w₁ : t₁ * Q ≤ 6 * B₁) (w₂0 : 0 ≤ B₂) (w₂ : 7 * B₂ ≤ 6 * (t₂ * Q))
    (wu : su * Q ≤ 6 * Bu) (wv0 : 0 ≤ Bv) (wv : 7 * Bv ≤ 6 * (sv * Q))
    (hP : y * t₁ * t₂ * Q + B₁ * t₂ + e' * t₁ * B₂ = Q)
    (hR : x * su * sv * Q + Bu * sv + e * su * Bv = s * Q)
    (hEp : Pb * t₂ = a₂ * Q + e' * d₂ * t₁)
    (hEr : (s * Pb + ε * Q ^ 2) * sv = s * aV * Q + e * dV * su)
    (ha₂ : IsCoprime a₂ (t₂ * Q)) (haV : IsCoprime aV (sv * Q)) :
    ((t₁ = 1 ∧ t₂ = 2 ∧ s = 2 ∧ su = 1 ∧ sv = 1) ∨ (t₁ = 1 ∧ t₂ = 3 ∧ s = 3 ∧ su = 1 ∧ sv = 1) ∨
      (t₁ = 1 ∧ t₂ = 3 ∧ s = 3 ∧ su = 3 ∧ sv = 3)) ∧ e * dV = e' * d₂ ∧
      s * sv * a₂ + ε * Q * sv * t₂ = s * aV * t₂ := by
  have hQ0 : 0 < Q := by omega
  have hwp : 13 * (t₁ * t₂) ≤ 42 := by
    have a1 : t₂ * (t₁ * Q) ≤ t₂ * (6 * B₁) := mul_le_mul_of_nonneg_left w₁ (by omega)
    have a2 : t₁ * (7 * B₂) ≤ t₁ * (6 * (t₂ * Q)) := mul_le_mul_of_nonneg_left w₂ (by omega)
    have a3 : 0 ≤ t₁ * B₂ := mul_nonneg (by omega) w₂0
    have a5 : 0 ≤ t₁ * t₂ * Q := mul_nonneg (mul_nonneg (by omega) (by omega)) hQ0.le
    have a4 : 0 ≤ (y - 1) * (t₁ * t₂ * Q) := mul_nonneg (by omega) a5
    have h : 13 * (t₁ * t₂) * Q ≤ 42 * Q := by
      rcases he' with rfl | rfl <;> nlinarith
    exact le_of_mul_le_mul_right h hQ0
  have hwr : 13 * (su * sv) ≤ 42 * s := by
    have a1 : sv * (su * Q) ≤ sv * (6 * Bu) := mul_le_mul_of_nonneg_left wu (by omega)
    have a2 : su * (7 * Bv) ≤ su * (6 * (sv * Q)) := mul_le_mul_of_nonneg_left wv (by omega)
    have a3 : 0 ≤ su * Bv := mul_nonneg (by omega) wv0
    have a5 : 0 ≤ su * sv * Q := mul_nonneg (mul_nonneg (by omega) (by omega)) hQ0.le
    have a4 : 0 ≤ (x - 1) * (su * sv * Q) := mul_nonneg (by omega) a5
    have h : 13 * (su * sv) * Q ≤ 42 * s * Q := by
      rcases he with rfl | rfl <;> nlinarith
    exact le_of_mul_le_mul_right h hQ0
  have e1 : t₁ * 1 ≤ t₁ * t₂ := mul_le_mul_of_nonneg_left ht₂ (by omega)
  have e2 : 1 * t₂ ≤ t₁ * t₂ := mul_le_mul_of_nonneg_right ht₁ (by omega)
  have e3 : su * 1 ≤ su * sv := mul_le_mul_of_nonneg_left hsv (by omega)
  have e4 : 1 * sv ≤ su * sv := mul_le_mul_of_nonneg_right hsu (by omega)
  have ht₁3 : t₁ ≤ 3 := by omega
  have ht₂3 : t₂ ≤ 3 := by omega
  have hsu12 : su ≤ 12 := by omega
  have hsv12 : sv ≤ 12 := by omega
  have hw : e * dV * (su * t₂) - e' * d₂ * (s * sv * t₁) =
      Q * (s * sv * a₂ + ε * Q * sv * t₂ - s * aV * t₂) := by
    linear_combination (-t₂) * hEr + (s * sv) * hEp
  have hσ : e * dV = 1 ∨ e * dV = -1 := by
    rcases he with rfl | rfl <;> rcases hdV with rfl | rfl <;> norm_num
  have hτ : e' * d₂ = 1 ∨ e' * d₂ = -1 := by
    rcases he' with rfl | rfl <;> rcases hd₂ with rfl | rfl <;> norm_num
  have hX : 0 < su * t₂ := mul_pos (by omega) (by omega)
  have hX36 : su * t₂ ≤ 12 * 3 := mul_le_mul hsu12 ht₂3 (by omega) (by norm_num)
  have hY : 0 < s * sv * t₁ := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hssv : s * sv ≤ 4 * 12 := mul_le_mul hs4 hsv12 (by omega) (by norm_num)
  have hY144 : s * sv * t₁ ≤ 4 * 12 * 3 := mul_le_mul hssv ht₁3 (by omega) (by norm_num)
  have habs : |e * dV * (su * t₂) - e' * d₂ * (s * sv * t₁)| < Q := by
    rw [abs_lt]
    rcases hσ with h1 | h1 <;> rcases hτ with h2 | h2 <;> rw [h1, h2] <;> constructor <;> linarith
  have h0 := Int.eq_zero_of_abs_lt_dvd ⟨_, hw⟩ habs
  have hbal : su * t₂ = s * sv * t₁ ∧ e * dV = e' * d₂ := by
    rcases hσ with h1 | h1 <;> rcases hτ with h2 | h2 <;> rw [h1, h2] at h0 <;> rw [h1, h2] <;>
      constructor <;> linarith
  obtain ⟨hb1, hsign⟩ := hbal
  have hK : s * sv * a₂ + ε * Q * sv * t₂ - s * aV * t₂ = 0 := by
    rw [h0] at hw
    exact (mul_eq_zero.1 hw.symm).resolve_left hQ0.ne'
  have hrow : s * sv * a₂ + ε * Q * sv * t₂ = s * aV * t₂ := by linarith
  have hdvd : s ∣ Q * (sv * t₂) := by
    refine ⟨ε * (aV * t₂ - sv * a₂), ?_⟩
    rcases hε with rfl | rfl
    · linear_combination hK
    · linear_combination (-1 : ℤ) * hK
  have hsd : s ∣ sv * t₂ := hsQ.dvd_of_dvd_mul_left hdvd
  have hsv3 : sv ≤ 3 := by
    have h1 : 13 * (su * sv) * t₂ ≤ 42 * s * t₂ := mul_le_mul_of_nonneg_right hwr (by omega)
    have h2 : 13 * (su * sv) * t₂ = s * (13 * (sv * sv * t₁)) := by
      rw [show 13 * (su * sv) * t₂ = 13 * (su * t₂) * sv by ring, hb1]
      ring
    have h3 : s * (13 * (sv * sv * t₁)) ≤ s * (42 * t₂) := by linarith
    have h4 : 13 * (sv * sv * t₁) ≤ 42 * t₂ := le_of_mul_le_mul_left h3 (by omega)
    by_contra hc
    have h4' : (4 : ℤ) ≤ sv := by omega
    have h5 : 4 * 4 ≤ sv * sv := mul_le_mul h4' h4' (by norm_num) (by omega)
    have h6 : sv * sv * 1 ≤ sv * sv * t₁ :=
      mul_le_mul_of_nonneg_left ht₁ (mul_nonneg (by omega) (by omega))
    linarith
  have pQ : Q % 2 = 1 := by omega
  have pE : (ε * Q) % 2 = 1 := by rcases hε with rfl | rfl <;> omega
  have pa₂ : t₂ % 2 = 1 ∨ a₂ % 2 = 1 := by
    by_contra h
    have h2t : (2 : ℤ) ∣ t₂ := by omega
    have h2a : (2 : ℤ) ∣ a₂ := by omega
    rcases Int.isUnit_iff.1 (ha₂.isUnit_of_dvd' h2a (dvd_mul_of_dvd_left h2t Q)) with h | h <;>
      omega
  have paV : sv % 2 = 1 ∨ aV % 2 = 1 := by
    by_contra h
    have h2t : (2 : ℤ) ∣ sv := by omega
    have h2a : (2 : ℤ) ∣ aV := by omega
    rcases Int.isUnit_iff.1 (haV.isUnit_of_dvd' h2a (dvd_mul_of_dvd_left h2t Q)) with h | h <;>
      omega
  exact ⟨even_rows_table t₁ t₂ su sv s a₂ aV (ε * Q) ht₁ ht₁3 ht₂ ht₂3 hsv hsv3 hs2 hs4 hwp hwr
    hb1 hsd hrow pE pa₂ paV, hsign, hrow⟩

/-- A word with letters from one to five and the denominator `k 7 ^ c`, `c ≥ 1`: its matrix entry,
`k ≥ 1` and the two windows `q ≤ 6 b`, `0 ≤ b`, `7 b ≤ 6 q`. -/
theorem level_word_facts (c : ℕ) (hc : 1 ≤ c) (w : List ℕ) (k : ℕ) (hw : Letters w)
    (hq : den w = k * 7 ^ c) :
    (mat w).q = (k : ℤ) * 7 ^ c ∧ (1 : ℤ) ≤ k ∧ (k : ℤ) * 7 ^ c ≤ 6 * (mat w).b ∧
      0 ≤ (mat w).b ∧ 7 * (mat w).b ≤ 6 * ((k : ℤ) * 7 ^ c) := by
  have hQ7 : (7 : ℤ) ≤ 7 ^ c := by
    calc (7 : ℤ) = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ c := pow_le_pow_right₀ (by norm_num) hc
  have hqw := mat_q_of_den hq
  have hw0 : w ≠ [] := by
    rintro rfl
    have h1 : (1 : ℤ) = k * 7 ^ c := by simpa [mat] using hqw
    have : (7 : ℤ) ^ c ≤ 1 := Int.le_of_dvd one_pos ⟨k, by rw [h1]; ring⟩
    omega
  have hp : Pos w := fun y hy => (hw y hy).1
  obtain ⟨hb1, hbq, -, -, -⟩ := mat_bounds w hw0 hp
  have hk : (1 : ℤ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h] at hqw
      simp at hqw
      omega
    · exact_mod_cast h
  have h6 := den_le_six w hw0 hw
  have h7 := seven_b_le w hw (by rw [hqw]; nlinarith)
  rw [hqw] at h6 h7
  exact ⟨hqw, hk, h6, by omega, h7⟩

/-- A translate pair at the level `2 c`, `c ≥ 3`, whose members are junctions of words with letters
from one to five at the level `c` lies in one of three rows of cofactors `(t₁, t₂, s, σ_u, σ_v)`:
`(1, 2, 2, 1, 1)`, `(1, 3, 3, 1, 1)`, `(1, 3, 3, 3, 3)`; the signs satisfy `e det V = e' det W₂` and
the lower left entries of `W₂` and `V` satisfy the descent row. -/
theorem even_junction_rows (c : ℕ) (hc : 3 ≤ c) (w₁ w₂ u v : List ℕ) (t₁ t₂ su sv s : ℕ)
    (y x e' e ε : ℤ) (hw₁ : Letters w₁) (hw₂ : Letters w₂) (hu : Letters u) (hv : Letters v)
    (hq₁ : den w₁ = t₁ * 7 ^ c) (hq₂ : den w₂ = t₂ * 7 ^ c) (hqu : den u = su * 7 ^ c)
    (hqv : den v = sv * 7 ^ c) (hy : 1 ≤ y) (hx : 1 ≤ x) (he' : e' = 1 ∨ e' = -1)
    (he : e = 1 ∨ e = -1) (hε : ε = 1 ∨ ε = -1) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hP : (junctionMat (mat w₁) y e' (mat w₂)).q = 7 ^ (2 * c))
    (hR : (junctionMat (mat u) x e (mat v)).q = s * 7 ^ (2 * c))
    (hT : (junctionMat (mat u) x e (mat v)).b =
      s * (junctionMat (mat w₁) y e' (mat w₂)).b + ε * 7 ^ (2 * c)) :
    ((t₁ = 1 ∧ t₂ = 2 ∧ s = 2 ∧ su = 1 ∧ sv = 1) ∨ (t₁ = 1 ∧ t₂ = 3 ∧ s = 3 ∧ su = 1 ∧ sv = 1) ∨
      (t₁ = 1 ∧ t₂ = 3 ∧ s = 3 ∧ su = 3 ∧ sv = 3)) ∧ e * det (mat v) = e' * det (mat w₂) ∧
      (s : ℤ) * sv * (mat w₂).a + ε * 7 ^ c * sv * t₂ = s * (mat v).a * t₂ := by
  have hc1 : 1 ≤ c := by omega
  have hQ2 : (7 : ℤ) ^ (2 * c) = (7 ^ c) ^ 2 := by rw [← pow_mul, mul_comm]
  have hQ180 : (180 : ℤ) < 7 ^ c := by
    have h3 : (7 : ℤ) ^ 3 ≤ 7 ^ c := pow_le_pow_right₀ (by norm_num) hc
    norm_num at h3
    omega
  have hQ0 : (0 : ℤ) < 7 ^ c := by omega
  obtain ⟨hq₁', ht₁, w₁a, -, -⟩ := level_word_facts c hc1 w₁ t₁ hw₁ hq₁
  obtain ⟨hq₂', ht₂, -, w₂0, w₂b⟩ := level_word_facts c hc1 w₂ t₂ hw₂ hq₂
  obtain ⟨hqu', hsu, wua, -, -⟩ := level_word_facts c hc1 u su hu hqu
  obtain ⟨hqv', hsv, -, wv0, wvb⟩ := level_word_facts c hc1 v sv hv hqv
  have hP' : y * t₁ * t₂ * 7 ^ c + (mat w₁).b * t₂ + e' * t₁ * (mat w₂).b = 7 ^ c := by
    have hP2 := hP
    rw [junctionMat_q, hq₁', hq₂', hQ2] at hP2
    have h2 : (7 : ℤ) ^ c * (y * t₁ * t₂ * 7 ^ c + (mat w₁).b * t₂ + e' * t₁ * (mat w₂).b) =
        7 ^ c * 7 ^ c := by linear_combination hP2
    exact mul_left_cancel₀ hQ0.ne' h2
  have hR' : x * su * sv * 7 ^ c + (mat u).b * sv + e * su * (mat v).b = s * 7 ^ c := by
    have hR2 := hR
    rw [junctionMat_q, hqu', hqv', hQ2] at hR2
    have h2 : (7 : ℤ) ^ c * (x * su * sv * 7 ^ c + (mat u).b * sv + e * su * (mat v).b) =
        7 ^ c * (s * 7 ^ c) := by linear_combination hR2
    exact mul_left_cancel₀ hQ0.ne' h2
  have hEp : (junctionMat (mat w₁) y e' (mat w₂)).b * t₂ =
      (mat w₂).a * 7 ^ c + e' * det (mat w₂) * t₁ := by
    have hE := junctionMat_end_right (mat w₁) (mat w₂) y e'
    rw [hP, hq₁', hq₂', hQ2] at hE
    have h2 : (7 : ℤ) ^ c * ((junctionMat (mat w₁) y e' (mat w₂)).b * t₂) =
        7 ^ c * ((mat w₂).a * 7 ^ c + e' * det (mat w₂) * t₁) := by linear_combination hE
    exact mul_left_cancel₀ hQ0.ne' h2
  have hEr : (s * (junctionMat (mat w₁) y e' (mat w₂)).b + ε * (7 ^ c) ^ 2) * sv =
      s * (mat v).a * 7 ^ c + e * det (mat v) * su := by
    have hE := junctionMat_end_right (mat u) (mat v) x e
    rw [hT, hR, hqu', hqv', hQ2] at hE
    have h2 : (7 : ℤ) ^ c * ((s * (junctionMat (mat w₁) y e' (mat w₂)).b + ε * (7 ^ c) ^ 2) *
        sv) = 7 ^ c * (s * (mat v).a * 7 ^ c + e * det (mat v) * su) := by
      linear_combination hE
    exact mul_left_cancel₀ hQ0.ne' h2
  have hQodd : ¬ (2 : ℤ) ∣ 7 ^ c :=
    not_dvd_pow_seven (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) c
  have hsQ : IsCoprime (s : ℤ) (7 ^ c) := by
    apply IsCoprime.pow_right
    have hs : s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hs with rfl | rfl | rfl <;> exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have ha₂ : IsCoprime (mat w₂).a ((t₂ : ℤ) * 7 ^ c) := by rw [← hq₂']; exact a_coprime_q w₂
  have haV : IsCoprime (mat v).a ((sv : ℤ) * 7 ^ c) := by rw [← hqv']; exact a_coprime_q v
  obtain ⟨hrows, hsign, hrow⟩ := even_rows_core (7 ^ c) s ε e e' (det (mat w₂)) (det (mat v))
    t₁ t₂ su sv y x (junctionMat (mat w₁) y e' (mat w₂)).b (mat w₂).a (mat v).a (mat w₁).b
    (mat w₂).b (mat u).b (mat v).b hQ180 hQodd (by exact_mod_cast hs2) (by exact_mod_cast hs4)
    hsQ hε he he' (det_mat_unit w₂) (det_mat_unit v) ht₁ ht₂ hsu hsv hy hx w₁a w₂0 w₂b wua wv0
    wvb hP' hR' hEp hEr ha₂ haV
  refine ⟨?_, hsign, hrow⟩
  omega

/-- The descent of the rows with `σ_v = 1`: the reversed words of `V` (denominator `7 ^ c`) and of
`W₂` (denominator `s 7 ^ c`) form a translate pair one level down, `b = s b' - ε 7 ^ c`. -/
theorem even_junction_descent (c : ℕ) (hc : 3 ≤ c) (w₁ w₂ u v : List ℕ) (t₁ t₂ su sv s : ℕ)
    (y x e' e ε : ℤ) (hw₁ : Letters w₁) (hw₂ : Letters w₂) (hu : Letters u) (hv : Letters v)
    (hq₁ : den w₁ = t₁ * 7 ^ c) (hq₂ : den w₂ = t₂ * 7 ^ c) (hqu : den u = su * 7 ^ c)
    (hqv : den v = sv * 7 ^ c) (hy : 1 ≤ y) (hx : 1 ≤ x) (he' : e' = 1 ∨ e' = -1)
    (he : e = 1 ∨ e = -1) (hε : ε = 1 ∨ ε = -1) (hs2 : 2 ≤ s) (hs4 : s ≤ 4)
    (hP : (junctionMat (mat w₁) y e' (mat w₂)).q = 7 ^ (2 * c))
    (hR : (junctionMat (mat u) x e (mat v)).q = s * 7 ^ (2 * c))
    (hT : (junctionMat (mat u) x e (mat v)).b =
      s * (junctionMat (mat w₁) y e' (mat w₂)).b + ε * 7 ^ (2 * c)) (hsv1 : sv = 1) :
    den v.reverse = 7 ^ c ∧ den w₂.reverse = s * 7 ^ c ∧
      (mat w₂.reverse).b = s * (mat v.reverse).b - ε * 7 ^ c := by
  obtain ⟨hrows, -, hrow⟩ := even_junction_rows c hc w₁ w₂ u v t₁ t₂ su sv s y x e' e ε hw₁ hw₂
    hu hv hq₁ hq₂ hqu hqv hy hx he' he hε hs2 hs4 hP hR hT
  have ht : t₂ = s := by omega
  refine ⟨by rw [den_reverse, hqv, hsv1, one_mul], by rw [den_reverse, hq₂, ht], ?_⟩
  rw [mat_reverse, mat_reverse]
  simp only [tr]
  have hsv' : (sv : ℤ) = 1 := by exact_mod_cast hsv1
  have ht' : (t₂ : ℤ) = s := by exact_mod_cast ht
  rw [hsv', ht'] at hrow
  have hs0 : (s : ℤ) ≠ 0 := by positivity
  have h2 : (s : ℤ) * ((mat w₂).a - (s * (mat v).a - ε * 7 ^ c)) = 0 := by
    linear_combination hrow
  have := (mul_eq_zero.1 h2).resolve_left hs0
  linarith

end ZarembaSeven
