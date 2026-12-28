import ZarembaSeven.TranslateFolds
import ZarembaSeven.OddLaws
import ZarembaSeven.TwistedLayer

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Translate pairs whose upper member is a square.

A translate pair at the level `2 c` is a word `p` of `7 ^ (2 c)` and a word `r` of `s 7 ^ (2 c)`,
`s ∈ {2, 3, 4}`, with `b_r = s b_p + ε 7 ^ (2 c)`, `ε = ± 1` (`fold_translate_iff`). When `p` is
the square `W [[z, -1], [1, 0]] Wᵀ` of a word `W` of `7 ^ c`, its upper right entry is `- det W`
modulo `7 ^ c` (`selfFold_b_mod`).

* `self_fold_pair_ne`: the lower member is never the self-fold of a word of `7 ^ c`, at any level
  `c ≥ 1`: modulo seven the translate asks `s det W ≡ det W'`.
* `square_pair_core`, `square_junction_pair_empty`: the lower member is never a junction
  `U [[x, e], [1, 0]] Vᵀ`, `x ≥ 1`, `e = ± 1`, of two words with letters from one to five and
  denominators `σ_u 7 ^ c`, `σ_v 7 ^ c`, `c ≥ 3`. The end row of the junction
  (`junctionMat_end_right`) reads `(s b_p + ε 7 ^ (2 c)) σ_v = s a_V 7 ^ c + e σ_u det V`; the
  window of the junction gives `13 σ_u σ_v ≤ 42 s`; so `e σ_u det V = - s σ_v det W`, then
  `σ_u = s σ_v` and `s ∣ σ_v`, against the window.
* `square_cross_pairs_empty`, `square_cross_pairs_eighteen_empty`: in the form of
  `fold_translate_iff`, no translate pair at the level `2 c` (at the level `18`) has the square
  of a word of `7 ^ c` (of `7 ^ 9`) as its upper member and a junction of two words of the level
  `c` (of the level `9`) as its lower member.

Decide sites: none. -/

/-- The lower member of a translate pair is never the self-fold of a word of `7 ^ c` when the
upper member is the square of a word of `7 ^ c`: modulo seven the translate asks
`s det W ≡ det W'`, and `s det W - det W'` lies in `{± (s - 1), ± (s + 1)}`. -/
theorem self_fold_pair_ne (c : ℕ) (hc : 1 ≤ c) (w w' : List ℕ) (hw : den w = 7 ^ c)
    (hw' : den w' = 7 ^ c) (z x s ε : ℤ) (hs : s = 2 ∨ s = 3 ∨ s = 4) :
    (junctionMat (mat w') x (-1) (mat w')).b ≠
      s * (junctionMat (mat w) z (-1) (mat w)).b + ε * 7 ^ (2 * c) := by
  intro h
  have hq : (mat w).q = 7 ^ c := by rw [(mat_den w).1, hw]; push_cast; rfl
  have hq' : (mat w').q = 7 ^ c := by rw [(mat_den w').1, hw']; push_cast; rfl
  have h7 : (7 : ℤ) ∣ 7 ^ c := dvd_pow_self 7 (by omega)
  obtain ⟨k₁, hk₁⟩ := ((selfFold_b_mod (mat w) z).of_dvd (hq ▸ h7)).dvd
  obtain ⟨k₂, hk₂⟩ := ((selfFold_b_mod (mat w') x).of_dvd (hq' ▸ h7)).dvd
  obtain ⟨m, hm⟩ : (7 : ℤ) ∣ 7 ^ (2 * c) := dvd_pow_self 7 (by omega)
  have key : s * det (mat w) - det (mat w') = 7 * (k₂ - s * k₁ + ε * m) := by
    rw [hm] at h
    linear_combination h - s * hk₁ + hk₂
  generalize k₂ - s * k₁ + ε * m = K at key
  rcases det_mat_unit w with d | d <;> rcases det_mat_unit w' with d' | d' <;>
    rcases hs with rfl | rfl | rfl <;> rw [d, d'] at key <;> omega

/-- The integer core: a junction row `x σ_u σ_v Q + b_U σ_v + e σ_u b_V = s Q` with the windows
`σ_u Q ≤ 6 b_U`, `0 ≤ b_V`, `7 b_V ≤ 6 σ_v Q` and the end row
`(s P_b + ε Q ^ 2) σ_v = s a_V Q + e σ_u d_V` with `P_b ≡ δ` modulo `Q`, `δ, d_V, e, ε = ± 1`,
`s ∈ {2, 3, 4}` prime to `Q > 60`, have no solution. -/
theorem square_pair_core (Q s ε e δ dV su sv x Pb aV Bu Bv : ℤ) (hQ : 60 < Q) (hs2 : 2 ≤ s)
    (hs4 : s ≤ 4) (hsQ : IsCoprime s Q) (hε : ε = 1 ∨ ε = -1) (he : e = 1 ∨ e = -1)
    (hδ : δ = 1 ∨ δ = -1) (hdV : dV = 1 ∨ dV = -1) (hsu : 1 ≤ su) (hsv : 1 ≤ sv) (hx : 1 ≤ x)
    (hPb : Q ∣ δ - Pb) (wu : su * Q ≤ 6 * Bu) (wv0 : 0 ≤ Bv) (wv : 7 * Bv ≤ 6 * (sv * Q))
    (hR : x * su * sv * Q + Bu * sv + e * su * Bv = s * Q)
    (hT : (s * Pb + ε * Q ^ 2) * sv = s * aV * Q + e * su * dV) : False := by
  have hQ0 : 0 < Q := by omega
  have a1 : sv * (su * Q) ≤ sv * (6 * Bu) := mul_le_mul_of_nonneg_left wu (by omega)
  have a2 : su * (7 * Bv) ≤ su * (6 * (sv * Q)) := mul_le_mul_of_nonneg_left wv (by omega)
  have a3 : 0 ≤ su * Bv := mul_nonneg (by omega) wv0
  have a5 : 0 ≤ su * sv * Q := mul_nonneg (mul_nonneg (by omega) (by omega)) hQ0.le
  have a4 : 0 ≤ (x - 1) * (su * sv * Q) := mul_nonneg (by omega) a5
  have hwin : 13 * (su * sv) * Q ≤ 42 * s * Q := by
    rcases he with rfl | rfl <;> nlinarith
  have hP : 13 * (su * sv) ≤ 42 * s := le_of_mul_le_mul_right hwin hQ0
  have hsu12 : su ≤ 12 := by nlinarith
  have hsv12 : sv ≤ 12 := by nlinarith
  obtain ⟨m, hm⟩ := hPb
  have hw : e * su * dV - s * sv * δ = Q * (-(s * sv * m) + ε * Q * sv - s * aV) := by
    linear_combination (-1 : ℤ) * hT + (-(s * sv)) * hm
  have habs : |e * su * dV - s * sv * δ| < Q := by
    have hssv : s * sv ≤ 48 := by nlinarith
    have hssv0 : 0 ≤ s * sv := by nlinarith
    rw [abs_lt]
    rcases he with rfl | rfl <;> rcases hdV with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      constructor <;> linarith
  have h0 : e * su * dV - s * sv * δ = 0 := Int.eq_zero_of_abs_lt_dvd ⟨_, hw⟩ habs
  have hssv1 : 0 < s * sv := by nlinarith
  have hsu_eq : su = s * sv := by
    rcases he with rfl | rfl <;> rcases hdV with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      linarith
  have hK : -(s * sv * m) + ε * Q * sv - s * aV = 0 := by
    rw [h0] at hw
    exact (mul_eq_zero.1 hw.symm).resolve_left hQ0.ne'
  have hsdvd : s ∣ Q * sv := by
    refine ⟨ε * (sv * m + aV), ?_⟩
    rcases hε with rfl | rfl
    · linear_combination hK
    · linear_combination (-1 : ℤ) * hK
  have hsv' : s ∣ sv := hsQ.dvd_of_dvd_mul_left hsdvd
  have hs_le : s ≤ sv := Int.le_of_dvd (by omega) hsv'
  rw [hsu_eq] at hP
  have h4 : 4 ≤ sv * sv := by nlinarith
  have h4s : 4 * s ≤ s * (sv * sv) := by
    nlinarith [mul_le_mul_of_nonneg_left h4 (by omega : (0 : ℤ) ≤ s)]
  nlinarith

/-- No junction of two words with letters from one to five and denominators `σ_u 7 ^ c`,
`σ_v 7 ^ c`, `c ≥ 3`, with a connector `x ≥ 1` and a sign `e = ± 1`, has the denominator
`s 7 ^ (2 c)`, `s ∈ {2, 3, 4}`, and the upper right entry `s b_p + ε 7 ^ (2 c)` for the square
`p = W [[z, -1], [1, 0]] Wᵀ` of a word of `7 ^ c`. -/
theorem square_junction_pair_empty (c : ℕ) (hc : 3 ≤ c) (w u v : List ℕ) (su sv : ℕ)
    (z x e s ε : ℤ) (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1) (he : e = 1 ∨ e = -1)
    (hx : 1 ≤ x) (hu : Letters u) (hv : Letters v) (hw : den w = 7 ^ c)
    (hqu : den u = su * 7 ^ c) (hqv : den v = sv * 7 ^ c)
    (hR : (junctionMat (mat u) x e (mat v)).q = s * 7 ^ (2 * c))
    (hT : (junctionMat (mat u) x e (mat v)).b =
      s * (junctionMat (mat w) z (-1) (mat w)).b + ε * 7 ^ (2 * c)) : False := by
  have hQ2 : (7 : ℤ) ^ (2 * c) = (7 ^ c) ^ 2 := by rw [← pow_mul, mul_comm]
  have hQ60 : (60 : ℤ) < 7 ^ c := by
    have h3 : (7 : ℤ) ^ 3 ≤ 7 ^ c := pow_le_pow_right₀ (by norm_num) hc
    norm_num at h3
    omega
  have hQ0 : (0 : ℤ) < 7 ^ c := by omega
  have hqw : (mat w).q = 7 ^ c := by rw [(mat_den w).1, hw]; push_cast; rfl
  have hqU : (mat u).q = (su : ℤ) * 7 ^ c := mat_q_of_den hqu
  have hqV : (mat v).q = (sv : ℤ) * 7 ^ c := mat_q_of_den hqv
  have nonempty : ∀ (t : List ℕ) (k : ℕ), (mat t).q = (k : ℤ) * 7 ^ c → t ≠ [] := by
    rintro t k ht rfl
    have h1 : (1 : ℤ) = k * 7 ^ c := by simpa [mat] using ht
    have : (7 : ℤ) ^ c ≤ 1 := Int.le_of_dvd one_pos ⟨k, by rw [h1]; ring⟩
    omega
  have hu0 := nonempty u su hqU
  have hv0 := nonempty v sv hqV
  have hup : Pos u := fun y hy => (hu y hy).1
  have hvp : Pos v := fun y hy => (hv y hy).1
  have one_le : ∀ (t : List ℕ) (k : ℕ), t ≠ [] → Pos t → (mat t).q = (k : ℤ) * 7 ^ c →
      (1 : ℤ) ≤ k := by
    intro t k ht hp hq
    obtain ⟨h1, h2, -, -, -⟩ := mat_bounds t ht hp
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk] at hq
      simp at hq
      omega
    · exact_mod_cast hk
  have hsu1 := one_le u su hu0 hup hqU
  have hsv1 := one_le v sv hv0 hvp hqV
  have wu := den_le_six u hu0 hu
  have wv := seven_b_le v hv (by rw [hqV]; nlinarith)
  have wv0 := (b_le_q v hvp).1
  rw [hqU] at wu
  rw [hqV] at wv
  have hR' : x * su * sv * 7 ^ c + (mat u).b * sv + e * su * (mat v).b = s * 7 ^ c := by
    rw [junctionMat_q, hqU, hqV, hQ2] at hR
    have h2 : (7 : ℤ) ^ c * (x * su * sv * 7 ^ c + (mat u).b * sv + e * su * (mat v).b) =
        7 ^ c * (s * 7 ^ c) := by linear_combination hR
    exact mul_left_cancel₀ hQ0.ne' h2
  have hT' : (s * (junctionMat (mat w) z (-1) (mat w)).b + ε * (7 ^ c) ^ 2) * sv =
      s * (mat v).a * 7 ^ c + e * su * det (mat v) := by
    have hE := junctionMat_end_right (mat u) (mat v) x e
    rw [hT, hR, hqU, hqV, hQ2] at hE
    have h2 : (7 : ℤ) ^ c * ((s * (junctionMat (mat w) z (-1) (mat w)).b + ε * (7 ^ c) ^ 2) * sv) =
        7 ^ c * (s * (mat v).a * 7 ^ c + e * su * det (mat v)) := by linear_combination hE
    exact mul_left_cancel₀ hQ0.ne' h2
  have hPb : (7 : ℤ) ^ c ∣ -det (mat w) - (junctionMat (mat w) z (-1) (mat w)).b := by
    have := (selfFold_b_mod (mat w) z).dvd
    rwa [hqw] at this
  have hsQ : IsCoprime s (7 ^ c) := by
    apply IsCoprime.pow_right
    have hs : s = 2 ∨ s = 3 ∨ s = 4 := by omega
    rcases hs with rfl | rfl | rfl <;> exact Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have hδ : -det (mat w) = 1 ∨ -det (mat w) = -1 := by
    rcases det_mat_unit w with d | d <;> rw [d] <;> norm_num
  exact square_pair_core (7 ^ c) s ε e (-det (mat w)) (det (mat v)) su sv x
    (junctionMat (mat w) z (-1) (mat w)).b (mat v).a (mat u).b (mat v).b hQ60 hs2 hs4 hsQ hε he
    hδ (det_mat_unit v) hsu1 hsv1 hx hPb wu wv0 wv hR' hT'

/-- In the form of `fold_translate_iff`: no translate pair at the level `2 c`, `c ≥ 3`, has the
square of a word of `7 ^ c` as its upper member and a junction of two words of the level `c` with
letters from one to five as its lower member. -/
theorem square_cross_pairs_empty (c : ℕ) (hc : 3 ≤ c) :
    ¬ ∃ (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε : ℤ),
      oddOrb_shapedList p ∧ oddOrb_shapedList r ∧ den p = 7 ^ (2 * c) ∧
      den r = s * 7 ^ (2 * c) ∧ 2 ≤ s ∧ s ≤ 4 ∧ (ε = 1 ∨ ε = -1) ∧
      (mat r).b = s * (mat p).b + ε * 7 ^ (2 * c) ∧
      den w = 7 ^ c ∧ mat p = junctionMat (mat w) z (-1) (mat w) ∧
      Letters u ∧ Letters v ∧ den u = su * 7 ^ c ∧ den v = sv * 7 ^ c ∧ 1 ≤ x ∧
      (e = 1 ∨ e = -1) ∧ mat r = junctionMat (mat u) x e (mat v) := by
  rintro ⟨p, r, w, u, v, s, su, sv, z, x, e, ε, -, -, -, hqr, hs2, hs4, hε, hb, hw, hp, hu, hv,
    hqu, hqv, hx, he, hr⟩
  refine square_junction_pair_empty c hc w u v su sv z x e s ε (by exact_mod_cast hs2)
    (by exact_mod_cast hs4) hε he hx hu hv hw hqu hqv ?_ ?_
  · rw [← hr]
    exact mat_q_of_den hqr
  · rw [← hr, ← hp]
    exact hb

/-- At the level `18`: no translate pair at the level `18` has the square of a word of `7 ^ 9` as
its upper member and a junction of two words of the level `9` with letters from one to five as its
lower member. -/
theorem square_cross_pairs_eighteen_empty :
    ¬ ∃ (p r w u v : List ℕ) (s su sv : ℕ) (z x e ε : ℤ),
      oddOrb_shapedList p ∧ oddOrb_shapedList r ∧ den p = 7 ^ 18 ∧
      den r = s * 7 ^ 18 ∧ 2 ≤ s ∧ s ≤ 4 ∧ (ε = 1 ∨ ε = -1) ∧
      (mat r).b = s * (mat p).b + ε * 7 ^ 18 ∧
      den w = 7 ^ 9 ∧ mat p = junctionMat (mat w) z (-1) (mat w) ∧
      Letters u ∧ Letters v ∧ den u = su * 7 ^ 9 ∧ den v = sv * 7 ^ 9 ∧ 1 ≤ x ∧
      (e = 1 ∨ e = -1) ∧ mat r = junctionMat (mat u) x e (mat v) :=
  square_cross_pairs_empty 9 (by norm_num)

end ZarembaSeven
