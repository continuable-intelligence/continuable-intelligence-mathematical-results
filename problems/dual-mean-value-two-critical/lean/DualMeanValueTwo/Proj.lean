import DualMeanValueTwo.Far

set_option autoImplicit false

/-!
# The far orientation: two exact arcs and one frequency band

Setting of `Far.lean`: on the Fejér circle `|z|² = Re z`, `q(x) = P(z) = ∑_{j ≤ K} e_j z^j` with
`1 = e_0 = e_1 ≥ e_2 ≥ ... ≥ e_K > 0`, and `(1 - z)P(z) = 1 - ∑_{i ≥ 2} p_i z^i`
(`p_{j+1} = e_j - e_{j+1}`, `p_{K+1} = e_K`).

* PJ (`one_le_norm_of_proj`): `Re((1 - z)P) ≥ |1 - z|` gives `|P| ≥ 1`; with
  `Re((1 - z)P) = ∑ p_i (1 - Re z^i)` (`re_one_sub_mul`) this projection is never weaker than the
  real inequality of `Far.lean`.
* RP (`one_le_re_of_im`): `(1 - Re z)(Re P - 1) = Im z · ∑ w_j Im z^j`, so `Re P ≥ 1` on the arc
  `|arg z| ≤ π/K` (`im_mul_im_pow_nonneg`).
* PI (`norm_one_sub_le_of_index`): for `Re z ≤ 21/25`, `1 - Re z^i ≥ |1 - z|` for every `i ≥ 2`
  (exact polynomial certificates `cert_two` ... `cert_six`).
* CB (`CharBand`, `one_le_norm_of_charBand`): on the remaining band `π/K ≤ |arg z|`,
  `cos² (arg z) ≥ 21/25`, the bound `1 - Re z^i ≥ min(1, 1 - cos(i arg z))` reduces PJ to an
  inequality for the law of `J` alone.

So `Statement` follows from `CharBand` on the far pairs (`statement_of_charBand`).
-/

namespace DualMeanValueTwo

open Finset Complex

/-- `(conj(1 - z) z^{j+1}).re = -(Im z)(Im z^j)` on the Fejér circle `|z|² = Re z`. -/
lemma re_conj_mul_pow (z : ℂ) (hz : Complex.normSq z = z.re) (j : ℕ) :
    ((starRingEnd ℂ) (1 - z) * z ^ (j + 1)).re = -(z.im * (z ^ j).im) := by
  have h1 : (starRingEnd ℂ) (1 - z) * z = (z.im : ℂ) * I := by
    have hm : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
      rw [mul_comm]; exact Complex.mul_conj z
    rw [map_sub, map_one, sub_mul, one_mul, hm, hz]
    apply Complex.ext <;> simp
  rw [pow_succ', ← mul_assoc, h1]
  simp [Complex.mul_re]

/-- The real part of the telescoped identity: with weights `w_j = e_j - e_{j+1}`,
`Re((1 - z)P(z)) = ∑_{j<N} w_j (1 - Re z^{j+1}) + e_N (1 - Re z^{N+1})` when `e_0 = 1`. -/
lemma re_one_sub_mul (e : ℕ → ℝ) (he0 : e 0 = 1) (z : ℂ) (N : ℕ) :
    ((1 - z) * ∑ j ∈ range (N + 1), (e j : ℂ) * z ^ j).re
      = ∑ j ∈ range N, (e j - e (j + 1)) * (1 - (z ^ (j + 1)).re)
        + e N * (1 - (z ^ (N + 1)).re) := by
  rw [ek_identity e z N]
  have htel : ∑ j ∈ range N, (e j - e (j + 1)) = e 0 - e N := Finset.sum_range_sub' e N
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul]
  have : ∑ j ∈ range N, (e j - e (j + 1)) * (1 - (z ^ (j + 1)).re)
      = ∑ j ∈ range N, (e j - e (j + 1)) - ∑ j ∈ range N, (e j - e (j + 1)) * (z ^ (j + 1)).re := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, htel, he0]
  ring

/-- A non-increasing finite sequence stays above its last term. -/
lemma le_of_mono (e : ℕ → ℝ) (N : ℕ) (hmono : ∀ j < N, e (j + 1) ≤ e j) :
    ∀ j ≤ N, e N ≤ e j := by
  have key : ∀ d j, j + d = N → e N ≤ e j := by
    intro d
    induction d with
    | zero => intro j hj; rw [← hj]; simp
    | succ d ih =>
      intro j hj
      have h1 := ih (j + 1) (by omega)
      have h2 := hmono j (by omega)
      linarith
  intro j hj
  exact key (N - j) j (by omega)

/-- `Re P` on a small arc: on the Fejér circle, if `(Im z)(Im z^j) ≥ 0` for every
`j ≤ N`, then `Re P(z) ≥ 1` for real `1 = e_0 ≥ e_1 ≥ ... ≥ e_N ≥ 0`. -/
lemma one_le_re_of_im (e : ℕ → ℝ) (he0 : e 0 = 1) (N : ℕ) (hN : 0 ≤ e N)
    (hmono : ∀ j < N, e (j + 1) ≤ e j) (z : ℂ) (hz : Complex.normSq z = z.re)
    (him : ∀ j ≤ N, 0 ≤ z.im * (z ^ j).im) :
    1 ≤ (∑ j ∈ range (N + 1), (e j : ℂ) * z ^ j).re := by
  set P := ∑ j ∈ range (N + 1), (e j : ℂ) * z ^ j with hP
  have hid := ek_identity e z N
  rw [← hP, he0] at hid
  -- multiply by conj(1 - z) and take real parts
  have hns : (starRingEnd ℂ) (1 - z) * (1 - z) = ((1 - z.re : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
    have : Complex.normSq (1 - z) = 1 - z.re := by
      rw [Complex.normSq_apply] at hz ⊢
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      nlinarith [hz]
    rw [this]
  have hkey : ((1 - z.re : ℝ) : ℂ) * P
      = (starRingEnd ℂ) (1 - z) * (((1 : ℝ) : ℂ)
        - ∑ j ∈ range N, ((e j - e (j + 1) : ℝ) : ℂ) * z ^ (j + 1) - (e N : ℂ) * z ^ (N + 1)) := by
    rw [← hid, ← mul_assoc, hns]
  have hre := congrArg Complex.re hkey
  rw [Complex.re_ofReal_mul] at hre
  have hexp : ((starRingEnd ℂ) (1 - z) * (((1 : ℝ) : ℂ)
      - ∑ j ∈ range N, ((e j - e (j + 1) : ℝ) : ℂ) * z ^ (j + 1) - (e N : ℂ) * z ^ (N + 1))).re
      = (1 - z.re) + ∑ j ∈ range N, (e j - e (j + 1)) * (z.im * (z ^ j).im)
        + e N * (z.im * (z ^ N).im) := by
    rw [mul_sub, mul_sub, Complex.sub_re, Complex.sub_re, Finset.mul_sum, Complex.re_sum]
    have h1 : ((starRingEnd ℂ) (1 - z) * ((1 : ℝ) : ℂ)).re = 1 - z.re := by simp
    have h2 : ∀ j, ((starRingEnd ℂ) (1 - z) * (((e j - e (j + 1) : ℝ) : ℂ) * z ^ (j + 1))).re
        = -((e j - e (j + 1)) * (z.im * (z ^ j).im)) := by
      intro j
      rw [mul_left_comm, Complex.re_ofReal_mul, re_conj_mul_pow z hz j]; ring
    have h3 : ((starRingEnd ℂ) (1 - z) * ((e N : ℂ) * z ^ (N + 1))).re
        = -(e N * (z.im * (z ^ N).im)) := by
      rw [mul_left_comm, Complex.re_ofReal_mul, re_conj_mul_pow z hz N]; ring
    rw [h1, h3, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_neg_distrib]
    ring
  rw [hexp] at hre
  have hS : 0 ≤ ∑ j ∈ range N, (e j - e (j + 1)) * (z.im * (z ^ j).im) :=
    Finset.sum_nonneg fun j hj => mul_nonneg (sub_nonneg.mpr (hmono j (Finset.mem_range.mp hj)))
      (him j (Finset.mem_range.mp hj).le)
  have hT : 0 ≤ e N * (z.im * (z ^ N).im) := mul_nonneg hN (him N le_rfl)
  by_cases ha : z.re < 1
  · have hpos : 0 < 1 - z.re := by linarith
    by_contra hcon
    have hcon := not_le.mp hcon
    have : (1 - z.re) * P.re < (1 - z.re) * 1 := mul_lt_mul_of_pos_left hcon hpos
    linarith
  · -- z.re ≥ 1 on the Fejér circle forces z = 1
    have hz1 : z = 1 := by
      have hre1 : z.re ≤ 1 := by
        have := Complex.normSq_apply z
        nlinarith [sq_nonneg z.im, sq_nonneg (z.re - 1)]
      have hre1' : z.re = 1 := le_antisymm hre1 (not_lt.mp ha)
      have him0 : z.im = 0 := by
        have := Complex.normSq_apply z
        rw [hz, hre1'] at this
        nlinarith [sq_nonneg z.im]
      exact Complex.ext (by simp [hre1']) (by simp [him0])
    rw [hP, hz1]
    simp only [one_pow, mul_one]
    have hsum : (1 : ℝ) ≤ ∑ j ∈ range (N + 1), e j := by
      rw [Finset.sum_range_succ', he0]
      have : 0 ≤ ∑ j ∈ range N, e (j + 1) := by
        refine Finset.sum_nonneg fun j hj => ?_
        have := le_of_mono e N hmono (j + 1) (Finset.mem_range.mp hj)
        linarith
      linarith
    have : (∑ j ∈ range (N + 1), (e j : ℂ)).re = ∑ j ∈ range (N + 1), e j := by
      rw [Complex.re_sum]; simp
    rw [this]; exact hsum

/-- Polar form of a power. -/
lemma pow_polar (z : ℂ) (j : ℕ) :
    z ^ j = ((‖z‖ ^ j : ℝ) : ℂ) * exp ((((j : ℝ) * arg z : ℝ) : ℂ) * I) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

lemma re_pow_polar (z : ℂ) (j : ℕ) : (z ^ j).re = ‖z‖ ^ j * Real.cos (j * arg z) := by
  rw [pow_polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma im_pow_polar (z : ℂ) (j : ℕ) : (z ^ j).im = ‖z‖ ^ j * Real.sin (j * arg z) := by
  rw [pow_polar, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Pointwise bound used on the band: `1 - Re z^j ≥ min(1, 1 - cos(j arg z))` for `|z| ≤ 1`. -/
lemma min_le_one_sub_re_pow (z : ℂ) (hz1 : ‖z‖ ≤ 1) (j : ℕ) :
    min 1 (1 - Real.cos (j * arg z)) ≤ 1 - (z ^ j).re := by
  rw [re_pow_polar]
  have hc1 : Real.cos (j * arg z) ≤ 1 := Real.cos_le_one _
  have hp0 : 0 ≤ ‖z‖ ^ j := pow_nonneg (norm_nonneg _) j
  have hp1 : ‖z‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1
  rcases le_or_gt 0 (Real.cos (j * arg z)) with h | h
  · exact (min_le_right _ _).trans (by nlinarith)
  · exact (min_le_left _ _).trans (by nlinarith)

/-- Polynomial certificates on `0 ≤ a ≤ 21/25` (per-index bound; the coefficients are exact
rationals). -/
lemma cert_two (a : ℝ) (ha : 0 ≤ a) (hc : a ≤ 21 / 25) :
    0 ≤ 3 * a - 3 * a ^ 2 - 4 * a ^ 3 + 4 * a ^ 4 := by
  set s := 21 / 25 - a with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have key : (21 / 25 : ℝ) ^ 4 * (3 * a - 3 * a ^ 2 - 4 * a ^ 3 + 4 * a ^ 4)
      = 63 / 25 * a * s ^ 3 + 3402 / 625 * a ^ 2 * s ^ 2 + 14931 / 15625 * a ^ 3 * s
        + 9324 / 390625 * a ^ 4 := by rw [hs]; ring
  have hR : 0 ≤ 63 / 25 * a * s ^ 3 + 3402 / 625 * a ^ 2 * s ^ 2 + 14931 / 15625 * a ^ 3 * s
      + 9324 / 390625 * a ^ 4 := by positivity
  rw [← key] at hR
  exact (mul_nonneg_iff_of_pos_left (by norm_num)).mp hR

lemma cert_three (a : ℝ) (ha : 0 ≤ a) (hc : a ≤ 21 / 25) :
    0 ≤ a + 6 * a ^ 2 - 8 * a ^ 3 + 9 * a ^ 4 - 24 * a ^ 5 + 16 * a ^ 6 := by
  set s := 21 / 25 - a with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have key : (21 / 25 : ℝ) ^ 6 * (a + 6 * a ^ 2 - 8 * a ^ 3 + 9 * a ^ 4 - 24 * a ^ 5 + 16 * a ^ 6)
      = 21 / 25 * a * s ^ 5 + 5271 / 625 * a ^ 2 * s ^ 4 + 321762 / 15625 * a ^ 3 * s ^ 3
        + 9397479 / 390625 * a ^ 4 * s ^ 2 + 56973651 / 9765625 * a ^ 5 * s
        + 96799836 / 244140625 * a ^ 6 := by rw [hs]; ring
  have hR : 0 ≤ 21 / 25 * a * s ^ 5 + 5271 / 625 * a ^ 2 * s ^ 4 + 321762 / 15625 * a ^ 3 * s ^ 3
        + 9397479 / 390625 * a ^ 4 * s ^ 2 + 56973651 / 9765625 * a ^ 5 * s
        + 96799836 / 244140625 * a ^ 6 := by positivity
  rw [← key] at hR
  exact (mul_nonneg_iff_of_pos_left (by norm_num)).mp hR

lemma cert_four (a : ℝ) (ha : 0 ≤ a) (hc : a ≤ 21 / 25) :
    0 ≤ a - 2 * a ^ 2 + 16 * a ^ 3 - 15 * a ^ 4 - 16 * a ^ 5 + 80 * a ^ 6 - 128 * a ^ 7
      + 64 * a ^ 8 := by
  set s := 21 / 25 - a with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have key : (21 / 25 : ℝ) ^ 8 * (a - 2 * a ^ 2 + 16 * a ^ 3 - 15 * a ^ 4 - 16 * a ^ 5
      + 80 * a ^ 6 - 128 * a ^ 7 + 64 * a ^ 8)
      = 21 / 25 * a * s ^ 7 + 2793 / 625 * a ^ 2 * s ^ 6 + 291501 / 15625 * a ^ 3 * s ^ 5
        + 3764082 / 78125 * a ^ 4 * s ^ 4 + 580517259 / 9765625 * a ^ 5 * s ^ 3
        + 2662396821 / 48828125 * a ^ 6 * s ^ 2 + 81291417627 / 6103515625 * a ^ 7 * s
        + 144796405404 / 152587890625 * a ^ 8 := by rw [hs]; ring
  have hR : 0 ≤ 21 / 25 * a * s ^ 7 + 2793 / 625 * a ^ 2 * s ^ 6 + 291501 / 15625 * a ^ 3 * s ^ 5
        + 3764082 / 78125 * a ^ 4 * s ^ 4 + 580517259 / 9765625 * a ^ 5 * s ^ 3
        + 2662396821 / 48828125 * a ^ 6 * s ^ 2 + 81291417627 / 6103515625 * a ^ 7 * s
        + 144796405404 / 152587890625 * a ^ 8 := by positivity
  rw [← key] at hR
  exact (mul_nonneg_iff_of_pos_left (by norm_num)).mp hR

lemma cert_five (a : ℝ) (ha : 0 ≤ a) (hc : a ≤ 21 / 25) :
    0 ≤ a - 10 * a ^ 3 + 40 * a ^ 4 - 32 * a ^ 5 + 25 * a ^ 6 - 200 * a ^ 7 + 560 * a ^ 8
      - 640 * a ^ 9 + 256 * a ^ 10 := by
  set s := 21 / 25 - a with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have key : (21 / 25 : ℝ) ^ 10 * (a - 10 * a ^ 3 + 40 * a ^ 4 - 32 * a ^ 5 + 25 * a ^ 6
      - 200 * a ^ 7 + 560 * a ^ 8 - 640 * a ^ 9 + 256 * a ^ 10)
      = 21 / 25 * a * s ^ 9 + 189 / 25 * a ^ 2 * s ^ 8 + 75978 / 3125 * a ^ 3 * s ^ 7
        + 3826998 / 78125 * a ^ 4 * s ^ 6 + 854282268 / 9765625 * a ^ 5 * s ^ 5
        + 1357274961 / 9765625 * a ^ 6 * s ^ 4 + 25316064522 / 244140625 * a ^ 7 * s ^ 3
        + 2597599800432 / 30517578125 * a ^ 8 * s ^ 2
        + 16086158618607 / 762939453125 * a ^ 9 * s
        + 146536659910956 / 95367431640625 * a ^ 10 := by rw [hs]; ring
  have hR : 0 ≤ 21 / 25 * a * s ^ 9 + 189 / 25 * a ^ 2 * s ^ 8 + 75978 / 3125 * a ^ 3 * s ^ 7
        + 3826998 / 78125 * a ^ 4 * s ^ 6 + 854282268 / 9765625 * a ^ 5 * s ^ 5
        + 1357274961 / 9765625 * a ^ 6 * s ^ 4 + 25316064522 / 244140625 * a ^ 7 * s ^ 3
        + 2597599800432 / 30517578125 * a ^ 8 * s ^ 2
        + 16086158618607 / 762939453125 * a ^ 9 * s
        + 146536659910956 / 95367431640625 * a ^ 10 := by positivity
  rw [← key] at hR
  exact (mul_nonneg_iff_of_pos_left (by norm_num)).mp hR

lemma cert_six (a : ℝ) (ha : 0 ≤ a) (hc : a ≤ 21 / 25) : 0 ≤ 1 - 2 * a ^ 2 + a ^ 5 := by
  set s := 21 / 25 - a with hs
  have hs0 : 0 ≤ s := by rw [hs]; linarith
  have key : (21 / 25 : ℝ) ^ 5 * (1 - 2 * a ^ 2 + a ^ 5)
      = s ^ 5 + 5 * a * s ^ 4 + 5368 / 625 * a ^ 2 * s ^ 3 + 3604 / 625 * a ^ 3 * s ^ 2
        + 479 / 625 * a ^ 4 * s + 68476 / 9765625 * a ^ 5 := by rw [hs]; ring
  have hR : 0 ≤ s ^ 5 + 5 * a * s ^ 4 + 5368 / 625 * a ^ 2 * s ^ 3 + 3604 / 625 * a ^ 3 * s ^ 2
        + 479 / 625 * a ^ 4 * s + 68476 / 9765625 * a ^ 5 := by positivity
  rw [← key] at hR
  exact (mul_nonneg_iff_of_pos_left (by norm_num)).mp hR

/-- From squares: `0 ≤ y`, `x² ≤ y²`, `0 ≤ x` give `x ≤ y`. -/
lemma le_of_sq_le_sq' (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y :=
  (pow_le_pow_iff_left₀ hx hy two_ne_zero).mp h

/-- Per index: on the Fejér circle with `Re z ≤ 21/25`, `|1 - z| ≤ 1 - Re z^i` for
every `i ≥ 2`. -/
lemma norm_one_sub_le_of_index (z : ℂ) (hz : Complex.normSq z = z.re) (ha : z.re ≤ 21 / 25)
    (i : ℕ) (hi : 2 ≤ i) : ‖1 - z‖ ≤ 1 - (z ^ i).re := by
  have hb : z.im ^ 2 = z.re - z.re ^ 2 := by rw [Complex.normSq_apply] at hz; nlinarith [hz]
  have ha0 : 0 ≤ z.re := by rw [← hz]; exact Complex.normSq_nonneg z
  have hn2 : ‖1 - z‖ ^ 2 = 1 - z.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith [hb]
  have hzn : ‖z‖ ^ 2 = z.re := by rw [← Complex.normSq_eq_norm_sq, hz]
  have hz1 : ‖z‖ ≤ 1 := by nlinarith [norm_nonneg z]
  have hR1 : (z ^ i).re ≤ 1 :=
    (Complex.re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz1)
  -- reduce to `1 - Re z ≤ (1 - R)^2`
  suffices hsq : 1 - z.re ≤ (1 - (z ^ i).re) ^ 2 by
    refine le_of_sq_le_sq' _ _ (norm_nonneg _) (by linarith) ?_
    rw [hn2]; exact hsq
  set a := z.re with hadef
  set b := z.im with hbdef
  rcases (show i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ 6 ≤ i by omega) with h | h | h | h | h
  · subst h
    have e : (z ^ 2).re = 2 * a ^ 2 - a := by
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re]
      linear_combination -hb
    rw [e]; nlinarith [cert_two a ha0 ha]
  · subst h
    have e : (z ^ 3).re = 4 * a ^ 3 - 3 * a ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
      linear_combination (-3 * a) * hb
    rw [e]; nlinarith [cert_three a ha0 ha]
  · subst h
    have e : (z ^ 4).re = 8 * a ^ 4 - 8 * a ^ 3 + a ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
      linear_combination (-6 * a ^ 2 + b ^ 2 + (a - a ^ 2)) * hb
    rw [e]; nlinarith [cert_four a ha0 ha]
  · subst h
    have e : (z ^ 5).re = 16 * a ^ 5 - 20 * a ^ 4 + 5 * a ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
      linear_combination (-10 * a ^ 3 + 5 * a * (b ^ 2 + (a - a ^ 2))) * hb
    rw [e]; nlinarith [cert_five a ha0 ha]
  · -- `Re z^i ≤ |z|^i ≤ |z|^6 = a^3`
    have hle : (z ^ i).re ≤ a ^ 3 := by
      have h1 : (z ^ i).re ≤ ‖z‖ ^ i := (Complex.re_le_norm _).trans (by rw [norm_pow])
      have h2 : ‖z‖ ^ i ≤ ‖z‖ ^ 6 := pow_le_pow_of_le_one (norm_nonneg _) hz1 h
      have h3 : ‖z‖ ^ 6 = a ^ 3 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hzn]
      linarith
    have ha1 : a ^ 3 ≤ 1 := pow_le_one₀ ha0 (by linarith)
    have hc6 := cert_six a ha0 ha
    have h1 : 1 - a ≤ (1 - a ^ 3) ^ 2 := by nlinarith
    have h2 : (1 - a ^ 3) ^ 2 ≤ (1 - (z ^ i).re) ^ 2 := by
      apply pow_le_pow_left₀ (by linarith); linarith
    linarith

/-- Lower bound for `Re((1 - z)P(z))` from bounds `L i ≤ 1 - Re z^i` on the indices `2 ≤ i ≤ N + 1`
(the index `1` carries the weight `e_0 - e_1 = 0`). -/
lemma sum_le_re_one_sub_mul (e : ℕ → ℝ) (he0 : e 0 = 1) (he1 : e 1 = 1) (N : ℕ) (hN1 : 1 ≤ N)
    (hN : 0 ≤ e N) (hmono : ∀ j < N, e (j + 1) ≤ e j) (z : ℂ) (L : ℕ → ℝ)
    (hL : ∀ i, 2 ≤ i → i ≤ N + 1 → L i ≤ 1 - (z ^ i).re) :
    ∑ j ∈ range N, (e j - e (j + 1)) * L (j + 1) + e N * L (N + 1)
      ≤ ((1 - z) * ∑ j ∈ range (N + 1), (e j : ℂ) * z ^ j).re := by
  rw [re_one_sub_mul e he0 z N]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro j hj
    have hjN := Finset.mem_range.mp hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp [he0, he1]
    · exact mul_le_mul_of_nonneg_left (hL (j + 1) (by omega) (by omega))
        (sub_nonneg.mpr (hmono j hjN))
  · exact mul_le_mul_of_nonneg_left (hL (N + 1) (by omega) le_rfl) hN

/-- Projection: `|1 - z| ≤ Re((1 - z)P)` and `z ≠ 1` give `|P| ≥ 1`. -/
lemma one_le_norm_of_proj (P z : ℂ) (hz1 : z ≠ 1) (h : ‖1 - z‖ ≤ ((1 - z) * P).re) :
    1 ≤ ‖P‖ := by
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hz1))
  have h2 : ((1 - z) * P).re ≤ ‖1 - z‖ * ‖P‖ := (Complex.re_le_norm _).trans (by rw [norm_mul])
  by_contra hc
  have hc := not_le.mp hc
  have : ‖1 - z‖ * ‖P‖ < ‖1 - z‖ * 1 := mul_lt_mul_of_pos_left hc hpos
  linarith

lemma ec_one (K M : ℕ) (hK : 1 ≤ K) : ec K M 1 = 1 := by
  unfold ec
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKM : (0 : ℝ) < (M : ℝ) + K := by positivity
  rw [Nat.choose_one_right, Nat.choose_one_right, pow_one]
  push_cast
  field_simp
  ring

/-- On the arc `|arg z| ≤ π/N` every `(Im z)(Im z^j)`, `j ≤ N`, is nonnegative. -/
lemma im_mul_im_pow_nonneg (z : ℂ) (N : ℕ) (hN : 1 ≤ N) (h : |arg z| ≤ Real.pi / N) (j : ℕ)
    (hj : j ≤ N) : 0 ≤ z.im * (z ^ j).im := by
  rw [im_pow_polar, ← Complex.norm_mul_sin_arg]
  set θ := arg z
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hφ : (j : ℝ) * |θ| ≤ Real.pi := by
    calc (j : ℝ) * |θ| ≤ N * (Real.pi / N) := by
          apply mul_le_mul hjN h (abs_nonneg θ) hN0.le
      _ = Real.pi := by field_simp
  have hθπ : |θ| ≤ Real.pi := by
    rw [abs_le]; exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  have hsym : Real.sin θ * Real.sin (j * θ) = Real.sin |θ| * Real.sin (j * |θ|) := by
    rcases abs_choice θ with h' | h' <;> rw [h']
    simp [mul_neg, Real.sin_neg]
  have key : 0 ≤ Real.sin θ * Real.sin (j * θ) := by
    rw [hsym]
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg θ) hθπ)
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hj0 (abs_nonneg θ)) hφ)
  have e : ‖z‖ * Real.sin θ * (‖z‖ ^ j * Real.sin (j * θ))
      = (‖z‖ * ‖z‖ ^ j) * (Real.sin θ * Real.sin (j * θ)) := by ring
  rw [e]
  exact mul_nonneg (mul_nonneg (norm_nonneg z) (pow_nonneg (norm_nonneg z) j)) key

/-- The band of frequencies left after the two exact arcs: for
`π/K ≤ φ ≤ π/2` with `cos² φ ≥ 21/25`, the law `P(J = i)` (`J ≥ 2`, `P(J > j) = e_j`) satisfies
`∑ P(J = i) min(1, 1 - cos(iφ)) ≥ sin φ`. -/
def CharBand (K M : ℕ) : Prop :=
  ∀ φ : ℝ, Real.pi / K ≤ φ → φ ≤ Real.pi / 2 → 21 / 25 ≤ Real.cos φ ^ 2 →
    Real.sin φ ≤ ∑ j ∈ range K, (ec K M j - ec K M (j + 1))
        * min 1 (1 - Real.cos ((j + 1 : ℕ) * φ))
      + ec K M K * min 1 (1 - Real.cos ((K + 1 : ℕ) * φ))

/-- `CharBand` is satisfiable: for `K ≤ 6` the band is empty (`cos²(π/6) = 3/4 < 21/25`). -/
theorem charBand_of_le_six (K M : ℕ) (hK : 1 ≤ K) (h6 : K ≤ 6) : CharBand K M := by
  intro φ h1 h2 h3
  exfalso
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK6 : (K : ℝ) ≤ 6 := by exact_mod_cast h6
  have hπ6 : Real.pi / 6 ≤ φ := le_trans (div_le_div_of_nonneg_left Real.pi_pos.le hK0 hK6) h1
  have hc : Real.cos φ ≤ Real.cos (Real.pi / 6) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hπ6
  have hc0 : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) h2
  rw [Real.cos_pi_div_six] at hc
  have h3' : Real.cos φ ^ 2 ≤ 3 / 4 := by
    have hs : (√3 / 2) ^ 2 = 3 / 4 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← hs]; exact pow_le_pow_left₀ hc0 hc 2
  linarith

/-- The far mode bound on the boundary circle from `CharBand`. The circle splits into the
arc `|arg z| ≤ π/K` (`Re P ≥ 1`, `one_le_re_of_im`), the arc `Re z ≤ 21/25` (per-index bound,
`norm_one_sub_le_of_index`) and the band between them (`CharBand`); on the last two the projection
`Re((1 - z)P) ≥ |1 - z|` gives `|P| ≥ 1` (`one_le_norm_of_proj`). -/
theorem one_le_norm_of_charBand (K M : ℕ) (hK : 1 ≤ K) (hcb : CharBand K M) (x : ℂ)
    (hx : Complex.normSq x = (((K : ℝ) + M) / K) * x.re) : 1 ≤ ‖1 + shiftedS M K x‖ := by
  set D := ((K : ℝ) + M) / K with hDdef
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hD : 0 < D := by positivity
  set z : ℂ := x / (D : ℂ) with hzdef
  have hq : 1 + shiftedS M K x = ∑ j ∈ range (K + 1), (ec K M j : ℂ) * z ^ j :=
    one_add_shiftedS_eq_ec K M hK x
  have hzc : Complex.normSq z = z.re := by
    have e1 : Complex.normSq z = Complex.normSq x / (D * D) := by
      rw [hzdef, Complex.normSq_div, Complex.normSq_ofReal]
    have e2 : z.re = x.re / D := by rw [hzdef, Complex.div_ofReal_re]
    rw [e1, e2, hx]; field_simp
  rw [hq]
  set P := ∑ j ∈ range (K + 1), (ec K M j : ℂ) * z ^ j with hP
  have he0 := ec_zero K M
  have he1 := ec_one K M hK
  have hN := ec_nonneg K M K hK
  have hmono : ∀ j < K, ec K M (j + 1) ≤ ec K M j := fun j hj => ec_succ_le K M j hK hj
  have hzn : ‖z‖ ^ 2 = z.re := by rw [← Complex.normSq_eq_norm_sq, hzc]
  have hz1 : ‖z‖ ≤ 1 := by
    have := Complex.re_le_norm z; nlinarith [norm_nonneg z]
  have hn2 : ‖1 - z‖ ^ 2 = 1 - z.re := by
    have hb : z.im ^ 2 = z.re - z.re ^ 2 := by
      rw [Complex.normSq_apply] at hzc; nlinarith [hzc]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    nlinarith [hb]
  have htel : ∑ j ∈ range K, (ec K M j - ec K M (j + 1)) = ec K M 0 - ec K M K :=
    Finset.sum_range_sub' _ K
  by_cases hb : z.re ≤ 21 / 25
  · -- the outer arc: the per-index bound
    have hne : z ≠ 1 := by intro h; rw [h] at hb; norm_num at hb
    refine one_le_norm_of_proj P z hne ?_
    have hs := sum_le_re_one_sub_mul (ec K M) he0 he1 K hK hN hmono z (fun _ => ‖1 - z‖)
      (fun i hi _ => norm_one_sub_le_of_index z hzc hb i hi)
    have e : ∑ j ∈ range K, (ec K M j - ec K M (j + 1)) * ‖1 - z‖ + ec K M K * ‖1 - z‖
        = ‖1 - z‖ := by
      rw [← Finset.sum_mul, htel, he0]; ring
    linarith
  · have hb' : 21 / 25 < z.re := not_le.mp hb
    have hz0 : z ≠ 0 := by intro h; rw [h] at hb'; norm_num at hb'
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hcos : Real.cos (arg z) = ‖z‖ := by
      have h1 : ‖z‖ * Real.cos (arg z) = ‖z‖ * ‖z‖ := by
        rw [Complex.norm_mul_cos_arg, ← hzn]; ring
      exact mul_left_cancel₀ hnz.ne' h1
    have hθ2 : |arg z| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith))
    by_cases hs : |arg z| ≤ Real.pi / K
    · -- the arc near `z = 1`: `Re P ≥ 1`
      have hre := one_le_re_of_im (ec K M) he0 K hN hmono z hzc
        (fun j hj => im_mul_im_pow_nonneg z K hK hs j hj)
      exact hre.trans (Complex.re_le_norm P)
    · -- the band: `CharBand`
      have hs' : Real.pi / K < |arg z| := not_le.mp hs
      have hpiK : 0 < Real.pi / K := by positivity
      have hcosφ : Real.cos |arg z| = ‖z‖ := by rw [Real.cos_abs]; exact hcos
      have hsinφ : 0 ≤ Real.sin |arg z| :=
        Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
      have hband := hcb |arg z| hs'.le hθ2.le (by rw [hcosφ, hzn]; exact hb'.le)
      have hne : z ≠ 1 := by
        intro h
        rw [h, Complex.arg_one, abs_zero] at hs'
        linarith
      refine one_le_norm_of_proj P z hne ?_
      have hcosj : ∀ i : ℕ, Real.cos (i * |arg z|) = Real.cos (i * arg z) := by
        intro i
        rcases abs_choice (arg z) with h' | h' <;> rw [h']
        rw [mul_neg, Real.cos_neg]
      have hsum := sum_le_re_one_sub_mul (ec K M) he0 he1 K hK hN hmono z
        (fun i => min 1 (1 - Real.cos (i * |arg z|)))
        (fun i _ _ => by rw [hcosj i]; exact min_le_one_sub_re_pow z hz1 i)
      have hsin2 : Real.sin |arg z| ^ 2 = 1 - z.re := by
        rw [Real.sin_sq, hcosφ, hzn]
      have hle : ‖1 - z‖ ≤ Real.sin |arg z| :=
        le_of_sq_le_sq' _ _ (norm_nonneg _) hsinφ (by rw [hn2, hsin2])
      linarith

/-- The hard zone of `Far.lean` follows from `CharBand`. -/
theorem hardZone_of_charBand (K M : ℕ) (hK : 1 ≤ K) (h : CharBand K M) : HardZone K M :=
  fun x hx _ => one_le_norm_of_charBand K M hK h x hx

/-- `Statement` from `CharBand` on the far pairs. -/
theorem statement_of_charBand (H : ∀ k m : ℕ, 4 ≤ k → k + 2 ≤ m → CharBand m k) : Statement :=
  statement_of_hardZone fun k m hk hkm => hardZone_of_charBand m k (by omega) (H k m hk hkm)

end DualMeanValueTwo
