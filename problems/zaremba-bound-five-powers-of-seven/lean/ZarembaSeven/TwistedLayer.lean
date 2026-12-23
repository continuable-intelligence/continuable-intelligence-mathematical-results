import ZarembaSeven.Twisted

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The twisted folds of T. B. Hughes (Edition 7, Lemma 3(2)) over `z = 7` with any factor `t`
(the layer `T_t`), read by Euclid's algorithm, and the state they leave for the next step.

* `twisted_quotients`: the partial quotients of `a / q + σ t / (z q²)` are a word of `a / q` with
  determinant `σ` followed by those of `(z q - t r) / (t q)`, `r` its upper right entry.
* `twisted_step`: one step `T_t`, `7 ^ c → 7 ^ (2 c + 1)`, for any factor `t`.
* `pure_prefix_twisted`, `pure_prefix_letters`: every word of `7 q²` that begins with a word of
  `q` is such a step with `1 ≤ t ≤ 6`, and with letters at most five `2 ≤ t ≤ 5`.
* `fold_state`, `twisted_state`: the upper right entry after a classical fold `a / q ± 1 / q²`
  and after a step `T_t`, in closed form; `twisted_after_fold`: the tail of a step `T_t` after a
  classical fold is the expansion of `7 / t - a / q ± 1 / q²` (or of `7 / t - 1 + a / q ∓ 1 / q²`).
* `int_fold`, `fold_letter`, `twisted_twice_blocked`, `twisted_four_twice`: a second step with the
  same factor `t` after a step `T_t` carries a letter at least six when `t ∣ d (7 q - S)` for some
  `d` with `d² ∣ t` (`S` the lower right entry of the first tail); for `t = 4` always;
  `twisted_twice_square`: when `t ∣ (7 q)² - σ`; `twisted_three_twice`, `twisted_five_twice`: for
  `t = 3` when `σ = 1`, for `t = 5` when `σ = (-1) ^ (c + 1)`. -/

/-- Euclid's algorithm reads a twisted fold: if `u` is a word of positive letters with the
entries `q`, `r` in its first row, `A = z a q + σ t` with `a`, `σ` its lower left entry and its
determinant, `B = z q²`, and `0 < t q < N = z q - t r`, then the partial quotients of `A / B` are
`u` followed by those of `t q / N`. -/
theorem twisted_quotients (u : List ℕ) (hu : Pos u) (z t q r N A B : ℕ)
    (hq : (mat u).q = q) (hr : (mat u).b = r) (hN : (N : ℤ) = z * q - t * r)
    (h0 : 0 < t * q) (h1 : t * q < N)
    (hA : (A : ℤ) = z * (mat u).a * q + det (mat u) * t) (hB : (B : ℤ) = z * q ^ 2) :
    0 < A ∧ A < B ∧ quotients A B = u ++ quotients (t * q) N :=
  quotients_prefix u hu (t * q) N h0 h1 A B
    (by rw [hA, hN]; simp only [det]; rw [hq, hr]; push_cast; ring)
    (by rw [hB, hN, hq, hr]; push_cast; ring)

/-- One twisted fold `T_t` over `z = 7` with any factor `t`: a word `w` of `7 ^ c` and a
canonical word of `(7 · 7 ^ c - t r) / (t · 7 ^ c)` (`r` the upper right entry of `w`), both with
letters at most five, glue to a witness for `7 ^ (2 c + 1)`. -/
theorem twisted_step (w v : List ℕ) (e c t : ℕ) (he : 2 ≤ e) (hw : Letters w)
    (hv : Letters (v ++ [e])) (hq : den w = 7 ^ c)
    (hN : (den (v ++ [e]) : ℤ) = 7 * 7 ^ c - t * (mat w).b)
    (hD : num (v ++ [e]) = t * 7 ^ c) :
    IsZaremba 5 (7 ^ (2 * c + 1)) := by
  have ea : w ++ v ++ [e] = w ++ (v ++ [e]) := by simp
  refine isZaremba_word (w ++ v) e _ he ?_ ?_
  · intro y hy
    rw [ea, List.mem_append] at hy
    rcases hy with hy | hy
    · exact hw y hy
    · exact hv y hy
  · rw [ea]
    have h : ((den (w ++ (v ++ [e])) : ℕ) : ℤ) = ((7 ^ (2 * c + 1) : ℕ) : ℤ) := by
      rw [← (mat_den _).1, mat_append w (v ++ [e])]
      simp only [mul]
      rw [(mat_den w).1, (mat_den (v ++ [e])).1, (mat_den (v ++ [e])).2, hq, hN, hD]
      push_cast
      ring
    exact_mod_cast h

/-- The determinant makes the first row of a continuant matrix coprime. -/
theorem isCoprime_row (w : List ℕ) : IsCoprime (mat w).q (mat w).b := by
  have hd := det_mat w
  simp only [det] at hd
  rcases neg_one_pow_eq_or ℤ w.length with h | h <;> rw [h] at hd
  · exact ⟨(mat w).s, -(mat w).a, by linear_combination hd⟩
  · exact ⟨-(mat w).s, (mat w).a, by linear_combination -hd⟩

/-- Every pure-prefix step of the shape `q → 7 q²` is a twisted fold: if a word `w` of
denominator `q` is followed by a canonical word `v ++ [e]` and the glued word has the denominator
`7 q²`, then `v ++ [e]` is the canonical word of `(7 q - t r) / (t q)` for some `1 ≤ t ≤ 6`. -/
theorem pure_prefix_twisted (w v : List ℕ) (e q : ℕ) (he : 2 ≤ e) (hw : Pos w)
    (hv : Pos (v ++ [e])) (hq0 : 1 ≤ q) (hq : den w = q)
    (hW : den (w ++ v ++ [e]) = 7 * q ^ 2) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ 6 ∧ num (v ++ [e]) = t * q ∧
      (den (v ++ [e]) : ℤ) = 7 * q - t * (mat w).b := by
  obtain ⟨p0, p1, -⟩ := quotients_word v e he fun y hy => hv y (by simp [hy])
  have hW' : den (w ++ (v ++ [e])) = 7 * q ^ 2 := by
    rw [← hW]
    simp
  have key : (7 * q ^ 2 : ℤ) = q * den (v ++ [e]) + (mat w).b * num (v ++ [e]) := by
    have h := (mat_den (w ++ (v ++ [e]))).1
    rw [hW', mat_append w (v ++ [e])] at h
    simp only [mul] at h
    rw [(mat_den w).1, (mat_den (v ++ [e])).1, (mat_den (v ++ [e])).2, hq] at h
    push_cast at h
    linarith
  have hco := isCoprime_row w
  rw [(mat_den w).1, hq] at hco
  have hdvd : (q : ℤ) ∣ (num (v ++ [e]) : ℤ) * (mat w).b :=
    ⟨7 * q - den (v ++ [e]), by linear_combination -key⟩
  obtain ⟨T, hT⟩ := hco.dvd_of_dvd_mul_right hdvd
  have hq0' : (0 : ℤ) < q := by exact_mod_cast hq0
  have hp0' : (0 : ℤ) < num (v ++ [e]) := by exact_mod_cast p0
  have hT0 : 0 < T := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le hT0.le
  have hnum : num (v ++ [e]) = t * q := by
    have : ((num (v ++ [e]) : ℕ) : ℤ) = ((t * q : ℕ) : ℤ) := by rw [hT]; push_cast; ring
    exact_mod_cast this
  have hden : (den (v ++ [e]) : ℤ) = 7 * q - t * (mat w).b := by
    have : (q : ℤ) * den (v ++ [e]) = q * (7 * q - t * (mat w).b) := by
      rw [hT] at key
      linear_combination -key
    exact mul_left_cancel₀ hq0'.ne' this
  obtain ⟨-, n2, -, -⟩ := mat_nonneg w hw
  have hlt : (num (v ++ [e]) : ℤ) < den (v ++ [e]) := by exact_mod_cast p1
  rw [hnum, hden] at hlt
  push_cast at hlt
  refine ⟨t, ?_, ?_, hnum, hden⟩
  · by_contra h
    push Not at h
    have : t = 0 := by omega
    subst this
    push_cast at hT
    linarith
  · by_contra h
    push Not at h
    have h7 : (7 : ℤ) ≤ t := by exact_mod_cast h
    have := mul_nonneg (show (0 : ℤ) ≤ t by positivity) n2
    nlinarith

/-- A word with letters at most five has `q ≤ 6 r`: its value read backwards exceeds one
sixth. -/
theorem den_le_six (w : List ℕ) (hw0 : w ≠ []) (hw : Letters w) :
    (mat w).q ≤ 6 * (mat w).b := by
  obtain ⟨w0, k, rfl⟩ : ∃ w0 k, w = w0 ++ [k] :=
    ⟨w.dropLast, w.getLast hw0, (List.dropLast_append_getLast hw0).symm⟩
  have hk : (k : ℤ) ≤ 5 := by exact_mod_cast (hw k (by simp)).2
  have hb : (mat w0).b ≤ (mat w0).q ∧ 0 ≤ (mat w0).b := by
    rcases w0 with _ | ⟨x, l⟩
    · simp [mat]
    · obtain ⟨h1, h2, -, -, -⟩ := mat_bounds (x :: l) (List.cons_ne_nil _ _)
        fun y hy => (hw y (List.mem_append_left _ hy)).1
      exact ⟨h2, by linarith⟩
  rw [mat_append]
  simp only [mat, mul]
  nlinarith

/-- With letters at most five on both sides the factor of a pure-prefix step `q → 7 q²` lies
between two and five: `t = 1` would begin the tail with the letter six, `t = 6` would need
`q > 6 r`. -/
theorem pure_prefix_letters (w v : List ℕ) (e q : ℕ) (he : 2 ≤ e) (hw0 : w ≠ [])
    (hw : Letters w) (hv : Letters (v ++ [e])) (hq0 : 1 ≤ q) (hq : den w = q)
    (hW : den (w ++ v ++ [e]) = 7 * q ^ 2) :
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ 5 ∧ num (v ++ [e]) = t * q ∧
      (den (v ++ [e]) : ℤ) = 7 * q - t * (mat w).b := by
  have hwp : Pos w := fun x hx => (hw x hx).1
  have hvp : Pos (v ++ [e]) := fun x hx => (hv x hx).1
  obtain ⟨t, h1, -, hD, hN⟩ := pure_prefix_twisted w v e q he hwp hvp hq0 hq hW
  obtain ⟨p0, p1, p2⟩ := quotients_word v e he fun y hy => hvp y (by simp [hy])
  have h6r := den_le_six w hw0 hw
  rw [(mat_den w).1, hq] at h6r
  obtain ⟨b1, b2, -, -, -⟩ := mat_bounds w hw0 hwp
  rw [(mat_den w).1, hq] at b2
  have hlt : (num (v ++ [e]) : ℤ) < den (v ++ [e]) := by exact_mod_cast p1
  rw [hD, hN] at hlt
  push_cast at hlt
  refine ⟨t, ?_, ?_, hD, hN⟩
  · by_contra h2
    have ht1 : t = 1 := by omega
    subst ht1
    have hfirst : den (v ++ [e]) / num (v ++ [e]) ∈ v ++ [e] := by
      have e1 : quotients (num (v ++ [e])) (den (v ++ [e])) =
          den (v ++ [e]) / num (v ++ [e]) ::
            quotients (den (v ++ [e]) % num (v ++ [e])) (num (v ++ [e])) := by
        rw [quotients, if_neg (by omega)]
      have hm := List.mem_cons_self (a := den (v ++ [e]) / num (v ++ [e]))
        (l := quotients (den (v ++ [e]) % num (v ++ [e])) (num (v ++ [e])))
      rw [← e1, p2] at hm
      exact hm
    have h6 : den (v ++ [e]) / num (v ++ [e]) = 6 := by
      rw [hD]
      apply Nat.div_eq_of_lt_le
      · have : ((6 * (1 * q) : ℕ) : ℤ) ≤ den (v ++ [e]) := by
          rw [hN]
          push_cast
          linarith
        exact_mod_cast this
      · have : ((den (v ++ [e]) : ℕ) : ℤ) < (((6 + 1) * (1 * q) : ℕ) : ℤ) := by
          rw [hN]
          push_cast
          linarith
        exact_mod_cast this
    have := (hv _ hfirst).2
    omega
  · by_contra h5
    push Not at h5
    have h6 : (6 : ℤ) ≤ t := by exact_mod_cast h5
    nlinarith

/-- The state after a classical fold `a / q + ε / q²`: the upper right entry of a word of the
fold is `a q - ε` when its determinant is `1` and `q² - a q + ε` when it is `-1` (the inverse of
`a q + ε` modulo `q²` is `ε - a q`). -/
theorem fold_state (W : List ℕ) (hW0 : W ≠ []) (hW : Pos W) (q a : ℕ) (hq2 : 2 ≤ q)
    (ha0 : 1 ≤ a) (haq : a < q) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) (hQ : (mat W).q = q ^ 2)
    (hA : (mat W).a = a * q + ε) :
    (det (mat W) = 1 → (mat W).b = a * q - ε) ∧
      (det (mat W) = -1 → (mat W).b = q ^ 2 - a * q + ε) := by
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq2
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha0
  have haq' : (a : ℤ) + 1 ≤ q := by exact_mod_cast haq
  have hq4 : (2 : ℤ) ≤ (mat W).q := by rw [hQ]; nlinarith
  have hb := mat_b_lt W hW0 hW hq4
  obtain ⟨hb1, -, -, -, -⟩ := mat_bounds W hW0 hW
  rw [hQ] at hb
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε1 : -1 ≤ ε ∧ ε ≤ 1 := by rcases hε with rfl | rfl <;> norm_num
  have key : (mat W).b - det (mat W) * (a * q - ε) =
      (q : ℤ) ^ 2 * (a ^ 2 * (mat W).b - (a * q - ε) * (mat W).s) := by
    simp only [det]
    rw [hQ, hA]
    linear_combination (-(mat W).b) * hε2
  have p1 : (2 : ℤ) ≤ a * q := by nlinarith
  have p2 : (a : ℤ) * q ≤ q ^ 2 - q := by nlinarith
  generalize (a : ℤ) ^ 2 * (mat W).b - (a * q - ε) * (mat W).s = m at key
  constructor
  · intro hd
    rw [hd] at key
    have hm : m = 0 := by
      rcases lt_trichotomy m 0 with h | h | h
      · have := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) (sq_nonneg (q : ℤ))
        nlinarith
      · exact h
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) (sq_nonneg (q : ℤ))
        nlinarith
    rw [hm] at key
    linarith
  · intro hd
    rw [hd] at key
    have hm : m = 1 := by
      rcases lt_trichotomy m 1 with h | h | h
      · have := mul_le_mul_of_nonneg_left (show m ≤ 0 by omega) (sq_nonneg (q : ℤ))
        nlinarith
      · exact h
      · have := mul_le_mul_of_nonneg_left (show 2 ≤ m by omega) (sq_nonneg (q : ℤ))
        nlinarith
    rw [hm] at key
    linarith

/-- The state after a step `T_t`: if `u` is the tail of a step `T_t` on `w` (`(mat u).q = 7 q -
t r`, `(mat u).a = t q`), the glued word has the denominator `7 q²` and the upper right entry `R`
with `t R = 7 q S - σ`, `S`, `σ` the lower right entry and the determinant of `u`. -/
theorem twisted_state (w u : List ℕ) (q r t : ℕ) (hq : (mat w).q = q) (hr : (mat w).b = r)
    (hN : (mat u).q = 7 * q - t * r) (hD : (mat u).a = t * q) :
    (mat (w ++ u)).q = 7 * q ^ 2 ∧
      t * (mat (w ++ u)).b = 7 * q * (mat u).s - det (mat u) := by
  rw [mat_append]
  simp only [mul, det]
  rw [hq, hr, hN, hD]
  constructor <;> ring

/-- The tail of a step `T_t` after a classical fold, in closed form. For a reduced `a / q` in
`(0, 1)`, `q ≥ 2`, `ε = ± 1`, the fold `A / q² = a / q + ε / q²` and `σ = ± 1`, the partial
quotients of `A / q² + σ t / (7 q⁴)` are a word of `A / q²` followed by those of `t q² / N` with
`N = 7 q² - t b`, `b = a q - ε` for `σ = 1` and `b = q² - a q + ε` for `σ = -1`: the tail is the
expansion of `7 / t - a / q + ε / q²`, resp. of `7 / t - 1 + a / q - ε / q²`. -/
theorem twisted_after_fold (q a A t N X : ℕ) (hq : 2 ≤ q) (ha0 : 1 ≤ a) (haq : a < q) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) (hA : (A : ℤ) = a * q + ε) (hco : Nat.Coprime A (q ^ 2)) (σ b : ℤ)
    (hb : (σ = 1 ∧ b = a * q - ε) ∨ (σ = -1 ∧ b = q ^ 2 - a * q + ε))
    (hN : (N : ℤ) = 7 * q ^ 2 - t * b) (h0 : 0 < t * q ^ 2) (h1 : t * q ^ 2 < N)
    (hX : (X : ℤ) = 7 * A * q ^ 2 + σ * t) :
    ∃ u, u ≠ [] ∧ Pos u ∧ (mat u).q = q ^ 2 ∧ (mat u).a = A ∧
      quotients X (7 * (q ^ 2) ^ 2) = u ++ quotients (t * q ^ 2) N := by
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha0
  have haq' : (a : ℤ) + 1 ≤ q := by exact_mod_cast haq
  have hε1 : -1 ≤ ε ∧ ε ≤ 1 := by rcases hε with rfl | rfl <;> norm_num
  have hA0 : 0 < A := by
    have : (0 : ℤ) < A := by rw [hA]; nlinarith
    exact_mod_cast this
  have hAq : A < q ^ 2 := by
    have : (A : ℤ) < ((q ^ 2 : ℕ) : ℤ) := by rw [hA]; push_cast; nlinarith
    exact_mod_cast this
  have hσ : σ = 1 ∨ σ = -1 := hb.imp (·.1) (·.1)
  obtain ⟨u, hne, hp, huq, hua, hud⟩ := exists_word_det (q ^ 2) A hA0 hAq hco σ hσ
  have huq' : (mat u).q = (q : ℤ) ^ 2 := by rw [huq]; push_cast; ring
  have hua' : (mat u).a = a * q + ε := by rw [hua, hA]
  obtain ⟨s1, s2⟩ := fold_state u hne hp q a hq ha0 haq ε hε huq' hua'
  have hub : (mat u).b = b := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact s1 hud
    · exact s2 hud
  obtain ⟨n1, n2, n3, n4⟩ := mat_nonneg u hp
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le n2
  refine ⟨u, hne, hp, huq', hua, ?_⟩
  exact (twisted_quotients u hp 7 t (q ^ 2) r N X (7 * (q ^ 2) ^ 2) (by rw [huq]) hr
    (by rw [hN, ← hr, hub]; push_cast; ring) h0 h1
    (by rw [hX, hud, hua]; push_cast; ring) (by push_cast; ring)).2.2

/-- The classical fold with an integer factor `F ≥ 2` carries the letter `F - 1`: for a reduced
fraction `β / q` in `(0, 1)`, `q ≥ 2`, and `σ = ± 1`, the partial quotients of
`(F q β + σ) / (F q²)` contain `F - 1` (the case `F = 14` is `fourteen_fold`). -/
theorem int_fold (F q β A : ℕ) (hF : 2 ≤ F) (hq : 2 ≤ q) (hβ : 0 < β) (hβq : β < q)
    (hco : Nat.Coprime β q) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hA : (A : ℤ) = F * q * β + σ) :
    F - 1 ∈ quotients A (F * q ^ 2) := by
  obtain ⟨u, hne, hp, huq, hua, hud⟩ := exists_word_det q β hβ hβq hco σ hσ
  have hb := mat_b_lt u hne hp (by rw [huq]; exact_mod_cast hq)
  obtain ⟨hb1, -, -, -, -⟩ := mat_bounds u hne hp
  obtain ⟨n1, n2, n3, n4⟩ := mat_nonneg u hp
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le n2
  rw [huq, hr] at hb
  rw [hr] at hb1
  have hrq : r < q := by exact_mod_cast hb
  have hr1 : 1 ≤ r := by exact_mod_cast hb1
  have hFq : 2 * q ≤ F * q := Nat.mul_le_mul_right q hF
  have hcast : ((F * q - r : ℕ) : ℤ) = F * q - r := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have key := quotients_prefix u hp q (F * q - r) (by omega) (by omega) A (F * q ^ 2)
    (by
      simp only [det] at hud
      rw [hA, hua, hcast, ← hud, huq, hr, hua]
      ring)
    (by
      rw [hcast, huq, hr]
      push_cast
      ring)
  rw [key.2.2]
  apply List.mem_append_right
  rw [quotients, if_neg (by omega)]
  have : (F * q - r) / q = F - 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.sub_mul, one_mul]
      omega
    · rw [Nat.sub_add_cancel (by omega)]
      omega
  rw [this]
  exact List.mem_cons_self

/-- A tail pair `(A, B)` with `A = F D²` and `B = k A + F D β + σ`, `0 < β < D`, carries a
letter at least `F - 1`: after the integer part `k` comes the fold of `β / D` with the factor `F`
(reduced: a common factor `g` of `β` and `D` raises the factor to `F g²`). -/
theorem fold_letter (F D β k A B : ℕ) (hF : 2 ≤ F) (hD : 2 ≤ D) (hβ : 0 < β) (hβD : β < D)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hA : A = F * D ^ 2)
    (hB : (B : ℤ) = k * A + F * D * β + σ) :
    ∃ x ∈ quotients A B, F - 1 ≤ x := by
  -- the remainder
  have hσ1 : -1 ≤ σ ∧ σ ≤ 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hFD : (4 : ℤ) ≤ F * D := by
    have : (2 : ℤ) ≤ F := by exact_mod_cast hF
    have : (2 : ℤ) ≤ D := by exact_mod_cast hD
    nlinarith
  have hβ' : (1 : ℤ) ≤ β := by exact_mod_cast hβ
  have hβD' : (β : ℤ) + 1 ≤ D := by exact_mod_cast hβD
  have hX0 : (0 : ℤ) ≤ F * D * β + σ := by nlinarith
  obtain ⟨X, hX⟩ := Int.eq_ofNat_of_zero_le hX0
  have hXA : X < A := by
    have : (X : ℤ) < A := by
      rw [← hX, hA]
      push_cast
      nlinarith
    exact_mod_cast this
  have hBk : B = k * A + X := by
    have : (B : ℤ) = k * A + X := by rw [hB, ← hX]; ring
    exact_mod_cast this
  have hA0 : 0 < A := by omega
  have hdiv : B / A = k := by
    rw [hBk, Nat.mul_comm, Nat.mul_add_div hA0, Nat.div_eq_of_lt hXA, add_zero]
  have hmod : B % A = X := by
    rw [hBk, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hXA]
  have hq : quotients A B = k :: quotients X A := by
    rw [quotients, if_neg (by omega), hdiv, hmod]
  -- reduce `β / D`
  set g := Nat.gcd β D with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hβ
  obtain ⟨β0, hβ0⟩ : g ∣ β := Nat.gcd_dvd_left β D
  obtain ⟨D0, hD0⟩ : g ∣ D := Nat.gcd_dvd_right β D
  have hco : Nat.Coprime β0 D0 := by
    have := Nat.coprime_div_gcd_div_gcd (m := β) (n := D) hg0
    rw [← hg] at this
    rwa [hβ0, hD0, Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  have hβ0p : 0 < β0 := by
    rcases Nat.eq_zero_or_pos β0 with h | h
    · rw [h, mul_zero] at hβ0; omega
    · exact h
  have hβ0D : β0 < D0 := by
    rw [hβ0, hD0] at hβD
    exact Nat.lt_of_mul_lt_mul_left hβD
  have hD02 : 2 ≤ D0 := by omega
  have hF' : 2 ≤ F * g ^ 2 := by
    have : 1 ≤ g ^ 2 := Nat.one_le_pow _ _ hg0
    nlinarith
  have hfold := int_fold (F * g ^ 2) D0 β0 X hF' hD02 hβ0p hβ0D hco σ hσ
    (by rw [← hX, hβ0, hD0]; push_cast; ring)
  have hAeq : F * g ^ 2 * D0 ^ 2 = A := by rw [hA, hD0]; ring
  rw [hAeq] at hfold
  refine ⟨F * g ^ 2 - 1, ?_, ?_⟩
  · rw [hq]
    exact List.mem_cons_of_mem _ hfold
  · have : F ≤ F * g ^ 2 := by
      have : 1 ≤ g ^ 2 := Nat.one_le_pow _ _ hg0
      nlinarith
    omega

/-- Two successive steps with the same factor `t`: if `u` is the tail of a step `T_t` on a word
`w` of denominator `q ≥ 2` and `S` is the lower right entry of `u`, and `t ∣ d (7 q - S)` for
some `d ≥ 1` with `d² ∣ t`, then the tail `v ++ [e]` of a second step `T_t` on `w ++ u` (its
canonical word of `(7 Q - t R) / (t Q)`, `Q = 7 q²`, `R` the upper right entry of `w ++ u`)
carries a letter at least six; precisely a letter at least `7 t / d² - 1`. -/
theorem twisted_twice_blocked (w u v : List ℕ) (e q r t d : ℕ) (hq2 : 2 ≤ q) (ht : 1 ≤ t)
    (hd : 1 ≤ d) (hdt : d * d ∣ t) (hwq : (mat w).q = q) (hwr : (mat w).b = r)
    (hN : (mat u).q = 7 * q - t * r) (hD : (mat u).a = t * q)
    (hS : (t : ℤ) ∣ d * (7 * q - (mat u).s)) (he : 2 ≤ e) (hv : Pos (v ++ [e]))
    (hN' : (den (v ++ [e]) : ℤ) = 7 * (7 * q ^ 2) - t * (mat (w ++ u)).b)
    (hD' : num (v ++ [e]) = t * (7 * q ^ 2)) :
    ∃ x ∈ v ++ [e], 6 ≤ x := by
  obtain ⟨-, hR⟩ := twisted_state w u q r t hwq hwr hN hD
  obtain ⟨F0, rfl⟩ := hdt
  have hF0 : 1 ≤ F0 := by
    rcases Nat.eq_zero_or_pos F0 with h | h
    · rw [h, mul_zero] at ht; omega
    · exact h
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq2
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  -- `7 q - S = d F0 Y`
  obtain ⟨Y, hY⟩ := hS
  have hY' : (7 * q - (mat u).s : ℤ) = d * F0 * Y := by
    have : (d : ℤ) * (7 * q - (mat u).s) = d * (d * F0 * Y) := by
      rw [hY]; push_cast; ring
    exact mul_left_cancel₀ (by positivity) this
  -- the second tail
  have hden : (den (v ++ [e]) : ℤ) = 7 * q * (d * F0 * Y) + det (mat u) := by
    rw [hN']
    push_cast at hR ⊢
    linear_combination -hR + 7 * q * hY'
  -- `S` is coprime to `q`
  have hdetu := det_mat u
  have hσ : det (mat u) = 1 ∨ det (mat u) = -1 := hdetu ▸ neg_one_pow_eq_or ℤ u.length
  have hDq : (0 : ℤ) < d * q := by positivity
  -- `Y = k (d q) + β`
  set D : ℕ := d * q with hDdef
  have hD2 : 2 ≤ D := by rw [hDdef]; nlinarith
  have hD0 : (0 : ℤ) < (D : ℤ) := by exact_mod_cast (show 0 < D by omega)
  set β := Y % (D : ℤ) with hβdef
  set k := Y / (D : ℤ) with hkdef
  have hYk : Y = D * k + β := by
    have := Int.emod_add_mul_ediv Y D
    linarith
  have hβ0 : 0 ≤ β := Int.emod_nonneg _ hD0.ne'
  have hβD : β < D := Int.emod_lt_of_pos _ hD0
  have hβne : β ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hYk
    -- then `q ∣ S`, and `q ∣ σ`
    have hdetu' := hdetu
    simp only [det] at hdetu'
    rw [hN, hD] at hdetu'
    have hqS : (mat u).s = q * (7 - d * F0 * d * k) := by
      have hY2 := hY'
      rw [hYk, hDdef] at hY2
      push_cast at hY2
      linear_combination -hY2
    rw [hqS] at hdetu'
    have hqσ : (q : ℤ) ∣ (-1) ^ u.length :=
      ⟨(7 * q - (d * d * F0 : ℕ) * r) * (7 - d * F0 * d * k) - (d * d * F0 : ℕ) * (mat u).b,
        by rw [← hdetu']; push_cast; ring⟩
    rcases neg_one_pow_eq_or ℤ u.length with h | h <;> rw [h] at hqσ
    · have := Int.le_of_dvd one_pos hqσ
      linarith
    · have := Int.le_of_dvd one_pos (dvd_neg.mpr hqσ)
      linarith
  have hβ1 : 1 ≤ β := by omega
  -- the denominator in the form of `fold_letter`
  have hF7 : (7 : ℤ) * F0 ≥ 7 := by
    have : (1 : ℤ) ≤ F0 := by exact_mod_cast hF0
    linarith
  have hk0 : 0 ≤ k := by
    by_contra hk
    push Not at hk
    have hk1 : k ≤ -1 := by omega
    have hpos : (0 : ℤ) ≤ den (v ++ [e]) := by positivity
    rw [hden, hYk] at hpos
    have hM : (14 : ℤ) ≤ 7 * q * (d * F0) := by
      have : (1 : ℤ) ≤ F0 := by exact_mod_cast hF0
      have : (1 : ℤ) ≤ d * F0 := by nlinarith
      nlinarith
    have hexp : (7 * q * (d * F0 * (D * k + β)) : ℤ) =
        (7 * q * (d * F0)) * (D * k) + (7 * q * (d * F0)) * β := by ring
    rw [hexp] at hpos
    have h1 : (7 * q * (d * F0) : ℤ) * (D * k) ≤ (7 * q * (d * F0)) * (D * (-1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hk1 hD0.le
    have h2 : (7 * q * (d * F0) : ℤ) * β ≤ (7 * q * (d * F0)) * (D - 1) := by
      apply mul_le_mul_of_nonneg_left (by omega) (by positivity)
    have hσ1 : det (mat u) ≤ 1 := by rcases hσ with h | h <;> rw [h]; norm_num
    generalize (7 * q * (d * F0) : ℤ) = M at hpos h1 h2 hM
    have e1 : M * (D * (-1)) = -(M * D) := by ring
    have e2 : M * (D - 1) = M * D - M := by ring
    rw [e1] at h1
    rw [e2] at h2
    linarith
  obtain ⟨βn, hβn⟩ := Int.eq_ofNat_of_zero_le hβ0
  obtain ⟨kn, hkn⟩ := Int.eq_ofNat_of_zero_le hk0
  obtain ⟨p0, p1, p2⟩ := quotients_word v e he fun y hy => hv y (by simp [hy])
  have hfl := fold_letter (7 * F0) D βn kn (num (v ++ [e])) (den (v ++ [e])) (by omega) hD2
    (by omega) (by omega) (det (mat u)) hσ (by rw [hD', hDdef]; ring)
    (by
      rw [hden, hD', hYk, ← hβn, ← hkn, hDdef]
      push_cast
      ring)
  obtain ⟨x, hx, hxF⟩ := hfl
  rw [p2] at hx
  exact ⟨x, hx, by omega⟩

/-- Two successive steps `T_4` over a word of odd denominator are impossible with letters at most
five: the lower right entry `S` of the first tail is odd (its determinant is odd and its lower
left entry `4 q` is even), so `4 ∣ 2 (7 q - S)`, and `twisted_twice_blocked` applies with
`d = 2`. -/
theorem twisted_four_twice (w u v : List ℕ) (e q r : ℕ) (hq2 : 2 ≤ q) (hqo : Odd q)
    (hwq : (mat w).q = q) (hwr : (mat w).b = r) (hN : (mat u).q = 7 * q - 4 * r)
    (hD : (mat u).a = 4 * q) (he : 2 ≤ e) (hv : Pos (v ++ [e]))
    (hN' : (den (v ++ [e]) : ℤ) = 7 * (7 * q ^ 2) - 4 * (mat (w ++ u)).b)
    (hD' : num (v ++ [e]) = 4 * (7 * q ^ 2)) :
    ∃ x ∈ v ++ [e], 6 ≤ x := by
  have hodd : Odd ((mat u).q * (mat u).s - (mat u).a * (mat u).b) := by
    have h := det_mat u
    simp only [det] at h
    rw [h]
    rcases neg_one_pow_eq_or ℤ u.length with h' | h' <;> rw [h']
    · exact odd_one
    · exact ⟨-1, by norm_num⟩
  have hqo' : Odd (q : ℤ) := by exact_mod_cast hqo
  have hNodd : Odd ((mat u).q) := by
    rw [hN]
    have : Odd (7 * (q : ℤ)) := Odd.mul ⟨3, by norm_num⟩ hqo'
    obtain ⟨m, hm⟩ := this
    exact ⟨m - 2 * r, by rw [hm]; ring⟩
  have hEven : Even ((mat u).a * (mat u).b) := by
    rw [hD]
    exact ⟨2 * q * (mat u).b, by ring⟩
  have hSodd : Odd ((mat u).s) := by
    have h1 := (Int.odd_sub.mp hodd).mpr hEven
    exact (Int.odd_mul.mp h1).2
  have h7q : Odd (7 * (q : ℤ)) := Odd.mul ⟨3, by norm_num⟩ hqo'
  obtain ⟨m, hm⟩ : Even (7 * (q : ℤ) - (mat u).s) := Int.even_sub.mpr
    ⟨fun h => absurd h (Int.not_even_iff_odd.mpr h7q),
     fun h => absurd h (Int.not_even_iff_odd.mpr hSodd)⟩
  exact twisted_twice_blocked w u v e q r 4 2 hq2 (by norm_num) (by norm_num) (by norm_num)
    hwq hwr (by rw [hN]; push_cast; ring) (by rw [hD]; push_cast; ring)
    ⟨m, by push_cast; linear_combination 2 * hm⟩ he hv (by rw [hN']; push_cast; ring)
    (by rw [hD'])

/-- Two successive steps with the same factor `t` are blocked when `t ∣ (7 q)² - σ`, `σ` the
determinant of the first tail: then `t ∣ 7 q - S` by the identity
`7 q - S = 7 q σ (σ - 7 q S) + S σ ((7 q)² - σ)` and `σ - 7 q S = - t (r S + q B)`. -/
theorem twisted_twice_square (w u v : List ℕ) (e q r t : ℕ) (hq2 : 2 ≤ q) (ht : 1 ≤ t)
    (hwq : (mat w).q = q) (hwr : (mat w).b = r) (hN : (mat u).q = 7 * q - t * r)
    (hD : (mat u).a = t * q) (hsq : (t : ℤ) ∣ (7 * q) ^ 2 - det (mat u)) (he : 2 ≤ e)
    (hv : Pos (v ++ [e]))
    (hN' : (den (v ++ [e]) : ℤ) = 7 * (7 * q ^ 2) - t * (mat (w ++ u)).b)
    (hD' : num (v ++ [e]) = t * (7 * q ^ 2)) :
    ∃ x ∈ v ++ [e], 6 ≤ x := by
  have hσ2 : det (mat u) ^ 2 = 1 := by
    rw [det_mat]
    rcases neg_one_pow_eq_or ℤ u.length with h | h <;> rw [h] <;> norm_num
  have hdet : det (mat u) = (7 * q - t * r) * (mat u).s - t * q * (mat u).b := by
    simp only [det]
    rw [hN, hD]
  obtain ⟨Z, hZ⟩ := hsq
  refine twisted_twice_blocked w u v e q r t 1 hq2 ht le_rfl (by simp) hwq hwr hN hD
    ⟨7 * q * det (mat u) * (-(r * (mat u).s + q * (mat u).b)) + (mat u).s * det (mat u) * Z,
      ?_⟩ he hv hN' hD'
  push_cast
  linear_combination (7 * q * det (mat u)) * hdet + ((mat u).s * det (mat u)) * hZ -
    (7 * q - (mat u).s) * hσ2

/-- Two successive steps `T_3` over a word of `7 ^ c` are blocked when the first tail has the
determinant `1`: `(7 ^ (c + 1))² ≡ 1 (mod 3)`. -/
theorem twisted_three_twice (w u v : List ℕ) (e c r : ℕ) (hc : 1 ≤ c)
    (hwq : (mat w).q = 7 ^ c) (hwr : (mat w).b = r) (hN : (mat u).q = 7 * 7 ^ c - 3 * r)
    (hD : (mat u).a = 3 * 7 ^ c) (hσ : det (mat u) = 1) (he : 2 ≤ e) (hv : Pos (v ++ [e]))
    (hN' : (den (v ++ [e]) : ℤ) = 7 * (7 * (7 ^ c) ^ 2) - 3 * (mat (w ++ u)).b)
    (hD' : num (v ++ [e]) = 3 * (7 * (7 ^ c) ^ 2)) :
    ∃ x ∈ v ++ [e], 6 ≤ x := by
  have h2 : 2 ≤ 7 ^ c := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)
  refine twisted_twice_square w u v e (7 ^ c) r 3 h2 (by norm_num) (by rw [hwq]; push_cast; ring)
    hwr (by rw [hN]; push_cast; ring) (by rw [hD]; push_cast; ring) ?_ he hv
    (by rw [hN']; push_cast; ring) hD'
  rw [hσ]
  have e1 : ((7 : ℤ) * ((7 ^ c : ℕ) : ℤ)) ^ 2 = ((7 : ℤ) ^ 2) ^ (c + 1) := by
    push_cast
    rw [show (49 : ℤ) = 7 ^ 2 by norm_num, ← pow_mul]
    ring
  rw [e1]
  have := sub_dvd_pow_sub_pow ((7 : ℤ) ^ 2) 1 (c + 1)
  rw [one_pow] at this
  exact dvd_trans ⟨16, by norm_num⟩ this

/-- Two successive steps `T_5` over a word of `7 ^ c` are blocked when the first tail has the
determinant `(-1) ^ (c + 1)`: `(7 ^ (c + 1))² = 49 ^ (c + 1) ≡ (-1) ^ (c + 1) (mod 5)`. -/
theorem twisted_five_twice (w u v : List ℕ) (e c r : ℕ) (hc : 1 ≤ c)
    (hwq : (mat w).q = 7 ^ c) (hwr : (mat w).b = r) (hN : (mat u).q = 7 * 7 ^ c - 5 * r)
    (hD : (mat u).a = 5 * 7 ^ c) (hσ : det (mat u) = (-1) ^ (c + 1)) (he : 2 ≤ e)
    (hv : Pos (v ++ [e]))
    (hN' : (den (v ++ [e]) : ℤ) = 7 * (7 * (7 ^ c) ^ 2) - 5 * (mat (w ++ u)).b)
    (hD' : num (v ++ [e]) = 5 * (7 * (7 ^ c) ^ 2)) :
    ∃ x ∈ v ++ [e], 6 ≤ x := by
  have h2 : 2 ≤ 7 ^ c := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)
  refine twisted_twice_square w u v e (7 ^ c) r 5 h2 (by norm_num) (by rw [hwq]; push_cast; ring)
    hwr (by rw [hN]; push_cast; ring) (by rw [hD]; push_cast; ring) ?_ he hv
    (by rw [hN']; push_cast; ring) hD'
  rw [hσ]
  have e1 : ((7 : ℤ) * ((7 ^ c : ℕ) : ℤ)) ^ 2 = ((7 : ℤ) ^ 2) ^ (c + 1) := by
    push_cast
    rw [show (49 : ℤ) = 7 ^ 2 by norm_num, ← pow_mul]
    ring
  rw [e1]
  exact dvd_trans ⟨10, by norm_num⟩ (sub_dvd_pow_sub_pow ((7 : ℤ) ^ 2) (-1) (c + 1))

/-- A fixed instance of `twisted_step` with `t = 3` (one fixed certificate;
the hypotheses are checked by `norm_num` on these words only): `2 / 7 = [0; 3, 1, 1]` and the
tail `21 / 37 = [0; 1, 1, 3, 5]` glue to a witness for `7 ^ 3`. -/
theorem twisted_three_step_one : IsZaremba 5 (7 ^ (2 * 1 + 1)) :=
  twisted_step [3, 1, 1] [1, 1, 3] 5 1 3 (by norm_num) (by simp [Letters]) (by simp [Letters])
    (by norm_num [den]) (by norm_num [den, mat]) (by norm_num [num, den])

/-- A fixed instance of `twisted_step` with `t = 4` (one fixed certificate):
`2 / 7 = [0; 3, 1, 1]` and the tail `28 / 33 = [0; 1, 5, 1, 1, 2]` glue to a witness for
`7 ^ 3`. -/
theorem twisted_four_step_one : IsZaremba 5 (7 ^ (2 * 1 + 1)) :=
  twisted_step [3, 1, 1] [1, 5, 1, 1] 2 1 4 (by norm_num) (by simp [Letters])
    (by simp [Letters]) (by norm_num [den]) (by norm_num [den, mat]) (by norm_num [num, den])

/-- A fixed instance of `twisted_step` with `t = 5` (one fixed certificate): the
word `[3, 1, 2, 4, 1, 5]` of `7 ^ 3` and the tail `[1, 4, 2, 1, 1, 2, 3, 2, 1, 2]` glue to a
witness for `7 ^ 7`. -/
theorem twisted_five_step_three : IsZaremba 5 (7 ^ (2 * 3 + 1)) :=
  twisted_step [3, 1, 2, 4, 1, 5] [1, 4, 2, 1, 1, 2, 3, 2, 1] 2 3 5 (by norm_num)
    (by simp [Letters]) (by simp [Letters]) (by norm_num [den]) (by norm_num [den, mat])
    (by norm_num [num, den])

end ZarembaSeven
