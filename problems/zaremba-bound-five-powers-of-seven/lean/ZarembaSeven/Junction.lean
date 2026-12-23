import ZarembaSeven.TwistedLayer

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The junction law for witnesses of powers of seven and the partner step.

A junction of two words `u`, `v` with the connector `[[x, e], [1, 0]]` is the matrix
`M(u) [[x, e], [1, 0]] M(v)ᵀ`: for `e = 1` the matrix of `u ++ [x] ++ reverse v`, for `e = -1` the
fold of `u` and `v` with the connector `x`.

* `junction_law`: if `den u = s_u 7 ^ a`, `den v = s_v 7 ^ b` (`7 ∤ s_u s_v`, `a ≥ 1`,
  letters at most five) and the junction has the denominator `7 ^ N`, then `a = b`, `s_u` and
  `s_v` are coprime, `x s_u s_v 7 ^ a + b_u s_v + e s_u b_v = 7 ^ (N - a)`, and an odd step
  `N = 2 a + 1` with `s_u, s_v ≥ 2` is a fold (`e = -1`) with the connector one and `s_u s_v` in
  `{6, 10, 12, 15, 18, 20, 22}`; the shift of the reversed values is `(7 - s_u s_v) 7 ^ a`.
* `partner_equation`: the case `(s_u, s_v) = (2, 3)` is `3 b_u - 2 b_v = 7 ^ a`.
* `partner_step`: every solution of that equation with the end conditions gives a word of
  `7 ^ (2 a + 1)` with letters at most five; `partner_step_seventy_two` is the fixed instance
  `72 / 343 = F([4, 1, 2], 1, [4, 5])`.
* `even_partner_barrier`: two self-folds of words of one pure power of seven never satisfy
  the partner equation (their upper right entries are `- det` modulo the old denominator).
* `translation_cluster_law`: two unimodular matrices with the same denominator `q` whose
  lower left and upper right entries differ by `k q / m` and `l q / m` have `m ∣ k l q` (same
  determinant) or `q ∣ 2 m²`; for `q` prime to `m k l` and `q ≥ 3` this forces `m = ± 1`. -/

/-- The connector `[[x, e], [1, 0]]`. -/
def junction (x e : ℤ) : Mat := ⟨x, e, 1, 0⟩

/-- The junction `X [[x, e], [1, 0]] Yᵀ` of two matrices. -/
def junctionMat (X : Mat) (x e : ℤ) (Y : Mat) : Mat := mul (mul X (junction x e)) (tr Y)

theorem junctionMat_q (X Y : Mat) (x e : ℤ) :
    (junctionMat X x e Y).q = x * X.q * Y.q + X.b * Y.q + e * X.q * Y.b := by
  simp only [junctionMat, junction, mul, tr]
  ring

theorem junctionMat_b (X Y : Mat) (x e : ℤ) :
    (junctionMat X x e Y).b = (x * X.q + X.b) * Y.a + e * X.q * Y.s := by
  simp only [junctionMat, junction, mul, tr]
  ring

/-- With `e = 1` the junction is the matrix of the concatenation `u ++ [x] ++ reverse v`. -/
theorem junctionMat_concat (u v : List ℕ) (x : ℕ) :
    mat (u ++ [x] ++ v.reverse) = junctionMat (mat u) x 1 (mat v) := by
  rw [mat_append, mat_append, mat_reverse, junctionMat]
  congr 2
  ext <;> simp [mat, junction]

/-- The reversed value of a word with letters at most five is at most `6 / 7` once the
denominator is at least six: `7 b ≤ 6 q`. -/
theorem seven_b_le (w : List ℕ) (hw : Letters w) (hq : 6 ≤ (mat w).q) :
    7 * (mat w).b ≤ 6 * (mat w).q := by
  have hw0 : w ≠ [] := by
    rintro rfl
    simp [mat] at hq
  obtain ⟨w0, k, rfl⟩ : ∃ w0 k, w = w0 ++ [k] :=
    ⟨w.dropLast, w.getLast hw0, (List.dropLast_append_getLast hw0).symm⟩
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast (hw k (by simp)).1
  have hk5 : (k : ℤ) ≤ 5 := by exact_mod_cast (hw k (by simp)).2
  have e : mat [k] = ⟨k, 1, 1, 0⟩ := by simp [mat]
  rw [mat_append, e] at hq ⊢
  simp only [mul] at hq ⊢
  rcases w0 with _ | ⟨y, l⟩
  · simp only [mat] at hq
    linarith
  · have h6 := den_le_six (y :: l) (List.cons_ne_nil _ _)
      (fun z hz => hw z (List.mem_append_left _ hz))
    obtain ⟨h1, -, -, -, -⟩ := mat_bounds (y :: l) (List.cons_ne_nil _ _)
      (fun z hz => (hw z (List.mem_append_left _ hz)).1)
    nlinarith

/-- The upper right entry of any word of positive letters is at most its denominator. -/
theorem b_le_q (w : List ℕ) (hw : Pos w) : 0 ≤ (mat w).b ∧ (mat w).b ≤ (mat w).q := by
  rcases w with _ | ⟨y, l⟩
  · simp [mat]
  · obtain ⟨h1, h2, -, -, -⟩ := mat_bounds (y :: l) (List.cons_ne_nil _ _) hw
    exact ⟨by linarith, h2⟩

/-- The facts about one half of a junction that the law uses: a word with letters at most five
and the denominator `s 7 ^ a`, `7 ∤ s`, `a ≥ 1`. -/
theorem half_facts (w : List ℕ) (hw : Letters w) (s a : ℕ) (hs : ¬ 7 ∣ s) (ha : 1 ≤ a)
    (hq : den w = s * 7 ^ a) :
    (mat w).q = s * 7 ^ a ∧ 1 ≤ s ∧ (mat w).q ≤ 6 * (mat w).b ∧
      7 * (mat w).b ≤ 6 * (mat w).q ∧ (mat w).b < (mat w).q ∧ ¬ (7 : ℤ) ∣ (mat w).b ∧
      7 ≤ (mat w).q := by
  have hq' : (mat w).q = s * 7 ^ a := by rw [(mat_den w).1, hq]; push_cast; ring
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exact absurd (h ▸ dvd_zero 7) hs
    · exact h
  have h7 : (7 : ℤ) ≤ 7 ^ a := by
    calc (7 : ℤ) = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hq7 : (7 : ℤ) ≤ (mat w).q := by
    rw [hq']
    have : (1 : ℤ) ≤ s := by exact_mod_cast hs1
    nlinarith
  have hw0 : w ≠ [] := by
    rintro rfl
    simp [mat] at hq7
  have hwp : Pos w := fun x hx => (hw x hx).1
  refine ⟨hq', hs1, den_le_six w hw0 hw, seven_b_le w hw (by linarith),
    mat_b_lt w hw0 hwp (by linarith), seven_not_dvd_b w ?_, hq7⟩
  rw [hq']
  exact Dvd.dvd.mul_left (dvd_pow_self 7 (by omega)) _

/-- The valuation argument of the junction law: if `7 ^ (k + 1)` divides `Z`, `7 ^ k ∣ Z'` exactly
in the sense `Z' = s 7 ^ k` with `7 ∤ s`, and `7 ∤ β`, then `7 ^ (k + 1)` does not divide
`Z + β Z'`. -/
theorem not_dvd_of_unit_part (Z β s : ℤ) (k : ℕ) (hZ : (7 : ℤ) ^ (k + 1) ∣ Z)
    (hβ : ¬ (7 : ℤ) ∣ β) (hs : ¬ (7 : ℤ) ∣ s) : ¬ (7 : ℤ) ^ (k + 1) ∣ Z + β * (s * 7 ^ k) := by
  intro h
  have h1 : (7 : ℤ) ^ k * 7 ∣ 7 ^ k * (β * s) := by
    have := (Int.dvd_add_right hZ).1 h
    rw [← pow_succ]
    convert this using 1
    ring
  have h2 : (7 : ℤ) ∣ β * s := (mul_dvd_mul_iff_left (pow_ne_zero k (by norm_num))).1 h1
  have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  rcases hp.dvd_or_dvd h2 with h3 | h3
  · exact hβ h3
  · exact hs h3

/-- A power of seven that `7 ^ (k + 1)` does not divide is at most `7 ^ k`. -/
theorem pow_le_of_not_dvd (N k : ℕ) (h : ¬ (7 : ℤ) ^ (k + 1) ∣ 7 ^ N) : (7 : ℤ) ^ N ≤ 7 ^ k := by
  apply pow_le_pow_right₀ (by norm_num)
  by_contra hN
  exact h (pow_dvd_pow 7 (by omega))

/-- The products `s_u s_v ≤ 22` of two coprime cofactors `≥ 2` prime to seven: a fixed case split
over `2 ≤ s_u, s_v ≤ 11` (a fixed finite table, independent of every exponent). -/
theorem cofactor_set (su sv : ℕ) (h2u : 2 ≤ su) (h2v : 2 ≤ sv) (h22 : su * sv ≤ 22)
    (hc : Nat.Coprime su sv) (h7u : ¬ 7 ∣ su) (h7v : ¬ 7 ∣ sv) :
    su * sv ∈ ({6, 10, 12, 15, 18, 20, 22} : Finset ℕ) := by
  have hu : su ≤ 11 := by nlinarith
  have hv : sv ≤ 11 := by nlinarith
  simp only [Finset.mem_insert, Finset.mem_singleton]
  interval_cases su <;> interval_cases sv <;> first | omega | (norm_num at hc)

/-- The arithmetic of an odd step with two non-pure halves: with `q_u = s_u Q`, `q_v = s_v Q`, the
end bounds `q ≤ 6 b`, `7 b ≤ 6 q` on both halves, `s_u s_v ≥ 6` and
`x s_u s_v Q + b_u s_v + e s_u b_v = 7 Q`, the junction is a fold with the connector one and
`s_u s_v ≤ 22`. -/
theorem odd_step_core (Qu Bu Qv Bv Q x e : ℤ) (su sv : ℕ) (qu : Qu = su * Q) (qv : Qv = sv * Q)
    (hu6 : Qu ≤ 6 * Bu) (hu7 : 7 * Bu ≤ 6 * Qu) (hv6 : Qv ≤ 6 * Bv) (hv7 : 7 * Bv ≤ 6 * Qv)
    (hQ0 : 0 < Q) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1) (hP6 : 6 ≤ su * sv)
    (hEq : x * su * sv * Q + Bu * sv + e * su * Bv = 7 * Q) :
    e = -1 ∧ x = 1 ∧ Bu * sv - su * Bv = (7 - su * sv) * Q ∧ su * sv ≤ 22 := by
  subst qu qv
  have hsu0 : (0 : ℤ) ≤ su := by positivity
  have hsv0 : (0 : ℤ) ≤ sv := by positivity
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = su * sv := ⟨_, rfl⟩
  have hP6' : (6 : ℤ) ≤ P := by rw [hP]; exact_mod_cast hP6
  have hA1 : P * Q ≤ 6 * (Bu * sv) := by
    have := mul_le_mul_of_nonneg_right hu6 hsv0
    rw [hP]
    linarith [this]
  have hA2 : 7 * (Bu * sv) ≤ 6 * (P * Q) := by
    have := mul_le_mul_of_nonneg_right hu7 hsv0
    rw [hP]
    linarith [this]
  have hB1 : P * Q ≤ 6 * (su * Bv) := by
    have := mul_le_mul_of_nonneg_left hv6 hsu0
    rw [hP]
    linarith [this]
  have hB2 : 7 * (su * Bv) ≤ 6 * (P * Q) := by
    have := mul_le_mul_of_nonneg_left hv7 hsu0
    rw [hP]
    linarith [this]
  have hE : x * (P * Q) + Bu * sv + e * (su * Bv) = 7 * Q := by
    linear_combination hEq + x * Q * hP
  have hPQ : 6 * Q ≤ P * Q := mul_le_mul_of_nonneg_right hP6' hQ0.le
  have hxPQ : P * Q ≤ x * (P * Q) := le_mul_of_one_le_left (by linarith) hx
  rcases he with rfl | rfl
  · exfalso
    linarith
  · have hx1 : x = 1 := by
      by_contra hx2
      have hx2' : 2 ≤ x := by omega
      have : 2 * (P * Q) ≤ x * (P * Q) := mul_le_mul_of_nonneg_right hx2' (by linarith)
      linarith
    subst hx1
    refine ⟨rfl, rfl, by linear_combination hEq, ?_⟩
    have h13 : 13 * (P * Q) ≤ 294 * Q := by linarith
    by_contra h
    have : (23 : ℤ) ≤ P := by rw [hP]; exact_mod_cast (by omega : 23 ≤ su * sv)
    have := mul_le_mul_of_nonneg_right this hQ0.le
    linarith

/-- The junction law. Let `u`, `v` be words with letters from one to five, `den u = s_u 7 ^ a`,
`den v = s_v 7 ^ b` with `7 ∤ s_u`, `7 ∤ s_v`, `a ≥ 1`, a connector `x ≥ 1`, `e = ± 1`, and let the
junction `M(u) [[x, e], [1, 0]] M(v)ᵀ` have the denominator `7 ^ N`. Then `a = b` (J1), `s_u` and
`s_v` are coprime (J2), `a ≤ N` and `x s_u s_v 7 ^ a + b_u s_v + e s_u b_v = 7 ^ (N - a)` (J3), and
an odd step `N = 2 a + 1` with `s_u, s_v ≥ 2` has `e = -1`, `x = 1`,
`b_u s_v - s_u b_v = (7 - s_u s_v) 7 ^ a` and `s_u s_v ∈ {6, 10, 12, 15, 18, 20, 22}`. The last
membership is read off `6 ≤ s_u s_v ≤ 22` (both bounds from the law: `s_u ≠ s_v`, and
`13 s_u s_v ≤ 294` from `1 / 6 < b / q ≤ 6 / 7`) by a fixed case split over `2 ≤ s_u, s_v ≤ 11`,
which does not depend on `a`. -/
theorem junction_law (u v : List ℕ) (su sv a b N : ℕ) (x e : ℤ) (hu : Letters u) (hv : Letters v)
    (hsu : ¬ 7 ∣ su) (hsv : ¬ 7 ∣ sv) (hqu : den u = su * 7 ^ a) (hqv : den v = sv * 7 ^ b)
    (ha : 1 ≤ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hW : (junctionMat (mat u) x e (mat v)).q = 7 ^ N) :
    a = b ∧ Nat.Coprime su sv ∧ a ≤ N ∧
      x * su * sv * 7 ^ a + (mat u).b * sv + e * su * (mat v).b = 7 ^ (N - a) ∧
      (N = 2 * a + 1 → 2 ≤ su → 2 ≤ sv →
        e = -1 ∧ x = 1 ∧ (mat u).b * sv - su * (mat v).b = (7 - su * sv) * 7 ^ a ∧
          su * sv ∈ ({6, 10, 12, 15, 18, 20, 22} : Finset ℕ)) := by
  obtain ⟨qu, su1, hu6, hu7, hult, hu7b, hu7q⟩ := half_facts u hu su a hsu ha hqu
  rw [junctionMat_q] at hW
  have hvp : Pos v := fun y hy => (hv y hy).1
  obtain ⟨hbv0, hbvq⟩ := b_le_q v hvp
  have hqv' : (mat v).q = sv * 7 ^ b := by rw [(mat_den v).1, hqv]; push_cast; ring
  have hsv1 : (1 : ℤ) ≤ sv := by
    rcases Nat.eq_zero_or_pos sv with h | h
    · exact absurd (h ▸ dvd_zero 7) hsv
    · exact_mod_cast h
  have hsu1 : (1 : ℤ) ≤ su := by exact_mod_cast su1
  have hsu7 : ¬ (7 : ℤ) ∣ su := fun h => hsu (by exact_mod_cast h)
  have hsv7 : ¬ (7 : ℤ) ∣ sv := fun h => hsv (by exact_mod_cast h)
  set Qu := (mat u).q
  set Bu := (mat u).b
  set Qv := (mat v).q
  set Bv := (mat v).b
  have hQv1 : 1 ≤ Qv := by
    rw [hqv']
    have : (1 : ℤ) ≤ 7 ^ b := one_le_pow₀ (by norm_num)
    nlinarith
  have hBu2 : 2 ≤ Bu := by linarith
  -- the junction is at least `Qu (Qv - Bv) + Bu Qv`
  have hlow : Qu * (Qv - Bv) + Bu * Qv ≤ 7 ^ N := by
    rw [← hW]
    have hQQ : 0 ≤ Qu * Qv := mul_nonneg (by linarith) (by linarith)
    have hQB : 0 ≤ Qu * Bv := mul_nonneg (by linarith) hbv0
    have h1 : Qu * Qv ≤ x * Qu * Qv := by
      have := mul_le_mul_of_nonneg_right hx hQQ
      linarith [show x * Qu * Qv = x * (Qu * Qv) by ring]
    rcases he with rfl | rfl <;> linarith
  have hpos : 0 ≤ Qu * (Qv - Bv) := mul_nonneg (by linarith) (by linarith)
  -- (J1)
  have hab : a = b := by
    rcases lt_trichotomy a b with h | h | h
    · exfalso
      have hb1 : 1 ≤ b := by omega
      obtain ⟨-, -, -, -, hvlt, -, -⟩ := half_facts v hv sv b hsv hb1 hqv
      have hnd : ¬ (7 : ℤ) ^ (a + 1) ∣ 7 ^ N := by
        rw [← hW]
        have hZ : (7 : ℤ) ^ (a + 1) ∣ x * Qu * Qv + Bu * Qv := by
          rw [hqv']
          have : (7 : ℤ) ^ (a + 1) ∣ 7 ^ b := pow_dvd_pow 7 (by omega)
          exact ⟨(x * Qu + Bu) * sv * 7 ^ (b - (a + 1)), by
            rw [show (7 : ℤ) ^ b = 7 ^ (a + 1) * 7 ^ (b - (a + 1)) by
              rw [← pow_add]; congr 1; omega]
            ring⟩
        have hβ : ¬ (7 : ℤ) ∣ e * Bv := by
          obtain ⟨-, -, -, -, -, h7b, -⟩ := half_facts v hv sv b hsv hb1 hqv
          rcases he with rfl | rfl
          · simpa using h7b
          · simpa using h7b
        have key : x * Qu * Qv + Bu * Qv + e * Qu * Bv =
            (x * Qu * Qv + Bu * Qv) + (e * Bv) * (su * 7 ^ a) := by rw [qu]; ring
        rw [key]
        exact not_dvd_of_unit_part _ _ _ a hZ hβ hsu7
      have hle := pow_le_of_not_dvd N a hnd
      have : Qu < 7 ^ N := by
        have : 1 ≤ Qv - Bv := by linarith
        nlinarith
      have hQu : (7 : ℤ) ^ a ≤ Qu := by rw [qu]; nlinarith [pow_pos (by norm_num : (0 : ℤ) < 7) a]
      linarith
    · exact h
    · exfalso
      have hnd : ¬ (7 : ℤ) ^ (b + 1) ∣ 7 ^ N := by
        rw [← hW]
        have hZ : (7 : ℤ) ^ (b + 1) ∣ x * Qu * Qv + e * Qu * Bv := by
          rw [qu]
          exact ⟨(x * Qv + e * Bv) * su * 7 ^ (a - (b + 1)), by
            rw [show (7 : ℤ) ^ a = 7 ^ (b + 1) * 7 ^ (a - (b + 1)) by
              rw [← pow_add]; congr 1; omega]
            ring⟩
        have key : x * Qu * Qv + Bu * Qv + e * Qu * Bv =
            (x * Qu * Qv + e * Qu * Bv) + Bu * (sv * 7 ^ b) := by rw [hqv']; ring
        rw [key]
        exact not_dvd_of_unit_part _ _ _ b hZ hu7b hsv7
      have hle := pow_le_of_not_dvd N b hnd
      have hQv : (7 : ℤ) ^ b ≤ Qv := by rw [hqv']; nlinarith [pow_pos (by norm_num : (0 : ℤ) < 7) b]
      nlinarith
  subst b
  set Q : ℤ := 7 ^ a with hQ
  have hQ7 : 7 ≤ Q := by
    calc (7 : ℤ) = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ a := pow_le_pow_right₀ (by norm_num) ha
  -- (J2) and (J3)
  have hY : Q * (x * su * sv * Q + Bu * sv + e * su * Bv) = 7 ^ N := by
    rw [← hW, qu, hqv']
    ring
  have haN : a ≤ N := by
    have h1 : Q ≤ 7 ^ N := by
      have : 1 ≤ Qv - Bv := by
        obtain ⟨-, -, -, -, hvlt, -, -⟩ := half_facts v hv sv a hsv ha hqv
        linarith
      have h2 : Qu ≤ Qu * (Qv - Bv) := le_mul_of_one_le_right (by linarith) this
      have h3 : Q ≤ Qu := by rw [qu]; exact le_mul_of_one_le_left (by positivity) hsu1
      have h4 : 0 ≤ Bu * Qv := mul_nonneg (by linarith) (by linarith)
      linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℤ) < 7)).1 h1
  have hJ3 : x * su * sv * Q + Bu * sv + e * su * Bv = 7 ^ (N - a) := by
    have h2 : (7 : ℤ) ^ N = Q * 7 ^ (N - a) := by rw [hQ, ← pow_add]; congr 1; omega
    rw [h2] at hY
    exact mul_left_cancel₀ (by positivity) hY
  have hcop : Nat.Coprime su sv := by
    have hg : ((Nat.gcd su sv : ℕ) : ℤ) ∣ (7 : ℤ) ^ (N - a) := by
      rw [← hJ3]
      obtain ⟨k1, hk1⟩ : ((Nat.gcd su sv : ℕ) : ℤ) ∣ su :=
        Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left _ _)
      obtain ⟨k2, hk2⟩ : ((Nat.gcd su sv : ℕ) : ℤ) ∣ sv :=
        Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _)
      rw [hk1, hk2]
      exact ⟨x * k1 * (((Nat.gcd su sv : ℕ) : ℤ) * k2) * Q + Bu * k2 + e * k1 * Bv, by ring⟩
    have hg' : Nat.gcd su sv ∣ 7 ^ (N - a) := by exact_mod_cast hg
    have hc : Nat.Coprime su (7 ^ (N - a)) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_comm).1 ((Nat.Prime.coprime_iff_not_dvd
        (by norm_num : Nat.Prime 7)).2 hsu))
    exact Nat.eq_one_of_dvd_one (hc ▸ Nat.dvd_gcd (Nat.gcd_dvd_left su sv) hg')
  refine ⟨rfl, hcop, haN, hJ3, ?_⟩
  intro hN hsu2 hsv2
  -- the odd step
  rw [hN, show 2 * a + 1 - a = a + 1 by omega, pow_succ, ← hQ] at hJ3
  have hne : su ≠ sv := by
    rintro rfl
    rw [Nat.coprime_self] at hcop
    omega
  have hP6 : 6 ≤ su * sv := by
    rcases Nat.lt_or_gt_of_ne hne with h | h <;> nlinarith
  obtain ⟨-, -, hv6, hv7, -, -, -⟩ := half_facts v hv sv a hsv ha hqv
  obtain ⟨h1, h2, h3, h4⟩ := odd_step_core Qu Bu Qv Bv Q x e su sv qu hqv' hu6 hu7 hv6 hv7
    (by positivity) hx he hP6 (by linear_combination hJ3)
  exact ⟨h1, h2, h3, cofactor_set su sv hsu2 hsv2 h4 hcop hsu hsv⟩

/-- The partner equation (P): an odd junction `N = 2 a + 1` of halves with the cofactors `2` and
`3` is the fold with the connector one and `3 b_u - 2 b_v = 7 ^ a`. -/
theorem partner_equation (u v : List ℕ) (a : ℕ) (x e : ℤ) (hu : Letters u) (hv : Letters v)
    (hqu : den u = 2 * 7 ^ a) (hqv : den v = 3 * 7 ^ a) (ha : 1 ≤ a) (hx : 1 ≤ x)
    (he : e = 1 ∨ e = -1) (hW : (junctionMat (mat u) x e (mat v)).q = 7 ^ (2 * a + 1)) :
    e = -1 ∧ x = 1 ∧ 3 * (mat u).b - 2 * (mat v).b = 7 ^ a := by
  obtain ⟨-, -, -, -, h⟩ := junction_law u v 2 3 a a (2 * a + 1) x e hu hv (by norm_num)
    (by norm_num) hqu hqv ha hx he hW
  obtain ⟨h1, h2, h3, -⟩ := h rfl le_rfl (by norm_num)
  refine ⟨h1, h2, ?_⟩
  push_cast at h3
  linear_combination h3

/-- The sign of the shift: in an odd junction of two non-pure halves the reversed value of the
first half exceeds that of the second (`b_u s_v > s_u b_v`) exactly when `s_u s_v = 6`. -/
theorem odd_junction_shift (u v : List ℕ) (su sv a : ℕ) (x e : ℤ) (hu : Letters u)
    (hv : Letters v) (hsu : ¬ 7 ∣ su) (hsv : ¬ 7 ∣ sv) (hqu : den u = su * 7 ^ a)
    (hqv : den v = sv * 7 ^ a) (ha : 1 ≤ a) (hx : 1 ≤ x) (he : e = 1 ∨ e = -1)
    (hW : (junctionMat (mat u) x e (mat v)).q = 7 ^ (2 * a + 1)) (h2u : 2 ≤ su) (h2v : 2 ≤ sv) :
    (0 < (mat u).b * sv - su * (mat v).b ↔ su * sv = 6) := by
  obtain ⟨-, -, -, -, h⟩ := junction_law u v su sv a a (2 * a + 1) x e hu hv hsu hsv hqu hqv ha
    hx he hW
  obtain ⟨-, -, h3, h4⟩ := h rfl h2u h2v
  rw [h3]
  have hQ : (0 : ℤ) < 7 ^ a := by positivity
  have h6 : 6 ≤ su * sv := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at h4
    omega
  constructor
  · intro hpos
    have : (0 : ℤ) < 7 - su * sv := pos_of_mul_pos_left hpos hQ.le
    have : ((su * sv : ℕ) : ℤ) < 7 := by push_cast; linarith
    have : su * sv < 7 := by exact_mod_cast this
    omega
  · intro h6'
    have : ((su : ℤ) * sv) = 6 := by exact_mod_cast h6'
    rw [this]
    linarith

/-- The fold with the connector one of `u' ++ [p]` and `(k₀ :: t₀) ++ [k]` is the word
`u' ++ [p + 1, k - 1] ++ reverse (k₀ :: t₀)` (the matrix identity
`[[p, 1], [1, 0]] [[1, -1], [1, 0]] [[k, 1], [1, 0]] = M([p + 1, k - 1])`). -/
theorem fold_one_word (u' t₀ : List ℕ) (p k₀ k : ℕ) (hk : 1 ≤ k) :
    mat (u' ++ [p + 1, k - 1] ++ (k₀ :: t₀).reverse) =
      junctionMat (mat (u' ++ [p])) 1 (-1) (mat ((k₀ :: t₀) ++ [k])) := by
  rw [mat_append, mat_append, mat_reverse, mat_append u', mat_append (k₀ :: t₀), junctionMat]
  have hk' : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by rw [Nat.cast_sub hk]; simp
  generalize mat u' = X
  generalize mat (k₀ :: t₀) = T
  ext <;> simp only [mat, mul, tr, junction, hk'] <;> push_cast <;> ring

/-- The partner step: a word `u = u' ++ [p]` of `2 · 7 ^ a` and a word
`v = (k₀ :: t₀) ++ [k]` of `3 · 7 ^ a`, letters at most five, `p ≤ 4`, `k, k₀ ≥ 2`, with
`3 b_u - 2 b_v = 7 ^ a`, give the word `u' ++ [p + 1, k - 1] ++ reverse t₀ ++ [k₀]` of
`7 ^ (2 a + 1)`, whose letters are at most five. -/
theorem partner_step (u' t₀ : List ℕ) (p k₀ k a : ℕ) (hu : Letters (u' ++ [p])) (hp : p ≤ 4)
    (hv : Letters ((k₀ :: t₀) ++ [k])) (hk₀ : 2 ≤ k₀) (hk : 2 ≤ k)
    (hqu : den (u' ++ [p]) = 2 * 7 ^ a) (hqv : den ((k₀ :: t₀) ++ [k]) = 3 * 7 ^ a)
    (hP : 3 * (mat (u' ++ [p])).b - 2 * (mat ((k₀ :: t₀) ++ [k])).b = 7 ^ a) :
    den (u' ++ [p + 1, k - 1] ++ t₀.reverse ++ [k₀]) = 7 ^ (2 * a + 1) ∧
      IsZaremba 5 (7 ^ (2 * a + 1)) := by
  have e1 : u' ++ [p + 1, k - 1] ++ t₀.reverse ++ [k₀] =
      u' ++ [p + 1, k - 1] ++ (k₀ :: t₀).reverse := by simp
  have hW : den (u' ++ [p + 1, k - 1] ++ t₀.reverse ++ [k₀]) = 7 ^ (2 * a + 1) := by
    have h := congrArg Mat.q (fold_one_word u' t₀ p k₀ k (by omega))
    rw [junctionMat_q, (mat_den _).1, (mat_den (u' ++ [p])).1,
      (mat_den ((k₀ :: t₀) ++ [k])).1, hqu, hqv] at h
    rw [e1]
    have : ((den (u' ++ [p + 1, k - 1] ++ (k₀ :: t₀).reverse) : ℕ) : ℤ) = 7 ^ (2 * a + 1) := by
      rw [h]
      push_cast
      linear_combination (7 : ℤ) ^ a * hP
    exact_mod_cast this
  refine ⟨hW, isZaremba_word (u' ++ [p + 1, k - 1] ++ t₀.reverse) k₀ _ hk₀ ?_ hW⟩
  have hk5 : k ≤ 5 := (hv k (by simp)).2
  intro y hy
  simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
    or_false] at hy
  rcases hy with ((hy | hy | hy) | hy) | hy
  · exact hu y (by simp [hy])
  · omega
  · omega
  · exact hv y (by simp [hy])
  · exact hv y (by simp [hy])

/-- The fixed instance of the partner step (one fixed word):
`72 / 343 = F([4, 1, 2], 1, [4, 5]) = [4, 1, 3, 4, 4]`, with `den [4, 1, 2] = 14`,
`den [4, 5] = 21` and `3 · 5 - 2 · 4 = 7`. -/
theorem partner_step_seventy_two :
    den [4, 1, 3, 4, 4] = 7 ^ (2 * 1 + 1) ∧ IsZaremba 5 (7 ^ (2 * 1 + 1)) :=
  partner_step [4, 1] [] 2 4 5 1 (by simp [Letters]) (by norm_num) (by simp [Letters])
    (by norm_num) (by norm_num) (by norm_num [den]) (by norm_num [den])
    (by norm_num [mat])

/-- The satisfiability witness of the hypotheses of `junction_law` (a fixed object): the
fold of `[4, 1, 2]` (cofactor `2`) and `[4, 5]` (cofactor `3`) with the connector one has the
denominator `7 ^ 3`. -/
theorem junction_law_witness :
    Letters [4, 1, 2] ∧ Letters [4, 5] ∧ den [4, 1, 2] = 2 * 7 ^ 1 ∧ den [4, 5] = 3 * 7 ^ 1 ∧
      (junctionMat (mat [4, 1, 2]) 1 (-1) (mat [4, 5])).q = 7 ^ (2 * 1 + 1) := by
  refine ⟨by simp [Letters], by simp [Letters], by norm_num [den], by norm_num [den], ?_⟩
  norm_num [junctionMat_q, mat]

/-- The upper right entry of a junction is `X.b Y.a` modulo `X.q`. -/
theorem junctionMat_b_mod (X Y : Mat) (x e : ℤ) :
    (junctionMat X x e Y).b ≡ X.b * Y.a [ZMOD X.q] := by
  rw [junctionMat_b, Int.modEq_iff_dvd]
  exact ⟨-(x * Y.a + e * Y.s), by ring⟩

/-- For a self-fold `X [[z, -1], [1, 0]] Xᵀ` the upper right entry is `- det X` modulo `X.q`. -/
theorem selfFold_b_mod (X : Mat) (z : ℤ) : (junctionMat X z (-1) X).b ≡ -det X [ZMOD X.q] := by
  rw [junctionMat_b, Int.modEq_iff_dvd]
  exact ⟨-(z * X.a), by simp only [det]; ring⟩

/-- The even-partner barrier: self-folds `D = F(w₁, z, w₁)`, `T = F(w₂, z', w₂)` of two words
of one pure power `7 ^ a`, `a ≥ 1`, any connectors, never satisfy a partner equation at any
level: `7` divides neither `3 b_D - 2 b_T` nor `2 b_D - 3 b_T` (modulo seven these are
`- 3 det w₁ + 2 det w₂` and `- 2 det w₁ + 3 det w₂`, in `{± 1, ± 5}`). With the free folds
`z = 2, 3` (cofactors `2`, `3` at the level `2 a`) this is the barrier at even levels. -/
theorem even_partner_barrier (w₁ w₂ : List ℕ) (a : ℕ) (ha : 1 ≤ a) (h₁ : den w₁ = 7 ^ a)
    (h₂ : den w₂ = 7 ^ a) (z z' : ℤ) :
    ¬ (7 : ℤ) ∣ 3 * (junctionMat (mat w₁) z (-1) (mat w₁)).b -
        2 * (junctionMat (mat w₂) z' (-1) (mat w₂)).b ∧
      ¬ (7 : ℤ) ∣ 2 * (junctionMat (mat w₁) z (-1) (mat w₁)).b -
        3 * (junctionMat (mat w₂) z' (-1) (mat w₂)).b := by
  have h7 : ∀ w : List ℕ, den w = 7 ^ a → (7 : ℤ) ∣ (mat w).q := fun w hw => by
    rw [(mat_den w).1, hw]
    push_cast
    exact dvd_pow_self 7 (by omega)
  have g₁ := ((selfFold_b_mod (mat w₁) z).of_dvd (h7 w₁ h₁)).dvd
  have g₂ := ((selfFold_b_mod (mat w₂) z').of_dvd (h7 w₂ h₂)).dvd
  rw [det_mat] at g₁ g₂
  rcases neg_one_pow_eq_or ℤ w₁.length with d₁ | d₁ <;>
    rcases neg_one_pow_eq_or ℤ w₂.length with d₂ | d₂ <;> rw [d₁] at g₁ <;> rw [d₂] at g₂ <;>
    constructor <;> intro h <;> omega

/-- The translation-cluster law: two matrices `X`, `Y` of determinant `± 1` with the same
upper left entry `q ≠ 0`, whose lower left and upper right entries are translated by `k q / m`
and `l q / m` (`m Y.a = m X.a + k q`, `m Y.b = m X.b + l q`), satisfy
`m² (det Y - det X) = q (m² (Y.s - X.s) - m (l X.a + k X.b) - k l q)`; hence `m ∣ k l q` when the
determinants agree and `q ∣ 2 m²` when they differ. -/
theorem translation_cluster_law (X Y : Mat) (q m k l : ℤ) (hX : det X = 1 ∨ det X = -1)
    (hY : det Y = 1 ∨ det Y = -1) (hXq : X.q = q) (hYq : Y.q = q) (hq : q ≠ 0)
    (ha : m * Y.a = m * X.a + k * q) (hb : m * Y.b = m * X.b + l * q) :
    (det X = det Y → m ∣ k * l * q) ∧ (det X ≠ det Y → q ∣ 2 * m ^ 2) := by
  have key : m ^ 2 * (det Y - det X) =
      q * (m ^ 2 * (Y.s - X.s) - m * (l * X.a + k * X.b) - k * l * q) := by
    simp only [det]
    rw [hXq, hYq]
    linear_combination (-(m * Y.b)) * ha - (m * X.a + k * q) * hb
  constructor
  · intro hd
    rw [hd, sub_self, mul_zero] at key
    have h0 : m ^ 2 * (Y.s - X.s) - m * (l * X.a + k * X.b) - k * l * q = 0 := by
      rcases mul_eq_zero.1 key.symm with h | h
      · exact absurd h hq
      · exact h
    exact ⟨m * (Y.s - X.s) - (l * X.a + k * X.b), by linear_combination -h0⟩
  · intro hd
    have h2 : det Y - det X = 2 ∨ det Y - det X = -2 := by omega
    obtain ⟨c, hc⟩ : q ∣ m ^ 2 * (det Y - det X) := ⟨_, key⟩
    rcases h2 with h | h <;> rw [h] at hc
    · exact ⟨c, by linear_combination hc⟩
    · exact ⟨-c, by linear_combination -hc⟩

/-- The translation-cluster law read at the powers of seven: if `q ≥ 3` is prime to `m` and `k l` is prime to `m`, the
translation is trivial, `m = ± 1`. For `q = s 7 ^ a` with `s` prime to `m` there is no pair of
matrices of that form with a translation by a proper fraction `k / m`. -/
theorem translation_trivial (X Y : Mat) (q m k l : ℤ) (hX : det X = 1 ∨ det X = -1)
    (hY : det Y = 1 ∨ det Y = -1) (hXq : X.q = q) (hYq : Y.q = q) (hq : 3 ≤ q)
    (ha : m * Y.a = m * X.a + k * q) (hb : m * Y.b = m * X.b + l * q) (hmq : IsCoprime m q)
    (hmkl : IsCoprime m (k * l)) : m = 1 ∨ m = -1 := by
  obtain ⟨h1, h2⟩ := translation_cluster_law X Y q m k l hX hY hXq hYq (by omega) ha hb
  by_cases hd : det X = det Y
  · have hc : IsCoprime m (k * l * q) := hmkl.mul_right hmq
    exact Int.isUnit_iff.1 (hc.isUnit_of_dvd' dvd_rfl (h1 hd))
  · have hq2 : q ∣ 2 := (hmq.symm.pow_right (n := 2)).dvd_of_dvd_mul_right (h2 hd)
    have := Int.le_of_dvd (by norm_num) hq2
    omega

end ZarembaSeven
