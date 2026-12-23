import ZarembaSeven.Glue

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The twisted fold with the factor `t = 2` over `z = 7` (the case `t = 2`, `z = 7` of the
twisted folds of T. B. Hughes, Edition 7, Lemma 3(2)): a word `w` of `7 ^ c` followed by a letter
`x` and a word `v` of `2 * 7 ^ c` whose glued word has the denominator `7 ^ (2 c + 1)`. One step
is possible (`twisted_two_step`); a second step of the same kind after the first is never possible
with letters at most five (`twisted_two_twice`): its tail is the classical fold with the factor
`14` of a fraction with the denominator `7 ^ c`, which carries the letter `13`
(`fourteen_fold`). -/

theorem mat_nonneg (u : List ℕ) (hu : Pos u) :
    0 ≤ (mat u).q ∧ 0 ≤ (mat u).b ∧ 0 ≤ (mat u).a ∧ 0 ≤ (mat u).s := by
  rcases u with _ | ⟨k, l⟩
  · simp [mat]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := mat_bounds (k :: l) (List.cons_ne_nil _ _) hu
    exact ⟨by linarith, by linarith, by linarith, h3⟩

/-- Every reduced fraction `β / q` in `(0, 1)` is the value of a word of positive letters whose
last letter is at least two (Euclid's algorithm). -/
theorem exists_word (q : ℕ) :
    ∀ β : ℕ, 0 < β → β < q → Nat.Coprime β q →
      ∃ t e, 2 ≤ e ∧ Pos (t ++ [e]) ∧ (mat (t ++ [e])).q = q ∧ (mat (t ++ [e])).a = β := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro β hβ hβq hco
  rcases Nat.lt_or_ge β 2 with h1 | h2
  · obtain rfl : β = 1 := by omega
    refine ⟨[], q, by omega, ?_, ?_, ?_⟩
    · intro x hx
      simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · simp [mat]
    · simp [mat]
  · have hρ : 0 < q % β := by
      rcases Nat.eq_zero_or_pos (q % β) with h | h
      · exfalso
        have hd : β ∣ q := Nat.dvd_of_mod_eq_zero h
        have : Nat.gcd β q = β := Nat.gcd_eq_left hd
        rw [Nat.Coprime] at hco
        omega
      · exact h
    have hco' : Nat.Coprime (q % β) β := by
      rw [Nat.Coprime, ← Nat.gcd_rec]
      exact hco
    obtain ⟨t, e, he, hp, hq, ha⟩ := ih β hβq (q % β) hρ (Nat.mod_lt _ (by omega)) hco'
    have hk : 1 ≤ q / β := (Nat.one_le_div_iff (by omega)).mpr hβq.le
    refine ⟨q / β :: t, e, he, ?_, ?_, ?_⟩
    · intro x hx
      rw [List.cons_append, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hk
      · exact hp x hx
    · have e1 : mat (q / β :: t ++ [e]) =
          ⟨((q / β : ℕ) : ℤ) * (mat (t ++ [e])).q + (mat (t ++ [e])).a,
            ((q / β : ℕ) : ℤ) * (mat (t ++ [e])).b + (mat (t ++ [e])).s,
            (mat (t ++ [e])).q, (mat (t ++ [e])).b⟩ := rfl
      rw [e1]
      simp only
      rw [hq, ha]
      have h := Nat.div_add_mod q β
      have h' : ((q / β : ℕ) : ℤ) * (β : ℤ) + ((q % β : ℕ) : ℤ) = (q : ℤ) := by
        rw [mul_comm]; exact_mod_cast h
      linarith
    · have e1 : (mat (q / β :: t ++ [e])).a = (mat (t ++ [e])).q := rfl
      rw [e1, hq]

/-- The same word with either sign of the determinant: the last letter `e` may be written
`e - 1, 1`. -/
theorem exists_word_det (q β : ℕ) (hβ : 0 < β) (hβq : β < q) (hco : Nat.Coprime β q)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ u, u ≠ [] ∧ Pos u ∧ (mat u).q = q ∧ (mat u).a = β ∧ det (mat u) = σ := by
  obtain ⟨t, e, he, hp, hq, ha⟩ := exists_word q β hβ hβq hco
  have hd := det_mat (t ++ [e])
  have hflip : mat (t ++ [e - 1, 1]) = ⟨(mat (t ++ [e])).q, (mat (t ++ [e])).q - (mat t).q,
      (mat (t ++ [e])).a, (mat (t ++ [e])).a - (mat t).a⟩ := by
    rw [mat_append, mat_append]
    have : ((e - 1 : ℕ) : ℤ) = (e : ℤ) - 1 := by omega
    ext <;> simp only [mat, mul, this] <;> push_cast <;> ring
  have hd' := det_mat (t ++ [e - 1, 1])
  have hlen : (t ++ [e - 1, 1]).length = (t ++ [e]).length + 1 := by simp
  rcases neg_one_pow_eq_or ℤ (t ++ [e]).length with h | h
  · rcases hσ with rfl | rfl
    · exact ⟨t ++ [e], by simp, hp, hq, ha, by rw [hd, h]⟩
    · refine ⟨t ++ [e - 1, 1], by simp, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | rfl | rfl
        · exact hp x (by simp [hx])
        · omega
        · omega
      · rw [hflip, hq]
      · rw [hflip, ha]
      · rw [hd', hlen, pow_succ, h]
        norm_num
  · rcases hσ with rfl | rfl
    · refine ⟨t ++ [e - 1, 1], by simp, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | rfl | rfl
        · exact hp x (by simp [hx])
        · omega
        · omega
      · rw [hflip, hq]
      · rw [hflip, ha]
      · rw [hd', hlen, pow_succ, h]
        norm_num
    · exact ⟨t ++ [e], by simp, hp, hq, ha, by rw [hd, h]⟩

/-- Euclid's algorithm reads a word in front of a tail: if `(B, A)` is the image of the tail pair
`(B', A')`, `0 < A' < B'`, under the continuant matrix of a word of positive letters, then the
partial quotients of `A / B` are the word followed by those of `A' / B'`. -/
theorem quotients_prefix (u : List ℕ) (hu : Pos u) (A' B' : ℕ) (h0 : 0 < A') (h1 : A' < B') :
    ∀ A B : ℕ, (A : ℤ) = (mat u).a * B' + (mat u).s * A' →
      (B : ℤ) = (mat u).q * B' + (mat u).b * A' →
        0 < A ∧ A < B ∧ quotients A B = u ++ quotients A' B' := by
  induction u with
  | nil =>
    intro A B hA hB
    simp only [mat] at hA hB
    have e1 : A = A' := by omega
    have e2 : B = B' := by omega
    subst e1 e2
    exact ⟨h0, h1, rfl⟩
  | cons k l ih =>
    intro A B hA hB
    have hl : Pos l := fun x hx => hu x (List.mem_cons_of_mem _ hx)
    have hk : (1 : ℤ) ≤ k := by exact_mod_cast hu k List.mem_cons_self
    obtain ⟨n1, n2, n3, n4⟩ := mat_nonneg l hl
    have e : mat (k :: l) = ⟨k * (mat l).q + (mat l).a, k * (mat l).b + (mat l).s,
        (mat l).q, (mat l).b⟩ := rfl
    rw [e] at hA hB
    simp only at hA hB
    -- the tail pair of `l`: `(A, A₁)`
    have hA1 : (0 : ℤ) ≤ (mat l).a * B' + (mat l).s * A' := by positivity
    obtain ⟨A₁, hA₁⟩ := Int.eq_ofNat_of_zero_le hA1
    obtain ⟨p0, p1, p2⟩ := ih hl A₁ A hA₁.symm hA
    have hB' : B = k * A + A₁ := by
      have : (B : ℤ) = k * A + A₁ := by rw [hB, hA, ← hA₁]; ring
      exact_mod_cast this
    refine ⟨by omega, ?_, ?_⟩
    · have : 1 ≤ k := by exact_mod_cast hk
      rw [hB']
      nlinarith
    · rw [quotients, if_neg (by omega)]
      have d1 : B / A = k := by
        rw [hB', Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt p1, add_zero]
      have d2 : B % A = A₁ := by
        rw [hB', Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p1]
      rw [d1, d2, p2, List.cons_append]

/-- The classical fold with the factor fourteen carries the letter thirteen: for a reduced
fraction `β / q` in `(0, 1)`, `q ≥ 2`, and `σ = ± 1`, the partial quotients of
`(14 q β + σ) / (14 q²) = β / q + σ / (14 q²)` contain `13`. -/
theorem fourteen_fold (q β A : ℕ) (hq : 2 ≤ q) (hβ : 0 < β) (hβq : β < q)
    (hco : Nat.Coprime β q) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hA : (A : ℤ) = 14 * q * β + σ) :
    13 ∈ quotients A (14 * q ^ 2) := by
  obtain ⟨u, hne, hp, huq, hua, hud⟩ := exists_word_det q β hβ hβq hco σ hσ
  have hb := mat_b_lt u hne hp (by rw [huq]; exact_mod_cast hq)
  obtain ⟨hb1, -, -, -, -⟩ := mat_bounds u hne hp
  obtain ⟨n1, n2, n3, n4⟩ := mat_nonneg u hp
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le n2
  rw [huq, hr] at hb
  rw [hr] at hb1
  have hrq : r < q := by exact_mod_cast hb
  have hr1 : 1 ≤ r := by exact_mod_cast hb1
  have key := quotients_prefix u hp q (14 * q - r) (by omega) (by omega) A (14 * q ^ 2)
    (by
      simp only [det] at hud
      rw [hA, hua]
      have : ((14 * q - r : ℕ) : ℤ) = 14 * q - r := by omega
      rw [this, ← hud, huq, hr, hua]
      ring)
    (by
      have : ((14 * q - r : ℕ) : ℤ) = 14 * q - r := by omega
      rw [this, huq, hr]
      push_cast
      ring)
  rw [key.2.2]
  apply List.mem_append_right
  rw [quotients, if_neg (by omega)]
  have : (14 * q - r) / q = 13 := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; omega
    · rw [Nat.mul_comm]; omega
  rw [this]
  exact List.mem_cons_self

/-- The entries of a word glued to another through one letter. -/
theorem mat_glue_one (w v : List ℕ) (x : ℕ) :
    (mat (w ++ [x] ++ v)).q = ((mat w).q * x + (mat w).b) * (mat v).q + (mat w).q * (mat v).a ∧
      (mat (w ++ [x] ++ v)).b =
        ((mat w).q * x + (mat w).b) * (mat v).b + (mat w).q * (mat v).s := by
  rw [mat_append, mat_append]
  constructor <;> simp only [mat, mul] <;> ring

/-- One twisted fold with `t = 2` over `z = 7`: a word `w` of `7 ^ c` with letters at most five,
a letter `x ≤ 5` and a canonical word `v` of `2 * 7 ^ c` with letters at most five whose
numerator is `(7 - 2 x) 7 ^ c - 2 r` (`r` the denominator of `w` without its last letter) glue to
a witness for `7 ^ (2 c + 1)`. -/
theorem twisted_two_step (w t : List ℕ) (e x c : ℕ) (he : 2 ≤ e) (hx1 : 1 ≤ x) (hx5 : x ≤ 5)
    (hw : Letters w) (hv : Letters (t ++ [e]))
    (hq : den w = 7 ^ c) (hQ : den (t ++ [e]) = 2 * 7 ^ c)
    (hP : (num (t ++ [e]) : ℤ) = (7 - 2 * x) * 7 ^ c - 2 * (mat w).b) :
    IsZaremba 5 (7 ^ (2 * c + 1)) := by
  have ea : w ++ [x] ++ t ++ [e] = w ++ [x] ++ (t ++ [e]) := by simp
  refine isZaremba_word (w ++ [x] ++ t) e _ he ?_ ?_
  · intro y hy
    rw [ea, List.mem_append, List.mem_append] at hy
    rcases hy with (hy | hy) | hy
    · exact hw y hy
    · rw [List.mem_singleton] at hy
      subst hy
      exact ⟨hx1, hx5⟩
    · exact hv y hy
  · rw [ea]
    have h := (mat_glue_one w (t ++ [e]) x).1
    have d1 := (mat_den (w ++ [x] ++ (t ++ [e]))).1
    have d2 := (mat_den w).1
    have d3 := mat_den (t ++ [e])
    rw [hq] at d2
    rw [hQ] at d3
    have : ((den (w ++ [x] ++ (t ++ [e])) : ℕ) : ℤ) = ((7 ^ (2 * c + 1) : ℕ) : ℤ) := by
      rw [← d1, h, d2, d3.1, d3.2, hP]
      push_cast
      ring
    exact_mod_cast this

/-- The obstruction at `b = 1`: after a twisted fold with `t = 2` over `z = 7`, a second twisted
fold of the same kind has the letter `13` in its tail. Precisely: if `den w = 7 ^ c` (`c ≥ 1`),
`den v = 2 * 7 ^ c`, the glued word `W = w ++ [x] ++ v` has `den W = 7 ^ (2 c + 1)`, and the
canonical word `v' = t ++ [e]` of positive letters has `den v' = 2 * 7 ^ (2 c + 1)` and
`den (W ++ [x'] ++ v') = 7 ^ (4 c + 3)`, then `13 ∈ v'`. -/
theorem twisted_two_twice (w v t : List ℕ) (e x x' c : ℕ) (hc : 1 ≤ c) (he : 2 ≤ e)
    (hv' : Pos (t ++ [e])) (hq : den w = 7 ^ c) (hQ : den v = 2 * 7 ^ c)
    (hW : den (w ++ [x] ++ v) = 7 ^ (2 * c + 1))
    (hQ' : den (t ++ [e]) = 2 * 7 ^ (2 * c + 1))
    (hall : den (w ++ [x] ++ v ++ [x'] ++ (t ++ [e])) = 7 ^ (4 * c + 3)) :
    13 ∈ t ++ [e] := by
  -- the entries
  obtain ⟨g1, g2⟩ := mat_glue_one w v x
  obtain ⟨h1, -⟩ := mat_glue_one (w ++ [x] ++ v) (t ++ [e]) x'
  have dw := (mat_den w).1
  have dv := (mat_den v).1
  have dW := (mat_den (w ++ [x] ++ v)).1
  have dv' := mat_den (t ++ [e])
  have dall := (mat_den (w ++ [x] ++ v ++ [x'] ++ (t ++ [e]))).1
  rw [hq] at dw
  rw [hQ] at dv
  rw [hW] at dW
  rw [hQ'] at dv'
  rw [hall] at dall
  push_cast at dw dv dW dv' dall
  have hq7 : (7 : ℤ) ≤ 7 ^ c := by
    calc (7 : ℤ) = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ c := pow_le_pow_right₀ (by norm_num) hc
  have q7 : (7 : ℤ) ∣ 7 ^ c := dvd_pow_self 7 (by omega)
  have qodd : Odd ((7 : ℤ) ^ c) := Odd.pow ⟨3, by norm_num⟩
  have e2 : (7 : ℤ) ^ (2 * c + 1) = 7 * 7 ^ c * 7 ^ c := by ring
  have e4 : (7 : ℤ) ^ (4 * c + 3) = 7 * 7 ^ c * 7 ^ c * (7 * (7 * 7 ^ c * 7 ^ c)) := by ring
  rw [e2] at dW dv'
  rw [e4] at dall
  have hp1 : ((num (t ++ [e]) : ℕ) : ℤ) < ((den (t ++ [e]) : ℕ) : ℤ) := by
    obtain ⟨-, p1, -⟩ := quotients_word t e he fun y hy => hv' y (by simp [hy])
    exact_mod_cast p1
  rw [hQ'] at hp1
  push_cast at hp1
  rw [e2] at hp1
  have hdv := det_mat v
  simp only [det] at hdv
  rw [dv] at hdv
  generalize hσdef : ((-1 : ℤ) ^ v.length) = σ at hdv
  have hσ : σ = 1 ∨ σ = -1 := hσdef ▸ neg_one_pow_eq_or ℤ v.length
  generalize hqdef : (7 : ℤ) ^ c = q at hq7 q7 qodd dw dv dW dv' dall hp1 hdv
  generalize (mat w).b = r at g1 g2
  generalize (mat v).a = Pv at g1 hdv
  generalize (mat v).b = Bv at g2 hdv
  generalize (mat v).s = Sv at g2 hdv
  generalize hRW : (mat (w ++ [x] ++ v)).b = RW at g2 h1
  rw [← dv'.2] at hp1
  generalize hPv' : (mat (t ++ [e])).a = Pv' at h1 hp1
  -- first glue: `2 (q x + r) + Pv = 7 q`
  have eq1 : 2 * (q * x + r) + Pv = 7 * q := by
    have : q * (2 * (q * x + r) + Pv) = q * (7 * q) := by
      rw [g1, dw, dv] at dW
      linear_combination dW
    exact mul_left_cancel₀ (by positivity) this
  -- `2 RW = 7 q Bv + σ`
  have eqR : 2 * RW = 7 * q * Bv + σ := by
    rw [g2, dw]
    linear_combination Bv * eq1 + hdv
  -- second glue: `Pv' = 7 D - 2 D x' - 2 RW` with `D = 7 q²`
  have eq2 : 2 * (7 * q * q * x' + RW) + Pv' = 7 * (7 * q * q) := by
    have : (7 * q * q) * (2 * (7 * q * q * x' + RW) + Pv') =
        (7 * q * q) * (7 * (7 * q * q)) := by
      rw [h1, dW, dv'.1] at dall
      linear_combination dall
    exact mul_left_cancel₀ (by positivity) this
  -- parity: `q` and `Bv` are odd
  have bodd : Odd Bv := by
    have : Odd (Pv * Bv) := by
      rcases hσ with h | h
      · exact ⟨q * Sv - 1, by linear_combination -hdv - h⟩
      · exact ⟨q * Sv, by linear_combination -hdv - h⟩
    exact (Int.odd_mul.mp this).2
  obtain ⟨m, hm⟩ := qodd
  obtain ⟨n, hn⟩ := bodd
  have h2β : 2 * (7 * m + 3 - 2 * x' * m - x' - n) = (7 - 2 * x') * q - Bv := by
    linear_combination (-(7 - 2 * (x' : ℤ))) * hm + hn
  generalize 7 * m + 3 - 2 * (x' : ℤ) * m - x' - n = β at h2β
  have hP' : Pv' = 14 * q * β - σ := by linear_combination eq2 - eqR - 7 * q * h2β
  -- seven does not divide `Bv`
  have n7 : ¬ (7 : ℤ) ∣ Bv := by
    intro h
    have : (7 : ℤ) ∣ σ := by
      rw [← hdv]
      exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right q7 _) _) (dvd_mul_of_dvd_right h _)
    rcases hσ with h' | h' <;> rw [h'] at this <;> norm_num at this
  have n7b : ¬ (7 : ℤ) ∣ β := by
    intro h
    apply n7
    have : Bv = (7 - 2 * x') * q - 2 * β := by linarith
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right q7 _) (dvd_mul_of_dvd_right h _)
  -- `0 < Pv' < 14 q²`
  have hp0 : (0 : ℤ) < Pv' := by
    rw [← hPv', dv'.2]
    obtain ⟨p0, -, -⟩ := quotients_word t e he fun y hy => hv' y (by simp [hy])
    exact_mod_cast p0
  have hq0 : (0 : ℤ) ≤ 14 * q := by linarith
  have hβ0 : 0 < β := by
    rcases lt_trichotomy β 0 with h | h | h
    · exfalso
      have := mul_le_mul_of_nonneg_left (show β ≤ -1 by omega) hq0
      rcases hσ with h' | h' <;> linarith
    · exfalso
      apply n7b
      rw [h]
      exact dvd_zero 7
    · exact h
  have hβq : β < q := by
    rcases lt_trichotomy β q with h | h | h
    · exact h
    · exfalso
      apply n7b
      rw [h]
      exact q7
    · exfalso
      have := mul_le_mul_of_nonneg_left (show q + 1 ≤ β by omega) hq0
      rcases hσ with h' | h' <;> linarith
  -- the natural numbers of `fourteen_fold`
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le hβ0.le
  have hb0 : 0 < b := by omega
  have hbq : b < 7 ^ c := by
    have : (b : ℤ) < ((7 ^ c : ℕ) : ℤ) := by rw [← hb]; push_cast; rw [hqdef]; exact hβq
    exact_mod_cast this
  have hco : Nat.Coprime b (7 ^ c) := by
    have hp7 : Nat.Prime 7 := by norm_num
    have : ¬ 7 ∣ b := by
      intro h
      apply n7b
      rw [hb]
      exact_mod_cast h
    exact Nat.Coprime.pow_right c ((Nat.Prime.coprime_iff_not_dvd hp7).mpr this).symm
  have h2 : 2 ≤ 7 ^ c := by
    have : (7 : ℤ) ≤ ((7 ^ c : ℕ) : ℤ) := by push_cast; rw [hqdef]; exact hq7
    have : 7 ≤ 7 ^ c := by exact_mod_cast this
    omega
  have key := fourteen_fold (7 ^ c) b (num (t ++ [e])) h2 hb0 hbq hco (-σ)
    (by
      rcases hσ with h | h
      · right; rw [h]
      · left; rw [h]; norm_num)
    (by rw [← dv'.2, hPv', hP', hb, ← hqdef]; push_cast; ring)
  have hden : den (t ++ [e]) = 14 * (7 ^ c) ^ 2 := by rw [hQ']; ring
  obtain ⟨-, -, p2⟩ := quotients_word t e he fun y hy => hv' y (by simp [hy])
  rw [← hden, p2] at key
  exact key

/-- The obstruction in the form of the bound: no word `w ++ [x] ++ v ++ [x'] ++ v'` of two
successive twisted folds with `t = 2` over `z = 7` has its last part `v'` with letters at most
five. -/
theorem twisted_two_twice_letters (w v t : List ℕ) (e x x' c : ℕ) (hc : 1 ≤ c) (he : 2 ≤ e)
    (hv' : Letters (t ++ [e])) (hq : den w = 7 ^ c) (hQ : den v = 2 * 7 ^ c)
    (hW : den (w ++ [x] ++ v) = 7 ^ (2 * c + 1))
    (hQ' : den (t ++ [e]) = 2 * 7 ^ (2 * c + 1)) :
    den (w ++ [x] ++ v ++ [x'] ++ (t ++ [e])) ≠ 7 ^ (4 * c + 3) := by
  intro hall
  have := twisted_two_twice w v t e x x' c hc he (fun y hy => (hv' y hy).1) hq hQ hW hQ' hall
  have := (hv' 13 this).2
  omega

/-- A fixed instance of `twisted_two_step` (one fixed certificate; the
hypotheses are checked by `norm_num` on these words only): `72 / 343 = [0; 4, 1, 3, 4, 4]`, the
letter `3` and `181 / 686 = [0; 3, 1, 3, 1, 3, 4, 2]` glue to a witness for `7 ^ 7`. -/
theorem twisted_two_step_three : IsZaremba 5 (7 ^ (2 * 3 + 1)) :=
  twisted_two_step [4, 1, 3, 4, 4] [3, 1, 3, 1, 3, 4] 2 3 3 (by norm_num) (by norm_num)
    (by norm_num) (by simp [Letters]) (by simp [Letters])
    (by norm_num [den]) (by norm_num [den]) (by norm_num [num, den, mat])

end ZarembaSeven
