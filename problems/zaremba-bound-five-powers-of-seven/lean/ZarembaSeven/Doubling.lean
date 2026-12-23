import ZarembaSeven.Junction

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The doubling step (D) and the assembly of the statement from odd exponents.

A shaped word of a denominator `q` begins with a letter from two to four, or with a one followed by
a letter from one to three, and ends with a letter from two to four, or with a letter from one to
three followed by a one. Folding a shaped word with itself and a connector `x` from one to five
gives a shaped word of `x q ^ 2` (`Shaped.fold`; for `x = 1` the doubling of Hughes,
Proposition 4). So every power of seven is shaped as soon as every odd power `7 ^ (2 c + 1)`,
`c ≥ 1`, is shaped (`shaped_pow_seven_of_odd`), and the statement follows
(`statement_of_odd_shaped`); the odd step may use all smaller exponents (`shaped_pow_seven`,
`statement_of_shaped_step`).

`shaped_odd_junction` is the sufficiency half of `junction_law` with the shapes: a fold with the
connector one of two shaped halves of the denominators `s_u 7 ^ a`, `s_v 7 ^ a` whose upper right
entries satisfy `b_u s_v - s_u b_v = (7 - s_u s_v) 7 ^ a` is a shaped word of `7 ^ (2 a + 1)`;
`shaped_seven_cube` is its instance `72 / 343 = F([4, 1, 2], 1, [4, 5])`.

The end shapes `StartA`, `StartB`, `EndA`, `EndB`, the fold words `fold_word`, `fold_one` and the
sandwiches describe how a fold acts on the first and last letters (the connector matrix written as
`junction x (-1)`). -/

/-- The word begins with a letter from two to four. -/
def StartA (t : List ℕ) : Prop := ∃ (k : ℕ) (s : List ℕ), 2 ≤ k ∧ k ≤ 4 ∧ t = k :: s

/-- The word begins with a one and a letter from one to three. -/
def StartB (t : List ℕ) : Prop := ∃ (c : ℕ) (s : List ℕ), 1 ≤ c ∧ c ≤ 3 ∧ t = 1 :: c :: s

/-- The word is `t` followed by a letter from two to four. -/
def EndA (t w : List ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧ w = t ++ [k + 1]

/-- The word is `t` followed by a letter from one to three and a one. -/
def EndB (t w : List ℕ) : Prop := ∃ c : ℕ, 1 ≤ c ∧ c ≤ 3 ∧ w = t ++ [c, 1]

theorem letters_append {u v : List ℕ} : Letters (u ++ v) ↔ Letters u ∧ Letters v := by
  simp only [Letters, List.mem_append]
  exact ⟨fun h => ⟨fun x hx => h x (.inl hx), fun x hx => h x (.inr hx)⟩,
    fun h x hx => hx.elim (h.1 x) (h.2 x)⟩

theorem letters_reverse {u : List ℕ} : Letters u.reverse ↔ Letters u := by
  simp [Letters]

theorem EndA.prefix {t w : List ℕ} (h : EndA t w) : ∃ e, w = t ++ e :=
  let ⟨_, _, _, h⟩ := h; ⟨_, h⟩

theorem EndB.prefix {t w : List ℕ} (h : EndB t w) : ∃ e, w = t ++ e :=
  let ⟨_, _, _, h⟩ := h; ⟨_, h⟩

theorem StartA.append {t : List ℕ} (h : StartA t) (r : List ℕ) : StartA (t ++ r) := by
  obtain ⟨k, s, hk, hk', rfl⟩ := h
  exact ⟨k, s ++ r, hk, hk', rfl⟩

theorem StartB.append {t : List ℕ} (h : StartB t) (r : List ℕ) : StartB (t ++ r) := by
  obtain ⟨c, s, hc, hc', rfl⟩ := h
  exact ⟨c, s ++ r, hc, hc', rfl⟩

/-- A fold with a connector from two to five is a word which begins as `u` and ends as the
reversal of `v`; the letters at the junction are at most five. -/
theorem fold_word (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 4) {tu u tv v : List ℕ} (hu : ∃ e, u = tu ++ e)
    (hv : EndA tv v ∨ EndB tv v) (lu : Letters u) :
    ∃ m, Letters m ∧
      mat (tu ++ m ++ tv.reverse) = junctionMat (mat u) ((j + 1 : ℕ) : ℤ) (-1) (mat v) := by
  obtain ⟨e, rfl⟩ := hu
  have le := (letters_append.1 lu).2
  rcases hv with ⟨k, hk, hk', rfl⟩ | ⟨c, hc, hc', rfl⟩
  · refine ⟨e ++ [j, 1, k], letters_append.2 ⟨le, ?_⟩, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · rw [← List.append_assoc, mat_append, mat_append, mat_reverse, mat_append tv, junctionMat,
        Mat.mul_assoc, Mat.mul_assoc]
      congr 1
      ext <;> simp only [mat, mul, tr, junction] <;> push_cast <;> ring
  · refine ⟨e ++ [j, c + 1], letters_append.2 ⟨le, ?_⟩, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · rw [← List.append_assoc, mat_append, mat_append, mat_reverse, mat_append tv, junctionMat,
        Mat.mul_assoc, Mat.mul_assoc]
      congr 1
      ext <;> simp only [mat, mul, tr, junction] <;> push_cast <;> ring

/-- The fold of a word with itself with the connector one. -/
theorem fold_one {t w : List ℕ} (h : EndA t w ∨ EndB t w) :
    ∃ m, Letters m ∧ mat (t ++ m ++ t.reverse) = junctionMat (mat w) 1 (-1) (mat w) := by
  rcases h with ⟨k, hk, hk', rfl⟩ | ⟨c, hc, hc', rfl⟩
  · refine ⟨[k + 2, k], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · rw [mat_append, mat_append, mat_reverse, mat_append t [k + 1], junctionMat]
      ext <;> simp only [mat, mul, tr, junction] <;> push_cast <;> ring
  · refine ⟨[c, c + 2], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · rw [mat_append, mat_append, mat_reverse, mat_append t [c, 1], junctionMat]
      ext <;> simp only [mat, mul, tr, junction] <;> push_cast <;> ring

/-- A word which begins as `t` and ends as the reversal of `t'`, where `t'` begins with a
letter from two to four. -/
theorem sandwich_A {t t' : List ℕ} (m : List ℕ) (h' : StartA t') :
    ∃ r, EndA (t ++ r) (t ++ m ++ t'.reverse) := by
  obtain ⟨k, s, hk, hk', rfl⟩ := h'
  exact ⟨m ++ s.reverse, k - 1, by omega, by omega, by
    rw [Nat.sub_add_cancel (by omega)]; simp⟩

/-- The same where `t'` begins with a one and a letter from one to three. -/
theorem sandwich_B {t t' : List ℕ} (m : List ℕ) (h' : StartB t') :
    ∃ r, EndB (t ++ r) (t ++ m ++ t'.reverse) := by
  obtain ⟨c, s, hc, hc', rfl⟩ := h'
  exact ⟨m ++ s.reverse, c, hc, hc', by simp⟩

/-- The integer `q` is the denominator of a shaped word with letters from one to five: the word
`w = t ++ e` begins with a letter from two to four or with a one and a letter from one to three,
and its end `e` is a letter from two to four or a letter from one to three and a one. -/
def Shaped (q : ℕ) : Prop :=
  ∃ t w : List ℕ, (StartA t ∨ StartB t) ∧ (EndA t w ∨ EndB t w) ∧ Letters w ∧ den w = q

/-- The ending `[c, 1]` and the ending `[c + 1]` give the same denominator. -/
theorem den_endB (t : List ℕ) (c : ℕ) : den (t ++ [c, 1]) = den (t ++ [c + 1]) := by
  have h1 := (mat_den (t ++ [c, 1])).1
  have h2 := (mat_den (t ++ [c + 1])).1
  rw [mat_append] at h1 h2
  have e : (mul (mat t) (mat [c, 1])).q = (mul (mat t) (mat [c + 1])).q := by
    simp only [mat, mul]
    push_cast
    ring
  exact_mod_cast h1.symm.trans (e.trans h2)

/-- A shaped denominator satisfies the conjecture with the constant five. -/
theorem Shaped.isZaremba {q : ℕ} (h : Shaped q) : IsZaremba 5 q := by
  obtain ⟨t, w, -, hw, lw, hq⟩ := h
  rcases hw with ⟨k, hk, hk', rfl⟩ | ⟨c, hc, hc', rfl⟩
  · exact isZaremba_word t (k + 1) q (by omega) lw hq
  · refine isZaremba_word t (c + 1) q (by omega) ?_ ((den_endB t c).symm.trans hq)
    refine letters_append.2 ⟨(letters_append.1 lw).1, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega

/-- (D) The fold of a shaped word with itself and a connector `x` from one to five is a shaped
word of `x q ^ 2`; for `x = 1` this is the doubling of Hughes, Proposition 4. -/
theorem Shaped.fold {q : ℕ} (h : Shaped q) (x : ℕ) (hx1 : 1 ≤ x) (hx5 : x ≤ 5) :
    Shaped (x * q ^ 2) := by
  obtain ⟨t, w, hs, hw, lw, hq⟩ := h
  have pw : ∃ e, w = t ++ e := hw.elim EndA.prefix EndB.prefix
  have lt : Letters t := by
    obtain ⟨e, rfl⟩ := pw
    exact (letters_append.1 lw).1
  obtain ⟨m, lm, em⟩ : ∃ m, Letters m ∧
      mat (t ++ m ++ t.reverse) = junctionMat (mat w) (x : ℤ) (-1) (mat w) := by
    rcases Nat.lt_or_ge x 2 with h2 | h2
    · obtain rfl : x = 1 := by omega
      simpa using fold_one hw
    · obtain ⟨m, lm, em⟩ := fold_word (x - 1) (by omega) (by omega) pw hw lw
      refine ⟨m, lm, ?_⟩
      rw [em, Nat.sub_add_cancel (by omega)]
  have hden : den (t ++ m ++ t.reverse) = x * q ^ 2 := by
    have h1 := (mat_den (t ++ m ++ t.reverse)).1
    have h2 := (mat_den w).1
    rw [em, junctionMat_q, h2, hq] at h1
    have : ((den (t ++ m ++ t.reverse) : ℕ) : ℤ) = ((x * q ^ 2 : ℕ) : ℤ) := by
      rw [← h1]
      push_cast
      ring
    exact_mod_cast this
  have lW : Letters (t ++ m ++ t.reverse) :=
    letters_append.2 ⟨letters_append.2 ⟨lt, lm⟩, letters_reverse.2 lt⟩
  rcases hs with hA | hB
  · obtain ⟨r, hr⟩ := sandwich_A (t := t) m hA
    exact ⟨t ++ r, _, .inl (hA.append r), .inl hr, lW, hden⟩
  · obtain ⟨r, hr⟩ := sandwich_B (t := t) m hB
    exact ⟨t ++ r, _, .inr (hB.append r), .inr hr, lW, hden⟩

/-- The square of a shaped denominator is shaped (the doubling (D)). -/
theorem Shaped.sq {q : ℕ} (h : Shaped q) : Shaped (q ^ 2) := by
  simpa using h.fold 1 le_rfl (by norm_num)

/-- `2 / 7 = [0; 3, 2]`: seven is shaped. -/
theorem shaped_seven : Shaped 7 :=
  ⟨[3], [3, 2], .inl ⟨3, [], by norm_num, by norm_num, rfl⟩, .inl ⟨1, le_rfl, by norm_num, rfl⟩,
    by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega,
    by simp [den]⟩

/-- Assembly with the strong odd step: if every odd power `7 ^ (2 c + 1)`, `c ≥ 1`, is shaped as
soon as all powers `7 ^ m` with `1 ≤ m ≤ c` are, then every power `7 ^ n`, `n ≥ 1`, is shaped
(induction on `n`: an even exponent by `Shaped.sq`, the exponent one by `shaped_seven`). -/
theorem shaped_pow_seven
    (hO : ∀ c, 1 ≤ c → (∀ m, 1 ≤ m → m ≤ c → Shaped (7 ^ m)) → Shaped (7 ^ (2 * c + 1))) :
    ∀ n, 1 ≤ n → Shaped (7 ^ n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hk : 1 ≤ k := by omega
      have e : (7 : ℕ) ^ (2 * k) = (7 ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
      rw [e]
      exact (ih k (by omega) hk).sq
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using shaped_seven
      · exact hO k hk fun m hm hmk => ih m (by omega) hm

/-- Every power of seven is shaped as soon as every odd power `7 ^ (2 c + 1)`, `c ≥ 1`, is. -/
theorem shaped_pow_seven_of_odd (hO : ∀ c, 1 ≤ c → Shaped (7 ^ (2 * c + 1))) :
    ∀ n, 1 ≤ n → Shaped (7 ^ n) :=
  shaped_pow_seven fun c hc _ => hO c hc

/-- The statement from the odd step (O) with the shapes kept, all smaller exponents available. -/
theorem statement_of_shaped_step
    (hO : ∀ c, 1 ≤ c → (∀ m, 1 ≤ m → m ≤ c → Shaped (7 ^ m)) → Shaped (7 ^ (2 * c + 1))) :
    Statement := fun n hn => (shaped_pow_seven hO n hn).isZaremba

/-- The statement from shaped odd powers: (D) reduces the question to the odd exponents. -/
theorem statement_of_odd_shaped (hO : ∀ c, 1 ≤ c → Shaped (7 ^ (2 * c + 1))) : Statement :=
  fun n hn => (shaped_pow_seven_of_odd hO n hn).isZaremba

/-- The odd junction with shapes (sufficiency half of `junction_law`): halves `u = u' ++ [p]` of
`s_u 7 ^ a` and `v = (k₀ :: t₀) ++ [k]` of `s_v 7 ^ a`, letters at most five, `p ≤ 4`, `k ≥ 2`,
`u'` shaped at the start, `k₀` from two to four, with `b_u s_v - s_u b_v = (7 - s_u s_v) 7 ^ a`,
fold with the connector one into the shaped word `u' ++ [p + 1, k - 1] ++ reverse t₀ ++ [k₀]`
of `7 ^ (2 a + 1)`. -/
theorem shaped_odd_junction (u' t₀ : List ℕ) (p k₀ k a su sv : ℕ) (hs : StartA u' ∨ StartB u')
    (hu : Letters (u' ++ [p])) (hp : p ≤ 4) (hv : Letters ((k₀ :: t₀) ++ [k])) (hk : 2 ≤ k)
    (hk₀ : 2 ≤ k₀) (hk₀' : k₀ ≤ 4) (hqu : den (u' ++ [p]) = su * 7 ^ a)
    (hqv : den ((k₀ :: t₀) ++ [k]) = sv * 7 ^ a)
    (hrel : (mat (u' ++ [p])).b * sv - su * (mat ((k₀ :: t₀) ++ [k])).b =
      (7 - su * sv) * 7 ^ a) :
    Shaped (7 ^ (2 * a + 1)) := by
  set W := u' ++ [p + 1, k - 1] ++ (k₀ :: t₀).reverse with hW
  have hden : den W = 7 ^ (2 * a + 1) := by
    have h1 := (mat_den W).1
    rw [hW, fold_one_word u' t₀ p k₀ k (by omega), junctionMat_q, (mat_den (u' ++ [p])).1,
      (mat_den ((k₀ :: t₀) ++ [k])).1, hqu, hqv] at h1
    have : ((den W : ℕ) : ℤ) = ((7 ^ (2 * a + 1) : ℕ) : ℤ) := by
      rw [← h1]
      push_cast
      linear_combination (7 : ℤ) ^ a * hrel
    exact_mod_cast this
  have lu' : Letters u' := (letters_append.1 hu).1
  have lp : p ≤ 5 := ((letters_append.1 hu).2 p (by simp)).2
  have lt₀ : Letters t₀ := fun x hx => hv x (by simp [hx])
  have lW : Letters W := by
    rw [hW]
    refine letters_append.2 ⟨letters_append.2 ⟨lu', ?_⟩, letters_reverse.2 ?_⟩
    · have := (hv k (by simp)).2
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact lt₀ x hx
  have hE : EndA (u' ++ [p + 1, k - 1] ++ t₀.reverse) W := by
    refine ⟨k₀ - 1, by omega, by omega, ?_⟩
    rw [hW, Nat.sub_add_cancel (by omega)]
    simp
  have hS : StartA (u' ++ [p + 1, k - 1] ++ t₀.reverse) ∨
      StartB (u' ++ [p + 1, k - 1] ++ t₀.reverse) := by
    rw [List.append_assoc]
    exact hs.imp (·.append _) (·.append _)
  exact ⟨_, W, hS, .inl hE, lW, hden⟩

/-- `72 / 343 = [0; 4, 1, 3, 4, 4]`: `7 ^ 3` is shaped, as the odd junction of `[4, 1, 2]`
(`2 · 7`) and `[4, 5]` (`3 · 7`); a fixed instance of the hypotheses of `shaped_odd_junction`
and of the subject of `statement_of_odd_shaped` at `c = 1`. -/
theorem shaped_seven_cube : Shaped (7 ^ (2 * 1 + 1)) :=
  shaped_odd_junction [4, 1] [] 2 4 5 1 2 3 (.inl ⟨4, [1], by norm_num, by norm_num, rfl⟩)
    (by intro x hx; simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx; omega)
    (by norm_num)
    (by intro x hx; simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx; omega)
    (by norm_num) (by norm_num) (by norm_num) (by simp [den]) (by simp [den])
    (by simp [mat])

/-- Forty-nine is shaped: the doubling of `2 / 7` (a fixed instance of `Shaped.sq`). -/
theorem shaped_seven_sq : Shaped (7 ^ 2) := shaped_seven.sq

end ZarembaSeven
