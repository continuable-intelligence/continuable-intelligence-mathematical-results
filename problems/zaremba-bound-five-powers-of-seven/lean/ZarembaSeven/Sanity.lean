import ZarembaSeven.Statement

set_option autoImplicit false

namespace ZarembaSeven

/-! Satisfiability of `Statement`, the reading of each clause of the question as a lemma, the
weaker statement `OddTower` with its relation to `Statement`, fixed members of the family,
the degenerate exponent `0` and negative instances of the predicate. Every instance below is one
fixed object, not evidence for the statement. -/

/-! ### The clauses of the question -/

/-- For a positive exponent, coprimality with `7 ^ n` is the condition `gcd(a, 7) = 1` of the
question. -/
theorem coprime_pow_seven_iff (a n : ℕ) (hn : 1 ≤ n) : a.Coprime (7 ^ n) ↔ Nat.gcd a 7 = 1 :=
  Nat.coprime_pow_right_iff (by omega) a 7

/-- For a positive exponent, a numerator coprime to `7 ^ n` is at least one: the numerator `0`
is excluded, as the question asks (`1 ≤ a`). -/
theorem one_le_of_coprime_pow_seven (a n : ℕ) (hn : 1 ≤ n) (h : a.Coprime (7 ^ n)) : 1 ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.coprime_zero_left] at h
    have h7 : 7 ≤ 7 ^ n :=
      calc 7 = 7 ^ 1 := by norm_num
        _ ≤ 7 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  · exact ha

/-- For every `n ≥ 1`, `IsZaremba 5 (7 ^ n)` is the body of the question with every clause
written out: `1 ≤ a < 7 ^ n`, `gcd(a, 7) = 1`, all partial quotients at most five. -/
theorem isZaremba_pow_seven_iff (n : ℕ) (hn : 1 ≤ n) :
    IsZaremba 5 (7 ^ n) ↔ ∃ a : ℕ, 1 ≤ a ∧ a < 7 ^ n ∧ Nat.gcd a 7 = 1 ∧
      ∀ x ∈ quotients a (7 ^ n), x ≤ 5 := by
  constructor
  · rintro ⟨a, hlt, hco, hq⟩
    exact ⟨a, one_le_of_coprime_pow_seven a n hn hco, hlt,
      (coprime_pow_seven_iff a n hn).1 hco, hq⟩
  · rintro ⟨a, -, hlt, hg, hq⟩
    exact ⟨a, hlt, (coprime_pow_seven_iff a n hn).2 hg, hq⟩

/-- `Statement` is the question of the source with every clause written out. -/
theorem statement_iff_source :
    Statement ↔ ∀ n : ℕ, 1 ≤ n → ∃ a : ℕ, 1 ≤ a ∧ a < 7 ^ n ∧ Nat.gcd a 7 = 1 ∧
      ∀ x ∈ quotients a (7 ^ n), x ≤ 5 := by
  unfold Statement
  exact forall_congr' fun n => forall_congr' fun hn => isZaremba_pow_seven_iff n hn

/-- The telescope of `Statement`: the exponent `n = 1` meets the hypothesis
`1 ≤ n`. -/
theorem witness_main : ∃ n : ℕ, ∃ _ : 1 ≤ n, True := ⟨1, le_refl 1, trivial⟩

/-! ### Infinitely many odd exponents -/

/-- A weaker statement: for every
`N` there is an odd exponent `c > N` with `IsZaremba 5 (7 ^ c)`. It asks for infinitely many odd
exponents only, not for every `n ≥ 1`. -/
def OddTower : Prop := ∀ N : ℕ, ∃ c : ℕ, Odd c ∧ N < c ∧ IsZaremba 5 (7 ^ c)

/-- The question implies the weaker statement (take `c = 2 N + 1`). -/
theorem oddTower_of_statement (h : Statement) : OddTower := fun N =>
  ⟨2 * N + 1, odd_two_mul_add_one N, by omega, h _ (by omega)⟩

/-- The weaker statement says exactly that the set of odd exponents `c` with `7 ^ c` five-Zaremba is
infinite. -/
theorem oddTower_iff_infinite :
    OddTower ↔ {c : ℕ | Odd c ∧ IsZaremba 5 (7 ^ c)}.Infinite := by
  constructor
  · intro h
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨c, hc, hN, hz⟩ := h N
    exact ⟨c, ⟨hc, hz⟩, hN⟩
  · intro h N
    obtain ⟨c, ⟨hc, hz⟩, hN⟩ := h.exists_gt N
    exact ⟨c, hc, hN, hz⟩

/-! ### Fixed members of the family -/

/-- `2 / 7 = [0; 3, 2]` (a fixed fraction). -/
theorem quotients_two_seven : quotients 2 7 = [3, 2] := by
  simp [quotients]

/-- `18 / 49 = [0; 2, 1, 2, 1, 1, 2]` (a fixed fraction). -/
theorem quotients_eighteen : quotients 18 49 = [2, 1, 2, 1, 1, 2] := by
  simp [quotients]

/-- `72 / 343 = [0; 4, 1, 3, 4, 4]` (a fixed fraction). -/
theorem quotients_seventy_two : quotients 72 343 = [4, 1, 3, 4, 4] := by
  simp [quotients]

/-- The exponent `1`: `2 / 7` (a fixed object). -/
theorem isZaremba_seven_one : IsZaremba 5 (7 ^ 1) := by
  refine ⟨2, by norm_num, by norm_num, fun x hx => ?_⟩
  rw [pow_one, quotients_two_seven] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

/-- The exponent `2`: `18 / 49` (a fixed object). -/
theorem isZaremba_seven_two : IsZaremba 5 (7 ^ 2) := by
  refine ⟨18, by norm_num, by norm_num, fun x hx => ?_⟩
  rw [show (7 : ℕ) ^ 2 = 49 by norm_num, quotients_eighteen] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

/-- The exponent `3`: `72 / 343` (a fixed object). -/
theorem isZaremba_seven_three : IsZaremba 5 (7 ^ 3) := by
  refine ⟨72, by norm_num, by norm_num, fun x hx => ?_⟩
  rw [show (7 : ℕ) ^ 3 = 343 by norm_num, quotients_seventy_two] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

/-- The body of the question at `n = 1` in the words of the source: `a = 2`, `1 ≤ 2 < 7`,
`gcd(2, 7) = 1`, `2 / 7 = [0; 3, 2]` (a fixed object). -/
theorem source_body_one : ∃ a : ℕ, 1 ≤ a ∧ a < 7 ^ 1 ∧ Nat.gcd a 7 = 1 ∧
    ∀ x ∈ quotients a (7 ^ 1), x ≤ 5 :=
  (isZaremba_pow_seven_iff 1 le_rfl).1 isZaremba_seven_one

/-- The body of the question at `n = 2` (a fixed object). -/
theorem source_body_two : ∃ a : ℕ, 1 ≤ a ∧ a < 7 ^ 2 ∧ Nat.gcd a 7 = 1 ∧
    ∀ x ∈ quotients a (7 ^ 2), x ≤ 5 :=
  (isZaremba_pow_seven_iff 2 (by norm_num)).1 isZaremba_seven_two

/-- The body of the question at `n = 3` (a fixed object). -/
theorem source_body_three : ∃ a : ℕ, 1 ≤ a ∧ a < 7 ^ 3 ∧ Nat.gcd a 7 = 1 ∧
    ∀ x ∈ quotients a (7 ^ 3), x ≤ 5 :=
  (isZaremba_pow_seven_iff 3 (by norm_num)).1 isZaremba_seven_three

/-! ### Degenerate objects and negative instances -/

/-- The exponent `0` lies outside the question: at `7 ^ 0 = 1` no numerator `a` with
`1 ≤ a < 1` exists, while `IsZaremba` admits `a = 0` there (`isZaremba_zero_one`). So the
hypothesis `1 ≤ n` of `Statement` is the range of the question, and `isZaremba_pow_seven_iff`
needs it. -/
theorem not_source_body_zero : ¬ ∃ a : ℕ, 1 ≤ a ∧ a < 7 ^ 0 ∧ Nat.gcd a 7 = 1 ∧
    ∀ x ∈ quotients a (7 ^ 0), x ≤ 5 := by
  rintro ⟨a, h1, hlt, -, -⟩
  rw [pow_zero] at hlt
  omega

/-- `1 / 7 = [0; 7]` (a fixed fraction). -/
theorem quotients_one_seven : quotients 1 7 = [7] := by
  simp [quotients]

/-- Not every admissible numerator works: `a = 1` at `n = 1` meets `1 ≤ a < 7` and
`gcd(a, 7) = 1`, but its partial quotient `7` exceeds five (a fixed object). -/
theorem not_bounded_one_seven : ¬ ∀ x ∈ quotients 1 (7 ^ 1), x ≤ 5 := by
  intro h
  have := h 7 (by rw [pow_one, quotients_one_seven]; simp)
  omega

/-- Degenerate denominator: for `q = 1` the predicate holds with `a = 0` and no partial quotient
at all; the hypothesis `1 ≤ n` of `Statement` keeps the question away from it. -/
theorem isZaremba_zero_one : IsZaremba 0 1 := ⟨0, by norm_num, by norm_num, by simp [quotients]⟩

/-- The predicate is not vacuous at the constant four: the denominator `6` has no reduced fraction
with partial quotients at most four (`1 / 6 = [0; 6]`, `5 / 6 = [0; 1, 5]`). A fixed object. -/
theorem not_isZaremba_four_six : ¬ IsZaremba 4 6 := by
  rintro ⟨a, h, hc, hx⟩
  interval_cases a
  · simp at hc
  · have := hx 6 (by simp [quotients])
    omega
  · norm_num at hc
  · norm_num at hc
  · norm_num at hc
  · have := hx 5 (by simp [quotients])
    omega

end ZarembaSeven
