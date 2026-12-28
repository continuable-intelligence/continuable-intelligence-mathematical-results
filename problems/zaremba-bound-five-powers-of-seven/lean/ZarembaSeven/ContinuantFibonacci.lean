import ZarembaSeven.MiddleFourTwoWindow

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The size of a word of denominator `7 ^ 4`.

The continuant of a word with positive letters grows at least like the Fibonacci numbers:
`F (n + 1) ≤ q_w` and `F n ≤ a_w` for a word of length `n`. Since `F 18 = 2584 > 7 ^ 4`, a word
of denominator `7 ^ 4` has at most sixteen letters. The denominator is supermultiplicative,
`q_u q_v ≤ q_(u ++ v)`, and a block `4 ^ m 3 4 1` has denominator at least `16`, so a word of
denominator `7 ^ 4` contains at most two disjoint such blocks.

* `fib_le_mat`: `F (n + 1) ≤ q_w` and `F n ≤ a_w`.
* `length_le_sixteen_of_q`: `q_w = 7 ^ 4` gives `|w| ≤ 16`.
* `mat_q_mul_le_append`: `q_u q_v ≤ q_(u ++ v)`.
* `beta_block_q_ge`: the block `4 ^ m 3 4 1` has `16 ≤ q`.
* `three_factor_q_ge`: three factors with `16 ≤ q` give `4096 ≤ q` of the word.
* `no_three_beta_blocks`: no word `u β_m₁ β_m₂ β_m₃ w` has denominator `7 ^ 4`.
-/

/-- The continuant of a word with positive letters is at least a Fibonacci number. -/
theorem fib_le_mat (w : List ℕ) (hw : Pos w) :
    (Nat.fib (w.length + 1) : ℤ) ≤ (mat w).q ∧ (Nat.fib w.length : ℤ) ≤ (mat w).a := by
  induction w with
  | nil => simp [mat]
  | cons k l ih =>
    have hl : Pos l := fun x hx => hw x (by simp [hx])
    have hk : (1 : ℤ) ≤ k := by exact_mod_cast hw k (by simp)
    obtain ⟨h1, h2⟩ := ih hl
    have hf : Nat.fib (l.length + 1 + 1) = Nat.fib l.length + Nat.fib (l.length + 1) :=
      Nat.fib_add_two
    have hf' : (Nat.fib (l.length + 1 + 1) : ℤ) = Nat.fib l.length + Nat.fib (l.length + 1) := by
      rw [hf]; push_cast; ring
    have hq0 : (0 : ℤ) ≤ (mat l).q := le_trans (Int.natCast_nonneg _) h1
    have hkq : (mat l).q ≤ (k : ℤ) * (mat l).q := by nlinarith
    have hm : (mat (k :: l)).q = k * (mat l).q + (mat l).a ∧ (mat (k :: l)).a = (mat l).q :=
      ⟨rfl, rfl⟩
    have hlen : (k :: l).length = l.length + 1 := rfl
    rw [hm.1, hm.2, hlen]
    exact ⟨by linarith, h1⟩

/-- A word with positive letters and denominator `7 ^ 4` has at most sixteen letters. -/
theorem length_le_sixteen_of_q (w : List ℕ) (hw : Pos w) (hq : (mat w).q = 7 ^ 4) :
    w.length ≤ 16 := by
  by_contra h
  have hm : Nat.fib 18 ≤ Nat.fib (w.length + 1) := Nat.fib_mono (by omega)
  have h18 : Nat.fib 18 = 2584 := by decide
  rw [h18] at hm
  have h2 : (2584 : ℤ) ≤ (Nat.fib (w.length + 1) : ℤ) := by exact_mod_cast hm
  have h1 := (fib_le_mat w hw).1
  rw [hq] at h1
  norm_num at h1
  linarith

/-- The denominator is supermultiplicative on words with positive letters. -/
theorem mat_q_mul_le_append (u v : List ℕ) (hu : Pos u) (hv : Pos v) :
    (mat u).q * (mat v).q ≤ (mat (u ++ v)).q := by
  have hb := (b_le_q u hu).1
  have ha := (mat_a_le_q v hv).1
  have hp := mul_nonneg hb ha
  rw [mat_append]
  simp only [mul]
  linarith

/-- The block `4 ^ m 3 4 1` has denominator at least `16`. -/
theorem beta_block_q_ge (m : ℕ) : 16 ≤ (mat (List.replicate m 4 ++ [3, 4, 1])).q := by
  have hr : Pos (List.replicate m 4) := fun x hx => by
    have := List.eq_of_mem_replicate hx
    omega
  have h3 : Pos [3, 4, 1] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    omega
  have hq3 : (mat [3, 4, 1]).q = 16 := by norm_num [mat]
  have hf := (fib_le_mat (List.replicate m 4) hr).1
  have hpos : (1 : ℤ) ≤ (Nat.fib ((List.replicate m 4).length + 1) : ℤ) := by
    have h := Nat.fib_pos.mpr (Nat.succ_pos (List.replicate m 4).length)
    exact_mod_cast h
  have hmul := mat_q_mul_le_append (List.replicate m 4) [3, 4, 1] hr h3
  rw [hq3] at hmul
  linarith

/-- Three factors of denominator at least `16` give a word of denominator at least
`4096`. -/
theorem three_factor_q_ge (u x y z w : List ℕ) (hu : Pos u) (hx : Pos x) (hy : Pos y)
    (hz : Pos z) (hw : Pos w) (h16x : 16 ≤ (mat x).q) (h16y : 16 ≤ (mat y).q)
    (h16z : 16 ≤ (mat z).q) : 4096 ≤ (mat (u ++ x ++ y ++ z ++ w)).q := by
  have pos_app : ∀ a b : List ℕ, Pos a → Pos b → Pos (a ++ b) := fun a b ha hb t ht => by
    rcases List.mem_append.mp ht with h | h
    · exact ha t h
    · exact hb t h
  have hu1 : (1 : ℤ) ≤ (mat u).q := by
    have h := Nat.fib_pos.mpr (Nat.succ_pos u.length)
    have h' : (1 : ℤ) ≤ (Nat.fib (u.length + 1) : ℤ) := by exact_mod_cast h
    linarith [(fib_le_mat u hu).1]
  have hw1 : (1 : ℤ) ≤ (mat w).q := by
    have h := Nat.fib_pos.mpr (Nat.succ_pos w.length)
    have h' : (1 : ℤ) ≤ (Nat.fib (w.length + 1) : ℤ) := by exact_mod_cast h
    linarith [(fib_le_mat w hw).1]
  have p1 := pos_app u x hu hx
  have p2 := pos_app _ _ p1 hy
  have p3 := pos_app _ _ p2 hz
  have e1 := mat_q_mul_le_append u x hu hx
  have e2 := mat_q_mul_le_append (u ++ x) y p1 hy
  have e3 := mat_q_mul_le_append (u ++ x ++ y) z p2 hz
  have e4 := mat_q_mul_le_append (u ++ x ++ y ++ z) w p3 hw
  have s1 : 16 ≤ (mat (u ++ x)).q := by nlinarith
  have s2 : 256 ≤ (mat (u ++ x ++ y)).q := by nlinarith
  have s3 : 4096 ≤ (mat (u ++ x ++ y ++ z)).q := by nlinarith
  nlinarith

/-- No word `u β_m₁ β_m₂ β_m₃ w` with positive letters, `β_m = 4 ^ m 3 4 1`, has denominator
`7 ^ 4`. -/
theorem no_three_beta_blocks (u w : List ℕ) (hu : Pos u) (hw : Pos w) (m₁ m₂ m₃ : ℕ) :
    (mat (u ++ (List.replicate m₁ 4 ++ [3, 4, 1]) ++ (List.replicate m₂ 4 ++ [3, 4, 1]) ++
      (List.replicate m₃ 4 ++ [3, 4, 1]) ++ w)).q ≠ 7 ^ 4 := by
  intro h
  have hb : ∀ m : ℕ, Pos (List.replicate m 4 ++ [3, 4, 1]) := fun m t ht => by
    rcases List.mem_append.mp ht with h' | h'
    · have := List.eq_of_mem_replicate h'
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      omega
  have := three_factor_q_ge u _ _ _ w hu (hb m₁) (hb m₂) (hb m₃) hw (beta_block_q_ge m₁)
    (beta_block_q_ge m₂) (beta_block_q_ge m₃)
  rw [h] at this
  norm_num at this

end ZarembaSeven
