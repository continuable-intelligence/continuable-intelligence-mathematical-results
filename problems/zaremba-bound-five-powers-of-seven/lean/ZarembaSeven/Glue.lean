import ZarembaSeven.Words

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The denominator of a glued word `w ++ m ++ reverse w₂` and the middle-word wall at the prime
seven: two words whose denominators are pure powers of seven cannot be glued through a middle
word with letters at most five into a word whose denominator is seven times the product. The wall
is a barrier for one construction, credited to the repository Svyable/zaremba-fold (README at commit
907cc4821c05, written there for the prime eleven); it is not a result about the statement. -/

/-- The letters of a word are positive. -/
def Pos (w : List ℕ) : Prop := ∀ x ∈ w, 1 ≤ x

theorem det_mat (w : List ℕ) : det (mat w) = (-1) ^ w.length := by
  induction w with
  | nil => simp [mat, det]
  | cons k l ih =>
    simp only [mat, det, List.length_cons, pow_succ] at ih ⊢
    linear_combination (-1 : ℤ) * ih

/-- The entries of the continuant matrix of a nonempty word with positive letters. -/
theorem mat_bounds (w : List ℕ) (hw : w ≠ []) (hp : Pos w) :
    1 ≤ (mat w).b ∧ (mat w).b ≤ (mat w).q ∧ 0 ≤ (mat w).s ∧ (mat w).s ≤ (mat w).a ∧
      (mat w).a ≤ (mat w).q := by
  induction w with
  | nil => exact absurd rfl hw
  | cons k l ih =>
    have hk : (1 : ℤ) ≤ k := by exact_mod_cast hp k List.mem_cons_self
    rcases l with _ | ⟨k', l'⟩
    · simp only [mat]
      refine ⟨by norm_num, by linarith, by norm_num, by norm_num, by linarith⟩
    · obtain ⟨h1, h2, h3, h4, h5⟩ :=
        ih (List.cons_ne_nil _ _) fun x hx => hp x (List.mem_cons_of_mem _ hx)
      set M := mat (k' :: l')
      have e : mat (k :: k' :: l') = ⟨k * M.q + M.a, k * M.b + M.s, M.q, M.b⟩ := rfl
      rw [e]
      refine ⟨by nlinarith, by nlinarith, by linarith, by linarith, by nlinarith⟩

/-- The upper right entry is smaller than the denominator once the denominator is at least
two: equality would make the denominator divide the determinant `± 1`. -/
theorem mat_b_lt (w : List ℕ) (hw : w ≠ []) (hp : Pos w) (hq : 2 ≤ (mat w).q) :
    (mat w).b < (mat w).q := by
  obtain ⟨-, h2, -, -, -⟩ := mat_bounds w hw hp
  rcases h2.lt_or_eq with h | h
  · exact h
  · exfalso
    have hd := det_mat w
    simp only [det] at hd
    rw [h] at hd
    rcases neg_one_pow_eq_or ℤ w.length with h1 | h1 <;> rw [h1] at hd <;>
      rcases lt_trichotomy ((mat w).s - (mat w).a) 0 with h3 | h3 | h3 <;> nlinarith

/-- A prime power denominator is coprime to the upper right entry, by the determinant. -/
theorem seven_not_dvd_b (w : List ℕ) (hq : (7 : ℤ) ∣ (mat w).q) : ¬ (7 : ℤ) ∣ (mat w).b := by
  intro hb
  have hd := det_mat w
  simp only [det] at hd
  have h7 : (7 : ℤ) ∣ (-1) ^ w.length := by
    rw [← hd]
    exact dvd_sub (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_right hb _)
  rcases neg_one_pow_eq_or ℤ w.length with h1 | h1 <;> rw [h1] at h7 <;> norm_num at h7

/-- The glueing identity: the denominator of `w ++ m ++ reverse w₂` through the continuant
matrix `[[u, v], [v', w']]` of the middle word and the denominators `q, r` of `w` and of `w`
without its last letter (likewise `q₂, r₂`) is `u q q₂ + v q r₂ + v' r q₂ + w' r r₂`. -/
theorem den_glue (w m w₂ : List ℕ) :
    ((den (w ++ m ++ w₂.reverse) : ℕ) : ℤ) =
      (mat m).q * (mat w).q * (mat w₂).q + (mat m).b * (mat w).q * (mat w₂).b +
        (mat m).a * (mat w).b * (mat w₂).q + (mat m).s * (mat w).b * (mat w₂).b := by
  rw [← (mat_den _).1, mat_append, mat_append, mat_reverse]
  simp only [mul, tr]
  ring

/-- The middle-word wall at seven (credit: Svyable/zaremba-fold, README at 907cc4821c05):
if the denominators of `w` and `w₂` are `7 ^ c` and `7 ^ c₂` with `c, c₂ ≥ 1`, all letters are
positive and the glued word `w ++ m ++ reverse w₂` has the denominator `7 ^ (c + c₂ + 1)`, then
the middle word is the single letter six. -/
theorem middle_word_wall (w m w₂ : List ℕ) (c c₂ : ℕ) (hc : 1 ≤ c) (hc₂ : 1 ≤ c₂)
    (hw : Pos w) (hm : Pos m) (hw₂ : Pos w₂) (hm0 : m ≠ [])
    (hq : den w = 7 ^ c) (hq₂ : den w₂ = 7 ^ c₂)
    (hD : den (w ++ m ++ w₂.reverse) = 7 ^ (c + c₂ + 1)) : m = [6] := by
  have hD' := den_glue w m w₂
  rw [hD] at hD'
  have eq := (mat_den w).1
  have eq₂ := (mat_den w₂).1
  rw [hq] at eq
  rw [hq₂] at eq₂
  have ne : w ≠ [] := by
    rintro rfl
    simp only [den] at hq
    have : 7 ≤ 7 ^ c := by
      calc 7 = 7 ^ 1 := by norm_num
        _ ≤ 7 ^ c := Nat.pow_le_pow_right (by norm_num) hc
    omega
  have ne₂ : w₂ ≠ [] := by
    rintro rfl
    simp only [den] at hq₂
    have : 7 ≤ 7 ^ c₂ := by
      calc 7 = 7 ^ 1 := by norm_num
        _ ≤ 7 ^ c₂ := Nat.pow_le_pow_right (by norm_num) hc₂
    omega
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', c₂ = d' + 1 := ⟨c₂ - 1, by omega⟩
  have hp1' : (0 : ℤ) < 7 ^ c' := by positivity
  have hp2' : (0 : ℤ) < 7 ^ d' := by positivity
  have hq7 : (mat w).q = 7 * 7 ^ c' := by rw [eq]; push_cast; ring
  have hq₂7 : (mat w₂).q = 7 * 7 ^ d' := by rw [eq₂]; push_cast; ring
  clear eq eq₂
  have hr : (mat w).b < (mat w).q := mat_b_lt w ne hw (by rw [hq7]; linarith [hp1'])
  have hr₂ : (mat w₂).b < (mat w₂).q := mat_b_lt w₂ ne₂ hw₂ (by rw [hq₂7]; linarith [hp2'])
  set q := (mat w).q
  set q₂ := (mat w₂).q
  set r := (mat w).b
  set r₂ := (mat w₂).b
  have hp1 : (0 : ℤ) < 7 ^ c' := by positivity
  have hp2 : (0 : ℤ) < 7 ^ d' := by positivity
  have hD7 : ((7 ^ (c' + 1 + (d' + 1) + 1) : ℕ) : ℤ) = 7 * q * q₂ := by
    rw [hq7, hq₂7]; push_cast; ring
  rw [hD7] at hD'
  obtain ⟨hr1, -, -, -, -⟩ := mat_bounds w ne hw
  obtain ⟨hr₂1, -, -, -, -⟩ := mat_bounds w₂ ne₂ hw₂
  have hqq : 0 < q * q₂ := by rw [hq7, hq₂7]; positivity
  rcases m with _ | ⟨k, _ | ⟨k', l⟩⟩
  · exact absurd rfl hm0
  · -- one letter: `k q q₂ + q r₂ + r q₂ = 7 q q₂`, so `k = 6`
    have e : mat [k] = ⟨k, 1, 1, 0⟩ := by simp [mat]
    rw [e] at hD'
    simp only at hD'
    have hlo : (k : ℤ) * (q * q₂) < 7 * (q * q₂) := by nlinarith
    have hhi : 7 * (q * q₂) < ((k : ℤ) + 2) * (q * q₂) := by nlinarith
    have k1 : (k : ℤ) < 7 := lt_of_mul_lt_mul_right hlo hqq.le
    have k2 : (7 : ℤ) < k + 2 := lt_of_mul_lt_mul_right hhi hqq.le
    have : k = 6 := by omega
    rw [this]
  · -- at least two letters: `7 ∣ w' r r₂` forces `7 ∣ w'`, while `1 ≤ w' ≤ u < 7`
    exfalso
    have hm' : Pos (k' :: l) := fun x hx => hm x (List.mem_cons_of_mem _ hx)
    obtain ⟨g1, g2, g3, g4, g5⟩ := mat_bounds (k' :: l) (List.cons_ne_nil _ _) hm'
    have hk : (1 : ℤ) ≤ k := by exact_mod_cast hm k List.mem_cons_self
    set M := mat (k' :: l)
    have e : mat (k :: k' :: l) = ⟨k * M.q + M.a, k * M.b + M.s, M.q, M.b⟩ := rfl
    rw [e] at hD'
    simp only at hD'
    -- the entries: `u = k M.q + M.a`, `v = k M.b + M.s ≥ 1`, `v' = M.q ≥ 1`, `w' = M.b ≥ 1`
    have hr0 : (0 : ℤ) ≤ r := by linarith
    have hq0 : (0 : ℤ) ≤ q := by linarith
    have hq₂0 : (0 : ℤ) ≤ q₂ := by linarith
    have p1 : 0 ≤ (k * M.b + M.s) * q * r₂ :=
      mul_nonneg (mul_nonneg (by nlinarith) hq0) (by linarith)
    have p2 : 0 ≤ M.q * r * q₂ := mul_nonneg (mul_nonneg (by linarith) hr0) hq₂0
    have p3 : 0 < M.b * r * r₂ := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have hu : (k * M.q + M.a) * (q * q₂) < 7 * (q * q₂) := by linarith
    have hu' : k * M.q + M.a < 7 := lt_of_mul_lt_mul_right hu hqq.le
    have hkq : M.q ≤ (k : ℤ) * M.q := le_mul_of_one_le_left (by linarith) hk
    have hw6 : M.b ≤ 6 := by linarith
    have h7 : (7 : ℤ) ∣ M.b * r * r₂ := by
      have : M.b * r * r₂ = 7 * (q * q₂) - (k * M.q + M.a) * q * q₂ - (k * M.b + M.s) * q * r₂ -
          M.q * r * q₂ := by linarith
      rw [this, hq7, hq₂7]
      exact ⟨7 * 7 * 7 ^ c' * 7 ^ d' - (k * M.q + M.a) * 7 ^ c' * (7 * 7 ^ d') -
        (k * M.b + M.s) * 7 ^ c' * r₂ - M.q * r * 7 ^ d', by ring⟩
    have hp : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
    have n1 : ¬ (7 : ℤ) ∣ r := seven_not_dvd_b w ⟨7 ^ c', hq7⟩
    have n2 : ¬ (7 : ℤ) ∣ r₂ := seven_not_dvd_b w₂ ⟨7 ^ d', hq₂7⟩
    rcases hp.dvd_or_dvd h7 with h | h
    · rcases hp.dvd_or_dvd h with h' | h'
      · obtain ⟨j, hj⟩ := h'
        omega
      · exact n1 h'
    · exact n2 h

/-- The middle-word wall in the form of the bound: no middle word with letters between one and five glues two pure
powers of seven `7 ^ c`, `7 ^ c₂` into `7 ^ (c + c₂ + 1)`. -/
theorem middle_word_wall_letters (w m w₂ : List ℕ) (c c₂ : ℕ) (hc : 1 ≤ c) (hc₂ : 1 ≤ c₂)
    (hw : Pos w) (hm : Letters m) (hw₂ : Pos w₂) (hm0 : m ≠ [])
    (hq : den w = 7 ^ c) (hq₂ : den w₂ = 7 ^ c₂) :
    den (w ++ m ++ w₂.reverse) ≠ 7 ^ (c + c₂ + 1) := by
  intro hD
  have := middle_word_wall w m w₂ c c₂ hc hc₂ hw (fun x hx => (hm x hx).1) hw₂ hm0 hq hq₂ hD
  subst this
  have := (hm 6 List.mem_cons_self).2
  omega

end ZarembaSeven
