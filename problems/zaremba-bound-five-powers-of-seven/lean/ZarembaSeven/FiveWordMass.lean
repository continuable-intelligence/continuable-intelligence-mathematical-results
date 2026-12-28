import ZarembaSeven.Words

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The mass of the words with letters from one to five, and the count of those of bounded
denominator.

`fiveWords n` lists the words of length `n` with letters from one to five, each once
(`mem_fiveWords`, `nodup_fiveWords`, `length_fiveWords`). Appending a letter `k` acts on the
row of a word by `(q, b) ↦ (k q + b, q)` (`mat_append_letter`), so the mass
`wordMass n x = ∑ 1 / (q + x b) ^ 2` over `fiveWords n` obeys the transfer recursion: the mass
of length `n + 1` at `x` is the sum over `k = 1, ..., 5` of `(k + x) ^ (-2)` times the mass of
length `n` at `1 / (k + x)` (`wordMass_succ`). The function `1 / (1 + x)` is a subeigenfunction
of this transfer operator with the eigenvalue `5 / 6`: its image is `1 / (1 + x) - 1 / (6 + x)`
by telescoping (`transfer_five`), and `1 / (6 + x) ≥ 1 / (6 (1 + x))` for `x ≥ 0`. Hence
`wordMass n x ≤ 2 (5 / 6) ^ n / (1 + x)` on `[0, 1]` (`wordMass_le`), at most
`2 Q ^ 2 (5 / 6) ^ n` words of length `n` have denominator at most `Q` (`count_den_le`), and for
every `m` at most `5 ^ m / 4 + 12 Q ^ 2 (5 / 6) ^ m` words of length below `N` do
(`count_cut_le`); with `6 ^ m` near `2 Q ^ 2` the count is of order `Q ^ (2 log 5 / log 6)`, an
exponent below two.

Decide sites: none. -/

/-- The words of length `n` with letters from one to five, letters appended on the right. -/
def fiveWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (fiveWords n).flatMap fun w => [w ++ [1], w ++ [2], w ++ [3], w ++ [4], w ++ [5]]

theorem length_fiveWords : ∀ n, (fiveWords n).length = 5 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [fiveWords, List.length_flatMap]
    simp only [List.length_cons, List.length_nil]
    rw [List.map_const', List.sum_replicate, length_fiveWords n, pow_succ, smul_eq_mul]

theorem mem_fiveWords : ∀ (n : ℕ) (w : List ℕ), w ∈ fiveWords n ↔ w.length = n ∧ Letters w
  | 0, w => by
    simp only [fiveWords, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨rfl, fun t ht => absurd ht List.not_mem_nil⟩
    · exact fun h => h.1
  | n + 1, w => by
    rw [fiveWords, List.mem_flatMap]
    constructor
    · rintro ⟨v, hv, hw⟩
      obtain ⟨hvl, hvL⟩ := (mem_fiveWords n v).mp hv
      have hk : ∃ k, 1 ≤ k ∧ k ≤ 5 ∧ w = v ++ [k] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with h | h | h | h | h <;> exact ⟨_, by norm_num, by norm_num, h⟩
      obtain ⟨k, hk1, hk5, rfl⟩ := hk
      refine ⟨by simp [hvl], fun t ht => ?_⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact hvL t ht
      · rw [List.mem_singleton.mp ht]
        exact ⟨hk1, hk5⟩
    · rintro ⟨hl, hL⟩
      have hw0 : w ≠ [] := by
        rintro rfl
        simp at hl
      refine ⟨w.dropLast, (mem_fiveWords n _).mpr ⟨by simp [hl], fun t ht =>
        hL t (List.mem_of_mem_dropLast ht)⟩, ?_⟩
      have hk := hL (w.getLast hw0) (List.getLast_mem hw0)
      have e := (List.dropLast_append_getLast hw0).symm
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      obtain ⟨hk1, hk5⟩ := hk
      interval_cases h : w.getLast hw0
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr e)))

theorem nodup_fiveWords : ∀ n, (fiveWords n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
    rw [fiveWords]
    refine List.nodup_flatMap.2 ⟨fun w _ => ?_, ?_⟩
    · simp
    · refine (nodup_fiveWords n).imp fun {u v} huv => ?_
      intro z hu hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      apply huv
      rcases hu with rfl | rfl | rfl | rfl | rfl <;>
        rcases hv with h | h | h | h | h <;>
          exact (List.append_inj' h rfl).1

/-- Appending a letter `k` to a word acts on its row by `(q, b) ↦ (k q + b, q)`. -/
theorem mat_append_letter (w : List ℕ) (k : ℕ) :
    (mat (w ++ [k])).q = k * (mat w).q + (mat w).b ∧ (mat (w ++ [k])).b = (mat w).q := by
  rw [mat_append]
  constructor
  · simp only [mat, mul]
    ring
  · simp only [mat, mul]
    ring

/-- The mass of the words of length `n` at the point `x`. -/
def wordMass (n : ℕ) (x : ℚ) : ℚ :=
  ((fiveWords n).map fun w => 1 / (((mat w).q : ℚ) + x * (mat w).b) ^ 2).sum

theorem sum_flatMap_five (L : List (List ℕ)) (g : List ℕ → ℚ) :
    ((L.flatMap fun w => [w ++ [1], w ++ [2], w ++ [3], w ++ [4], w ++ [5]]).map g).sum =
      (L.map fun w => g (w ++ [1])).sum + (L.map fun w => g (w ++ [2])).sum +
        (L.map fun w => g (w ++ [3])).sum + (L.map fun w => g (w ++ [4])).sum +
          (L.map fun w => g (w ++ [5])).sum := by
  induction L with
  | nil => simp
  | cons w L ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

/-- One letter `k` of the transfer: the term of `w ++ [k]` at `x` is `(k + x) ^ (-2)` times the
term of `w` at `1 / (k + x)`. -/
theorem term_letter (w : List ℕ) (k : ℕ) (x : ℚ) (hk : 0 < (k : ℚ) + x) :
    1 / (((mat (w ++ [k])).q : ℚ) + x * (mat (w ++ [k])).b) ^ 2 =
      1 / ((k : ℚ) + x) ^ 2 * (1 / (((mat w).q : ℚ) + 1 / ((k : ℚ) + x) * (mat w).b) ^ 2) := by
  obtain ⟨hq, hb⟩ := mat_append_letter w k
  rw [hq, hb]
  push_cast
  have e : (k : ℚ) * (mat w).q + (mat w).b + x * (mat w).q =
      ((k : ℚ) + x) * (((mat w).q : ℚ) + 1 / ((k : ℚ) + x) * (mat w).b) := by
    field_simp
    ring
  rw [e, mul_pow, one_div_mul_one_div]

/-- The transfer recursion of the mass. -/
theorem wordMass_succ (n : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    wordMass (n + 1) x =
      1 / (1 + x) ^ 2 * wordMass n (1 / (1 + x)) + 1 / (2 + x) ^ 2 * wordMass n (1 / (2 + x)) +
        1 / (3 + x) ^ 2 * wordMass n (1 / (3 + x)) +
          1 / (4 + x) ^ 2 * wordMass n (1 / (4 + x)) +
            1 / (5 + x) ^ 2 * wordMass n (1 / (5 + x)) := by
  unfold wordMass
  rw [fiveWords, sum_flatMap_five]
  have h : ∀ k : ℕ, 0 < (k : ℚ) + x → ∀ c : ℚ, c = k →
      ((fiveWords n).map fun w =>
          1 / (((mat (w ++ [k])).q : ℚ) + x * (mat (w ++ [k])).b) ^ 2).sum =
        1 / (c + x) ^ 2 * ((fiveWords n).map fun w =>
          1 / (((mat w).q : ℚ) + 1 / (c + x) * (mat w).b) ^ 2).sum := by
    intro k hk c hc
    subst hc
    rw [← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun w _ => term_letter w k x hk
  rw [h 1 (by positivity) 1 (by norm_num), h 2 (by positivity) 2 (by norm_num),
    h 3 (by positivity) 3 (by norm_num), h 4 (by positivity) 4 (by norm_num),
    h 5 (by positivity) 5 (by norm_num)]

/-- The function `1 / (1 + x)` under the transfer operator of the letters one to five, times a
constant `c ≥ 0`: at most `(5 / 6) c / (1 + x)` for `x ≥ 0`. -/
theorem transfer_five (x c : ℚ) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    1 / (1 + x) ^ 2 * (c / (1 + 1 / (1 + x))) + 1 / (2 + x) ^ 2 * (c / (1 + 1 / (2 + x))) +
        1 / (3 + x) ^ 2 * (c / (1 + 1 / (3 + x))) + 1 / (4 + x) ^ 2 * (c / (1 + 1 / (4 + x))) +
          1 / (5 + x) ^ 2 * (c / (1 + 1 / (5 + x))) ≤ 5 / 6 * c / (1 + x) := by
  have key : 1 / (1 + x) ^ 2 * (c / (1 + 1 / (1 + x))) +
      1 / (2 + x) ^ 2 * (c / (1 + 1 / (2 + x))) + 1 / (3 + x) ^ 2 * (c / (1 + 1 / (3 + x))) +
        1 / (4 + x) ^ 2 * (c / (1 + 1 / (4 + x))) + 1 / (5 + x) ^ 2 * (c / (1 + 1 / (5 + x))) =
      5 * c / ((1 + x) * (6 + x)) := by
    have h1 : (1 + x) ≠ 0 := by positivity
    have h2 : (2 + x) ≠ 0 := by positivity
    have h3 : (3 + x) ≠ 0 := by positivity
    have h4 : (4 + x) ≠ 0 := by positivity
    have h5 : (5 + x) ≠ 0 := by positivity
    have h6 : (6 + x) ≠ 0 := by positivity
    have e1 : 1 + 1 / (1 + x) = (2 + x) / (1 + x) := by field_simp; ring
    have e2 : 1 + 1 / (2 + x) = (3 + x) / (2 + x) := by field_simp; ring
    have e3 : 1 + 1 / (3 + x) = (4 + x) / (3 + x) := by field_simp; ring
    have e4 : 1 + 1 / (4 + x) = (5 + x) / (4 + x) := by field_simp; ring
    have e5 : 1 + 1 / (5 + x) = (6 + x) / (5 + x) := by field_simp; ring
    rw [e1, e2, e3, e4, e5]
    field_simp
    ring
  rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hc hx]

/-- The transfer law: `wordMass n x ≤ 2 (5 / 6) ^ n / (1 + x)` for `0 ≤ x ≤ 1`. -/
theorem wordMass_le : ∀ (n : ℕ) (x : ℚ), 0 ≤ x → x ≤ 1 →
    wordMass n x ≤ 2 * (5 / 6) ^ n / (1 + x)
  | 0, x, hx0, hx1 => by
    simp only [wordMass, fiveWords, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      mat, pow_zero]
    rw [le_div_iff₀ (by positivity)]
    norm_num
    linarith
  | n + 1, x, hx0, hx1 => by
    rw [wordMass_succ n x hx0]
    have hy : ∀ k : ℚ, 1 ≤ k → 0 ≤ 1 / (k + x) ∧ 1 / (k + x) ≤ 1 := by
      intro k hk
      refine ⟨by positivity, ?_⟩
      rw [div_le_one (by positivity)]
      linarith
    have hc : (0 : ℚ) ≤ 2 * (5 / 6) ^ n := by positivity
    have b : ∀ k : ℚ, 1 ≤ k → 1 / (k + x) ^ 2 * wordMass n (1 / (k + x)) ≤
        1 / (k + x) ^ 2 * (2 * (5 / 6) ^ n / (1 + 1 / (k + x))) := by
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (wordMass_le n _ (hy k hk).1 (hy k hk).2) (by positivity)
    have t := transfer_five x (2 * (5 / 6) ^ n) hx0 hc
    have e : (5 / 6 : ℚ) * (2 * (5 / 6) ^ n) / (1 + x) = 2 * (5 / 6) ^ (n + 1) / (1 + x) := by
      ring
    rw [← e]
    linarith [b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num), b 4 (by norm_num),
      b 5 (by norm_num)]

theorem den_pos_of_letters : ∀ w : List ℕ, (∀ t ∈ w, 1 ≤ t) → 0 < den w
  | [], _ => by simp [den]
  | k :: l, h => by
    rw [den_cons]
    have hk := h k List.mem_cons_self
    have hl := den_pos_of_letters l fun t ht => h t (List.mem_cons_of_mem _ ht)
    nlinarith

theorem count_le_mass (Q : ℕ) : ∀ L : List (List ℕ), (∀ w ∈ L, 0 < den w) →
    ((L.filter fun w => den w ≤ Q).length : ℚ) ≤
      (Q : ℚ) ^ 2 * (L.map fun w => 1 / ((den w : ℚ)) ^ 2).sum
  | [], _ => by simp
  | w :: L, h => by
    have ih := count_le_mass Q L fun v hv => h v (List.mem_cons_of_mem _ hv)
    have hw : (0 : ℚ) < den w := by exact_mod_cast h w List.mem_cons_self
    have ht : (0 : ℚ) ≤ (Q : ℚ) ^ 2 * (1 / (den w : ℚ) ^ 2) := by positivity
    rw [List.filter_cons, List.map_cons, List.sum_cons, mul_add]
    by_cases hq : den w ≤ Q
    · have hq' : (den w : ℚ) ≤ Q := by exact_mod_cast hq
      have h1 : (1 : ℚ) ≤ (Q : ℚ) ^ 2 * (1 / (den w : ℚ) ^ 2) := by
        rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
        exact pow_le_pow_left₀ hw.le hq' 2
      simp only [hq, decide_true, if_true, List.length_cons]
      push_cast
      linarith
    · simp only [hq, decide_false]
      simp only [Bool.false_eq_true, if_false]
      linarith

/-- At most `2 Q ^ 2 (5 / 6) ^ n` words of length `n` with letters from one to five have
denominator at most `Q`. -/
theorem count_den_le (n Q : ℕ) :
    (((fiveWords n).filter fun w => den w ≤ Q).length : ℚ) ≤ 2 * (Q : ℚ) ^ 2 * (5 / 6) ^ n := by
  have hpos : ∀ w ∈ fiveWords n, 0 < den w := fun w hw =>
    den_pos_of_letters w fun t ht => (((mem_fiveWords n w).mp hw).2 t ht).1
  have h0 := wordMass_le n 0 le_rfl zero_le_one
  have e : wordMass n 0 = ((fiveWords n).map fun w => 1 / ((den w : ℚ)) ^ 2).sum := by
    unfold wordMass
    congr 1
    refine List.map_congr_left fun w _ => ?_
    rw [zero_mul, add_zero, (mat_den w).1]
    push_cast
    rfl
  rw [e] at h0
  have hc := count_le_mass Q (fiveWords n) hpos
  have hQ : (0 : ℚ) ≤ (Q : ℚ) ^ 2 := by positivity
  calc _ ≤ _ := hc
    _ ≤ (Q : ℚ) ^ 2 * (2 * (5 / 6) ^ n / (1 + 0)) := mul_le_mul_of_nonneg_left h0 hQ
    _ = _ := by ring

/-- For every `m`, at most `5 ^ m / 4 + 12 Q ^ 2 (5 / 6) ^ m` words of length below `N` with
letters from one to five have denominator at most `Q`. -/
theorem count_cut_le (Q m N : ℕ) :
    ((∑ n ∈ Finset.range N, ((fiveWords n).filter fun w => den w ≤ Q).length : ℕ) : ℚ) ≤
      5 ^ m / 4 + 12 * (Q : ℚ) ^ 2 * (5 / 6) ^ m := by
  push_cast
  have hpt : ∀ n ∈ Finset.range N, (((fiveWords n).filter fun w => den w ≤ Q).length : ℚ) ≤
      if n < m then (5 : ℚ) ^ n else 2 * (Q : ℚ) ^ 2 * (5 / 6) ^ n := by
    intro n _
    split_ifs
    · have h := List.length_filter_le (fun w => decide (den w ≤ Q)) (fiveWords n)
      rw [length_fiveWords] at h
      exact_mod_cast h
    · exact count_den_le n Q
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_ite]
  have hA : ∑ n ∈ (Finset.range N).filter (fun n => n < m), (5 : ℚ) ^ n ≤ 5 ^ m / 4 := by
    have hs : (Finset.range N).filter (fun n => n < m) ⊆ Finset.range m := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact hn.2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity).trans ?_
    have hg := geom_sum_mul (5 : ℚ) m
    have hp : (0 : ℚ) ≤ 5 ^ m := by positivity
    linarith
  have hB : ∑ n ∈ (Finset.range N).filter (fun n => ¬ n < m), 2 * (Q : ℚ) ^ 2 * (5 / 6) ^ n ≤
      12 * (Q : ℚ) ^ 2 * (5 / 6) ^ m := by
    have hs : (Finset.range N).filter (fun n => ¬ n < m) ⊆ Finset.Ico m N := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hn ⊢
      omega
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity).trans ?_
    rw [← Finset.mul_sum]
    have hg := geom_sum_Ico_le_of_lt_one (m := m) (n := N) (show (0 : ℚ) ≤ 5 / 6 by norm_num)
      (show (5 / 6 : ℚ) < 1 by norm_num)
    have hQ : (0 : ℚ) ≤ 2 * (Q : ℚ) ^ 2 := by positivity
    calc 2 * (Q : ℚ) ^ 2 * ∑ i ∈ Finset.Ico m N, (5 / 6 : ℚ) ^ i
        ≤ 2 * (Q : ℚ) ^ 2 * ((5 / 6) ^ m / (1 - 5 / 6)) := mul_le_mul_of_nonneg_left hg hQ
      _ = _ := by ring
  linarith

end ZarembaSeven
