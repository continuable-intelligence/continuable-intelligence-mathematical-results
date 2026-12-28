import ZarembaSeven.InsertionPairs

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The insertion relation of the pairs `(2, 3)` and `(1, 4)` has a cycle.

For words `x`, `v`, `y`, `den (x ++ v ++ y) - 7 den (x ++ y)` is the upper left entry of
`mat x (mat v - 7 I) mat y` (`insertion_relation_value`): the insertion law
`r_x (mat v - 7 I) c_y = 0` with the first row `r_x` of `mat x` and the first column `c_y` of
`mat y`. Peeling the letters next to the insertion, `x = x₀ ++ u`, `y = w ++ y₀`, turns the state
`N` into `mat u N mat w`, of the same determinant. With `N₂₃ = [[0, 2], [3, -6]]` and
`N₁₄ = [[-2, 1], [4, -6]]`:

* `mat [2, 4, 1] N₂₃ mat [1, 5, 2] = S₂₃ = [[-1, 2], [2, 2]]` and
  `mat [2, 4] S₂₃ mat [4, 2] = S₂₃` (`two_three_relation_entry`, `two_three_relation_cycle`);
* `mat [3, 1] N₁₄ mat [3] = S₁₄ = [[-2, 4], [1, 2]]` and `mat [4, 1] S₁₄ mat [4, 1] = S₁₄`
  (`one_four_relation_entry`, `one_four_relation_cycle`).

A balanced step (one period on each side, both of determinant one) returns the state, so the
states along the cycle are bounded, and the infinite two-sided expansions `1, 4, 2, 4, 2, …` and
`1, 5, 2, 4, 2, 4, …` (the point `(2 + √6, 3 + √6)` of `(α - 2)(β - 3) = 6`), resp.
`1, 3, 1, 4, 1, 4, …` and `3, 4, 1, 4, 1, …`, have all letters at most five. Closing the cycle
with the rows `(5, 1)`, `(4, 1)`, resp. `(2, 1)`, `(10, 3)`, on which `S` vanishes, gives
exact solutions of the insertion law with letters at most five at every depth
(`two_three_relation_family`, `one_four_relation_family`). -/

/-- The insertion defect is the upper left entry of `mat x (mat v - 7 I) mat y`. -/
theorem insertion_relation_value (x v y : List ℕ) :
    (den (x ++ v ++ y) : ℤ) - 7 * den (x ++ y) =
      (mul (mul (mat x) ⟨(mat v).q - 7, (mat v).b, (mat v).a, (mat v).s - 7⟩) (mat y)).q := by
  rw [← (mat_den (x ++ v ++ y)).1, ← (mat_den (x ++ y)).1]
  simp only [mat_append, mul]
  ring

/-- A state fixed by one period on each side is fixed by every power of the period. -/
theorem relation_cycle_iterate (w w' : List ℕ) (S : Mat) (h : mul (mul (mat w) S) (mat w') = S)
    (m : ℕ) :
    mul (mul (mat (List.replicate m w).flatten) S) (mat (List.replicate m w').flatten) = S := by
  induction m with
  | zero => ext <;> simp [mat, mul]
  | succ m ih =>
    have e1 : (List.replicate (m + 1) w).flatten = (List.replicate m w).flatten ++ w := by
      rw [List.replicate_succ', List.flatten_append]
      simp
    have e2 : (List.replicate (m + 1) w').flatten = w' ++ (List.replicate m w').flatten := by
      rw [List.replicate_succ, List.flatten_cons]
    rw [e1, e2, mat_append, mat_append]
    calc mul (mul (mul (mat (List.replicate m w).flatten) (mat w)) S)
          (mul (mat w') (mat (List.replicate m w').flatten))
        = mul (mul (mat (List.replicate m w).flatten) (mul (mul (mat w) S) (mat w')))
            (mat (List.replicate m w').flatten) := by simp only [Mat.mul_assoc]
      _ = S := by rw [h]; exact ih

/-- The letters of a repeated word. -/
theorem letters_replicate (w : List ℕ) (hw : Letters w) (m : ℕ) :
    Letters (List.replicate m w).flatten := by
  intro z hz
  obtain ⟨l, hl, hzl⟩ := List.mem_flatten.mp hz
  rw [(List.mem_replicate.mp hl).2] at hzl
  exact hw z hzl

/-- The entry of the pair `(2, 3)` into its cycle state. -/
theorem two_three_relation_entry :
    mul (mul (mat [2, 4, 1]) ⟨0, 2, 3, -6⟩) (mat [1, 5, 2]) = ⟨-1, 2, 2, 2⟩ := by
  ext <;> simp [mat, mul]

/-- The cycle of the pair `(2, 3)`: the period `[2, 4]` on the left, `[4, 2]` on the right. -/
theorem two_three_relation_cycle :
    mul (mul (mat [2, 4]) ⟨-1, 2, 2, 2⟩) (mat [4, 2]) = ⟨-1, 2, 2, 2⟩ := by
  ext <;> simp [mat, mul]

/-- The entry of the pair `(1, 4)` into its cycle state. -/
theorem one_four_relation_entry :
    mul (mul (mat [3, 1]) ⟨-2, 1, 4, -6⟩) (mat [3]) = ⟨-2, 4, 1, 2⟩ := by
  ext <;> simp [mat, mul]

/-- The cycle of the pair `(1, 4)`: the period `[4, 1]` on both sides. -/
theorem one_four_relation_cycle :
    mul (mul (mat [4, 1]) ⟨-2, 4, 1, 2⟩) (mat [4, 1]) = ⟨-2, 4, 1, 2⟩ := by
  ext <;> simp [mat, mul]

/-- For every `m`, the words `x = [5] ++ [2, 4]^m ++ [2, 4, 1]` and
`y = [1, 5, 2] ++ [4, 2]^m ++ [4]` have letters at most five and satisfy the insertion law of the
pair `(2, 3)`: `den (x ++ [2, 3] ++ y) = 7 den (x ++ y)`. -/
theorem two_three_relation_family (m : ℕ) :
    Letters ([5] ++ (List.replicate m [2, 4]).flatten ++ [2, 4, 1]) ∧
      Letters ([1, 5, 2] ++ (List.replicate m [4, 2]).flatten ++ [4]) ∧
      den (([5] ++ (List.replicate m [2, 4]).flatten ++ [2, 4, 1]) ++ [2, 3] ++
          ([1, 5, 2] ++ (List.replicate m [4, 2]).flatten ++ [4])) =
        7 * den (([5] ++ (List.replicate m [2, 4]).flatten ++ [2, 4, 1]) ++
          ([1, 5, 2] ++ (List.replicate m [4, 2]).flatten ++ [4])) := by
  have l24 : Letters [2, 4] := letters_cons 2 _ (by norm_num) (by norm_num)
    (letters_cons 4 _ (by norm_num) (by norm_num) letters_nil)
  have l42 : Letters [4, 2] := letters_cons 4 _ (by norm_num) (by norm_num)
    (letters_cons 2 _ (by norm_num) (by norm_num) letters_nil)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · simp at hz; omega
    · exact letters_replicate _ l24 m z hz
    · simp at hz; omega
  · intro z hz
    simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · simp at hz; omega
    · exact letters_replicate _ l42 m z hz
    · simp at hz; omega
  · have key := insertion_relation_value ([5] ++ (List.replicate m [2, 4]).flatten ++ [2, 4, 1])
      [2, 3] ([1, 5, 2] ++ (List.replicate m [4, 2]).flatten ++ [4])
    have hN : (⟨(mat [2, 3]).q - 7, (mat [2, 3]).b, (mat [2, 3]).a, (mat [2, 3]).s - 7⟩ : Mat) =
        ⟨0, 2, 3, -6⟩ := by
      ext <;> simp [mat]
    have hc := relation_cycle_iterate [2, 4] [4, 2] ⟨-1, 2, 2, 2⟩ two_three_relation_cycle m
    have hval : (mul (mul (mat ([5] ++ (List.replicate m [2, 4]).flatten ++ [2, 4, 1]))
        ⟨0, 2, 3, -6⟩) (mat ([1, 5, 2] ++ (List.replicate m [4, 2]).flatten ++ [4]))).q = 0 := by
      simp only [mat_append]
      calc (mul (mul (mul (mul (mat [5]) (mat (List.replicate m [2, 4]).flatten))
              (mat [2, 4, 1])) ⟨0, 2, 3, -6⟩)
            (mul (mul (mat [1, 5, 2]) (mat (List.replicate m [4, 2]).flatten)) (mat [4]))).q
          = (mul (mul (mat [5]) (mul (mul (mat (List.replicate m [2, 4]).flatten)
              (mul (mul (mat [2, 4, 1]) ⟨0, 2, 3, -6⟩) (mat [1, 5, 2])))
              (mat (List.replicate m [4, 2]).flatten))) (mat [4])).q := by
            simp only [Mat.mul_assoc]
        _ = 0 := by
            rw [two_three_relation_entry, hc]
            simp [mat, mul]
    rw [hN, hval] at key
    have : (den (([5] ++ (List.replicate m [2, 4]).flatten ++ [2, 4, 1]) ++ [2, 3] ++
          ([1, 5, 2] ++ (List.replicate m [4, 2]).flatten ++ [4])) : ℤ) =
        7 * den (([5] ++ (List.replicate m [2, 4]).flatten ++ [2, 4, 1]) ++
          ([1, 5, 2] ++ (List.replicate m [4, 2]).flatten ++ [4])) := by linarith
    exact_mod_cast this

/-- For every `m`, the words `x = [2] ++ [4, 1]^m ++ [3, 1]` and `y = [3] ++ [4, 1]^m ++ [3, 3]`
have letters at most five and satisfy the insertion law of the pair `(1, 4)`:
`den (x ++ [1, 4] ++ y) = 7 den (x ++ y)`. -/
theorem one_four_relation_family (m : ℕ) :
    Letters ([2] ++ (List.replicate m [4, 1]).flatten ++ [3, 1]) ∧
      Letters ([3] ++ (List.replicate m [4, 1]).flatten ++ [3, 3]) ∧
      den (([2] ++ (List.replicate m [4, 1]).flatten ++ [3, 1]) ++ [1, 4] ++
          ([3] ++ (List.replicate m [4, 1]).flatten ++ [3, 3])) =
        7 * den (([2] ++ (List.replicate m [4, 1]).flatten ++ [3, 1]) ++
          ([3] ++ (List.replicate m [4, 1]).flatten ++ [3, 3])) := by
  have l41 : Letters [4, 1] := letters_cons 4 _ (by norm_num) (by norm_num)
    (letters_cons 1 _ le_rfl (by norm_num) letters_nil)
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · simp at hz; omega
    · exact letters_replicate _ l41 m z hz
    · simp at hz; omega
  · intro z hz
    simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · simp at hz; omega
    · exact letters_replicate _ l41 m z hz
    · simp at hz; omega
  · have key := insertion_relation_value ([2] ++ (List.replicate m [4, 1]).flatten ++ [3, 1])
      [1, 4] ([3] ++ (List.replicate m [4, 1]).flatten ++ [3, 3])
    have hN : (⟨(mat [1, 4]).q - 7, (mat [1, 4]).b, (mat [1, 4]).a, (mat [1, 4]).s - 7⟩ : Mat) =
        ⟨-2, 1, 4, -6⟩ := by
      ext <;> simp [mat]
    have hc := relation_cycle_iterate [4, 1] [4, 1] ⟨-2, 4, 1, 2⟩ one_four_relation_cycle m
    have hval : (mul (mul (mat ([2] ++ (List.replicate m [4, 1]).flatten ++ [3, 1]))
        ⟨-2, 1, 4, -6⟩) (mat ([3] ++ (List.replicate m [4, 1]).flatten ++ [3, 3]))).q = 0 := by
      simp only [mat_append]
      calc (mul (mul (mul (mul (mat [2]) (mat (List.replicate m [4, 1]).flatten))
              (mat [3, 1])) ⟨-2, 1, 4, -6⟩)
            (mul (mul (mat [3]) (mat (List.replicate m [4, 1]).flatten)) (mat [3, 3]))).q
          = (mul (mul (mat [2]) (mul (mul (mat (List.replicate m [4, 1]).flatten)
              (mul (mul (mat [3, 1]) ⟨-2, 1, 4, -6⟩) (mat [3])))
              (mat (List.replicate m [4, 1]).flatten))) (mat [3, 3])).q := by
            simp only [Mat.mul_assoc]
        _ = 0 := by
            rw [one_four_relation_entry, hc]
            simp [mat, mul]
    rw [hN, hval] at key
    have : (den (([2] ++ (List.replicate m [4, 1]).flatten ++ [3, 1]) ++ [1, 4] ++
          ([3] ++ (List.replicate m [4, 1]).flatten ++ [3, 3])) : ℤ) =
        7 * den (([2] ++ (List.replicate m [4, 1]).flatten ++ [3, 1]) ++
          ([3] ++ (List.replicate m [4, 1]).flatten ++ [3, 3])) := by linarith
    exact_mod_cast this

end ZarembaSeven
