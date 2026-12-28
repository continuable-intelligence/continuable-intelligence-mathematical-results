import ZarembaSeven.Statement

set_option autoImplicit false

namespace ZarembaSeven

/-! A cost model where the twisted transfer contracts at every real point and the sharp cut sum
has no saving.

Two letters: the letter `1` of cost `1` acts on the mean-zero line of a two-point set by `-1`
(the swap), the letter `2` of cost `2` by `+1` (the identity). The words of cost `N` are
`costWords N`, counted by `fib (N + 1)` (`length_costWords`). Every word of cost `N` has the
sign `(-1) ^ N` (`costSign_of_mem`): the sign is a character of the cost. So the twisted sum over
the shell of cost `N` is `(-1) ^ N` times the count (`twisted_cost_shell`), the twisted sum over
the cut of cost at most `N` is `(-1) ^ N fib N + 1` (`twistCut_eq`), the count over the cut is
`fib (N + 3) - 1` (`countCut_eq`), and the count is at most five times the twisted sum plus a
constant (`twistCut_no_saving`): no power saving at any exponent.

The twisted transfer on the mean-zero line at a real point `z` is the number `z ^ 2 - z`: at
every `z ∈ [0, 1]` its modulus is at most `1 / 4` (`twisted_transfer_le`), a contraction at every
real point. At `-z*`, with `z* = (√5 - 1) / 2` the Perron point of `z + z ^ 2 = 1`
(`perronCost_eq`), its value is `1` (`twisted_transfer_perron`): the eigenvalue `1` sits on the
circle of radius `z*` away from the real axis, so a law for the sharp cut needs the twisted
transfer on the whole circle, and a contraction at real points alone does not give it. -/

/-- The words of cost exactly `N` over the letters `1` and `2`, the cost of a letter being its
value. -/
def costWords : ℕ → List (List ℕ)
  | 0 => [[]]
  | 1 => [[1]]
  | N + 2 => (costWords (N + 1)).map (1 :: ·) ++ (costWords N).map (2 :: ·)

theorem length_costWords : ∀ N, (costWords N).length = Nat.fib (N + 1)
  | 0 => rfl
  | 1 => rfl
  | N + 2 => by
    change ((costWords (N + 1)).map (1 :: ·) ++ (costWords N).map (2 :: ·)).length =
      Nat.fib (N + 1 + 2)
    rw [List.length_append, List.length_map, List.length_map, length_costWords (N + 1),
      length_costWords N, Nat.fib_add_two (n := N + 1)]
    omega

/-- The sign of a word: `-1` to the number of letters `1`. -/
def costSign (w : List ℕ) : ℤ := (-1) ^ w.count 1

theorem costSign_cons_one (w : List ℕ) : costSign (1 :: w) = -costSign w := by
  simp [costSign, pow_succ]

theorem costSign_cons_two (w : List ℕ) : costSign (2 :: w) = costSign w := by
  simp [costSign]

/-- The sign is a character of the cost. -/
theorem costSign_of_mem : ∀ N, ∀ w ∈ costWords N, costSign w = (-1) ^ N
  | 0, w, hw => by
    simp only [costWords, List.mem_singleton] at hw
    subst hw
    simp [costSign]
  | 1, w, hw => by
    simp only [costWords, List.mem_singleton] at hw
    subst hw
    simp [costSign]
  | N + 2, w, hw => by
    simp only [costWords, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [costSign_cons_one, costSign_of_mem (N + 1) u hu]
      ring
    · rw [costSign_cons_two, costSign_of_mem N u hu]
      ring

theorem twisted_cost_shell (N : ℕ) :
    ((costWords N).map costSign).sum = (-1) ^ N * ((costWords N).length : ℤ) := by
  rw [List.map_congr_left (fun w hw => costSign_of_mem N w hw), List.map_const',
    List.sum_replicate, nsmul_eq_mul, mul_comm]

/-- The twisted sum over the words of cost at most `N`. -/
def twistCut (N : ℕ) : ℤ := ∑ k ∈ Finset.range (N + 1), ((costWords k).map costSign).sum

/-- The number of words of cost at most `N`. -/
def countCut (N : ℕ) : ℕ := ∑ k ∈ Finset.range (N + 1), (costWords k).length

theorem twistCut_eq (N : ℕ) : twistCut N = (-1) ^ N * (Nat.fib N : ℤ) + 1 := by
  induction N with
  | zero => simp [twistCut, costWords, costSign]
  | succ N ih =>
    simp only [twistCut] at ih ⊢
    rw [Finset.sum_range_succ, ih, twisted_cost_shell, length_costWords]
    have h : (Nat.fib (N + 1 + 1) : ℤ) = Nat.fib N + Nat.fib (N + 1) := by
      exact_mod_cast Nat.fib_add_two
    rw [h]
    ring

theorem countCut_eq (N : ℕ) : countCut N + 1 = Nat.fib (N + 3) := by
  induction N with
  | zero => decide
  | succ N ih =>
    simp only [countCut] at ih ⊢
    rw [Finset.sum_range_succ, length_costWords]
    have h : Nat.fib (N + 1 + 3) = Nat.fib (N + 2) + Nat.fib (N + 3) := Nat.fib_add_two
    have h' : N + 1 + 1 = N + 2 := rfl
    rw [h, h']
    omega

theorem fib_add_three_le (M : ℕ) : Nat.fib (M + 1 + 3) ≤ 5 * Nat.fib (M + 1) := by
  have h2 : Nat.fib (M + 2) = Nat.fib M + Nat.fib (M + 1) := Nat.fib_add_two
  have h3 : Nat.fib (M + 3) = Nat.fib (M + 1) + Nat.fib (M + 2) := Nat.fib_add_two
  have h4 : Nat.fib (M + 1 + 3) = Nat.fib (M + 2) + Nat.fib (M + 3) := Nat.fib_add_two
  have hm : Nat.fib M ≤ Nat.fib (M + 1) := Nat.fib_mono (Nat.le_succ M)
  omega

/-- No saving: for every `N ≥ 1` the count over the cut is at most five times the modulus of the
twisted sum plus five. -/
theorem twistCut_no_saving (N : ℕ) (hN : 1 ≤ N) :
    ((countCut N : ℕ) : ℤ) + 1 ≤ 5 * (|twistCut N| + 1) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hc : ((countCut (M + 1) : ℕ) : ℤ) + 1 = Nat.fib (M + 1 + 3) := by
    exact_mod_cast countCut_eq (M + 1)
  have hf : (Nat.fib (M + 1 + 3) : ℤ) ≤ 5 * Nat.fib (M + 1) := by
    exact_mod_cast fib_add_three_le M
  have ht : (Nat.fib (M + 1) : ℤ) ≤ |twistCut (M + 1)| + 1 := by
    rw [twistCut_eq]
    have habs : |(-1 : ℤ) ^ (M + 1) * (Nat.fib (M + 1) : ℤ)| = Nat.fib (M + 1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    have := abs_sub_abs_le_abs_sub ((-1 : ℤ) ^ (M + 1) * (Nat.fib (M + 1) : ℤ))
      (-1)
    rw [habs, sub_neg_eq_add] at this
    simp only [abs_neg, abs_one] at this
    linarith
  rw [hc]
  linarith

/-- The twisted transfer on the mean-zero line contracts at every real point of `[0, 1]`. -/
theorem twisted_transfer_le (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1) : |z ^ 2 - z| ≤ 1 / 4 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (z - 1 / 2)]

/-- The Perron point of the count: `z* = (√5 - 1) / 2`. -/
noncomputable def perronCost : ℝ := (Real.sqrt 5 - 1) / 2

theorem perronCost_eq : perronCost + perronCost ^ 2 = 1 ∧ 0 < perronCost ∧ perronCost < 1 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold perronCost
  refine ⟨by linear_combination hs / 4, by linarith, by linarith⟩

/-- At `-z*` the twisted transfer has the value `1`. -/
theorem twisted_transfer_perron : (-perronCost) ^ 2 - (-perronCost) = 1 := by
  have h := perronCost_eq.1
  linear_combination h

end ZarembaSeven
