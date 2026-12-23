import ExactGapFamilyTwo.Lower

/-! # Checks of the definitions

* The hypothesis `6 ≤ n` of `Statement` is satisfiable (`statement_witness`).
* The parameters are those of Conjecture 1: `k = 2 ≤ l = n - 2 ≤ n`, gap `d = n - 4 ≥ 2`, and the
  claimed value `n - 3` is `max {n - k, l} - 1` (`params`).
* The function is not constant for any `n ≥ 6` (`exactFn_values`), and it is invariant under the
  negation of all bits (`exactFn_compl`), as `EXACT^n_{2,n-2}` must be.
* The lower half of `Statement`, `n - 3 ≤ T` for every exact algorithm with `T` queries, is already
  proved here for every `n ≥ 6` (`lower_half`): it is Theorem 3 of the source (lower bound
  `max {n - k, l} - 1`), proved in `Lower`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

/-- The hypothesis of `Statement` is satisfiable: the smallest case `n = 6`. -/
theorem statement_witness : ∃ (n : ℕ) (_ : 6 ≤ n), True := ⟨6, le_rfl, trivial⟩

/-- The parameters are admissible for Conjecture 1 and the claimed value is `max {n-k, l} - 1`. -/
theorem params (n : ℕ) (hn : 6 ≤ n) :
    2 ≤ n - 2 ∧ n - 2 ≤ n ∧ 2 ≤ (n - 2) - 2 ∧ (n - 2) - 2 = n - 4 ∧
      max (n - 2) (n - 2) - 1 = n - 3 := by
  omega

/-- The weight is at most the length. -/
theorem weight_le {n : ℕ} (x : Input n) : weight x ≤ n := by
  unfold weight
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The function takes both values for every `n ≥ 6`: the zero string is rejected, the strings
with two and with `n - 2` ones (the first bits set) are accepted. -/
theorem exactFn_values (n : ℕ) (hn : 6 ≤ n) :
    exactFn n 2 (n - 2) (fun _ => false) = false ∧
      exactFn n 2 (n - 2) (fun i => decide (i.1 < 2)) = true ∧
      exactFn n 2 (n - 2) (fun i => decide (i.1 < n - 2)) = true := by
  have hw : ∀ m, m ≤ n → weight (fun i : Fin n => decide (i.1 < m)) = m := by
    intro m hm
    have : (fun i : Fin n => decide (i.1 < m)) =
        fun i => decide (i ∈ (Finset.univ.filter fun i : Fin n => i.1 < m)) := by
      funext i
      simp
    rw [this, weight_indicator, Fin.card_filter_val_lt]
    omega
  refine ⟨?_, ?_, ?_⟩
  · have h0 : weight (fun _ : Fin n => false) = 0 := by simp [weight]
    rw [exactFn, h0, decide_eq_false_iff_not]
    omega
  · rw [exactFn, hw 2 (by omega)]
    simp
  · rw [exactFn, hw (n - 2) (by omega)]
    simp

/-- The weight of the negated input. -/
theorem weight_compl {n : ℕ} (x : Input n) : weight (fun i => !x i) = n - weight x := by
  unfold weight
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => x i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have : (Finset.univ.filter fun i => (!x i) = true) =
      Finset.univ.filter fun i => ¬ x i = true := by
    ext i
    simp
  rw [this]
  omega

/-- `EXACT^n_{2,n-2}` is invariant under the negation of all bits. -/
theorem exactFn_compl (n : ℕ) (hn : 6 ≤ n) (x : Input n) :
    exactFn n 2 (n - 2) (fun i => !x i) = exactFn n 2 (n - 2) x := by
  have hle := weight_le x
  unfold exactFn
  rw [weight_compl]
  apply decide_eq_decide.2
  omega

/-- The lower half of `Statement` (Theorem 3 of the source at `k = 2`, `l = n - 2`): every exact
algorithm for `EXACT^n_{2,n-2}` makes at least `n - 3` queries. -/
theorem lower_half (n : ℕ) (hn : 6 ≤ n) :
    n - 3 ∈ lowerBounds {T | ComputesExactly (exactFn n 2 (n - 2)) T} := by
  intro T hT
  have hl : n - 2 = 2 + (n - 4) := by omega
  rw [Set.mem_ofPred_eq, hl] at hT
  have := lower_left (d := n - 4) (k := 2) (by omega) (by omega) hT
  omega

end ExactGapFamilyTwo
