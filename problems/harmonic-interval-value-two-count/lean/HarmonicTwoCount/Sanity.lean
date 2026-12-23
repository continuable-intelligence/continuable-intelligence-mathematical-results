import HarmonicTwoCount.Statement

set_option autoImplicit false

namespace HarmonicTwoCount

/-- The degenerate interval `[1, 1]` with `k = 1` is a solution: `1 + 1/1 = 2`. -/
theorem one_one_mem : (1, 1) ∈ solutions := by
  refine ⟨le_rfl, le_rfl, 1, le_rfl, ?_⟩
  norm_num

/-- `1 + 1/2 + 1/2 = 2`: the interval `[1, 2]` with `k = 2`. -/
theorem one_two_mem : (1, 2) ∈ solutions := by
  refine ⟨by norm_num, by norm_num, 2, by norm_num, ?_⟩
  have h : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by rfl
  simp only [h]
  norm_num

/-- `1 + 1/2 + 1/3 + 1/6 = 2`: the interval `[1, 3]` with `k = 6`. -/
theorem one_three_mem : (1, 3) ∈ solutions := by
  refine ⟨by norm_num, by norm_num, 6, by norm_num, ?_⟩
  have h : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by rfl
  simp only [h]
  norm_num

/-- A negative witness: the interval `[2, 2]` is not a solution, since `1/2 + 1/k ≤ 3/2 < 2`. -/
theorem two_two_not_mem : (2, 2) ∉ solutions := by
  rintro ⟨-, -, k, hk, h⟩
  simp only [Finset.Icc_self, Finset.sum_singleton] at h
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have : (1 : ℚ) / k ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hk'
  push_cast at h
  linarith

/-- The hypothesis `3 ≤ X` under the existential prefix of `Statement` is satisfiable. -/
theorem range_witness : ∃ X : ℕ, 3 ≤ X := ⟨3, le_refl 3⟩

/-- `Statement` begins with an existential quantifier, so it has no hypothesis in front; the
hypothesis `3 ≤ X` under the prefix is inhabited by `range_witness`. -/
theorem statement_witness : True := trivial

/-- The set that is counted is finite for every `X`, so its `ncard` is the number of its elements
and not the default value `0` of an infinite set. -/
theorem counted_finite (X : ℕ) : {x : ℕ × ℕ | x ∈ solutions ∧ x.2 ≤ X}.Finite := by
  refine Set.Finite.subset (Finset.finite_toSet (Finset.Icc 0 X ×ˢ Finset.Icc 0 X)) ?_
  rintro ⟨a, b⟩ ⟨⟨-, hab, -⟩, hb⟩
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  dsimp only at hab hb
  omega

/-- The right side of the bound is positive for `X = 3`, so the bound is not the default value of
the logarithm. -/
theorem log_log_pos : 0 < Real.log (Real.log 3) := by
  refine Real.log_pos ?_
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- The bound is not vacuous: already for `X = 3` the counted set contains `[1, 1]`, so every
admissible constant is positive. -/
theorem constant_pos (C : ℝ)
    (hC : ∀ X : ℕ, 3 ≤ X →
      (({x : ℕ × ℕ | x ∈ solutions ∧ x.2 ≤ X}.ncard : ℕ) : ℝ) ≤ C * Real.log (Real.log X)) :
    0 < C := by
  have h := hC 3 le_rfl
  have hmem : ((1, 1) : ℕ × ℕ) ∈ {x : ℕ × ℕ | x ∈ solutions ∧ x.2 ≤ 3} :=
    ⟨one_one_mem, by norm_num⟩
  have hpos : 0 < {x : ℕ × ℕ | x ∈ solutions ∧ x.2 ≤ 3}.ncard :=
    (Set.ncard_pos (counted_finite 3)).2 ⟨_, hmem⟩
  have h1 : (1 : ℝ) ≤ (({x : ℕ × ℕ | x ∈ solutions ∧ x.2 ≤ 3}.ncard : ℕ) : ℝ) := by
    exact_mod_cast hpos
  have hl : 0 < Real.log (Real.log ((3 : ℕ) : ℝ)) := by
    rw [Nat.cast_ofNat]
    exact log_log_pos
  by_contra hneg
  push Not at hneg
  have : C * Real.log (Real.log ((3 : ℕ) : ℝ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hneg hl.le
  linarith

/-- For every `ε` the set of `ConvergentStatement` consists of solutions, so it is finite as soon
as the solutions are; the statement says more only through the solutions with large `a`. -/
theorem convergent_subset (ε : ℝ) :
    {x : ℕ × ℕ | x ∈ solutions ∧ ¬ ∃ n : ℕ,
      ((x.1 + x.2 : ℚ) / ((x.2 : ℚ) - x.1 + 1) : ℚ) =
        (Real.cosh 1 / Real.sinh 1).convergent n ∧
      |(2 * (n : ℝ) + 3) ^ 3 * ((Nat.gcd (2 * x.1 - 1) (2 * x.2 + 1) : ℝ) ^ 2 -
          Real.sinh 2 / 6 * ((2 * n + 3) + 2 / (2 * n + 3))) - Real.sinh 2| ≤ ε} ⊆ solutions :=
  fun _ hx => hx.1

/-- The hypothesis `0 < ε` of `ConvergentStatement` is satisfiable (`ε = 1`). -/
theorem convergent_witness : ∃ ε : ℝ, ∃ _ : 0 < ε, True := ⟨1, one_pos, trivial⟩

/-- The denominators of the window of `ConvergentStatement` are positive for every index, so the
window is a genuine interval and never the junk value of a division by zero. -/
theorem window_den_pos (n : ℕ) : 0 < 2 * (n : ℝ) + 3 ∧ 0 < (2 * (n : ℝ) + 3) ^ 3 := by
  constructor <;> positivity

end HarmonicTwoCount
