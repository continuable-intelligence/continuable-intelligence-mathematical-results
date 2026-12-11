import HarmonicIntervalTwo.Statement

set_option autoImplicit false

namespace HarmonicIntervalTwo

/-- The sets in the statement are not empty: `1 + 1/2 + 1/3 + 1/6 = 2`, and the greatest common
divisor is `gcd 1 7 = 1`. -/
theorem solutions_nonempty : (1, 3) ∈ solutions 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, 6, by norm_num, ?_⟩
  have h : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by rfl
  simp only [h]
  norm_num

/-- The degenerate interval `[1, 1]` with `k = 1` is a solution: `1 + 1/1 = 2`. -/
theorem one_one_mem : (1, 1) ∈ solutions 1 := by
  refine ⟨le_rfl, le_rfl, by norm_num, 1, le_rfl, ?_⟩
  norm_num

/-- A negative witness: the interval `[2, 2]` is not a solution for any bound, since
`1/2 + 1/k ≤ 3/2 < 2`. -/
theorem two_two_not_mem (G : ℕ) : (2, 2) ∉ solutions G := by
  rintro ⟨-, -, -, k, hk, h⟩
  simp only [Finset.Icc_self, Finset.sum_singleton] at h
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have : (1 : ℚ) / k ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hk'
  push_cast at h
  linarith

/-- The bound `G = 0` admits no solution, since the greatest common divisor of two odd numbers is
positive. -/
theorem solutions_zero : solutions 0 = ∅ := by
  ext ⟨a, b⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨-, -, h, -⟩
  dsimp only at h
  have : 0 < Nat.gcd (2 * a - 1) (2 * b + 1) := Nat.gcd_pos_of_pos_right _ (by omega)
  omega

/-- The sets in the statement grow with the bound, so the bound is a genuine restriction only from
above. -/
theorem solutions_mono {G G' : ℕ} (h : G ≤ G') : solutions G ⊆ solutions G' :=
  fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1.trans h, hx.2.2.2⟩

end HarmonicIntervalTwo
