import ZarembaSeven.OddSideSizeLaw

set_option autoImplicit false

/-!
# The approach "`SideK` through `N0Block`" is refuted

Placed beside `not_dsFree` (OddSideDepthNo) and `not_dsThreeFree` (OddSideThreeAdicNo).

**What it refutes:** the approach "`SideK` through `N0Block`": the block `N0Block` of the 3-block of the
tuple C_C (necessary in every system carrying it, `n0Block_of_sys`) has a solution at every level
`n ≥ N` for every `N ≥ 4`, by closed forms (connectors `x = 2`, `x0 = 1`, all signs `1`), so
no law that uses only the equations of `N0Block` excludes C_C.
**What it does not refute:** `SideK` itself, the cofactor bound, and the question: a solution of the necessary block is
not a system (no names below the block, no window law to every level).

decide sites: none (no `decide`, no `interval_cases`, no `native_decide`); the closed forms are
checked by `norm_num`, `omega`, `linarith`, `linear_combination` and `ring` at every level.
-/


namespace ZarembaSeven

/-- The `a` of the Y-halves of `A` in the uniform solution of `N0Block`. -/
def blkA (n : ℕ) : ℤ := 76 * 7 ^ (n - 2) + 1

/-- The `a` of `Y 0 A'` in the uniform solution of `N0Block`. -/
def blkC (n : ℕ) : ℤ := (125 * 7 ^ (n - 2) + 1) / 3

/-- The `b` of `A` in the uniform solution of `N0Block`. -/
def blkB (m : ℕ) : ℤ := 76 * 7 ^ (m - 2) + 7 ^ ((m + 1) / 2) - 1

/-- The `b` of `A'` in the uniform solution of `N0Block`. -/
def blkB' (m : ℕ) : ℤ := 125 * 7 ^ (m - 2) + 7 ^ ((m + 1) / 2) - 1

/-- The `b` of `X 0 A` in the uniform solution of `N0Block`. -/
def blkX (n : ℕ) : ℤ := 27 * 7 ^ (n - 2) - 1

/-- The `b` of `Y 0 A` in the uniform solution of `N0Block`. -/
def blkY (n : ℕ) : ℤ := 125 * 7 ^ (n - 2) - 1

/-- The block `N0Block` of the 3-block of C_C has a
solution at every level `n ≥ N` for every `N ≥ 4`, by closed forms (connectors `x = 2`,
`x0 = 1`, all signs `1`): no law that uses only the equations of `N0Block` excludes the tuple. -/
theorem n0Block_sat (N : ℕ) (hN : 4 ≤ N) :
    N0Block N 2 1 1 1 1 blkA blkA blkC blkB' blkB blkX blkY := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, Or.inl rfl, Or.inl rfl, Or.inl rfl,
    fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  set S : ℤ := 7 ^ k with hS
  have hS1 : 1 ≤ S := one_le_pow₀ (by norm_num)
  obtain ⟨j, hj⟩ : (6 : ℤ) ∣ S - 1 := by
    simpa [hS] using sub_dvd_pow_sub_pow (7 : ℤ) 1 k
  have q1 : (7 : ℤ) ^ (k + 4 - 2) = 49 * S := by
    rw [show k + 4 - 2 = k + 2 by omega, pow_add, hS]; ring
  have q2 : (7 : ℤ) ^ (k + 4) = 2401 * S := by rw [pow_add, hS]; ring
  have q3 : (7 : ℤ) ^ (2 * (k + 4) - 2) = 117649 * S ^ 2 := by
    rw [show 2 * (k + 4) - 2 = k + k + 6 by omega, pow_add, pow_add, hS]; ring
  have q4 : (7 : ℤ) ^ ((2 * (k + 4) + 1) / 2) = 2401 * S := by
    rw [show (2 * (k + 4) + 1) / 2 = k + 4 by omega]; exact q2
  have q5 : (7 : ℤ) ^ (2 * (k + 4) + 1 - 2) = 823543 * S ^ 2 := by
    rw [show 2 * (k + 4) + 1 - 2 = k + k + 7 by omega, pow_add, pow_add, hS]; ring
  have q6 : (7 : ℤ) ^ ((2 * (k + 4) + 1 + 1) / 2) = 16807 * S := by
    rw [show (2 * (k + 4) + 1 + 1) / 2 = k + 5 by omega, pow_add, hS]; ring
  have q7 : (7 : ℤ) ^ (k + 4 + 1) = 16807 * S := by rw [pow_add, pow_add, hS]; ring
  set E : ℤ := 7 ^ ((k + 4 + 1) / 2) with hE
  have hE1 : 1 ≤ E := one_le_pow₀ (by norm_num)
  have hE2 : E ≤ 49 * S := by
    rw [← q1, hE]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : 3 * blkC (k + 4) = 6125 * S + 1 := by
    have h3 : (125 : ℤ) * 7 ^ (k + 4 - 2) + 1 = 3 * (12250 * j + 2042) := by
      rw [q1]; linear_combination 6125 * hj
    simp only [blkC]
    rw [h3, Int.mul_ediv_cancel_left _ (by norm_num)]
    linear_combination -6125 * hj
  have hA : blkA (k + 4) = 3724 * S + 1 := by simp only [blkA]; rw [q1]; ring
  have hB : blkB (k + 4) = 3724 * S + E - 1 := by simp only [blkB]; rw [q1]; ring
  have hB' : blkB' (k + 4) = 6125 * S + E - 1 := by simp only [blkB']; rw [q1]; ring
  have hX : blkX (k + 4) = 1323 * S - 1 := by simp only [blkX]; rw [q1]; ring
  have hY : blkY (k + 4) = 6125 * S - 1 := by simp only [blkY]; rw [q1]; ring
  simp only [Win]
  rw [hA, hB, hB', hX, hY, q2, q7]
  refine ⟨by ring, ?_, ?_, ?_, by ring, ?_, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · simp only [blkB]; rw [q3, q4]; ring
  · simp only [blkB]; rw [q5, q6]; ring
  · simp only [blkB']; rw [q3, q4]; linear_combination -2401 * S * hC
  · exact ⟨19000 * j + 3167, by linear_combination 2401 * 9500 * S * hj⟩

end ZarembaSeven
