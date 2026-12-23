import ZarembaSeven.Doubling

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! An obstruction for the odd step (O) through doubling: the self-folds of the doubling family
cannot be the halves of an odd junction above the second level. -/

/-- An integer from one to five dividing a power of seven is one. -/
theorem eq_one_of_dvd_pow_seven (z : ℤ) (k : ℕ) (hz : 1 ≤ z ∧ z ≤ 5) (h : z ∣ 7 ^ k) : z = 1 := by
  have hc : IsCoprime z 7 := by
    obtain ⟨h1, h5⟩ := hz
    interval_cases z
    · exact isCoprime_one_left
    · exact ⟨-3, 1, by norm_num⟩
    · exact ⟨-2, 1, by norm_num⟩
    · exact ⟨2, -1, by norm_num⟩
    · exact ⟨3, -2, by norm_num⟩
  rcases Int.isUnit_iff.1 ((hc.pow_right (n := k)).isUnit_of_dvd' (dvd_refl z) h) with h1 | h1
  · exact h1
  · omega

/-- The self-fold barrier: let `X`, `Y` have the upper left entry `7 ^ a`, `a ≥ 2`, and
determinant `± 1`, and let `U = X [[z, -1], [1, 0]] Xᵀ`, `V = Y [[z', -1], [1, 0]] Yᵀ` be their
self-folds with connectors `z, z'` from one to five (cofactors `z, z'` at the level `2 a`). If a
junction `U [[x, e], [1, 0]] Vᵀ`, `e = ± 1`, has the upper left entry `7 ^ N` with
`N ≥ 2 a + 2` (the odd step is `N = 4 a + 1`), then `z = z' = 1`: only the pure doublings
remain, and those are excluded by `middle_word_wall`. Modulo `49` the upper right entries are
`- det X` and `- det Y` (`selfFold_b_mod`), so `49` divides `det X z' + e det Y z`, whose
absolute value is at most ten; hence `z = z'`, and then `z` divides a power of seven. -/
theorem selfFold_junction_barrier (X Y : Mat) (z z' x e : ℤ) (a N : ℕ) (ha : 2 ≤ a)
    (hXq : X.q = 7 ^ a) (hYq : Y.q = 7 ^ a) (hX : det X = 1 ∨ det X = -1)
    (hY : det Y = 1 ∨ det Y = -1) (hz : 1 ≤ z ∧ z ≤ 5) (hz' : 1 ≤ z' ∧ z' ≤ 5)
    (he : e = 1 ∨ e = -1) (hN : 2 * a + 2 ≤ N)
    (hJ : (junctionMat (junctionMat X z (-1) X) x e (junctionMat Y z' (-1) Y)).q = 7 ^ N) :
    z = 1 ∧ z' = 1 := by
  have d49 : ∀ k : ℕ, 2 ≤ k → (49 : ℤ) ∣ 7 ^ k := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨7 ^ j, by rw [pow_add]; norm_num⟩
  have hUq : (junctionMat X z (-1) X).q = z * 7 ^ (2 * a) := by
    rw [junctionMat_q, hXq]
    ring
  have hVq : (junctionMat Y z' (-1) Y).q = z' * 7 ^ (2 * a) := by
    rw [junctionMat_q, hYq]
    ring
  have hX49 : (49 : ℤ) ∣ X.q := by rw [hXq]; exact d49 a ha
  have hY49 : (49 : ℤ) ∣ Y.q := by rw [hYq]; exact d49 a ha
  obtain ⟨k₁, hk₁⟩ := ((selfFold_b_mod X z).of_dvd hX49).dvd
  obtain ⟨k₂, hk₂⟩ := ((selfFold_b_mod Y z').of_dvd hY49).dvd
  rw [junctionMat_q, hUq, hVq] at hJ
  generalize (junctionMat X z (-1) X).b = Ub at hJ hk₁
  generalize (junctionMat Y z' (-1) Y).b = Vb at hJ hk₂
  have hsplit : (7 : ℤ) ^ N = 7 ^ (2 * a) * 7 ^ (N - 2 * a) := by
    rw [← pow_add]
    congr 1
    omega
  have hpos : (0 : ℤ) < 7 ^ (2 * a) := by positivity
  have hS : x * z * z' * 7 ^ (2 * a) + Ub * z' + e * z * Vb = 7 ^ (N - 2 * a) := by
    have : 7 ^ (2 * a) * (x * z * z' * 7 ^ (2 * a) + Ub * z' + e * z * Vb) =
        7 ^ (2 * a) * 7 ^ (N - 2 * a) := by
      rw [← hsplit, ← hJ]
      ring
    exact mul_left_cancel₀ hpos.ne' this
  obtain ⟨k₃, hk₃⟩ : (49 : ℤ) ∣ Ub * z' + e * z * Vb := by
    have e1 : Ub * z' + e * z * Vb = 7 ^ (N - 2 * a) - 7 ^ (2 * a) * (x * z * z') := by
      rw [← hS]
      ring
    rw [e1]
    exact dvd_sub (d49 _ (by omega)) (dvd_mul_of_dvd_left (d49 _ (by omega)) _)
  have key : det X * z' + e * det Y * z = 49 * (-(z' * k₁) - e * z * k₂ - k₃) := by
    linear_combination (-z') * hk₁ + (-e * z) * hk₂ - hk₃
  have hzz : z = z' := by
    rcases hX with hx | hx <;> rcases hY with hy | hy <;> rcases he with rfl | rfl <;>
      rw [hx, hy] at key <;> omega
  subst hzz
  have hdz : z ∣ 7 ^ (N - 2 * a) := by
    rw [← hS]
    exact ⟨x * z * 7 ^ (2 * a) + Ub + e * Vb, by ring⟩
  have := eq_one_of_dvd_pow_seven z _ hz hdz
  exact ⟨this, this⟩

end ZarembaSeven
