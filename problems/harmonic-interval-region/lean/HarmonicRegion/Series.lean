import Mathlib

set_option autoImplicit false

namespace HarmonicRegion

/-- The numerators of the partial sums of the series of `sinh 1`. -/
def serL : ℕ → ℕ
  | 0 => 1
  | t + 1 => serL t * ((2 * t + 2) * (2 * t + 3)) + 1

/-- The denominators of the partial sums of the series of `sinh 1`. -/
def serD : ℕ → ℕ
  | 0 => 1
  | t + 1 => serD t * ((2 * t + 2) * (2 * t + 3))

theorem serD_eq (t : ℕ) : serD t = (2 * t + 1).factorial := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [serD, ih, show 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 by ring,
      Nat.factorial_succ (2 * t + 1 + 1), Nat.factorial_succ (2 * t + 1)]
    ring

theorem serD_pos (t : ℕ) : 0 < serD t := by
  rw [serD_eq]
  exact Nat.factorial_pos _

theorem sum_eq (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 : ℝ) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)
      = (serL t : ℝ) / serD t := by
  induction t with
  | zero => simp [serL, serD]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, ← serD_eq (t + 1)]
    have h1 : (0 : ℝ) < serD t := by exact_mod_cast serD_pos t
    simp only [serL, serD]
    push_cast
    field_simp
    ring

/-- The partial sums enclose `sinh 1`. -/
theorem sinh_bounds (t : ℕ) : (serL t : ℝ) < Real.sinh 1 * serD t ∧
    Real.sinh 1 * serD t < serL t + 1 := by
  have hD : (0 : ℝ) < serD t := by exact_mod_cast serD_pos t
  have hs := Real.hasSum_sinh 1
  have hshift := (hasSum_nat_add_iff' (t + 1)).2 hs
  rw [sum_eq] at hshift
  have hlow : 0 < Real.sinh 1 - serL t / serD t := by
    refine hasSum_lt (f := fun _ => (0 : ℝ)) (i := 0) (fun k => ?_) ?_ hasSum_zero hshift
    · positivity
    · positivity
  have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
    (1 / (serD t * 6 : ℝ))
  have hup : Real.sinh 1 - serL t / serD t ≤ 1 / (serD t * 6 : ℝ) * (1 - 1 / 4)⁻¹ := by
    refine hasSum_le (fun k => ?_) hshift hgeo
    have h1 : (serD t : ℝ) * 6 * 4 ^ k ≤ ((2 * (k + (t + 1)) + 1).factorial : ℝ) := by
      have h2 : (2 * t + 3).factorial * (2 * t + 3 + 1) ^ (2 * k) ≤ (2 * t + 3 + 2 * k).factorial :=
        Nat.factorial_mul_pow_le_factorial
      have h3 : serD t * 6 ≤ (2 * t + 3).factorial := by
        rw [serD_eq, show 2 * t + 3 = (2 * t + 1) + 1 + 1 by ring,
          Nat.factorial_succ (2 * t + 1 + 1), Nat.factorial_succ (2 * t + 1)]
        have h5 : 6 ≤ (2 * t + 1 + 1 + 1) * (2 * t + 1 + 1) := by nlinarith
        calc (2 * t + 1).factorial * 6
            ≤ (2 * t + 1).factorial * ((2 * t + 1 + 1 + 1) * (2 * t + 1 + 1)) :=
              Nat.mul_le_mul_left _ h5
          _ = _ := by ring
      have h4 : 4 ^ k ≤ (2 * t + 3 + 1) ^ (2 * k) :=
        (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h6 : serD t * 6 * 4 ^ k ≤ (2 * (k + (t + 1)) + 1).factorial := by
        refine (Nat.mul_le_mul h3 h4).trans ?_
        rw [show 2 * (k + (t + 1)) + 1 = 2 * t + 3 + 2 * k by ring]
        exact h2
      exact_mod_cast h6
    rw [one_pow, div_pow, one_pow, div_mul_div_comm, one_mul]
    exact one_div_le_one_div_of_le (by positivity) h1
  constructor
  · rw [sub_pos, div_lt_iff₀ hD] at hlow
    exact hlow
  · have h1 : 1 / (serD t * 6 : ℝ) * (1 - 1 / 4)⁻¹ < 1 / serD t := by
      have : 1 / (serD t * 6 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / serD t * (2 / 9) := by
        field_simp
        norm_num
      rw [this]
      have h2 : 0 < 1 / (serD t : ℝ) := by positivity
      linarith
    have h3 : Real.sinh 1 < (serL t + 1) / serD t := by
      rw [add_div]
      linarith
    rwa [lt_div_iff₀ hD] at h3

end HarmonicRegion
