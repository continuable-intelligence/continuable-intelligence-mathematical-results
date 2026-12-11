import GaussianRidge.Statement

set_option autoImplicit false

/-!
# The moments of the uniform law on the sphere
-/

namespace GaussianRidge

theorem sphereMoment_zero (d : ℕ) : sphereMoment d 0 = 1 := by simp [sphereMoment]

theorem sphereMoment_succ (d m : ℕ) :
    sphereMoment d (m + 1) = sphereMoment d m * ((2 * m + 1 : ℝ) / (d + 2 * m)) :=
  Finset.prod_range_succ _ m

theorem sphereMoment_pos {d : ℕ} (hd : 1 ≤ d) (m : ℕ) : 0 < sphereMoment d m := by
  have : (0 : ℝ) < d := by exact_mod_cast hd
  exact Finset.prod_pos fun i _ => by positivity

theorem sphereMoment_antitone {d : ℕ} (hd : 1 ≤ d) : Antitone (sphereMoment d) := by
  refine antitone_nat_of_succ_le fun m => ?_
  rw [sphereMoment_succ]
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  refine mul_le_of_le_one_right (sphereMoment_pos hd m).le ?_
  rw [div_le_one (by positivity)]
  linarith

/-- In dimension one every moment is `1`: one ridge function represents everything. -/
theorem sphereMoment_one (m : ℕ) : sphereMoment 1 m = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Nat.cast_one, add_comm, div_self]
  positivity

/-- The first moment is `1 / d`. -/
theorem sphereMoment_at_one (d : ℕ) : sphereMoment d 1 = 1 / d := by simp [sphereMoment]

/-- Passing from dimension `d` to `d + 2` at the order `m`. -/
theorem sphereMoment_add_two {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    sphereMoment (d + 2) m = sphereMoment d m * (d / (d + 2 * m)) := by
  have h0 : (0 : ℝ) < d := by exact_mod_cast hd
  induction m with
  | zero => simp [sphereMoment, h0.ne']
  | succ m ih =>
    rw [sphereMoment_succ, sphereMoment_succ, ih]
    push_cast
    field_simp
    ring

/-- At the order next to the dimension the moment is at most `2^(1-d)`. -/
theorem sphereMoment_half_le {d : ℕ} (hd : 1 ≤ d) : sphereMoment d ((d + 1) / 2) ≤ 2 / 2 ^ d := by
  induction d using Nat.twoStepInduction with
  | zero => omega
  | one => simp [sphereMoment_one]
  | more n ih _ =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num [sphereMoment]
    have e : (n + 2 + 1) / 2 = (n + 1) / 2 + 1 := by omega
    set k := (n + 1) / 2 with hk
    have h0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hk1 : (2 * k : ℝ) ≤ n + 1 := by
      have : 2 * k ≤ n + 1 := by omega
      exact_mod_cast this
    have hk2 : (n : ℝ) ≤ 2 * k := by
      have : n ≤ 2 * k := by omega
      exact_mod_cast this
    have hk3 : (2 * k - n : ℝ) * (2 * k - n - 1) = 0 := by
      have : 2 * k = n ∨ 2 * k = n + 1 := by omega
      rcases this with h | h
      · have : (2 * k : ℝ) = n := by exact_mod_cast h
        rw [this]; ring
      · have : (2 * k : ℝ) = n + 1 := by exact_mod_cast h
        rw [this]; ring
    rw [e, sphereMoment_succ, sphereMoment_add_two hn]
    have h1 : (n : ℝ) / (n + 2 * k) * ((2 * k + 1) / ((n + 2 : ℕ) + 2 * k)) ≤ 1 / 4 := by
      push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc sphereMoment n k * (n / (n + 2 * k)) * ((2 * k + 1) / ((n + 2 : ℕ) + 2 * k))
        = sphereMoment n k * (n / (n + 2 * k) * ((2 * k + 1) / ((n + 2 : ℕ) + 2 * k))) := by ring
      _ ≤ 2 / 2 ^ n * (1 / 4) :=
        mul_le_mul (ih hn) h1 (by positivity) (by positivity)
      _ = 2 / 2 ^ (n + 2) := by rw [pow_add]; ring

end GaussianRidge
