import HarmonicSecondFloor.Sharp

set_option autoImplicit false

namespace HarmonicSecondFloor

open GenContFract

theorem quot_bounds (n : ℕ) : 4 * (n : ℝ) + 2 < quot n ∧ quot n < 4 * (n : ℝ) + 3 := by
  have h1 := quot_eq n
  have h2 := quot_inv_pos (n + 1)
  have h3 := quot_inv_lt_one (n + 1)
  push_cast at h1
  constructor <;> linarith

/-- The complete quotient to second order. -/
theorem quot_second (n : ℕ) : 1 / (4 * (n : ℝ) + 7) ≤ quot n - (4 * n + 2) ∧
    quot n - (4 * n + 2) ≤ 1 / (4 * (n : ℝ) + 6) := by
  have h1 := quot_eq n
  obtain ⟨h2, h3⟩ := quot_bounds (n + 1)
  push_cast at h1 h2 h3
  have h4 : quot n - (4 * n + 2) = 1 / quot (n + 1) := by rw [h1, one_div]; ring
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [h4]
  exact ⟨one_div_le_one_div_of_le (by linarith) (by linarith),
    one_div_le_one_div_of_le (by linarith) (by linarith)⟩

/-- The reciprocal of the quality of a convergent to second order. -/
theorem quality_exact (r : ℚ) (n : ℕ) (hn : 1 ≤ n) (h : (GenContFract.of cothHalf).convs n = r) :
    ∃ f : ℝ, ((4 * n + 6) + f) * ((r.den : ℝ) ^ 2 * |cothHalf - r|) = 1 ∧
      1 / (4 * (n : ℝ) + 11) + 1 / (4 * n + 3) ≤ f ∧
      f ≤ 1 / (4 * (n : ℝ) + 10) + 1 / (4 * n + 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨A₀, B₀, A₁, B₁, g0, g1, -, hB₀, hB₀₁, hf₁, -⟩ := conts_data k
  obtain ⟨A, B, A', B', h1, h2, hdet, hB, hBB, hfac, hz⟩ := conts_data (k + 1)
  have hrec := contsAux_recurrence (get_cothHalf k) g0 g1
  rw [h2] at hrec
  rw [g1] at h1
  have eB : (B₁ : ℝ) = B := congrArg GenContFract.Pair.b h1
  have eB' : (B' : ℝ) = ((4 * k + 6 : ℤ) : ℝ) * B₁ + 1 * B₀ :=
    congrArg GenContFract.Pair.b hrec
  rw [eB] at eB'
  push_cast at eB'
  have hden : (GenContFract.of cothHalf).dens (k + 1) = B' := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h2]
  have hnum : (GenContFract.of cothHalf).nums (k + 1) = A' := by
    rw [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h2]
  have hB'pos : 0 < B' := lt_of_lt_of_le (by positivity) hfac
  have hB₁pos : 0 < B₁ := lt_of_lt_of_le (by positivity) hf₁
  have hr : r = (A' : ℚ) / B' := by
    rw [conv_eq_num_div_den, hnum, hden] at h
    exact_mod_cast h.symm
  have hcop : Nat.Coprime A'.natAbs B'.natAbs := by
    refine Int.isCoprime_iff_gcd_eq_one.1 ?_
    rcases hdet with h | h
    · exact ⟨-B, A, by linear_combination h⟩
    · exact ⟨B, -A, by linear_combination -h⟩
  have hrden : (r.den : ℤ) = B' := by
    rw [hr]
    exact Rat.den_div_eq_of_coprime hB'pos hcop
  have hrdenR : (r.den : ℝ) = B' := by exact_mod_cast hrden
  have hrR : ((r : ℚ) : ℝ) = (A' : ℝ) / B' := by
    rw [hr]
    push_cast
    rfl
  have hB'R : (0 : ℝ) < B' := by exact_mod_cast hB'pos
  have hBR : (0 : ℝ) < B := by
    rw [← eB]
    exact_mod_cast hB₁pos
  have hB₀R : (0 : ℝ) ≤ B₀ := by exact_mod_cast hB₀
  have hB₀B : (B₀ : ℝ) ≤ B := by
    rw [← eB]
    exact_mod_cast hB₀₁
  obtain ⟨x1, x2⟩ := quot_second (k + 1 + 1)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = quot (k + 1 + 1) := ⟨_, rfl⟩
  rw [← hx] at hz x1 x2
  push_cast at x1 x2 ⊢
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hx0 : 0 < x := by
    have : 0 ≤ 1 / (4 * ((k : ℝ) + 1 + 1) + 7) := by positivity
    linarith
  have hD : 0 < B' * x + B := by positivity
  have hprod : (cothHalf * B' - A') * (B' * x + B) = ((A * B' - A' * B : ℤ) : ℝ) := by
    push_cast
    linear_combination (B' : ℝ) * hz
  have habs : |cothHalf * B' - A'| * (B' * x + B) = 1 := by
    rw [← abs_of_pos hD, ← abs_mul, hprod]
    rcases hdet with h | h <;> rw [h] <;> norm_num
  have hQ : (r.den : ℝ) ^ 2 * |cothHalf - r| = B' * |cothHalf * B' - A'| := by
    rw [hrdenR, hrR]
    have e : cothHalf * B' - A' = B' * (cothHalf - A' / B') := by field_simp
    rw [e, abs_mul, abs_of_pos hB'R]
    ring
  have r1 : 1 / (4 * ((k : ℝ) + 1) + 3) ≤ B / B' := by
    rw [div_le_div_iff₀ (by positivity) hB'R, eB']
    linarith
  have r2 : (B : ℝ) / B' ≤ 1 / (4 * ((k : ℝ) + 1) + 2) := by
    rw [div_le_div_iff₀ hB'R (by positivity), eB']
    linarith
  refine ⟨x - (4 * ((k : ℝ) + 1 + 1) + 2) + B / B', ?_, ?_, ?_⟩
  · rw [hQ]
    have : B' * (B / B') = (B : ℝ) := by field_simp
    linear_combination habs + |cothHalf * B' - A'| * this
  · have e : 4 * ((k : ℝ) + 1 + 1) + 7 = 4 * ((k : ℝ) + 1) + 11 := by ring
    rw [e] at x1
    linarith
  · have e : 4 * ((k : ℝ) + 1 + 1) + 6 = 4 * ((k : ℝ) + 1) + 10 := by ring
    rw [e] at x2
    linarith

end HarmonicSecondFloor
