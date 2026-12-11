import GaussianRidge.Sine

set_option autoImplicit false

/-!
# The value of the moment at the order of the dimension, and comparison of bounds
-/

namespace GaussianRidge

open MeasureTheory

/-- `K_d = 2^(1-d)` for even `d ≥ 2`. -/
theorem sphereMoment_half_eq {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    sphereMoment d (d / 2) = 2 / 2 ^ d := by
  obtain ⟨k, rfl⟩ := he.two_dvd
  rw [Nat.mul_div_cancel_left k two_pos]
  have hk : 1 ≤ k := by omega
  clear hd he
  induction k, hk using Nat.le_induction with
  | base => norm_num [sphereMoment]
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, sphereMoment_succ, sphereMoment_add_two (by omega),
      ih, pow_add]
    push_cast
    field_simp
    ring

/-- The number `1 / √K_d` is `2^((d-1)/2)` for even `d ≥ 2`. -/
theorem one_div_sqrt_sphereMoment {d : ℕ} (hd : 2 ≤ d) (he : Even d) :
    1 / √(sphereMoment d (d / 2)) = (2 : ℝ) ^ (((d : ℝ) - 1) / 2) := by
  have h : sphereMoment d (d / 2) = (2 : ℝ) ^ (-((d : ℝ) - 1)) := by
    rw [sphereMoment_half_eq hd he, neg_sub, Real.rpow_sub two_pos, Real.rpow_one,
      Real.rpow_natCast]
  rw [h, Real.sqrt_eq_rpow, ← Real.rpow_mul two_pos.le, one_div, ← Real.rpow_neg two_pos.le]
  congr 1
  ring

/-- The bound `1 / (2 K)` is at least `A / (4 M √K)` exactly for `M ≥ A √K / 2`. -/
theorem bound_le_bound_iff {A M K : ℝ} (hM : 0 < M) (hK : 0 < K) :
    A / (4 * M * √K) ≤ 1 / (2 * K) ↔ A * √K / 2 ≤ M := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ K = s ^ 2 :=
    ⟨√K, Real.sqrt_pos.2 hK, (Real.sq_sqrt hK.le).symm⟩
  rw [Real.sqrt_sq hs.le, div_le_div_iff₀ (by positivity) (by positivity)]
  constructor
  · intro h
    have : s * (A * s / 2) ≤ s * M := by linarith
    exact le_of_mul_le_mul_left this hs
  · intro h
    have : s * (A * s / 2) ≤ s * M := mul_le_mul_of_nonneg_left h hs.le
    linarith

/-- The number `(c / 4M) 2^(d/4)` is at most `2^(d-3)` exactly for `M ≥ 2c 2^(-3d/4)`. -/
theorem sine_threshold_iff {c M : ℝ} (hM : 0 < M) (d : ℕ) :
    c / (4 * M) * (2 : ℝ) ^ ((d : ℝ) / 4) ≤ 2 ^ d / 8 ↔
      2 * c * (2 : ℝ) ^ (-(3 * (d : ℝ) / 4)) ≤ M := by
  have e : (2 : ℝ) ^ ((d : ℝ) / 4) = 2 ^ d * (2 : ℝ) ^ (-(3 * (d : ℝ) / 4)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    congr 1; ring
  rw [e]
  have hD : (0 : ℝ) < 2 ^ d := by positivity
  generalize (2 : ℝ) ^ (-(3 * (d : ℝ) / 4)) = y
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  constructor
  · intro h
    have : (2 ^ d : ℝ) * (2 * c * y) ≤ 2 ^ d * M := by linarith
    exact le_of_mul_le_mul_left this hD
  · intro h
    have : (2 ^ d : ℝ) * (2 * c * y) ≤ 2 ^ d * M := mul_le_mul_of_nonneg_left h hD.le
    linarith

/-- `SineStatement` in the form of the source: there are universal `a > 0` and `d₀` such that, for
`d ≥ d₀` and `c² / 2 < a`, a squared error at most `c² / 2` forces `r ≥ (c / 4M) 2^(d/4)` as soon
as `M ≥ 2c 2^(-3d/4)`. The number `M` is not a bound on the profiles. -/
theorem sine_source_form : ∃ a : ℝ, 0 < a ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ c M : ℝ,
    c ^ 2 / 2 < a → 0 < M → 2 * c * (2 : ℝ) ^ (-(3 * (d : ℝ) / 4)) ≤ M →
    ∀ (r : ℕ) (w : Fin r → Space d) (g : Fin r → ℝ → ℝ),
      (∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2 (gauss d)) →
      ∫ x, (Real.sin (4 * Real.pi * √d * ‖x‖ ^ 2) - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂gauss d ≤
        c ^ 2 / 2 →
      c / (4 * M) * (2 : ℝ) ^ ((d : ℝ) / 4) ≤ r := by
  obtain ⟨a, ha, d₀, h⟩ := sine_main
  refine ⟨a, ha, d₀, fun d hd c M hc hM hcM r w g hg herr => ?_⟩
  refine ((sine_threshold_iff hM d).2 hcM).trans ?_
  by_contra hlt
  have h1 : (8 * r : ℝ) ≤ 2 ^ d := by linarith
  have h2 := h d hd r (by exact_mod_cast h1) w g hg
  linarith

end GaussianRidge
