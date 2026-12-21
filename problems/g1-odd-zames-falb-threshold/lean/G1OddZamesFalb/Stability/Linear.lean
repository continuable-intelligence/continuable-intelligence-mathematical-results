import G1OddZamesFalb.Stability.Defs

set_option autoImplicit false

/-!
# The linear member is not stable for `κ ≥ 37/17`

`φ(x) = κ x` is odd and belongs to `Δ₁(0, κ)`. With `u₁ = 0` and the input `u₂ = δ₁` (one sample
`1` at time `1`) the loop has the response `e₂ = f`, `e₁ = κ f`, where

`f₀ = 0, f₁ = 1, f₂ = 1.1 κ, f₃ = κ (1.21 κ - 1.38)`,
`f_{n+4} = (1.1 κ - 1.8) f_{n+3} + (0.6 κ - 0.9) f_{n+2}`.

From time `2` on, `f` solves the closed-loop recursion `z² + 1.8 z + 0.9 - κ (1.1 z + 0.6)`, whose
value at `z = 1` is `3.7 - 1.7 κ ≤ 0`. For `κ ≥ 37/17` both coefficients are nonnegative and add up
to `1.7 κ - 2.7 ≥ 1`, and `f₂, f₃ ≥ 1`; so `f_t ≥ 1` for every `t ≥ 2` and the energy of the
response grows without bound while the input has energy `1`.
-/

namespace G1OddZamesFalb

open G1AbsStability

/-- The response `e₂` of the linear loop to the input `u₂ = δ₁`. -/
noncomputable def linResp (κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | 2 => 11 / 10 * κ
  | 3 => κ * (121 / 100 * κ - 138 / 100)
  | n + 4 => (11 / 10 * κ - 9 / 5) * linResp κ (n + 3) + (3 / 5 * κ - 9 / 10) * linResp κ (n + 2)

/-- The input `u₂ = δ₁`. -/
noncomputable def delta1 (t : ℕ) : ℝ := if t = 1 then 1 else 0

theorem linear_slopeRestricted {κ : ℝ} (hκ : 0 ≤ κ) : SlopeRestricted κ (fun x => κ * x) :=
  ⟨by simp, fun a b hab => ⟨by nlinarith, by nlinarith⟩⟩

theorem linear_isOdd (κ : ℝ) : IsOddFun (fun x => κ * x) := fun x => by ring

/-- The linear loop with `u₁ = 0`, `u₂ = δ₁` has the response `(κ f, f)`. -/
theorem linResp_loop (κ : ℝ) :
    Loop (fun x => κ * x) 0 delta1 (fun t => κ * linResp κ t) (linResp κ) := by
  refine ⟨⟨?_, ?_, fun t => ?_⟩, fun t => by simp⟩
  · simp [linResp, delta1]
  · simp [linResp, delta1]
  · match t with
    | 0 => simp [linResp, delta1]
    | 1 => simp [linResp, delta1]; ring
    | n + 2 =>
      have e : n + 2 + 2 = n + 4 := rfl
      simp only [e, delta1, linResp, show n + 4 ≠ 1 by omega, show n + 2 + 1 ≠ 1 by omega,
        show n + 2 ≠ 1 by omega, if_false, sub_zero]
      ring

theorem linResp_ge_one {κ : ℝ} (hκ : 37 / 17 ≤ κ) (n : ℕ) :
    1 ≤ linResp κ (n + 2) ∧ 1 ≤ linResp κ (n + 3) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [linResp]; linarith
    · simp only [linResp]; nlinarith
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have e : n + 1 + 3 = n + 4 := rfl
    rw [e, linResp]
    have hb : 0 ≤ 11 / 10 * κ - 9 / 5 := by linarith
    have ha : 0 ≤ 3 / 5 * κ - 9 / 10 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left ih.2 hb, mul_le_mul_of_nonneg_left ih.1 ha]

/-- The energy of the response on the samples `0, …, n + 2` is at least `n + 1`. -/
theorem linResp_energy {κ : ℝ} (hκ : 37 / 17 ≤ κ) (n : ℕ) :
    (n : ℝ) + 1 ≤ ∑ t ∈ Finset.range (n + 3), linResp κ t ^ 2 := by
  induction n with
  | zero =>
    rw [Finset.sum_range_succ]
    have h := (linResp_ge_one hκ 0).1
    have : 0 ≤ ∑ t ∈ Finset.range 2, linResp κ t ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    push_cast
    nlinarith
  | succ n ih =>
    rw [show n + 1 + 3 = n + 3 + 1 from rfl, Finset.sum_range_succ]
    have h := (linResp_ge_one hκ (n + 1)).1
    rw [show n + 1 + 2 = n + 3 from rfl] at h
    push_cast
    nlinarith

theorem delta1_energy (n : ℕ) :
    ∑ t ∈ Finset.range (n + 2), ((0 : ℕ → ℝ) t ^ 2 + delta1 t ^ 2) = 1 := by
  induction n with
  | zero => simp [delta1]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [delta1]

/-- For every `κ ≥ 37/17` the loop of `G₁` is not robustly stable over the odd members of
`Δ₁(0, κ)`: the linear member `φ(x) = κ x` has an unbounded response to an input of energy `1`. -/
theorem not_oddRobustlyStable {κ : ℝ} (hκ : 37 / 17 ≤ κ) : ¬ OddRobustlyStable κ := by
  rintro ⟨-, γ, hγ⟩
  have hκ0 : 0 ≤ κ := le_trans (by norm_num) hκ
  obtain ⟨β, hβ⟩ := hγ _ (linear_slopeRestricted hκ0) (linear_isOdd κ)
  set R := |γ| + |β| with hR
  obtain ⟨n, hn⟩ := exists_nat_gt (R ^ 2)
  have h := hβ _ _ _ _ (linResp_loop κ) (n + 2)
  rw [cutNorm, cutNorm, delta1_energy (n + 1), Real.sqrt_one, mul_one] at h
  have hE := linResp_energy hκ n
  have hle : ∑ t ∈ Finset.range (n + 3), linResp κ t ^ 2 ≤
      ∑ t ∈ Finset.range (n + 2 + 1), ((κ * linResp κ t) ^ 2 + linResp κ t ^ 2) :=
    Finset.sum_le_sum fun t _ => by nlinarith [sq_nonneg (κ * linResp κ t)]
  have hs : Real.sqrt ((n : ℝ) + 1) ≤
      Real.sqrt (∑ t ∈ Finset.range (n + 2 + 1), ((κ * linResp κ t) ^ 2 + linResp κ t ^ 2)) :=
    Real.sqrt_le_sqrt (hE.trans hle)
  have hγβ : γ + β ≤ R := by
    rw [hR]
    linarith [le_abs_self γ, le_abs_self β]
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hsq : R < Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.lt_sqrt hR0]
    linarith
  linarith
end G1OddZamesFalb
