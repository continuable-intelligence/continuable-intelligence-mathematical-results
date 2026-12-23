import Mathlib

set_option autoImplicit false

/-!
# Assembly of the reference image cap

The preprint (OpenAI, "A counterexample to Hadwiger's conjecture", 23 September 2026) is read as
literature and credited: the end of the proof of Lemma lem:frame-images (c) (Section 4): the bound
`4 ^ |E| 2 ^ (-t₊ N - (N - 2(d + h)) t₋)` is at most `2 ^ (-(1 - ε) t N)` once
`2(d + h) / N < ε / 2` and the prefactor is at most `2 ^ (ε N / 2)`. Definitions and proofs are
ours, from mathlib alone; the Lean code of the claim is not used.

* `reference_cap_assembly`: the exponent inequality, for all ranks `t₊ + t₋ ≥ 1`.
* `assembly_threshold`: for `ε > 0` both side conditions hold for every `N ≥ (2 s + 4 E) / ε`
  (the choice of `M_0` and of large `n` in the paper, as an explicit threshold).
* Fixed instance (regression guard, not evidence): `reference_cap_witness`.
-/

namespace HadwigerAndPlane

section ReferenceCap

/-- eq:reference-image-cap, assembly (Section 4): with `s = 2(d + h) ≤ (ε / 2) N` and
`4 ^ E ≤ 2 ^ (ε N / 2)`, for every plus rank `t₊` and minus rank `t₋` with `t₊ + t₋ ≥ 1`,
`4 ^ E 2 ^ (-(t₊ N + (N - s) t₋)) ≤ 2 ^ (-(1 - ε) (t₊ + t₋) N)`. -/
theorem reference_cap_assembly {N ε s : ℝ} {E tp tm : ℕ} (hε : 0 ≤ ε) (hN : 0 ≤ N)
    (hs : s ≤ ε / 2 * N) (hE : (4 : ℝ) ^ E ≤ (2 : ℝ) ^ (ε * N / 2)) (ht : 1 ≤ tp + tm) :
    (4 : ℝ) ^ E * (2 : ℝ) ^ (-((tp : ℝ) * N + (N - s) * tm)) ≤
      (2 : ℝ) ^ (-(1 - ε) * ((tp + tm : ℕ) : ℝ) * N) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-((tp : ℝ) * N + (N - s) * tm)) := by positivity
  calc (4 : ℝ) ^ E * (2 : ℝ) ^ (-((tp : ℝ) * N + (N - s) * tm))
      ≤ (2 : ℝ) ^ (ε * N / 2) * (2 : ℝ) ^ (-((tp : ℝ) * N + (N - s) * tm)) :=
        mul_le_mul_of_nonneg_right hE h2.le
    _ = (2 : ℝ) ^ (ε * N / 2 + -((tp : ℝ) * N + (N - s) * tm)) :=
        (Real.rpow_add (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (-(1 - ε) * ((tp + tm : ℕ) : ℝ) * N) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have ht' : (1 : ℝ) ≤ (tp : ℝ) + tm := by exact_mod_cast ht
        have htm : (0 : ℝ) ≤ tm := Nat.cast_nonneg _
        have htp : (0 : ℝ) ≤ tp := Nat.cast_nonneg _
        have hεN : 0 ≤ ε * N := mul_nonneg hε hN
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hs htm, mul_le_mul_of_nonneg_left ht' hεN,
          mul_nonneg hεN htp]

/-- The side conditions of `reference_cap_assembly` hold for every `N ≥ (2 s + 4 E) / ε` when
`ε > 0` and `s ≥ 0` (the paper's choice of `M_0` and of large `n`, as an explicit
threshold). -/
theorem assembly_threshold {N ε s : ℝ} {E : ℕ} (hε : 0 < ε) (hs0 : 0 ≤ s)
    (hN : (2 * s + 4 * E) / ε ≤ N) :
    s ≤ ε / 2 * N ∧ (4 : ℝ) ^ E ≤ (2 : ℝ) ^ (ε * N / 2) := by
  rw [div_le_iff₀ hε] at hN
  have hE0 : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  refine ⟨by nlinarith, ?_⟩
  have h4 : (4 : ℝ) ^ E = (2 : ℝ) ^ ((2 * E : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_mul]
    norm_num
  rw [h4]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  nlinarith

/-- Fixed instance of the hypotheses of `reference_cap_assembly` (regression guard, not evidence):
`N = 4`, `ε = 1`, `s = 2`, `E = 1`, `t₊ = t₋ = 1`. -/
theorem reference_cap_witness :
    (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 4 ∧ (2 : ℝ) ≤ 1 / 2 * 4 ∧
      (4 : ℝ) ^ (1 : ℕ) ≤ (2 : ℝ) ^ ((1 : ℝ) * 4 / 2) ∧
      1 ≤ 1 + 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
  have h : (1 : ℝ) * 4 / 2 = ((2 : ℕ) : ℝ) := by norm_num
  rw [h, Real.rpow_natCast]
  norm_num

end ReferenceCap

end HadwigerAndPlane
