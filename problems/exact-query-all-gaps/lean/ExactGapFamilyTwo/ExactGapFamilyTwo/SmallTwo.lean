import ExactGapFamilyTwo.EnvLaw
import ExactGapFamilyTwo.Small

/-!
# The gap `d = 2` for every number of variables

The chain of subroutines `R(2 + 2 j, γ_j, j)` of Ambainis, Iraids and Nagaj at the gap `d = 2`:
`R(2, 0, 0)` (`R_two`), `R(4, 1/9, 1)` and `R(6, 11/128, 2)` by `R_succ`, and from `m = 8 = 2 d²` on
the envelope `γ_j ≤ 2 / (2 + 2 j + 4)` is carried by `next_le_envelope` (`11/128 ≤ 2/10`
starts it). With `U_succ` and the base `U(2, 1)` (`U_equality`) this gives the main routine
`U(2 + 2 j, j + 1)` for every `j`, the column of the gap `d = 2`.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

variable {X ι : Type}

/-- The subroutine `R(4, 1/9, 1)` at the gap `2`. -/
theorem R_four_gapTwo [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 2) : R χ f 4 (1 / 9) 1 := by
  have h := R_succ hχ hf (m := 4) (γ := 0) (by norm_num) (by norm_num) le_rfl (by norm_num)
    (R_two hχ hf)
  have e : next ((2 : ℕ) : ℝ) ((4 : ℕ) : ℝ) 0 = 1 / 9 := by norm_num [next]
  rwa [e] at h

/-- The subroutine `R(6, 11/128, 2)` at the gap `2`. -/
theorem R_six_gapTwo [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 2) : R χ f 6 (11 / 128) 2 := by
  have h := R_succ hχ hf (m := 6) (γ := 1 / 9) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (R_four_gapTwo hχ hf)
  have e : next ((2 : ℕ) : ℝ) ((6 : ℕ) : ℝ) (1 / 9) = 11 / 128 := by norm_num [next]
  rwa [e] at h

/-- The envelope chain at the gap `2`: `R(6 + 2 j, γ, j + 2)` with `γ ≤ 2 / (6 + 2 j + 4)`. -/
theorem R_gapTwo_env [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 2) (j : ℕ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 2 / (((6 + 2 * j : ℕ) : ℝ) + 4) ∧ R χ f (6 + 2 * j) γ (j + 2) := by
  induction j with
  | zero => exact ⟨11 / 128, by norm_num, by norm_num, R_six_gapTwo hχ hf⟩
  | succ j ih =>
    obtain ⟨γ, h0, h1, hR⟩ := ih
    have hpos : (0 : ℝ) < ((6 + 2 * j : ℕ) : ℝ) + 4 := by positivity
    have hγ1 : γ < 1 := by
      refine lt_of_le_of_lt h1 ((div_lt_one hpos).2 ?_)
      push_cast
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hR' : R χ f (6 + 2 * (j + 1) - 2) γ (j + 2) := by
      rwa [show 6 + 2 * (j + 1) - 2 = 6 + 2 * j by omega]
    have hs := R_succ hχ hf (m := 6 + 2 * (j + 1)) (by omega) (by omega) h0 hγ1 hR'
    refine ⟨_, ?_, ?_, hs⟩
    · rw [next]
      exact div_nonneg (add_nonneg (mul_nonneg (by positivity) (div_nonneg h0 (by linarith)))
        (by positivity)) (by positivity)
    · have hm : 2 * 2 ^ 2 ≤ 6 + 2 * (j + 1) := by omega
      have h1' : γ ≤ 2 / (((6 + 2 * (j + 1) : ℕ) : ℝ) - 2 + ((2 : ℕ) : ℝ) ^ 2) := by
        refine h1.trans (le_of_eq ?_)
        push_cast
        ring_nf
      have h := next_le_envelope 2 le_rfl (6 + 2 * (j + 1)) hm γ h0 h1'
      refine h.trans (le_of_eq ?_)
      push_cast
      ring_nf

/-- Every subroutine of the chain at the gap `2`: `R(2 + 2 j, γ, j)` with `0 ≤ γ ≤ 1`. -/
theorem R_gapTwo_all [Fintype ι] [DecidableEq ι] {χ : X → ι → ℝ} (hχ : IsSign χ)
    {f : X → Bool} (hf : IsUnb χ f 2) (j : ℕ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ R χ f (2 + 2 * j) γ j := by
  rcases j with _ | _ | j
  · exact ⟨0, le_rfl, by norm_num, R_two hχ hf⟩
  · exact ⟨1 / 9, by norm_num, by norm_num, R_four_gapTwo hχ hf⟩
  · obtain ⟨γ, h0, h1, hR⟩ := R_gapTwo_env hχ hf j
    refine ⟨γ, h0, h1.trans ((div_le_one (by positivity)).2 ?_), ?_⟩
    · push_cast
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    · rwa [show 2 + 2 * (j + 1 + 1) = 6 + 2 * j by omega]

/-- **The column `d = 2`**: the main routine `U(2 + 2 j, 2 + j - 1)` for every `j`. -/
theorem U_column_two : ∀ j : ℕ, ∀ (X ι : Type) [Fintype ι] (χ : X → ι → ℝ)
    (f : X → Bool), IsSign χ → IsUnb χ f 2 → U χ f (2 + 2 * j) (2 + j - 1) := by
  intro j X ι _ χ f hχ hf
  classical
  induction j with
  | zero => exact U_equality hχ hf (by norm_num)
  | succ j ih =>
    obtain ⟨γ, -, h1, hR⟩ := R_gapTwo_all hχ hf (j + 1)
    have hU : U χ f (2 + 2 * (j + 1) - 2) (j + 1) := by
      rw [show 2 + 2 * (j + 1) - 2 = 2 + 2 * j by omega]
      rwa [show 2 + j - 1 = j + 1 by omega] at ih
    rw [show 2 + (j + 1) - 1 = j + 1 + 1 by omega]
    exact U_succ hχ (m := 2 + 2 * (j + 1)) (by omega) h1 hR hU

end ExactGapFamilyTwo
