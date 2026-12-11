import RationalPlateauGap.Gap
import RationalPlateauGap.Core

/-!
# Height and exclusion at the left endpoint

From `core`: `e = (x + y s)/M`, its conjugate `e' = (x - y s)/M`, and the integer polynomial
`M² X² - 2xM X + (x² - D y²) = M² (X - e)(X - e')`, `D = T² - 4`. Its coefficients are at most
`2 H²`. A rational `a/b ≠ e` either is not a root, and then `rat_quadratic_gap` gives
`|a/b - e| ≥ 1 / (3 b² H²)`, or it is `e' ≠ e`, and then `|a/b - e| = 2|y| s / M ≥ 2/M`.
-/

set_option autoImplicit false

namespace RationalPlateauGap

/-- The factorization of the quadratic of the left endpoint. -/
theorem quadratic_factor (x y M : ℤ) (hM : 0 < M) (s D : ℝ) (hs : s ^ 2 = D) (X : ℝ) :
    ((M ^ 2 : ℤ) : ℝ) * X ^ 2 + ((-2 * x * M : ℤ) : ℝ) * X + (x ^ 2 - D * y ^ 2) =
      ((M ^ 2 : ℤ) : ℝ) * (X - (x + y * s) / M) * (X - (x - y * s) / M) := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  push_cast
  field_simp
  rw [← hs]
  ring

theorem heightStatement : HeightStatement := by
  intro B₁ B₂ h₁ h₂ _ _ hT q q₁ hq
  obtain ⟨x, y, M, hM0, hMH, hw, he⟩ := core B₁ B₂ h₁ h₂ hT q q₁ hq
  obtain ⟨-, -, -, -, hT0, -⟩ := entry_bounds B₁ B₂ h₁ h₂
  set T := (B₁ * B₂).trace
  set H := heightScale (B₁ * B₂) q
  have hT2 : (2 : ℝ) < T := by exact_mod_cast hT
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (T : ℝ) ^ 2 - 4 by nlinarith)
  have hx : |x| ≤ H := by nlinarith [abs_nonneg y]
  have hyT : |y| * T ≤ H := by nlinarith [abs_nonneg x]
  have hH0 : 0 ≤ H := by linarith
  refine ⟨M ^ 2, -2 * x * M, x ^ 2 - (T ^ 2 - 4) * y ^ 2, by positivity, ?_, ?_, ?_, ?_⟩
  · have := quadratic_factor x y M hM0 _ _ hs (leftEndpoint B₁ B₂ q q₁)
    rw [← he, sub_self, mul_zero, zero_mul] at this
    rw [← this]
    push_cast
    ring
  · rw [abs_of_nonneg (by positivity)]
    nlinarith
  · rw [abs_mul, abs_mul, abs_of_pos hM0]
    norm_num
    nlinarith [abs_nonneg x]
  · have hx2 : x ^ 2 ≤ H ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy2 : (T ^ 2 - 4) * y ^ 2 ≤ H ^ 2 := by
      have : (|y| * T) ^ 2 ≤ H ^ 2 := pow_le_pow_left₀ (by positivity) hyT 2
      nlinarith [sq_abs y, sq_nonneg y]
    have hD0 : 0 ≤ (T ^ 2 - 4) * y ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg y)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x]

theorem exclusionStatement : ExclusionStatement := by
  intro B₁ B₂ h₁ h₂ _ _ hT q q₁ hq a b hb hlt
  obtain ⟨x, y, M, hM0, hMH, hw, he⟩ := core B₁ B₂ h₁ h₂ hT q q₁ hq
  obtain ⟨-, -, -, -, hT0, -⟩ := entry_bounds B₁ B₂ h₁ h₂
  set T := (B₁ * B₂).trace
  set H := heightScale (B₁ * B₂) q
  set e := leftEndpoint B₁ B₂ q q₁
  set s := Real.sqrt ((T : ℝ) ^ 2 - 4) with hsdef
  have hT2 : (2 : ℝ) < T := by exact_mod_cast hT
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ (T : ℝ) ^ 2 - 4 by nlinarith)
  rw [← hsdef] at hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hT3 : (3 : ℝ) ≤ T := by exact_mod_cast (show (3 : ℤ) ≤ T by omega)
  have hs1 : 1 ≤ s := by nlinarith
  have hsT : s ≤ T := by nlinarith
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM0
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hMHr : (M : ℝ) ≤ H := by exact_mod_cast hMH
  have hH1 : (1 : ℝ) ≤ H := hM1.trans hMHr
  have hyH : |(y : ℝ)| * s ≤ H := by
    have : (|y| * T : ℤ) ≤ H := by nlinarith [abs_nonneg x]
    have h' : (|(y : ℝ)| * T) ≤ H := by exact_mod_cast this
    nlinarith [abs_nonneg (y : ℝ)]
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hee' : e - (x - y * s) / M = 2 * y * s / M := by
    rw [he]; field_simp; ring
  set t : ℝ := (a : ℝ) / b
  set e' : ℝ := (x - y * s) / M
  have hδ : 1 / (3 * (b : ℝ) ^ 2 * (H : ℝ) ^ 2) ≤ 1 / M := by
    apply one_div_le_one_div_of_le hMr
    nlinarith [mul_le_mul hbr hbr zero_le_one (by linarith), mul_le_mul hH1 hH1 zero_le_one
      (by linarith)]
  by_contra hne
  have hfac := quadratic_factor x y M hM0 s ((T : ℝ) ^ 2 - 4) hs
  rw [← he] at hfac
  by_cases hroot : M ^ 2 * a ^ 2 + (-2 * x * M) * a * b + (x ^ 2 - (T ^ 2 - 4) * y ^ 2) * b ^ 2 = 0
  · -- `t` is a root, hence `t = e'`, and `e' ≠ e`
    have hb0 : (b : ℝ) ≠ 0 := by positivity
    have hz : ((M ^ 2 : ℤ) : ℝ) * (t - e) * (t - e') = 0 := by
      rw [← hfac t]
      have : ((M ^ 2 * a ^ 2 + (-2 * x * M) * a * b + (x ^ 2 - (T ^ 2 - 4) * y ^ 2) * b ^ 2 : ℤ)
        : ℝ) = 0 := by exact_mod_cast hroot
      push_cast at this ⊢
      simp only [t]
      field_simp
      linear_combination this
    have hM2 : ((M ^ 2 : ℤ) : ℝ) ≠ 0 := by positivity
    rcases mul_eq_zero.1 hz with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact hM2 h
      · exact hne (sub_eq_zero.1 h)
    · have ht : t = e' := sub_eq_zero.1 h
      rw [ht, abs_sub_comm, hee'] at hlt
      have hy : y ≠ 0 := by
        rintro rfl
        apply hne; rw [ht, ← sub_eq_zero, ← neg_sub, hee']; simp
      have hy1 : (1 : ℝ) ≤ |(y : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hy
      have : 2 / (M : ℝ) ≤ |2 * y * s / M| := by
        rw [abs_div, abs_of_pos hMr, abs_mul, abs_mul, abs_of_nonneg hs0]
        apply div_le_div_of_nonneg_right _ hMr.le
        norm_num
        nlinarith
      have h2 : 1 / (M : ℝ) < 2 / M := by
        apply div_lt_div_of_pos_right (by norm_num) hMr
      linarith
  · -- `t` is not a root: the Liouville gap
    have hgap := rat_quadratic_gap (e := e) (e' := e') hb
      (fun X => by have h := hfac X; push_cast at h ⊢; exact h) hroot
    have hlt1 : |t - e| < 1 := lt_of_lt_of_le hlt (hδ.trans (by
      rw [div_le_one hMr]; exact hM1))
    have he'b : |t - e'| ≤ 1 + 2 * |(y : ℝ)| * s / M := by
      have : t - e' = (t - e) + (e - e') := by ring
      rw [this, hee']
      calc |t - e + 2 * y * s / M| ≤ |t - e| + |2 * y * s / M| := abs_add_le _ _
        _ ≤ 1 + 2 * |(y : ℝ)| * s / M := by
          rw [abs_div, abs_of_pos hMr, abs_mul, abs_mul, abs_of_nonneg hs0]
          norm_num
          linarith
    have hM2 : |((M ^ 2 : ℤ) : ℝ)| = (M : ℝ) ^ 2 := by
      push_cast; exact abs_of_nonneg (by positivity)
    rw [hM2] at hgap
    have hkey : (M : ℝ) ^ 2 * |t - e'| ≤ 3 * (H : ℝ) ^ 2 := by
      calc (M : ℝ) ^ 2 * |t - e'| ≤ (M : ℝ) ^ 2 * (1 + 2 * |(y : ℝ)| * s / M) :=
            mul_le_mul_of_nonneg_left he'b (by positivity)
        _ = (M : ℝ) ^ 2 + 2 * M * (|(y : ℝ)| * s) := by field_simp
        _ ≤ (H : ℝ) ^ 2 + 2 * H * H := by
            gcongr
        _ = 3 * (H : ℝ) ^ 2 := by ring
    have h3 : 1 ≤ (b : ℝ) ^ 2 * |t - e| * (3 * (H : ℝ) ^ 2) := by
      calc (1 : ℝ) ≤ (b : ℝ) ^ 2 * (M : ℝ) ^ 2 * |t - e| * |t - e'| := hgap
        _ = (b : ℝ) ^ 2 * |t - e| * ((M : ℝ) ^ 2 * |t - e'|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hkey (by positivity)
    have hpos : 0 < 3 * (b : ℝ) ^ 2 * (H : ℝ) ^ 2 := by positivity
    rw [lt_div_iff₀ hpos] at hlt
    nlinarith

/-- The main theorem. -/
theorem main : Statement := ⟨gapStatement, heightStatement, exclusionStatement⟩

end RationalPlateauGap
