import RationalPlateauGap.Surd

/-!
# The left endpoint as a quadratic surd with explicit height

With `T = tr A > 2`, `D = T² - 4`, `s = √D`: `ρ(A)⁻¹ = (T - s)/2`, `ρ(A) - ρ(A)⁻¹ = s`,
`tr (B₁ P) = (tr (B₁ A) - ρ(A)⁻¹ tr B₁) / s`, and

  `e · 2^{q+q₁} D^q = (2m - τT + τ s)^q (T - s)^{q₁} s^q`,

the image under `ℤ√D → ℝ`, `√D ↦ s`, of `z = (2m - τT + τ√D)^q (T - √D)^{q₁} (√D)^q`. The weight
`wt T` bounds both coordinates of `z` by `(8 σ⁴)^q` (`core`).
-/

set_option autoImplicit false

namespace RationalPlateauGap

open Matrix

/-- `ρ⁻¹ = (T - √(T² - 4)) / 2` for `T = tr A > 2`. -/
theorem perronRoot_inv (A : Mat) (hT : 2 < A.trace) :
    (perronRoot A)⁻¹ = ((A.trace : ℝ) - Real.sqrt ((A.trace : ℝ) ^ 2 - 4)) / 2 := by
  have hT' : (2 : ℝ) < A.trace := by exact_mod_cast hT
  have hD : 0 ≤ (A.trace : ℝ) ^ 2 - 4 := by nlinarith
  have hs := Real.mul_self_sqrt hD
  refine (eq_inv_of_mul_eq_one_right ?_).symm
  unfold perronRoot
  linear_combination (-1 / 4 : ℝ) * hs

/-- `ρ - ρ⁻¹ = √(T² - 4)`. -/
theorem perronRoot_sub_inv (A : Mat) (hT : 2 < A.trace) :
    perronRoot A - (perronRoot A)⁻¹ = Real.sqrt ((A.trace : ℝ) ^ 2 - 4) := by
  rw [perronRoot_inv A hT]; unfold perronRoot; ring

/-- `tr (B₁ P) = (tr (B₁ A) - ρ⁻¹ tr B₁) / √(T² - 4)`. -/
theorem trace_mul_perronProj (B₁ B₂ : Mat) (hT : 2 < (B₁ * B₂).trace) :
    (B₁.map (Int.cast : ℤ → ℝ) * perronProj (B₁ * B₂)).trace =
      (((B₁ * (B₁ * B₂)).trace : ℝ) -
        (((B₁ * B₂).trace : ℝ) - Real.sqrt (((B₁ * B₂).trace : ℝ) ^ 2 - 4)) / 2 * B₁.trace) /
        Real.sqrt (((B₁ * B₂).trace : ℝ) ^ 2 - 4) := by
  unfold perronProj
  rw [perronRoot_sub_inv _ hT, perronRoot_inv _ hT]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
  simp
  ring

/-- The left endpoint in `ℚ(√D)`:
`e · 2^{q+q₁} (T² - 4)^q = (2m - τT + τ s)^q (T - s)^{q₁} s^q`, `m = tr (B₁ A)`, `τ = tr B₁`,
`s = √(T² - 4)`. -/
theorem leftEndpoint_mul (B₁ B₂ : Mat) (hT : 2 < (B₁ * B₂).trace) (q q₁ : ℕ) :
    leftEndpoint B₁ B₂ q q₁ * (2 ^ (q + q₁) * (((B₁ * B₂).trace : ℝ) ^ 2 - 4) ^ q) =
      (2 * ((B₁ * (B₁ * B₂)).trace : ℝ) - B₁.trace * (B₁ * B₂).trace +
          B₁.trace * Real.sqrt (((B₁ * B₂).trace : ℝ) ^ 2 - 4)) ^ q *
        (((B₁ * B₂).trace : ℝ) - Real.sqrt (((B₁ * B₂).trace : ℝ) ^ 2 - 4)) ^ q₁ *
        Real.sqrt (((B₁ * B₂).trace : ℝ) ^ 2 - 4) ^ q := by
  have hT' : (2 : ℝ) < (B₁ * B₂).trace := by exact_mod_cast hT
  have hD : 0 ≤ ((B₁ * B₂).trace : ℝ) ^ 2 - 4 := by nlinarith
  have hs2 := Real.sq_sqrt hD
  have hspos : 0 < Real.sqrt (((B₁ * B₂).trace : ℝ) ^ 2 - 4) := Real.sqrt_pos.2 (by nlinarith)
  unfold leftEndpoint
  rw [trace_mul_perronProj _ _ hT, div_eq_mul_inv _ (perronRoot _ ^ q₁), ← inv_pow,
    perronRoot_inv _ hT]
  set s := Real.sqrt (((B₁ * B₂).trace : ℝ) ^ 2 - 4)
  set T : ℝ := ((B₁ * B₂).trace : ℝ)
  set m : ℝ := ((B₁ * (B₁ * B₂)).trace : ℝ)
  set τ : ℝ := (B₁.trace : ℝ)
  rw [← hs2]
  calc ((m - (T - s) / 2 * τ) / s) ^ q * ((T - s) / 2) ^ q₁ * (2 ^ (q + q₁) * (s ^ 2) ^ q)
      = ((m - (T - s) / 2 * τ) / s * s ^ 2 * 2) ^ q * ((T - s) / 2 * 2) ^ q₁ := by
        rw [mul_pow, mul_pow, mul_pow, pow_add]; ring
    _ = ((2 * m - τ * T + τ * s) * s) ^ q * (T - s) ^ q₁ := by
        congr 2
        · field_simp
          ring
        · ring
    _ = _ := by rw [mul_pow]; ring

/-- The core: the left endpoint is `(x + y s) / M` with integers `x, y, M`, `0 < M ≤ H`,
`|x| + |y| T ≤ H`, `H = (8 σ⁴)^q`. -/
theorem core (B₁ B₂ : Mat) (h₁ : ∀ i j, (1 : Mat) i j ≤ B₁ i j)
    (h₂ : ∀ i j, (1 : Mat) i j ≤ B₂ i j) (hT : 2 < (B₁ * B₂).trace) (q q₁ : ℕ) (hq : q₁ ≤ q) :
    ∃ x y M : ℤ, 0 < M ∧ M ≤ heightScale (B₁ * B₂) q ∧
      |x| + |y| * (B₁ * B₂).trace ≤ heightScale (B₁ * B₂) q ∧
      leftEndpoint B₁ B₂ q q₁ = (x + y * Real.sqrt (((B₁ * B₂).trace : ℝ) ^ 2 - 4)) / M := by
  obtain ⟨hτ0, hτ, hm0, hm, hT0, hTσ⟩ := entry_bounds B₁ B₂ h₁ h₂
  have hle := leftEndpoint_mul B₁ B₂ hT q q₁
  set T := (B₁ * B₂).trace with hTdef
  set σ := entrySum (B₁ * B₂)
  set m := (B₁ * (B₁ * B₂)).trace
  set τ := B₁.trace
  have hσ1 : 1 ≤ σ := by linarith
  set D : ℤ := T ^ 2 - 4 with hDdef
  have hD0 : 0 < D := by nlinarith
  have hDT : D ≤ T ^ 2 := by linarith
  have hDσ : D ≤ σ ^ 2 := by nlinarith
  set s := Real.sqrt ((T : ℝ) ^ 2 - 4) with hsdef
  have hT2 : (2 : ℝ) < T := by exact_mod_cast hT
  have hss : s * s = ((D : ℤ) : ℝ) := by
    rw [hsdef, Real.mul_self_sqrt (by nlinarith)]
    simp only [hDdef]; push_cast; ring
  let φ : ℤ√D →+* ℝ := Zsqrtd.lift ⟨s, hss⟩
  have hφ : ∀ z : ℤ√D, φ z = z.re + z.im * s := fun z => Zsqrtd.lift_apply_apply _ _
  let a : ℤ√D := ⟨2 * m - τ * T, τ⟩
  let b : ℤ√D := ⟨T, -1⟩
  let c : ℤ√D := ⟨0, 1⟩
  let z : ℤ√D := a ^ q * b ^ q₁ * c ^ q
  have hMpos : 0 < (2 : ℤ) ^ (q + q₁) * D ^ q := by positivity
  refine ⟨z.re, z.im, 2 ^ (q + q₁) * D ^ q, hMpos, ?_, ?_, ?_⟩
  · -- the denominator
    have h1 : (2 : ℤ) ^ (q + q₁) ≤ 2 ^ q * 2 ^ q := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : D ^ q ≤ (σ ^ 2) ^ q := pow_le_pow_left₀ hD0.le hDσ q
    have h3 : (4 * σ ^ 2) ≤ 8 * σ ^ 4 := by nlinarith
    calc (2 : ℤ) ^ (q + q₁) * D ^ q ≤ 2 ^ q * 2 ^ q * (σ ^ 2) ^ q :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (4 * σ ^ 2) ^ q := by rw [← mul_pow, ← mul_pow]; ring
      _ ≤ (8 * σ ^ 4) ^ q := pow_le_pow_left₀ (by positivity) h3 q
  · -- the weight
    have hw0 : ∀ w : ℤ√D, 0 ≤ wt T w := fun w => by unfold wt; positivity
    have hw : wt T z ≤ wt T a ^ q * wt T b ^ q₁ * wt T c ^ q := by
      calc wt T z ≤ wt T (a ^ q * b ^ q₁) * wt T (c ^ q) := wt_mul hT0 hD0.le hDT _ _
        _ ≤ (wt T (a ^ q) * wt T (b ^ q₁)) * wt T c ^ q :=
          mul_le_mul (wt_mul hT0 hD0.le hDT _ _) (wt_pow hT0 hD0.le hDT _ _) (hw0 _)
            (mul_nonneg (hw0 _) (hw0 _))
        _ ≤ (wt T a ^ q * wt T b ^ q₁) * wt T c ^ q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (wt_pow hT0 hD0.le hDT _ _) (wt_pow hT0 hD0.le hDT _ _) (hw0 _)
              (pow_nonneg (hw0 _) _)) (pow_nonneg (hw0 _) _)
    have ha : wt T a ≤ 4 * σ ^ 2 := by
      change |2 * m - τ * T| + |τ| * T ≤ 4 * σ ^ 2
      rw [abs_of_nonneg hτ0]
      have : |2 * m - τ * T| ≤ 2 * m + τ * T := by
        rw [abs_le]; constructor <;> nlinarith
      nlinarith
    have hb : wt T b ≤ 2 * σ := by
      change |T| + |(-1 : ℤ)| * T ≤ 2 * σ
      rw [abs_of_nonneg hT0]; simp; linarith
    have hc : wt T c ≤ σ := by
      change |(0 : ℤ)| + |(1 : ℤ)| * T ≤ σ
      simp; linarith
    calc |z.re| + |z.im| * T = wt T z := rfl
      _ ≤ wt T a ^ q * wt T b ^ q₁ * wt T c ^ q := hw
      _ ≤ (4 * σ ^ 2) ^ q * (2 * σ) ^ q * σ ^ q :=
          mul_le_mul
            (mul_le_mul (pow_le_pow_left₀ (hw0 _) ha q)
              ((pow_le_pow_left₀ (hw0 _) hb q₁).trans (pow_le_pow_right₀ (by linarith) hq))
              (pow_nonneg (hw0 _) _) (by positivity))
            (pow_le_pow_left₀ (hw0 _) hc q) (pow_nonneg (hw0 _) _) (by positivity)
      _ = (8 * σ ^ 4) ^ q := by rw [← mul_pow, ← mul_pow]; ring
  · -- the value
    have hM : ((2 ^ (q + q₁) * D ^ q : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
    rw [eq_div_iff hM, ← hφ]
    have : φ z = φ a ^ q * φ b ^ q₁ * φ c ^ q := by simp [z, map_mul, map_pow]
    rw [this, hφ, hφ, hφ]
    simp only [a, b, c]
    push_cast [hDdef]
    rw [hle]
    ring

end RationalPlateauGap
