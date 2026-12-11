import RationalPlateauGap.Statement

/-!
# Weights on `ℤ√d` and entry bounds

`wt T z = |re z| + |im z| T` is submultiplicative on `ℤ√d` when `0 ≤ d ≤ T²`; it bounds both
coordinates of a product of powers by the product of the powers of the weights. For integer
matrices `B₁, B₂ ≥ I` the traces entering the left endpoint are bounded by the sum `σ` of the
entries of `A = B₁ B₂`.
-/

set_option autoImplicit false

namespace RationalPlateauGap

open Matrix

/-- The weight `|re z| + |im z| T` on `ℤ√d`; submultiplicative when `0 ≤ d ≤ T²`. -/
def wt {d : ℤ} (T : ℤ) (z : ℤ√d) : ℤ := |z.re| + |z.im| * T

theorem wt_mul {d T : ℤ} (hT : 0 ≤ T) (hd0 : 0 ≤ d) (hd : d ≤ T ^ 2) (z w : ℤ√d) :
    wt T (z * w) ≤ wt T z * wt T w := by
  simp only [wt, Zsqrtd.re_mul, Zsqrtd.im_mul]
  have h1 : |z.re * w.re + d * z.im * w.im| ≤ |z.re| * |w.re| + d * (|z.im| * |w.im|) := by
    calc _ ≤ |z.re * w.re| + |d * z.im * w.im| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hd0]; ring
  have h2 : |z.re * w.im + z.im * w.re| ≤ |z.re| * |w.im| + |z.im| * |w.re| := by
    calc _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul]
  have h3 : d * (|z.im| * |w.im|) ≤ T ^ 2 * (|z.im| * |w.im|) :=
    mul_le_mul_of_nonneg_right hd (by positivity)
  have h4 := mul_le_mul_of_nonneg_right h2 hT
  nlinarith

theorem wt_pow {d T : ℤ} (hT : 0 ≤ T) (hd0 : 0 ≤ d) (hd : d ≤ T ^ 2) (z : ℤ√d) (n : ℕ) :
    wt T (z ^ n) ≤ wt T z ^ n := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    calc wt T (z ^ n * z) ≤ wt T (z ^ n) * wt T z := wt_mul hT hd0 hd _ _
      _ ≤ wt T z ^ n * wt T z :=
        mul_le_mul_of_nonneg_right ih (by unfold wt; positivity)

/-- Entry bounds for `B₁, B₂ ≥ I`: with `A = B₁ B₂` and `σ` the sum of the entries of `A`,
`0 ≤ tr B₁ ≤ σ`, `0 ≤ tr (B₁ A) ≤ σ²`, `0 ≤ tr A ≤ σ`. -/
theorem entry_bounds (B₁ B₂ : Mat) (h₁ : ∀ i j, (1 : Mat) i j ≤ B₁ i j)
    (h₂ : ∀ i j, (1 : Mat) i j ≤ B₂ i j) :
    0 ≤ B₁.trace ∧ B₁.trace ≤ entrySum (B₁ * B₂) ∧
    0 ≤ (B₁ * (B₁ * B₂)).trace ∧ (B₁ * (B₁ * B₂)).trace ≤ entrySum (B₁ * B₂) ^ 2 ∧
    0 ≤ (B₁ * B₂).trace ∧ (B₁ * B₂).trace ≤ entrySum (B₁ * B₂) := by
  have a00 : 1 ≤ B₁ 0 0 := by simpa using h₁ 0 0
  have a01 : 0 ≤ B₁ 0 1 := by simpa using h₁ 0 1
  have a10 : 0 ≤ B₁ 1 0 := by simpa using h₁ 1 0
  have a11 : 1 ≤ B₁ 1 1 := by simpa using h₁ 1 1
  have b00 : 1 ≤ B₂ 0 0 := by simpa using h₂ 0 0
  have b01 : 0 ≤ B₂ 0 1 := by simpa using h₂ 0 1
  have b10 : 0 ≤ B₂ 1 0 := by simpa using h₂ 1 0
  have b11 : 1 ≤ B₂ 1 1 := by simpa using h₂ 1 1
  set A := B₁ * B₂ with hA
  have e00 : A 0 0 = B₁ 0 0 * B₂ 0 0 + B₁ 0 1 * B₂ 1 0 := by simp [hA, Matrix.mul_apply]
  have e01 : A 0 1 = B₁ 0 0 * B₂ 0 1 + B₁ 0 1 * B₂ 1 1 := by simp [hA, Matrix.mul_apply]
  have e10 : A 1 0 = B₁ 1 0 * B₂ 0 0 + B₁ 1 1 * B₂ 1 0 := by simp [hA, Matrix.mul_apply]
  have e11 : A 1 1 = B₁ 1 0 * B₂ 0 1 + B₁ 1 1 * B₂ 1 1 := by simp [hA, Matrix.mul_apply]
  have c00 : B₁ 0 0 ≤ A 0 0 := by rw [e00]; nlinarith
  have c01 : B₁ 0 1 ≤ A 0 1 := by rw [e01]; nlinarith
  have c10 : B₁ 1 0 ≤ A 1 0 := by rw [e10]; nlinarith
  have c11 : B₁ 1 1 ≤ A 1 1 := by rw [e11]; nlinarith
  have hm : (B₁ * A).trace = B₁ 0 0 * A 0 0 + B₁ 0 1 * A 1 0 + B₁ 1 0 * A 0 1 + B₁ 1 1 * A 1 1 := by
    simp [Matrix.trace_fin_two, Matrix.mul_apply]; ring
  have ht1 : B₁.trace = B₁ 0 0 + B₁ 1 1 := Matrix.trace_fin_two _
  have htA : A.trace = A 0 0 + A 1 1 := Matrix.trace_fin_two _
  have hs : entrySum A = A 0 0 + A 0 1 + A 1 0 + A 1 1 := rfl
  rw [hm, ht1, htA, hs]
  refine ⟨by linarith, by linarith, ?_, ?_, by linarith, by linarith⟩
  · have q1 := mul_nonneg (show 0 ≤ B₁ 0 0 by linarith) (show 0 ≤ A 0 0 by linarith)
    have q2 := mul_nonneg (show 0 ≤ B₁ 0 1 by linarith) (show 0 ≤ A 1 0 by linarith)
    have q3 := mul_nonneg (show 0 ≤ B₁ 1 0 by linarith) (show 0 ≤ A 0 1 by linarith)
    have q4 := mul_nonneg (show 0 ≤ B₁ 1 1 by linarith) (show 0 ≤ A 1 1 by linarith)
    linarith
  set σ := A 0 0 + A 0 1 + A 1 0 + A 1 1
  have p1 : B₁ 0 0 * A 0 0 ≤ σ * A 0 0 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have p2 : B₁ 0 1 * A 1 0 ≤ σ * A 1 0 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have p3 : B₁ 1 0 * A 0 1 ≤ σ * A 0 1 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have p4 : B₁ 1 1 * A 1 1 ≤ σ * A 1 1 := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

end RationalPlateauGap
