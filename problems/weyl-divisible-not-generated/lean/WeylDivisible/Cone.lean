import WeylDivisible.Generators

/-! # The inequality for circulant Markov dynamics

For `z` in the cone `Re (ω z) ≥ 0`, `Re (ω² z) ≥ 0` the number `λ = e^z` is the nontrivial
eigenvalue of the circulant with first row `p_k = (1 + 2 Re (ω^{-k} λ)) / 3`; the cone consists of
`β (ω - 1) + γ (ω² - 1)` with `β, γ ≥ 0`. Along `e^{tz}` one has `2 p_0 p_2 ≥ p_1²` and
`2 p_0 p_1 ≥ p_2²`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace WeylDivisible

/-- The system `a' = -(β+γ) a + β c + γ b`, `b' = β a + γ c - (β+γ) b`, `c' = β b + γ a - (β+γ) c`,
i.e. `p' = p * (β δ₁ + γ δ₂ - (β+γ) δ₀)` on `ℤ/3`, keeps `2ac - b² ≥ 0`. -/
theorem quadratic_nonneg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {a b c : ℝ → ℝ}
    (ha : ∀ t, HasDerivAt a (β * c t + γ * b t - (β + γ) * a t) t)
    (hb : ∀ t, HasDerivAt b (β * a t + γ * c t - (β + γ) * b t) t)
    (hc : ∀ t, HasDerivAt c (β * b t + γ * a t - (β + γ) * c t) t)
    (h0 : 0 ≤ 2 * a 0 * c 0 - b 0 ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 2 * a t * c t - b t ^ 2 := by
  have hG : ∀ s, HasDerivAt
      (fun s => Real.exp (2 * (β + γ) * s) * (2 * a s * c s - b s ^ 2))
      (Real.exp (2 * (β + γ) * s) * (2 * β * c s ^ 2 + 2 * γ * a s ^ 2)) s := by
    intro s
    have he : HasDerivAt (fun s => Real.exp (2 * (β + γ) * s))
        (Real.exp (2 * (β + γ) * s) * (2 * (β + γ))) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * (β + γ))).exp
    have hF := (((ha s).const_mul 2).mul (hc s)).sub ((hb s).pow 2)
    refine (he.mul hF).congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    push_cast
    ring
  have hmono : Monotone (fun s => Real.exp (2 * (β + γ) * s) * (2 * a s * c s - b s ^ 2)) :=
    monotone_of_deriv_nonneg (fun s => (hG s).differentiableAt) fun s => by
      rw [(hG s).deriv]; positivity
  have := hmono ht
  simp only [mul_zero, Real.exp_zero, one_mul] at this
  exact nonneg_of_mul_nonneg_right (h0.trans this) (Real.exp_pos _)

/-- The cone of the eigenvalues of circulant Markov generators of size three. -/
def cone : Set ℂ := {z | 0 ≤ (ω * z).re ∧ 0 ≤ (ω ^ 2 * z).re}

/-- The entries of the circulant with eigenvalues `1, λ, conj λ`. -/
noncomputable def entry (n : ℕ) (z : ℂ) : ℝ := (1 + 2 * (ω ^ n * z).re) / 3

theorem cone_add {z w : ℂ} (hz : z ∈ cone) (hw : w ∈ cone) : z + w ∈ cone := by
  constructor
  · rw [mul_add, Complex.add_re]; exact add_nonneg hz.1 hw.1
  · rw [mul_add, Complex.add_re]; exact add_nonneg hz.2 hw.2

theorem zero_mem_cone : (0 : ℂ) ∈ cone := by simp [cone]

theorem ω_re : ω.re = -1 / 2 := by
  have h1 : (ω + star ω).re = -1 := by
    rw [star_ω, ω_sq]; simp
  rw [Complex.add_re, Complex.star_def, Complex.conj_re] at h1
  linarith

theorem ω_im_sq : ω.im ^ 2 = 3 / 4 := by
  have h : Complex.normSq ω = 1 := by
    rw [Complex.normSq_eq_norm_sq, ω_primitive.norm'_eq_one (by norm_num)]; norm_num
  rw [Complex.normSq_apply, ω_re] at h
  nlinarith

theorem ω_sq_re : (ω ^ 2).re = -1 / 2 := by
  rw [← star_ω, Complex.star_def, Complex.conj_re, ω_re]

theorem ω_sq_im : (ω ^ 2).im = -ω.im := by
  rw [← star_ω, Complex.star_def, Complex.conj_im]

/-- `p_0 = entry 0`, `p_1 = entry 2`, `p_2 = entry 1` along `e^{tz}`. -/
theorem entry_exp {z : ℂ} (hz : z ∈ cone) :
    0 ≤ 2 * entry 0 (Complex.exp z) * entry 1 (Complex.exp z) - entry 2 (Complex.exp z) ^ 2 ∧
      0 ≤ 2 * entry 0 (Complex.exp z) * entry 2 (Complex.exp z) - entry 1 (Complex.exp z) ^ 2 := by
  have hd : ∀ (n : ℕ) (t : ℝ), HasDerivAt (fun t : ℝ => entry n (Complex.exp (t * z)))
      ((2 * (ω ^ n * (z * Complex.exp (t * z))).re) / 3) t := by
    intro n t
    have h1 : HasDerivAt (fun t : ℝ => ω ^ n * Complex.exp (t * z))
        (ω ^ n * (z * Complex.exp (t * z))) t := by
      have h0 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
      have := h0.cexp.const_mul (ω ^ n)
      rwa [mul_comm (Complex.exp _)] at this
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    exact ((h2.const_mul 2).const_add 1).div_const 3
  have e0 : ∀ n, entry n (Complex.exp ((0 : ℝ) * z)) = (1 + 2 * (ω ^ n).re) / 3 := by
    intro n; simp [entry]
  have i2 := ω_im_sq
  have r1 := ω_re
  have r2 := ω_sq_re
  have r3 := ω_sq_im
  obtain ⟨h1, h2⟩ := hz
  rw [Complex.mul_re] at h1 h2
  rw [r2, r3] at h2
  rw [r1] at h1
  -- `β = (2/3) Re (ω² z)`, `γ = (2/3) Re (ω z)`
  constructor
  · have := quadratic_nonneg (β := 2 / 3 * (-1 / 2 * z.re - -ω.im * z.im))
      (γ := 2 / 3 * (-1 / 2 * z.re - ω.im * z.im)) (by linarith) (by linarith)
      (a := fun t => entry 0 (Complex.exp (t * z))) (b := fun t => entry 2 (Complex.exp (t * z)))
      (c := fun t => entry 1 (Complex.exp (t * z)))
      (fun t => by
        convert hd 0 t using 1
        simp only [entry, pow_zero, pow_one, one_mul, Complex.mul_re, Complex.mul_im, r1, r2, r3]
        linear_combination ((-8 / 9 : ℝ) * z.im * (Complex.exp (t * z)).im) * i2)
      (fun t => by
        convert hd 2 t using 1
        simp only [entry, pow_zero, pow_one, one_mul, Complex.mul_re, Complex.mul_im, r1, r2, r3]
        linear_combination ((4 / 9 : ℝ) * z.im * (Complex.exp (t * z)).im) * i2)
      (fun t => by
        convert hd 1 t using 1
        simp only [entry, pow_zero, pow_one, one_mul, Complex.mul_re, Complex.mul_im, r1, r2, r3]
        linear_combination ((4 / 9 : ℝ) * z.im * (Complex.exp (t * z)).im) * i2)
      (by rw [e0, e0, e0, pow_zero, pow_one, r1, r2]; norm_num) zero_le_one
    simpa using this
  · have := quadratic_nonneg (β := 2 / 3 * (-1 / 2 * z.re - ω.im * z.im))
      (γ := 2 / 3 * (-1 / 2 * z.re - -ω.im * z.im)) (by linarith) (by linarith)
      (a := fun t => entry 0 (Complex.exp (t * z))) (b := fun t => entry 1 (Complex.exp (t * z)))
      (c := fun t => entry 2 (Complex.exp (t * z)))
      (fun t => by
        convert hd 0 t using 1
        simp only [entry, pow_zero, pow_one, one_mul, Complex.mul_re, Complex.mul_im, r1, r2, r3]
        linear_combination ((-8 / 9 : ℝ) * z.im * (Complex.exp (t * z)).im) * i2)
      (fun t => by
        convert hd 1 t using 1
        simp only [entry, pow_zero, pow_one, one_mul, Complex.mul_re, Complex.mul_im, r1, r2, r3]
        linear_combination ((4 / 9 : ℝ) * z.im * (Complex.exp (t * z)).im) * i2)
      (fun t => by
        convert hd 2 t using 1
        simp only [entry, pow_zero, pow_one, one_mul, Complex.mul_re, Complex.mul_im, r1, r2, r3]
        linear_combination ((4 / 9 : ℝ) * z.im * (Complex.exp (t * z)).im) * i2)
      (by rw [e0, e0, e0, pow_zero, pow_one, r1, r2]; norm_num) zero_le_one
    simpa using this

/-- The condition on the eigenvalue, closed. -/
def Good (z : ℂ) : Prop :=
  0 ≤ 2 * entry 0 z * entry 1 z - entry 2 z ^ 2 ∧ 0 ≤ 2 * entry 0 z * entry 2 z - entry 1 z ^ 2

theorem isClosed_good : IsClosed {z : ℂ | Good z} := by
  have h : ∀ n, Continuous (entry n) := fun n => by unfold entry; fun_prop
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  exact (isClosed_le continuous_const (((continuous_const.mul h0).mul h1).sub (h2.pow 2))).inter
    (isClosed_le continuous_const (((continuous_const.mul h0).mul h2).sub (h1.pow 2)))

end WeylDivisible
