import VaropoulosConstant.Upper

set_option autoImplicit false

/-!
# Sharpness

The polynomial `α ∑ z_j² - 2 ∑ z_j z_k`, `α = (1 + √13) / 6`, with the frame of three unit vectors
at angles of 120 degrees in the plane.
-/

namespace VaropoulosConstant

open Complex
open scoped Matrix.Norms.L2Operator

/-- The number `(1 + √13) / 6`, the positive root of `3 α² = α + 1`. -/
noncomputable def alpha : ℝ := (1 + √13) / 6

/-- The matrix with diagonal `α` and other entries `-1`. -/
noncomputable def extremal : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(alpha : ℂ), -1, -1; -1, (alpha : ℂ), -1; -1, -1, (alpha : ℂ)]

/-- The norm of the extremal polynomial. -/
noncomputable def extremalNorm : ℝ := √((49 + 79 * √13) / 18)

lemma extremal_isSymm : extremal.IsSymm := by
  ext j k; fin_cases j <;> fin_cases k <;> rfl

/-- The discriminant identity on the torus. -/
lemma discriminant_identity (a : ℝ) {z₁ z₂ z₃ : ℂ} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1)
    (h₃ : ‖z₃‖ = 1) :
    ‖form a a a (-1) (-1) (-1) z₁ z₂ z₃‖ ^ 2 =
      (a ^ 2 - a) / 2 * (‖z₁ + z₂ + z₃‖ ^ 2) ^ 2 + (1 + a) * (4 - 5 * a) * ‖z₁ + z₂ + z₃‖ ^ 2 +
        27 / 2 * a * (1 + a) - a * (1 + a) / 2 * ‖(z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)‖ ^ 2 := by
  have hc : ∀ z : ℂ, ‖z‖ = 1 → z ≠ 0 ∧ starRingEnd ℂ z = z⁻¹ := by
    intro z hz
    have h0 : z ≠ 0 := fun h0 => by simp [h0] at hz
    exact ⟨h0, (Complex.inv_eq_conj hz).symm⟩
  obtain ⟨n₁, c₁⟩ := hc z₁ h₁
  obtain ⟨n₂, c₂⟩ := hc z₂ h₂
  obtain ⟨n₃, c₃⟩ := hc z₃ h₃
  have : (((‖form a a a (-1) (-1) (-1) z₁ z₂ z₃‖ ^ 2 : ℝ)) : ℂ) =
      (((a ^ 2 - a) / 2 * (‖z₁ + z₂ + z₃‖ ^ 2) ^ 2 +
        (1 + a) * (4 - 5 * a) * ‖z₁ + z₂ + z₃‖ ^ 2 + 27 / 2 * a * (1 + a) -
        a * (1 + a) / 2 * ‖(z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp only [← Complex.mul_conj', form, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat,
      Complex.conj_ofReal, c₁, c₂, c₃]
    field_simp
    ring
  exact_mod_cast this

lemma extremal_torus {z₁ z₂ z₃ : ℂ} (h₁ : ‖z₁‖ = 1) (h₂ : ‖z₂‖ = 1) (h₃ : ‖z₃‖ = 1) :
    ‖form alpha alpha alpha (-1) (-1) (-1) z₁ z₂ z₃‖ ≤ extremalNorm := by
  obtain ⟨hr, hr₁, hr₂⟩ := sqrt13
  refine Real.le_sqrt_of_sq_le ?_
  rw [discriminant_identity alpha h₁ h₂ h₃]
  set t := ‖z₁ + z₂ + z₃‖ ^ 2
  have hα : 0 ≤ alpha * (1 + alpha) / 2 * ‖(z₁ - z₂) * (z₂ - z₃) * (z₃ - z₁)‖ ^ 2 := by
    have : 0 ≤ alpha := by unfold alpha; positivity
    positivity
  have hq : (alpha ^ 2 - alpha) / 2 * t ^ 2 + (1 + alpha) * (4 - 5 * alpha) * t +
      27 / 2 * alpha * (1 + alpha) =
      (49 + 79 * √13) / 18 - (√13 - 2) / 18 * (t - (√13 - 2)) ^ 2 := by
    unfold alpha
    linear_combination (t ^ 2 / 72 - t / 4 + 3 / 8 + (√13 - 6) / 18) * hr
  have : 0 ≤ (√13 - 2) / 18 * (t - (√13 - 2)) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Maximum modulus on the disc. -/
lemma disc_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f) {K : ℝ}
    (h : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ K) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ K := by
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := (0 : ℂ))
    (r := 1)) hf.diffContOnCl (fun w hw => h w ?_) ?_
  · rw [frontier_ball (0 : ℂ) one_ne_zero] at hw
    simpa using hw
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    simpa using hz

/-- A quadratic polynomial bounded on the torus has the same bound on the polydisc. -/
lemma polydisc_bound {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {K : ℝ} (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ K)
    {z₁ z₂ z₃ : ℂ} (h₁ : ‖z₁‖ ≤ 1) (h₂ : ‖z₂‖ ≤ 1) (h₃ : ‖z₃‖ ≤ 1) :
    ‖form a₁ a₂ a₃ b₁ b₂ b₃ z₁ z₂ z₃‖ ≤ K := by
  refine disc_bound (f := fun z => form a₁ a₂ a₃ b₁ b₂ b₃ z z₂ z₃) ?_ (fun y₁ k₁ => ?_) h₁
  · unfold form; fun_prop
  refine disc_bound (f := fun z => form a₁ a₂ a₃ b₁ b₂ b₃ y₁ z z₃) ?_ (fun y₂ k₂ => ?_) h₂
  · unfold form; fun_prop
  refine disc_bound (f := fun z => form a₁ a₂ a₃ b₁ b₂ b₃ y₁ y₂ z) ?_ (fun y₃ k₃ => ?_) h₃
  · unfold form; fun_prop
  exact h y₁ y₂ y₃ k₁ k₂ k₃

theorem extremal_boundedBy : BoundedBy extremal extremalNorm := by
  intro z hz
  rw [quad_eq_form extremal_isSymm]
  exact polydisc_bound (fun _ _ _ h₁ h₂ h₃ => extremal_torus h₁ h₂ h₃) (hz 0) (hz 1) (hz 2)

lemma extremalNorm_pos : 0 < extremalNorm := Real.sqrt_pos.2 (by positivity)

lemma cStar_mul_extremalNorm : cStar * extremalNorm = 3 * (1 + alpha) := by
  obtain ⟨hr, _, _⟩ := sqrt13
  rw [cStar, extremalNorm, ← Real.sqrt_mul (by positivity), alpha,
    Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  linear_combination (1027 / 972 - 1 / 4) * hr

/-- Three unit vectors of the plane at angles of 120 degrees. -/
noncomputable def frame : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[-1 / 2, √3 / 2], !₂[-1 / 2, -(√3 / 2)]]

lemma frame_inner (j k : Fin 3) : inner ℝ (frame j) (frame k) = if j = k then 1 else -1 / 2 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have key : inner ℝ (frame j) (frame k) = frame j 0 * frame k 0 + frame j 1 * frame k 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [mul_comm]
  rw [key]
  fin_cases j <;> fin_cases k <;> simp [frame] <;> nlinarith

lemma frame_norm (j : Fin 3) : ‖frame j‖ = 1 := by
  have := frame_inner j j
  rw [real_inner_self_eq_norm_sq, if_pos rfl] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this

lemma extremal_frame :
    ‖quadOp extremal fun j => varopoulos (frame j)‖ = 3 * (1 + alpha) := by
  have hα : 0 ≤ alpha := by unfold alpha; positivity
  rw [norm_quadOp_varopoulos]
  simp only [frame_inner, Fin.sum_univ_three, extremal]
  have : (3 * (1 + alpha) : ℝ) = ‖((3 * (1 + alpha) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_of_nonneg (by positivity)]
  rw [this]
  congr 1
  simp
  ring

/-- The three cube roots of unity. -/
noncomputable def roots : Fin 3 → ℂ :=
  ![1, ⟨-1 / 2, √3 / 2⟩, ⟨-1 / 2, -(√3 / 2)⟩]

lemma norm_roots (j : Fin 3) : ‖roots j‖ = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases j
  · simp [roots]
  all_goals
    simp only [roots, Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]
    simp [div_pow, h3]
    norm_num

lemma extremal_roots :
    ‖bilin extremal roots fun j => starRingEnd ℂ (roots j)‖ = 3 * (1 + alpha) := by
  have hα : 0 ≤ alpha := by unfold alpha; positivity
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have : (3 * (1 + alpha) : ℝ) = ‖((3 * (1 + alpha) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_of_nonneg (by positivity)]
  rw [this]
  congr 1
  apply Complex.ext
  · simp [bilin, Fin.sum_univ_three, extremal, roots]
    linear_combination (alpha / 2 + 1 / 2) * h3
  · simp [bilin, Fin.sum_univ_three, extremal, roots]
    ring

lemma cStar_le_of {c : ℝ} (h : 3 * (1 + alpha) ≤ c * extremalNorm) : cStar ≤ c := by
  rw [← cStar_mul_extremalNorm] at h
  exact le_of_mul_le_mul_right h extremalNorm_pos

theorem cStar_le_of_mem {c : ℝ} (h : c ∈ vonNeumannConstants 2) : cStar ≤ c := by
  refine cStar_le_of ?_
  rw [← extremal_frame]
  exact h frame (fun j => (frame_norm j).le) extremal extremal_isSymm _ extremal_boundedBy

theorem cStar_le_of_mem_polarization {c : ℝ} (h : c ∈ polarizationConstants) : cStar ≤ c := by
  refine cStar_le_of ?_
  rw [← extremal_roots]
  exact h extremal extremal_isSymm _ extremal_boundedBy _ _ (fun j => (norm_roots j).le)
    fun j => by rw [Complex.norm_conj]; exact (norm_roots j).le

end VaropoulosConstant
