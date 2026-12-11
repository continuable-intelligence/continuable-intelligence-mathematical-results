import VaropoulosConstant.Estimate

set_option autoImplicit false

/-!
# The upper bounds

Gram matrices of three vectors of a real inner product space, the polarization of a polynomial and
the triples of Varopoulos operators.
-/

namespace VaropoulosConstant

open Complex

variable {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {M : ℝ}

lemma TorusBound.flip₁ (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) :
    TorusBound a₁ a₂ a₃ b₁ (-b₂) (-b₃) M := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  refine le_of_eq_of_le (congrArg _ ?_) (h (-z₁) z₂ z₃ (by rwa [norm_neg]) h₂ h₃)
  simp only [form]; ring

lemma TorusBound.flip₂ (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) :
    TorusBound a₁ a₂ a₃ (-b₁) b₂ (-b₃) M := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  refine le_of_eq_of_le (congrArg _ ?_) (h z₁ (-z₂) z₃ h₁ (by rwa [norm_neg]) h₃)
  simp only [form]; ring

lemma TorusBound.flip₃ (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) :
    TorusBound a₁ a₂ a₃ (-b₁) (-b₂) b₃ M := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  refine le_of_eq_of_le (congrArg _ ?_) (h z₁ z₂ (-z₃) h₁ h₂ (by rwa [norm_neg]))
  simp only [form]; ring

/-- The case of nonnegative `1 + s_i - s_j - s_k`. -/
lemma corr_bound_aux (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) {s₁ s₂ s₃ : ℝ}
    (l₁ : -1 ≤ s₁) (l₂ : -1 ≤ s₂) (l₃ : -1 ≤ s₃)
    (hd : 0 ≤ 1 + 2 * s₁ * s₂ * s₃ - s₁ ^ 2 - s₂ ^ 2 - s₃ ^ 2)
    (h₁ : 0 ≤ 1 + s₁ - s₂ - s₃) (h₂ : 0 ≤ 1 + s₂ - s₁ - s₃) (h₃ : 0 ≤ 1 + s₃ - s₁ - s₂) :
    ‖corr a₁ a₂ a₃ b₁ b₂ b₃ s₁ s₂ s₃‖ ≤ cStar * M := by
  have := corr_bound_of_nonneg h (e₁ := (1 + s₁ - s₂ - s₃) / 2) (e₂ := (1 + s₂ - s₁ - s₃) / 2)
    (e₃ := (1 + s₃ - s₁ - s₂) / 2) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by nlinarith)
  convert this using 3 <;> ring

/-- A real correlation matrix of order three pairs with a quadratic polynomial bounded by `M` on the
torus to at most `cStar * M`. -/
lemma corr_bound (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) {s₁ s₂ s₃ : ℝ}
    (l₁ : |s₁| ≤ 1) (l₂ : |s₂| ≤ 1) (l₃ : |s₃| ≤ 1)
    (hd : 0 ≤ 1 + 2 * s₁ * s₂ * s₃ - s₁ ^ 2 - s₂ ^ 2 - s₃ ^ 2) :
    ‖corr a₁ a₂ a₃ b₁ b₂ b₃ s₁ s₂ s₃‖ ≤ cStar * M := by
  obtain ⟨l₁, u₁⟩ := abs_le.1 l₁
  obtain ⟨l₂, u₂⟩ := abs_le.1 l₂
  obtain ⟨l₃, u₃⟩ := abs_le.1 l₃
  rcases lt_or_ge (1 + s₁ - s₂ - s₃) 0 with h₁ | h₁
  · have := corr_bound_aux h.flip₁ (s₁ := s₁) (s₂ := -s₂) (s₃ := -s₃) l₁ (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    convert this using 2
    simp [corr]
  rcases lt_or_ge (1 + s₂ - s₁ - s₃) 0 with h₂ | h₂
  · have := corr_bound_aux h.flip₂ (s₁ := -s₁) (s₂ := s₂) (s₃ := -s₃) (by linarith) l₂
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    convert this using 2
    simp [corr]
  rcases lt_or_ge (1 + s₃ - s₁ - s₂) 0 with h₃ | h₃
  · have := corr_bound_aux h.flip₃ (s₁ := -s₁) (s₂ := -s₂) (s₃ := s₃) (by linarith)
      (by linarith) l₃ (by linarith) (by linarith) (by linarith) (by linarith)
    convert this using 2
    simp [corr]
  exact corr_bound_aux h l₁ l₂ l₃ hd h₁ h₂ h₃

/-! ## Gram matrices -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma abs_inner_le_one {u v : V} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : |inner ℝ u v| ≤ 1 :=
  (abs_real_inner_le_norm u v).trans (mul_le_one₀ hu (norm_nonneg v) hv)

/-- The determinant of the Gram matrix of three vectors of norm at most one, with the diagonal
replaced by `1`, is nonnegative. -/
lemma gram_det_nonneg (u : Fin 3 → V) (hu : ∀ j, ‖u j‖ ≤ 1) :
    0 ≤ 1 + 2 * inner ℝ (u 1) (u 2) * inner ℝ (u 0) (u 2) * inner ℝ (u 0) (u 1) -
      inner ℝ (u 1) (u 2) ^ 2 - inner ℝ (u 0) (u 2) ^ 2 - inner ℝ (u 0) (u 1) ^ 2 := by
  have hD : (Matrix.diagonal fun j => 1 - inner ℝ (u j) (u j)).PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun j => ?_
    have := abs_inner_le_one (hu j) (hu j)
    simpa using (abs_le.1 this).2
  have hP := ((Matrix.posSemidef_gram ℝ u).add hD).det_nonneg
  rw [Matrix.det_fin_three] at hP
  simp only [Matrix.add_apply, Matrix.gram_apply, Matrix.diagonal_apply] at hP
  simp only [Fin.isValue, ↓reduceIte, add_sub_cancel, Fin.reduceEq, add_zero,
    real_inner_comm (u 0) (u 1), real_inner_comm (u 0) (u 2), real_inner_comm (u 1) (u 2)] at hP
  linarith

lemma quad_eq_form {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsSymm) (z : Fin 3 → ℂ) :
    quad A z = form (A 0 0) (A 1 1) (A 2 2) (A 1 2) (A 0 2) (A 0 1) (z 0) (z 1) (z 2) := by
  simp only [quad, bilin, Fin.sum_univ_three, form, hA.apply 0 1, hA.apply 0 2, hA.apply 1 2]
  ring

lemma BoundedBy.nonneg {A : Matrix (Fin 3) (Fin 3) ℂ} (h : BoundedBy A M) : 0 ≤ M :=
  (norm_nonneg _).trans (h 0 (by simp))

/-- The pairing of a polynomial with the Gram matrix of three vectors of norm at most one. -/
theorem gram_bound {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsSymm) (h : BoundedBy A M)
    (x : Fin 3 → V) (hx : ∀ j, ‖x j‖ ≤ 1) :
    ‖∑ j, ∑ k, A j k * ((inner ℝ (x j) (x k) : ℝ) : ℂ)‖ ≤ cStar * M := by
  set u : Fin 3 → V := fun j => ‖x j‖⁻¹ • x j with hu
  have hxu : ∀ j, x j = ‖x j‖ • u j := by
    intro j
    by_cases h0 : x j = 0
    · simp [hu, h0]
    · simp [hu, smul_smul, h0]
  have hun : ∀ j, ‖u j‖ ≤ 1 := by
    intro j
    rw [hu]
    simp only [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  have hT : TorusBound (‖x 0‖ ^ 2 * A 0 0) (‖x 1‖ ^ 2 * A 1 1) (‖x 2‖ ^ 2 * A 2 2)
      (‖x 1‖ * ‖x 2‖ * A 1 2) (‖x 0‖ * ‖x 2‖ * A 0 2) (‖x 0‖ * ‖x 1‖ * A 0 1) M := by
    intro z₁ z₂ z₃ h₁ h₂ h₃
    have hz : ∀ j, ‖(fun j => (‖x j‖ : ℂ) * ![z₁, z₂, z₃] j) j‖ ≤ 1 := by
      intro j
      have : ‖![z₁, z₂, z₃] j‖ = 1 := by fin_cases j <;> simp [h₁, h₂, h₃]
      simp only [norm_mul, Complex.norm_real, norm_norm, this, mul_one]
      exact hx j
    have := h _ hz
    rw [quad_eq_form hA] at this
    refine le_of_eq_of_le (congrArg _ ?_) this
    simp [form]
    ring
  have := corr_bound hT (abs_inner_le_one (hun 1) (hun 2)) (abs_inner_le_one (hun 0) (hun 2))
    (abs_inner_le_one (hun 0) (hun 1)) (gram_det_nonneg u hun)
  refine le_of_eq_of_le (congrArg _ ?_) this
  have hI : ∀ j k, inner ℝ (x j) (x k) = ‖x j‖ * ‖x k‖ * inner ℝ (u j) (u k) := by
    intro j k
    conv_lhs => rw [hxu j, hxu k]
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp only [corr, Fin.sum_univ_three, real_inner_self_eq_norm_sq, hA.apply 0 1, hA.apply 0 2,
    hA.apply 1 2, real_inner_comm (x 0) (x 1), real_inner_comm (x 0) (x 2),
    real_inner_comm (x 1) (x 2)]
  rw [hI 0 1, hI 0 2, hI 1 2]
  push_cast
  ring

/-! ## Polarization -/

lemma bilin_comm {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsSymm) (z w : Fin 3 → ℂ) :
    bilin A z w = bilin A w z := by
  simp only [bilin, Fin.sum_univ_three, hA.apply 0 1, hA.apply 0 2, hA.apply 1 2]
  ring

/-- The bound of the polarization on the torus. -/
lemma bilin_torus {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsSymm) (h : BoundedBy A M)
    (z w : Fin 3 → ℂ) (hz : ∀ j, ‖z j‖ = 1) (hw : ∀ j, ‖w j‖ = 1) :
    ‖bilin A z w‖ ≤ cStar * M := by
  choose D hD using fun j => IsAlgClosed.exists_pow_nat_eq (z j * w j) two_pos
  have hDn : ∀ j, ‖D j‖ = 1 := by
    intro j
    have : ‖D j‖ ^ 2 = 1 := by rw [← norm_pow, hD, norm_mul, hz, hw, one_mul]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  have hD0 : ∀ j, D j ≠ 0 := fun j h0 => by simpa [h0] using hDn j
  set ζ : Fin 3 → ℂ := fun j => z j / D j with hζ
  have hζn : ∀ j, ‖ζ j‖ = 1 := fun j => by simp [hζ, hz, hDn]
  have hzζ : ∀ j, z j = D j * ζ j := fun j => by
    rw [hζ]; field_simp [hD0 j]
  have hwζ : ∀ j, w j = D j * starRingEnd ℂ (ζ j) := by
    intro j
    have hz0 : z j ≠ 0 := fun h0 => by simpa [h0] using hz j
    have h1 : ζ j * starRingEnd ℂ (ζ j) = 1 := by
      rw [Complex.mul_conj', hζn]; norm_num
    have h2 : z j * w j = z j * (D j * starRingEnd ℂ (ζ j)) := by
      rw [← hD j]
      nth_rw 1 [hzζ j]
      linear_combination (-(D j) ^ 2) * h1
    exact mul_left_cancel₀ hz0 h2
  set B : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun j k => D j * D k * A j k with hB
  have hBs : B.IsSymm := by
    ext j k
    simp only [hB, Matrix.transpose_apply, Matrix.of_apply, hA.apply j k]
    ring
  have hBb : BoundedBy B M := by
    intro y hy
    have := h (fun j => D j * y j) fun j => by rw [norm_mul, hDn, one_mul]; exact hy j
    refine le_of_eq_of_le (congrArg _ ?_) this
    simp only [quad, bilin, hB, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have := gram_bound hBs hBb ζ fun j => (hζn j).le
  refine le_of_eq_of_le (congrArg _ ?_) this
  have hI : ∀ j k, ((inner ℝ (ζ j) (ζ k) : ℝ) : ℂ) =
      (ζ k * starRingEnd ℂ (ζ j) + ζ j * starRingEnd ℂ (ζ k)) / 2 := by
    intro j k
    rw [Complex.inner, Complex.re_eq_add_conj]
    simp only [map_mul, Complex.conj_conj]
    ring
  have hs : bilin A z w = (bilin A z w + bilin A w z) / 2 := by
    rw [bilin_comm hA w z]; ring
  rw [hs]
  simp only [bilin, hB, Matrix.of_apply, hI]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hwζ j, hwζ k, hzζ j, hzζ k]
  ring

/-- A linear form bounded on the torus has the same bound on the polydisc. -/
lemma linear_bound {b : Fin 3 → ℂ} {K : ℝ}
    (h : ∀ w : Fin 3 → ℂ, (∀ j, ‖w j‖ = 1) → ‖∑ k, b k * w k‖ ≤ K) (w : Fin 3 → ℂ)
    (hw : ∀ j, ‖w j‖ ≤ 1) : ‖∑ k, b k * w k‖ ≤ K := by
  choose c hc hcb using fun j => RCLike.exists_norm_eq_mul_self (b j)
  have h1 : ∑ k, b k * c k = ((∑ k, ‖b k‖ : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]; exact (hcb k).symm
  have h2 := h c hc
  rw [h1, Complex.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)] at h2
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun k _ => ?_) h2)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hw k)

lemma bilin_eq_right (A : Matrix (Fin 3) (Fin 3) ℂ) (z w : Fin 3 → ℂ) :
    bilin A z w = ∑ k, (∑ j, A j k * z j) * w k := by
  simp only [bilin, Fin.sum_univ_three]; ring

/-- The bound of the polarization on the polydisc. -/
theorem bilin_bound {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : A.IsSymm) (h : BoundedBy A M)
    (z w : Fin 3 → ℂ) (hz : ∀ j, ‖z j‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ‖bilin A z w‖ ≤ cStar * M := by
  have step : ∀ z w : Fin 3 → ℂ, (∀ j, ‖z j‖ = 1) → (∀ j, ‖w j‖ ≤ 1) →
      ‖bilin A z w‖ ≤ cStar * M := by
    intro z w hz hw
    rw [bilin_eq_right]
    refine linear_bound (fun w' hw' => ?_) w hw
    rw [← bilin_eq_right]
    exact bilin_torus hA h z w' hz hw'
  rw [bilin_comm hA, bilin_eq_right]
  refine linear_bound (fun z' hz' => ?_) z hz
  rw [← bilin_eq_right, bilin_comm hA]
  exact step z' w hz' hw

/-! ## Varopoulos operators -/

open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

lemma varopoulos_mul (x y : EuclideanSpace ℝ (Fin m)) :
    varopoulos x * varopoulos y =
      Matrix.single (.inl ()) (.inr (.inr ())) ((inner ℝ x y : ℝ) : ℂ) := by
  ext i j
  rcases i with _ | i | _ <;> rcases j with _ | j | _ <;>
    simp [Matrix.mul_apply, varopoulos, PiLp.inner_apply, mul_comm]

lemma quadOp_varopoulos (A : Matrix (Fin 3) (Fin 3) ℂ) (x : Fin 3 → EuclideanSpace ℝ (Fin m)) :
    quadOp A (fun j => varopoulos (x j)) = Matrix.single (.inl ()) (.inr (.inr ()))
      (∑ j, ∑ k, A j k * ((inner ℝ (x j) (x k) : ℝ) : ℂ)) := by
  simp only [quadOp, varopoulos_mul, Matrix.smul_single, smul_eq_mul, Fin.sum_univ_three,
    ← Matrix.single_add]

lemma norm_single {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (c : ℂ) :
    ‖Matrix.single i j c‖ = ‖c‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (Matrix.single i j c)
  rw [Matrix.conjTranspose_single, Matrix.single_mul_single_same, ← Matrix.diagonal_single,
    Matrix.l2_opNorm_diagonal, Pi.norm_single, norm_mul, norm_star] at h
  nlinarith [norm_nonneg c, norm_nonneg (Matrix.single i j c),
    mul_self_inj (norm_nonneg (Matrix.single i j c)) (norm_nonneg c)] 

lemma norm_quadOp_varopoulos (A : Matrix (Fin 3) (Fin 3) ℂ)
    (x : Fin 3 → EuclideanSpace ℝ (Fin m)) :
    ‖quadOp A fun j => varopoulos (x j)‖ =
      ‖∑ j, ∑ k, A j k * ((inner ℝ (x j) (x k) : ℝ) : ℂ)‖ := by
  rw [quadOp_varopoulos, norm_single]

theorem cStar_mem_vonNeumannConstants (m : ℕ) : cStar ∈ vonNeumannConstants m := by
  intro x hx A hA M h
  rw [norm_quadOp_varopoulos]
  exact gram_bound hA h x hx

theorem cStar_mem_polarizationConstants : cStar ∈ polarizationConstants :=
  fun _ hA _ h z w hz hw => bilin_bound hA h z w hz hw

end VaropoulosConstant
