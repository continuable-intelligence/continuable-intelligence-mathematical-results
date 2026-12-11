import VaropoulosConstant.Main

set_option autoImplicit false

/-!
# Checks of the definitions

* `varopoulos_commute`, `norm_varopoulos`: the matrices of a triple commute and have the norms of
  the vectors; in particular they are contractions for vectors of norm at most one.
* `one_lt_cStar`, `cStar_bracket`: the size of the constant.
* `statement_witness`: the quantifiers of the statement range over nonempty sets; equality is
  attained with a positive bound.
* `isGreatest_norm`: the constant as the supremum of the source, with `|p| ≤ 1` on the polydisc.
* `five_fourths_mem`: the simple estimate.
-/

namespace VaropoulosConstant

open scoped Matrix.Norms.L2Operator

variable {m : ℕ}

theorem varopoulos_commute (x y : EuclideanSpace ℝ (Fin m)) :
    varopoulos x * varopoulos y = varopoulos y * varopoulos x := by
  rw [varopoulos_mul, varopoulos_mul, real_inner_comm]

/-- The action of a Varopoulos operator: `(a, v, b) ↦ (∑ x_j v_j, b x, 0)`. -/
theorem varopoulos_mulVec (x : EuclideanSpace ℝ (Fin m)) (v : Coord m → ℂ) :
    (varopoulos x).mulVec v =
      Sum.elim (fun _ => ∑ j, (x j : ℂ) * v (.inr (.inl j)))
        (Sum.elim (fun i => (x i : ℂ) * v (.inr (.inr ()))) fun _ => 0) := by
  ext i
  rcases i with _ | i | _ <;> simp [Matrix.mulVec, dotProduct, varopoulos]

theorem norm_varopoulos_le (x : EuclideanSpace ℝ (Fin m)) : ‖varopoulos x‖ ≤ ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [← abs_of_nonneg (norm_nonneg (_ : EuclideanSpace ℂ (Coord m))),
    ← abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg v)), ← sq_le_sq, mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq v, EuclideanSpace.norm_sq_eq x]
  have hrow : ‖∑ j, (x j : ℂ) * v (.inr (.inl j))‖ ^ 2 ≤
      (∑ j, ‖x j‖ ^ 2) * ∑ j, ‖v (.inr (.inl j))‖ ^ 2 := by
    refine le_trans ?_ (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => ‖x j‖)
      fun j => ‖v (.inr (.inl j))‖)
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
    exact Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_real]
  simp only [Fintype.sum_sum_type, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.trans_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, varopoulos_mulVec,
    Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton, norm_zero,
    norm_mul, mul_pow, Complex.norm_real, ← Finset.sum_mul]
  have : 0 ≤ (∑ j, ‖x j‖ ^ 2) * ‖v (.inl ())‖ ^ 2 := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_add,
    PUnit.default_eq_unit]
  linarith

theorem norm_varopoulos (x : EuclideanSpace ℝ (Fin m)) : ‖varopoulos x‖ = ‖x‖ := by
  refine le_antisymm (norm_varopoulos_le x) ?_
  have h := norm_mul_le (varopoulos x) (varopoulos x)
  rw [varopoulos_mul, norm_single, real_inner_self_eq_norm_sq, Complex.norm_real, norm_pow,
    norm_norm, ← sq] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-! ## The constant -/

theorem cStar_bracket : 1.2313 < cStar ∧ cStar < 1.2314 := by
  obtain ⟨hr, _, _⟩ := sqrt13
  have h₁ : (3.6055 : ℝ) < √13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h₂ : √13 < 3.6056 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor
  · rw [cStar, Real.lt_sqrt (by norm_num)]
    norm_num at h₁ ⊢
    linarith
  · rw [cStar, Real.sqrt_lt' (by norm_num)]
    norm_num at h₂ ⊢
    linarith

theorem one_lt_cStar : 1 < cStar := lt_trans (by norm_num) cStar_bracket.1

/-! ## Witnesses -/

/-- A symmetric matrix, a positive bound of its polynomial and three unit vectors of the plane with
equality; the operators are contractions. -/
theorem statement_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (M : ℝ) (x : Fin 3 → EuclideanSpace ℝ (Fin 2)),
      A.IsSymm ∧ 0 < M ∧ BoundedBy A M ∧ (∀ j, ‖x j‖ ≤ 1) ∧ (∀ j, ‖varopoulos (x j)‖ ≤ 1) ∧
        ‖quadOp A fun j => varopoulos (x j)‖ = cStar * M :=
  ⟨extremal, extremalNorm, frame, extremal_isSymm, extremalNorm_pos, extremal_boundedBy,
    fun j => (frame_norm j).le, fun j => (norm_varopoulos_le _).trans (frame_norm j).le,
    extremal_frame.trans cStar_mul_extremalNorm.symm⟩

/-- The constant as a supremum: the greatest value of `‖p(T)‖` over triples of Varopoulos operators
of real vectors of norm at most one and quadratic polynomials with `|p| ≤ 1` on the polydisc. -/
theorem isGreatest_norm :
    IsGreatest {c : ℝ | ∃ (m : ℕ) (x : Fin 3 → EuclideanSpace ℝ (Fin m))
      (A : Matrix (Fin 3) (Fin 3) ℂ), (∀ j, ‖x j‖ ≤ 1) ∧ A.IsSymm ∧ BoundedBy A 1 ∧
        c = ‖quadOp A fun j => varopoulos (x j)‖} cStar := by
  constructor
  · have hp := extremalNorm_pos
    have hs : ∀ z w, bilin (((extremalNorm⁻¹ : ℝ) : ℂ) • extremal) z w =
        ((extremalNorm⁻¹ : ℝ) : ℂ) * bilin extremal z w := by
      intro z w
      simp only [bilin, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    refine ⟨2, frame, ((extremalNorm⁻¹ : ℝ) : ℂ) • extremal, fun j => (frame_norm j).le,
      extremal_isSymm.smul _, fun z hz => ?_, ?_⟩
    · rw [quad, hs, norm_mul, Complex.norm_of_nonneg (by positivity), inv_mul_le_one₀ hp]
      exact extremal_boundedBy z hz
    · have : quadOp (((extremalNorm⁻¹ : ℝ) : ℂ) • extremal) (fun j => varopoulos (frame j)) =
          ((extremalNorm⁻¹ : ℝ) : ℂ) • quadOp extremal fun j => varopoulos (frame j) := by
        simp only [quadOp, Matrix.smul_apply, Finset.smul_sum, smul_assoc]
      rw [this, norm_smul, Complex.norm_of_nonneg (by positivity), extremal_frame,
        ← cStar_mul_extremalNorm]
      field_simp
  · rintro c ⟨m, x, A, hx, hA, h, rfl⟩
    simpa using cStar_mem_vonNeumannConstants m x hx A hA 1 h

/-- The simple estimate `5 / 4`, from one choice of the angle. -/
theorem simple_five_fourths {a₁ a₂ a₃ b₁ b₂ b₃ : ℂ} {M : ℝ}
    (h : TorusBound a₁ a₂ a₃ b₁ b₂ b₃ M) {e₁ e₂ e₃ : ℝ} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃)
    (hE : 2 ≤ e₁ + e₂ + e₃)
    (hd : (e₁ + e₂ + e₃ - 2) * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) ≤ e₁ * e₂ * e₃) :
    ‖corr a₁ a₂ a₃ b₁ b₂ b₃ (1 - e₂ - e₃) (1 - e₁ - e₃) (1 - e₁ - e₂)‖ ≤ 5 / 4 * M :=
  (simple_bound h h₁.le h₂.le h₃.le hE).trans
    (mul_le_mul_of_nonneg_right (by linarith [harmonic_le h₁ h₂ h₃ hd]) h.nonneg)

/-- The constant `5 / 4` is good for all sizes. -/
theorem five_fourths_mem (m : ℕ) : 5 / 4 ∈ vonNeumannConstants m := by
  intro x hx A hA M h
  refine (cStar_mem_vonNeumannConstants m x hx A hA M h).trans
    (mul_le_mul_of_nonneg_right ?_ h.nonneg)
  have := cStar_bracket.2
  norm_num at this ⊢
  linarith

end VaropoulosConstant
