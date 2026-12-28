import LiebThirringSum.Kinetic

/-!
# The Pauli split of the kinetic energy of a family on the line

For a finite family `u_j : ℝ → E` with values in a real inner product space (`E = ℂ` included),
occupations `ν_j ≥ 0`, density `ρ = ∑_j ν_j ‖u_j‖²` and `φ = √ρ`:

* `pauli_pointwise`: at one point, from `∑_j ν_j ‖z_j‖² = φ²` and `∑_j ν_j ⟪z_j, z_j'⟫ = φ φ'`,
  `∑_j ν_j ‖z_j'‖² = φ'² + ∑_j ν_j ‖z_j' - (φ'/φ) z_j‖²`;
* `sqrt_density_hasDerivAt`: where `ρ > 0`, `φ' = ∑_j ν_j ⟪u_j, u_j'⟫/φ`;
* `deriv_sqrt_density_sq_le`: `(deriv φ)² ≤ ∑_j ν_j ‖u_j'‖²` at every point, a zero of `ρ` being a
  local minimum of `φ`;
* `weizsaecker_le_kinetic`: `∫ₐᵇ (deriv φ)² ≤ ∑_j ν_j ∫ₐᵇ ‖u_j'‖²`;
* `mass_frame_norm`, `mass_frame_inner`: for `v_j = φ⁻¹ u_j` the Pauli density
  `‖u_j' - (φ'/φ) u_j‖²` is `ρ ‖v_j'‖²`, and `ρ ⟪v_i, v_j⟫ = ⟪u_i, u_j⟫`;
* `pauli_split`: when `ρ > 0`, `φ` is continuously differentiable, `φ b - φ a = ∫ₐᵇ φ'`,
  `∑_j ν_j ‖v_j‖² = 1` and `∑_j ν_j ∫ₐᵇ ‖u_j'‖² = ∫ₐᵇ φ'² + ∫ₐᵇ ρ ∑_j ν_j ‖v_j'‖²`.
-/

open MeasureTheory Set Real
open scoped InnerProductSpace

namespace LiebThirringSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Pauli identity at one point:
`∑_j ν_j ‖z_j'‖² = φ'² + ∑_j ν_j ‖z_j' - (φ'/φ) z_j‖²` when `∑_j ν_j ‖z_j‖² = φ²` and
`∑_j ν_j ⟪z_j, z_j'⟫ = φ φ'`. -/
theorem pauli_pointwise {N : ℕ} (ν : Fin N → ℝ) (z z' : Fin N → E) {φ φ' : ℝ} (hφ : φ ≠ 0)
    (hs : ∑ j, ν j * ‖z j‖ ^ 2 = φ ^ 2) (hj : ∑ j, ν j * ⟪z j, z' j⟫_ℝ = φ * φ') :
    ∑ j, ν j * ‖z' j‖ ^ 2 = φ' ^ 2 + ∑ j, ν j * ‖z' j - (φ' / φ) • z j‖ ^ 2 := by
  have e : ∀ j, ν j * ‖z' j - (φ' / φ) • z j‖ ^ 2 = ν j * ‖z' j‖ ^ 2
      - 2 * (φ' / φ) * (ν j * ⟪z j, z' j⟫_ℝ) + (φ' / φ) ^ 2 * (ν j * ‖z j‖ ^ 2) := by
    intro j
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm (z j) (z' j),
      Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hs, hj]
  field_simp
  ring

/-- Where `ρ = ∑_j ν_j ‖u_j‖² > 0`, `√ρ` has the derivative `∑_j ν_j ⟪u_j, u_j'⟫/√ρ`. -/
theorem sqrt_density_hasDerivAt {N : ℕ} (ν : Fin N → ℝ) (u : Fin N → ℝ → E) (d : Fin N → E)
    {x : ℝ} (hd : ∀ j, HasDerivAt (u j) (d j) x) (hpos : 0 < ∑ j, ν j * ‖u j x‖ ^ 2) :
    HasDerivAt (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2))
      ((∑ j, ν j * ⟪u j x, d j⟫_ℝ) / √(∑ j, ν j * ‖u j x‖ ^ 2)) x := by
  have hρ : HasDerivAt (fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2)
      (∑ j, ν j * (2 * ⟪u j x, d j⟫_ℝ)) x :=
    HasDerivAt.fun_sum fun j _ ↦ ((hd j).norm_sq).const_mul (ν j)
  refine (hρ.sqrt hpos.ne').congr_deriv ?_
  have hs : 0 < √(∑ j, ν j * ‖u j x‖ ^ 2) := Real.sqrt_pos.2 hpos
  rw [Finset.sum_congr rfl fun j _ ↦ (by ring : ν j * (2 * ⟪u j x, d j⟫_ℝ)
    = 2 * (ν j * ⟪u j x, d j⟫_ℝ)), ← Finset.mul_sum]
  field_simp

/-- `(deriv √ρ)² ≤ ∑_j ν_j ‖u_j'‖²` at every point. -/
theorem deriv_sqrt_density_sq_le {N : ℕ} (ν : Fin N → ℝ) (hν : ∀ j, 0 ≤ ν j)
    (u : Fin N → ℝ → E) (hu : ∀ j, Differentiable ℝ (u j)) (x : ℝ) :
    deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2 ≤ ∑ j, ν j * ‖deriv (u j) x‖ ^ 2 := by
  have h0 : ∀ y, 0 ≤ ∑ j, ν j * ‖u j y‖ ^ 2 := fun y ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν j) (sq_nonneg _)
  have hT : 0 ≤ ∑ j, ν j * ‖deriv (u j) x‖ ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν j) (sq_nonneg _)
  rcases (h0 x).lt_or_eq with hpos | hzero
  · have h := sqrt_density_hasDerivAt ν u (fun j ↦ deriv (u j) x)
      (fun j ↦ (hu j x).hasDerivAt) hpos
    rw [h.deriv]
    have hs := Real.sqrt_pos.2 hpos
    have key := pauli_pointwise ν (fun j ↦ u j x) (fun j ↦ deriv (u j) x) hs.ne'
      (Real.sq_sqrt (h0 x)).symm (mul_div_cancel₀ _ hs.ne').symm
    have hP : 0 ≤ ∑ j, ν j * ‖deriv (u j) x
        - ((∑ j, ν j * ⟪u j x, deriv (u j) x⟫_ℝ) / √(∑ j, ν j * ‖u j x‖ ^ 2)
          / √(∑ j, ν j * ‖u j x‖ ^ 2)) • u j x‖ ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hν j) (sq_nonneg _)
    linarith
  · have hmin : IsLocalMin (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x :=
      Filter.Eventually.of_forall fun y ↦ by
        simp only [← hzero, Real.sqrt_zero]
        exact Real.sqrt_nonneg _
    rw [hmin.deriv_eq_zero]
    simpa using hT

/-- The von Weizsäcker energy of the density is at most the kinetic energy:
`∫ₐᵇ (deriv √ρ)² ≤ ∑_j ν_j ∫ₐᵇ ‖u_j'‖²`. -/
theorem weizsaecker_le_kinetic {N : ℕ} (ν : Fin N → ℝ) (hν : ∀ j, 0 ≤ ν j)
    (u : Fin N → ℝ → E) (hu : ∀ j, ContDiff ℝ 1 (u j)) {a b : ℝ} (hab : a ≤ b) :
    ∫ x in a..b, deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2
      ≤ ∑ j, ν j * ∫ x in a..b, ‖deriv (u j) x‖ ^ 2 := by
  have hd : ∀ j, Differentiable ℝ (u j) := fun j ↦ (contDiff_one_iff_deriv.mp (hu j)).1
  have hc : ∀ j, Continuous (deriv (u j)) := fun j ↦ (contDiff_one_iff_deriv.mp (hu j)).2
  have ij : ∀ j, IntervalIntegrable (fun x ↦ ν j * ‖deriv (u j) x‖ ^ 2) volume a b :=
    fun j ↦ (continuous_const.mul ((hc j).norm.pow 2)).intervalIntegrable _ _
  have iT : IntervalIntegrable (fun x ↦ ∑ j, ν j * ‖deriv (u j) x‖ ^ 2) volume a b :=
    (continuous_finsetSum _ fun j _ ↦
      continuous_const.mul ((hc j).norm.pow 2)).intervalIntegrable _ _
  have iW : IntervalIntegrable
      (fun x ↦ deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2) volume a b := by
    refine iT.mono_fun' ((measurable_deriv _).pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact deriv_sqrt_density_sq_le ν hν u hd x
  calc ∫ x in a..b, deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2
      ≤ ∫ x in a..b, ∑ j, ν j * ‖deriv (u j) x‖ ^ 2 :=
        intervalIntegral.integral_mono_on hab iW iT fun x _ ↦
          deriv_sqrt_density_sq_le ν hν u hd x
    _ = ∑ j, ν j * ∫ x in a..b, ‖deriv (u j) x‖ ^ 2 := by
        rw [intervalIntegral.integral_finsetSum fun j _ ↦ ij j]
        simp_rw [intervalIntegral.integral_const_mul]

/-- The mass frame at one point: for `φ ≠ 0`, `φ² ‖φ⁻¹ z' - (φ'/φ²) z‖² = ‖z' - (φ'/φ) z‖²`. -/
theorem mass_frame_norm {φ φ' : ℝ} (hφ : φ ≠ 0) (z z' : E) :
    φ ^ 2 * ‖φ⁻¹ • z' + (-φ' / φ ^ 2) • z‖ ^ 2 = ‖z' - (φ' / φ) • z‖ ^ 2 := by
  have hv : φ⁻¹ • z' + (-φ' / φ ^ 2) • z = φ⁻¹ • (z' - (φ' / φ) • z) := by
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  rw [hv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp

/-- The mass frame keeps the Gram matrix: `φ² ⟪φ⁻¹ z, φ⁻¹ w⟫ = ⟪z, w⟫`. -/
theorem mass_frame_inner {φ : ℝ} (hφ : φ ≠ 0) (z w : E) :
    φ ^ 2 * ⟪φ⁻¹ • z, φ⁻¹ • w⟫_ℝ = ⟪z, w⟫_ℝ := by
  rw [real_inner_smul_left, real_inner_smul_right]
  field_simp

/-- The Pauli split: for continuously differentiable `u_j` with `ρ > 0`, the root `φ = √ρ` is
continuously differentiable with `φ b - φ a = ∫ₐᵇ φ'`, the mass frame `v_j = φ⁻¹ u_j` has
`∑_j ν_j ‖v_j‖² = 1`, and `∑_j ν_j ∫ₐᵇ ‖u_j'‖² = ∫ₐᵇ φ'² + ∫ₐᵇ ρ ∑_j ν_j ‖v_j'‖²`. -/
theorem pauli_split {N : ℕ} (ν : Fin N → ℝ) (u : Fin N → ℝ → E)
    (hu : ∀ j, ContDiff ℝ 1 (u j)) (hpos : ∀ x, 0 < ∑ j, ν j * ‖u j x‖ ^ 2) (a b : ℝ) :
    ContDiff ℝ 1 (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) ∧
    (∀ x y, √(∑ j, ν j * ‖u j y‖ ^ 2) - √(∑ j, ν j * ‖u j x‖ ^ 2)
      = ∫ t in x..y, deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) t) ∧
    (∀ x, ∑ j, ν j * ‖(√(∑ i, ν i * ‖u i x‖ ^ 2))⁻¹ • u j x‖ ^ 2 = 1) ∧
    ∑ j, ν j * ∫ x in a..b, ‖deriv (u j) x‖ ^ 2
      = (∫ x in a..b, deriv (fun y ↦ √(∑ j, ν j * ‖u j y‖ ^ 2)) x ^ 2)
        + ∫ x in a..b, (∑ j, ν j * ‖u j x‖ ^ 2)
          * ∑ j, ν j * ‖deriv (fun y ↦ (√(∑ i, ν i * ‖u i y‖ ^ 2))⁻¹ • u j y) x‖ ^ 2 := by
  set ρ : ℝ → ℝ := fun y ↦ ∑ j, ν j * ‖u j y‖ ^ 2 with hρdef
  set φ : ℝ → ℝ := fun y ↦ √(ρ y) with hφdef
  have hd : ∀ j, Differentiable ℝ (u j) := fun j ↦ (contDiff_one_iff_deriv.mp (hu j)).1
  have hc : ∀ j, Continuous (deriv (u j)) := fun j ↦ (contDiff_one_iff_deriv.mp (hu j)).2
  have hρc : ContDiff ℝ 1 ρ :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul ((hu j).norm_sq ℝ)
  have hφc : ContDiff ℝ 1 φ := hρc.sqrt fun x ↦ (hpos x).ne'
  have hφpos : ∀ x, 0 < φ x := fun x ↦ Real.sqrt_pos.2 (hpos x)
  obtain ⟨hφd, hφ'c⟩ := contDiff_one_iff_deriv.mp hφc
  have hφ' : ∀ x, deriv φ x = (∑ j, ν j * ⟪u j x, deriv (u j) x⟫_ℝ) / φ x := fun x ↦
    (sqrt_density_hasDerivAt ν u (fun j ↦ deriv (u j) x) (fun j ↦ (hd j x).hasDerivAt)
      (hpos x)).deriv
  have hsq : ∀ x, φ x ^ 2 = ρ x := fun x ↦ Real.sq_sqrt (hpos x).le
  have hv : ∀ j x, deriv (fun y ↦ (φ y)⁻¹ • u j y) x
      = (φ x)⁻¹ • deriv (u j) x + (-deriv φ x / φ x ^ 2) • u j x := fun j x ↦
    (((hφd x).hasDerivAt.inv (hφpos x).ne').smul (hd j x).hasDerivAt).deriv
  have hpt : ∀ x, ρ x * ∑ j, ν j * ‖deriv (fun y ↦ (φ y)⁻¹ • u j y) x‖ ^ 2
      = ∑ j, ν j * ‖deriv (u j) x‖ ^ 2 - deriv φ x ^ 2 := by
    intro x
    have key := pauli_pointwise ν (fun j ↦ u j x) (fun j ↦ deriv (u j) x) (φ' := deriv φ x)
      (hφpos x).ne' (hsq x).symm (by rw [hφ' x, mul_div_cancel₀ _ (hφpos x).ne'])
    rw [Finset.mul_sum]
    have e : ∀ j, ρ x * (ν j * ‖deriv (fun y ↦ (φ y)⁻¹ • u j y) x‖ ^ 2)
        = ν j * ‖deriv (u j) x - (deriv φ x / φ x) • u j x‖ ^ 2 := by
      intro j
      rw [hv j x, ← hsq x, ← mass_frame_norm (hφpos x).ne' (u j x) (deriv (u j) x)]
      ring
    rw [Finset.sum_congr rfl fun j _ ↦ e j]
    linarith
  refine ⟨hφc, fun x y ↦ ?_, fun x ↦ ?_, ?_⟩
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ (hφd t).hasDerivAt)
      (hφ'c.intervalIntegrable _ _)).symm
  · have e : ∀ j, ν j * ‖(φ x)⁻¹ • u j x‖ ^ 2 = (φ x ^ 2)⁻¹ * (ν j * ‖u j x‖ ^ 2) := by
      intro j
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
      ring
    change ∑ j, ν j * ‖(φ x)⁻¹ • u j x‖ ^ 2 = 1
    rw [Finset.sum_congr rfl fun j _ ↦ e j, ← Finset.mul_sum, hsq x]
    exact inv_mul_cancel₀ (hpos x).ne'
  · have iT : IntervalIntegrable (fun x ↦ ∑ j, ν j * ‖deriv (u j) x‖ ^ 2) volume a b :=
      (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul ((hc j).norm.pow 2)).intervalIntegrable _ _
    have iW : IntervalIntegrable (fun x ↦ deriv φ x ^ 2) volume a b :=
      (hφ'c.pow 2).intervalIntegrable _ _
    have ij : ∀ j, IntervalIntegrable (fun x ↦ ν j * ‖deriv (u j) x‖ ^ 2) volume a b :=
      fun j ↦ (continuous_const.mul ((hc j).norm.pow 2)).intervalIntegrable _ _
    change ∑ j, ν j * ∫ x in a..b, ‖deriv (u j) x‖ ^ 2 = (∫ x in a..b, deriv φ x ^ 2)
      + ∫ x in a..b, ρ x * ∑ j, ν j * ‖deriv (fun y ↦ (φ y)⁻¹ • u j y) x‖ ^ 2
    have h1 : ∫ x in a..b, ρ x * ∑ j, ν j * ‖deriv (fun y ↦ (φ y)⁻¹ • u j y) x‖ ^ 2
        = (∫ x in a..b, ∑ j, ν j * ‖deriv (u j) x‖ ^ 2) - ∫ x in a..b, deriv φ x ^ 2 := by
      rw [intervalIntegral.integral_congr fun x _ ↦ hpt x, intervalIntegral.integral_sub iT iW]
    have h2 : ∫ x in a..b, ∑ j, ν j * ‖deriv (u j) x‖ ^ 2
        = ∑ j, ν j * ∫ x in a..b, ‖deriv (u j) x‖ ^ 2 := by
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ ij j]
      simp_rw [intervalIntegral.integral_const_mul]
    rw [h1, ← h2]
    ring

end LiebThirringSum
