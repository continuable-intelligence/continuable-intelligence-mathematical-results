import LiebThirringSum.PlaneLift
import LiebThirringSum.KyFanBound
import LiebThirringSum.Bridge
import LiebThirringSum.CubeLevelSmall
import LiebThirringSum.ProductPotential

set_option autoImplicit false

/-!
# Upper bounds for the sum of the negative eigenvalues from a form bound of finite trace

`negEigenvalueSum V` is built from the weak eigenfunctions of `-Δ - V`. If
`∫ |∇u|² - ∫ V |u|² ≥ -P(u)` on `H¹(ℝ³)` and `∑_j P(u_j) ≤ R` for every finite orthonormal family
`u_j` in `L²(ℝ³)`, then `Σ|λ_j| ≤ R` (`negEigenvalueSum_le_of_form_bound`): an orthonormal family of
eigenfunctions with eigenvalues `E_j < 0` has `|E_j| = -q(u_j) ≤ P(u_j)`, an eigenspace of
infinite dimension would carry such families of every length, and the unordered sum is the
supremum of its finite parts.

* `P(u) = ∑_k c_k |⟨φ_k, u⟩|²` with `c_k ≥ 0` and `φ_k ∈ L²`: `Σ|λ_j| ≤ ∑_k c_k ∫ |φ_k|²` by
  Bessel's inequality in the eigenfunctions (`negEigenvalueSum_le_of_rank_form_bound`), and
  `Σ|λ_j| ≤ ∑_k c_k` for orthonormal `φ_k`.
* The cube well `g 1_{[0,1]³}`: the lower bound of `cube_form_lower_bound` has
  `P(u) = ∑_{m,l,j} d_{mlj} |a_{mlj}(u)|² / (m_m m_l m_j)` with `a_{mlj}(u) = ∫ u Φ_{mlj}` for the
  product `Φ_{mlj}(x) = ψ_m(x₁) ψ_l(x₂) ψ_j(x₃)` of the bound states, `∫ |Φ_{mlj}|² = m_m m_l m_j`,
  so `Σ|λ_j| ≤ ∑ d_{mlj} = cubeLevelSum g` (`negEigenvalueSum_cube_le_cubeLevelSum`), and with
  `cubeLevelSum_le_five_halves` the semiclassical bound on this family
  (`negEigenvalueSum_cube_le_semiclassical`).
-/

open MeasureTheory Set

namespace LiebThirringSum

/-- An orthonormal family of eigenspace vectors with negative eigenvalues, read as functions:
a bound on every orthonormal family of weak eigenfunctions bounds `∑_a |e_a|`. -/
theorem sum_abs_le_of_eigen_bound_lp {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVm : AEStronglyMeasurable V volume) {R : ℝ}
    (hB : ∀ (N : ℕ) (u : Fin N → E3 → ℂ), (∀ j, MemLp (u j) 2) → IsOrthonormalFamily u →
      ∀ e : Fin N → ℝ, (∀ j, e j < 0) → (∀ j, IsWeakEigenfunction V (e j) (u j)) →
        ∑ j, -e j ≤ R)
    {ι : Type} [Fintype ι] (w : ι → Lp ℂ 2 (volume : Measure E3)) (hw : Orthonormal ℂ w)
    (e : ι → ℝ) (he : ∀ a, e a < 0) (hwe : ∀ a, w a ∈ eigenspace V (e a)) :
    ∑ a, |e a| ≤ R := by
  classical
  let eqv := Fintype.equivFin ι
  let u : Fin (Fintype.card ι) → E3 → ℂ := fun j ↦ (w (eqv.symm j) : E3 → ℂ)
  have hON : IsOrthonormalFamily u := by
    intro j k
    rw [← inner_eq_l2Inner, orthonormal_iff_ite.1 hw]
    simp only [EmbeddingLike.apply_eq_iff_eq]
  have h := hB _ u (fun j ↦ Lp.memLp _) hON (fun j ↦ e (eqv.symm j)) (fun j ↦ he _)
    (fun j ↦ isWeakEigenfunction_of_mem_eigenspace hV0 hVm (hwe _))
  calc ∑ a, |e a| = ∑ a, -e a := Finset.sum_congr rfl fun a _ ↦ abs_of_neg (he a)
    _ = ∑ j, -e (eqv.symm j) :=
        (Fintype.sum_equiv eqv.symm (fun j ↦ -e (eqv.symm j)) (fun a ↦ -e a)
          fun _ ↦ rfl).symm
    _ ≤ R := h

/-- **The sum of the negative eigenvalues from finite families.** If every orthonormal family of
weak eigenfunctions `u_j` with eigenvalues `e_j < 0` has `∑_j |e_j| ≤ R`, then `Σ|λ_j| ≤ R`: every
eigenspace of a negative eigenvalue is finite dimensional and every finite part of the sum is
such a family. -/
theorem negEigenvalueSum_le_of_eigen_bound {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVm : AEStronglyMeasurable V volume) {R : ℝ}
    (hB : ∀ (N : ℕ) (u : Fin N → E3 → ℂ), (∀ j, MemLp (u j) 2) → IsOrthonormalFamily u →
      ∀ e : Fin N → ℝ, (∀ j, e j < 0) → (∀ j, IsWeakEigenfunction V (e j) (u j)) →
        ∑ j, -e j ≤ R) :
    negEigenvalueSum V ≤ ENNReal.ofReal R := by
  classical
  have hpart : ∀ (s : Finset (Set.Iio (0 : ℝ))) (n : Set.Iio (0 : ℝ) → ℕ),
      (∀ E ∈ s, (n E : Cardinal) ≤ Module.rank ℂ (eigenspace V E)) →
      ∑ E ∈ s, (n E : ℝ) * |(E : ℝ)| ≤ R := by
    intro s n hn
    have hb : ∀ E : s, ∃ b : Fin (n E) → eigenspace V E, Orthonormal ℂ b := fun E ↦
      exists_orthonormal_of_le_rank _ (hn E E.2)
    choose b hb using hb
    have hOF : OrthogonalFamily ℂ (fun E : s ↦ eigenspace V E)
        (fun E ↦ (eigenspace V E).subtypeₗᵢ) := by
      intro E E' hne v v'
      simp only [Submodule.coe_subtypeₗᵢ]
      rw [inner_eq_l2Inner]
      refine l2_orthogonal_of_ne (fun h ↦ hne ?_)
        (isWeakEigenfunction_of_mem_eigenspace hV0 hVm v.2)
        (isWeakEigenfunction_of_mem_eigenspace hV0 hVm v'.2)
      exact Subtype.ext (Subtype.ext h)
    have hON := hOF.orthonormal_sigma_orthonormal hb
    have h := sum_abs_le_of_eigen_bound_lp hV0 hVm hB _ hON
      (fun a ↦ ((a.1 : Set.Iio (0 : ℝ)) : ℝ)) (fun a ↦ a.1.1.2) (fun a ↦ (b a.1 a.2).2)
    rw [Fintype.sum_sigma] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    rwa [Finset.sum_coe_sort s (fun E ↦ (n E : ℝ) * |(E : ℝ)|)] at h
  have hrank : ∀ E : Set.Iio (0 : ℝ), Module.rank ℂ (eigenspace V E) < Cardinal.aleph0 := by
    intro E
    by_contra hcon
    rw [not_lt] at hcon
    have hE : 0 < |(E : ℝ)| := abs_pos.2 (ne_of_lt E.2)
    obtain ⟨m, hm⟩ := exists_nat_gt (R / |(E : ℝ)|)
    have h := hpart {E} (fun _ ↦ m) (fun E' hE' ↦ by
      rw [Finset.mem_singleton.1 hE']
      exact (Cardinal.natCast_lt_aleph0 (n := m)).le.trans hcon)
    rw [Finset.sum_singleton] at h
    have h' : (m : ℝ) * |(E : ℝ)| ≤ R := h
    rw [div_lt_iff₀ hE] at hm
    linarith
  have hfd : ∀ E : Set.Iio (0 : ℝ), FiniteDimensional ℂ (eigenspace V E) := fun E ↦
    Module.rank_lt_aleph0_iff.1 (hrank E)
  rw [negEigenvalueSum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have h := hpart s (fun E ↦ Module.finrank ℂ (eigenspace V E))
    (fun E _ ↦ (Module.finrank_eq_rank ℂ (eigenspace V E)).le)
  calc ∑ E ∈ s, ENNReal.ofReal |(E : ℝ)| * eigenMultiplicity V E
      = ∑ E ∈ s, ENNReal.ofReal ((Module.finrank ℂ (eigenspace V E) : ℝ) * |(E : ℝ)|) := by
        refine Finset.sum_congr rfl fun E _ ↦ ?_
        rw [eigenMultiplicity_eq_finrank, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, mul_comm]
    _ = ENNReal.ofReal (∑ E ∈ s, (Module.finrank ℂ (eigenspace V E) : ℝ) * |(E : ℝ)|) :=
        (ENNReal.ofReal_sum_of_nonneg fun E _ ↦
          mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)).symm
    _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal h

/-- **The trace form of the form bound.** For `V ≥ 0` measurable, if
`∫ |∇u|² - ∫ V |u|² ≥ -P(u)` for every `u ∈ H¹(ℝ³)` and `∑_j P(u_j) ≤ R` for every finite
orthonormal family in `L²(ℝ³)`, then `Σ|λ_j| ≤ R`. -/
theorem negEigenvalueSum_le_of_form_bound {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVm : AEStronglyMeasurable V volume) (P : (E3 → ℂ) → ℝ) {R : ℝ}
    (hq : ∀ (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ), IsH1WithGradient u G →
      -P u ≤ (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) - ∫ x, V x * ‖u x‖ ^ 2)
    (hP : ∀ (N : ℕ) (u : Fin N → E3 → ℂ), (∀ j, MemLp (u j) 2) → IsOrthonormalFamily u →
      ∑ j, P (u j) ≤ R) :
    negEigenvalueSum V ≤ ENNReal.ofReal R := by
  refine negEigenvalueSum_le_of_eigen_bound hV0 hVm fun N u hu ho e _ heig ↦ ?_
  refine le_trans (Finset.sum_le_sum fun j _ ↦ ?_) (hP N u hu ho)
  obtain ⟨G, hG, hid⟩ := eigen_identity (heig j)
  have h1 : l2Inner (u j) (u j) = 1 := by rw [ho j j, if_pos rfl]
  rw [l2Inner_self] at h1
  have h2 : ∫ x, ‖u j x‖ ^ 2 = 1 := by exact_mod_cast h1
  have h3 := hq (u j) G hG.1
  rw [h2, mul_one] at hid
  linarith

/-- **A form bound of finite rank.** For `V ≥ 0` measurable, `φ_k ∈ L²(ℝ³)` and `c_k ≥ 0` with
`∫ |∇u|² - ∫ V |u|² ≥ -∑_k c_k |⟨φ_k, u⟩|²` on `H¹(ℝ³)`: `Σ|λ_j| ≤ ∑_k c_k ∫ |φ_k|²`. -/
theorem negEigenvalueSum_le_of_rank_form_bound {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVm : AEStronglyMeasurable V volume) {K : ℕ} (φ : Fin K → E3 → ℂ)
    (hφ : ∀ k, MemLp (φ k) 2) (c : Fin K → ℝ) (hc : ∀ k, 0 ≤ c k)
    (hq : ∀ (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ), IsH1WithGradient u G →
      -∑ k, c k * ‖l2Inner (φ k) u‖ ^ 2 ≤
        (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) - ∫ x, V x * ‖u x‖ ^ 2) :
    negEigenvalueSum V ≤ ENNReal.ofReal (∑ k, c k * ∫ x, ‖φ k x‖ ^ 2) := by
  refine negEigenvalueSum_le_of_form_bound hV0 hVm
    (fun u ↦ ∑ k, c k * ‖l2Inner (φ k) u‖ ^ 2) hq fun N u hu ho ↦ ?_
  show ∑ j, ∑ k, c k * ‖l2Inner (φ k) (u j)‖ ^ 2 ≤ _
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_norm_l2Inner_sq_le hu ho (hφ k)) (hc k)

/-- **A form bound by an orthonormal family.** For `V ≥ 0` measurable, orthonormal
`φ_1, …, φ_K ∈ L²(ℝ³)` and `c_k ≥ 0` with `∫ |∇u|² - ∫ V |u|² ≥ -∑_k c_k |⟨φ_k, u⟩|²` on
`H¹(ℝ³)`: `Σ|λ_j| ≤ ∑_k c_k`. -/
theorem negEigenvalueSum_le_of_orthonormal_form_bound {V : E3 → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hVm : AEStronglyMeasurable V volume) {K : ℕ} (φ : Fin K → E3 → ℂ)
    (hφ : ∀ k, MemLp (φ k) 2) (ho : IsOrthonormalFamily φ) (c : Fin K → ℝ)
    (hc : ∀ k, 0 ≤ c k)
    (hq : ∀ (u : E3 → ℂ) (G : Fin 3 → E3 → ℂ), IsH1WithGradient u G →
      -∑ k, c k * ‖l2Inner (φ k) u‖ ^ 2 ≤
        (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) - ∫ x, V x * ‖u x‖ ^ 2) :
    negEigenvalueSum V ≤ ENNReal.ofReal (∑ k, c k) := by
  have hn : ∀ k, ∫ x, ‖φ k x‖ ^ 2 = 1 := fun k ↦ by
    have h1 : l2Inner (φ k) (φ k) = 1 := by rw [ho k k, if_pos rfl]
    rw [l2Inner_self] at h1
    exact_mod_cast h1
  have h := negEigenvalueSum_le_of_rank_form_bound hV0 hVm φ hφ c hc hq
  simp only [hn, mul_one] at h
  exact h

/-- Bessel's inequality for the pairing with a fixed `Φ ∈ L²(ℝ³)`: for orthonormal `u_j`,
`∑_j |∫ u_j Φ|² ≤ ∫ |Φ|²`. -/
theorem sum_norm_integral_mul_sq_le {N : ℕ} {u : Fin N → E3 → ℂ} (hu : ∀ j, MemLp (u j) 2)
    (ho : IsOrthonormalFamily u) {Φ : E3 → ℂ} (hΦ : MemLp Φ 2) :
    ∑ j, ‖∫ x, u j x * Φ x‖ ^ 2 ≤ ∫ x, ‖Φ x‖ ^ 2 := by
  have hs : MemLp (fun x ↦ starRingEnd ℂ (Φ x)) 2 volume := hΦ.star
  have h := sum_norm_l2Inner_sq_le hu ho hs
  have e1 : ∀ j, l2Inner (fun x ↦ starRingEnd ℂ (Φ x)) (u j) = ∫ x, u j x * Φ x := fun j ↦ by
    unfold l2Inner
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Complex.conj_conj]
    ring
  simp only [e1, Complex.norm_conj] at h
  exact h

section Split

variable {W X : Type*} [MeasurableSpace W] [MeasurableSpace X] {ν : Measure W} [SFinite ν]
  {μ : Measure X} {e : ℝ × W ≃ᵐ X}

/-- The `L²` mass of a function that reads `ψ(s) χ(w)` through a split:
`∫ |Ψ|² = ∫ ψ² · ∫ |χ|²`. -/
theorem integral_sq_norm_of_comp_split_eq_mul (he : MeasurePreserving e (volume.prod ν) μ)
    {Ψ : X → ℂ} (hΨ2 : MemLp Ψ 2 μ) {ψ : ℝ → ℝ} {χ : W → ℂ}
    (hΨ : ∀ p, Ψ (e p) = (ψ p.1 : ℂ) * χ p.2) :
    ∫ x, ‖Ψ x‖ ^ 2 ∂μ = (∫ s, ψ s ^ 2) * ∫ w, ‖χ w‖ ^ 2 ∂ν := by
  rw [integral_eq_integral_slices he ((memLp_two_iff_integrable_sq_norm hΨ2.1).1 hΨ2),
    ← integral_const_mul]
  congr 1
  funext w
  simp only [hΨ, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  exact integral_mul_const (‖χ w‖ ^ 2) fun s ↦ ψ s ^ 2

end Split

/-- The product `ψ(z₀) χ(z₁)` on the plane. -/
noncomputable def planeTensor (ψ χ : ℝ → ℝ) (z : Fin 2 → ℝ) : ℂ :=
  (ψ (z 0) : ℂ) * (χ (z 1) : ℂ)

theorem continuous_planeTensor {ψ χ : ℝ → ℝ} (hψ : Continuous ψ) (hχ : Continuous χ) :
    Continuous (planeTensor ψ χ) :=
  (Complex.continuous_ofReal.comp (hψ.comp (continuous_apply 0))).mul
    (Complex.continuous_ofReal.comp (hχ.comp (continuous_apply 1)))

theorem memLp_planeTensor {ψ χ : ℝ → ℝ} (hψc : Continuous ψ) (hψ : MemLp ψ 2 volume)
    (hχc : Continuous χ) (hχ : MemLp χ 2 volume) : MemLp (planeTensor ψ χ) 2 volume :=
  memLp_of_comp_split_eq_mul measurePreserving_finTwoArrow_symm
    (continuous_planeTensor hψc hχc).aestronglyMeasurable hψ hχ.ofReal fun _ ↦ rfl

/-- `∫ |ψ(z₀) χ(z₁)|² dz = ∫ ψ² · ∫ χ²`. -/
theorem integral_sq_norm_planeTensor {ψ χ : ℝ → ℝ} (hψc : Continuous ψ)
    (hψ : MemLp ψ 2 volume) (hχc : Continuous χ) (hχ : MemLp χ 2 volume) :
    ∫ z, ‖planeTensor ψ χ z‖ ^ 2 = (∫ s, ψ s ^ 2) * ∫ s, χ s ^ 2 := by
  rw [integral_sq_norm_of_comp_split_eq_mul measurePreserving_finTwoArrow_symm
    (memLp_planeTensor hψc hψ hχc hχ) (ψ := ψ) (χ := fun s ↦ (χ s : ℂ)) fun _ ↦ rfl]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem memLp_fibreTensor_planeTensor {ψ ψ' ψ'' : ℝ → ℝ} (hψc : Continuous ψ)
    (hψ : MemLp ψ 2 volume) (hψ'c : Continuous ψ') (hψ' : MemLp ψ' 2 volume)
    (hψ''c : Continuous ψ'') (hψ'' : MemLp ψ'' 2 volume) :
    MemLp (fibreTensor ψ (planeTensor ψ' ψ'')) 2 volume :=
  memLp_fibreTensor hψc hψ (continuous_planeTensor hψ'c hψ''c)
    (memLp_planeTensor hψ'c hψ' hψ''c hψ'')

/-- `∫ |ψ(x₁) ψ'(x₂) ψ''(x₃)|² dx = ∫ ψ² · ∫ ψ'² · ∫ ψ''²`. -/
theorem integral_sq_norm_fibreTensor_planeTensor {ψ ψ' ψ'' : ℝ → ℝ} (hψc : Continuous ψ)
    (hψ : MemLp ψ 2 volume) (hψ'c : Continuous ψ') (hψ' : MemLp ψ' 2 volume)
    (hψ''c : Continuous ψ'') (hψ'' : MemLp ψ'' 2 volume) :
    ∫ x, ‖fibreTensor ψ (planeTensor ψ' ψ'') x‖ ^ 2 =
      (∫ s, ψ s ^ 2) * ((∫ s, ψ' s ^ 2) * ∫ s, ψ'' s ^ 2) := by
  rw [integral_sq_norm_of_comp_split_eq_mul measurePreserving_fibreEquiv
    (memLp_fibreTensor_planeTensor hψc hψ hψ'c hψ' hψ''c hψ'') (ψ := ψ)
    (χ := planeTensor ψ' ψ'') fun p ↦ by rw [fibreEquiv_apply, fibreTensor_fibrePoint],
    integral_sq_norm_planeTensor hψ'c hψ' hψ''c hψ'']

/-- The iterated coefficient `∫ ψ''(y) ∫ ψ'(s) ∫ ψ(r) f(r, s, y) dr ds dy` is the pairing of `f`
with `ψ(x₁) ψ'(x₂) ψ''(x₃)`. -/
theorem integral_mul_fibreTensor_planeTensor {ψ ψ' ψ'' : ℝ → ℝ} (hψc : Continuous ψ)
    (hψ : MemLp ψ 2 volume) (hψ'c : Continuous ψ') (hψ' : MemLp ψ' 2 volume)
    (hψ''c : Continuous ψ'') (hψ'' : MemLp ψ'' 2 volume) {f : E3 → ℂ} (hf : MemLp f 2) :
    ∫ x, f x * fibreTensor ψ (planeTensor ψ' ψ'') x =
      ∫ y, (ψ'' y : ℂ) * planeCoeff ψ' (fibreCoeff ψ f) y := by
  rw [integral_mul_fibreTensor hf (memLp_fibreTensor_planeTensor hψc hψ hψ'c hψ' hψ''c hψ''),
    integral_mul_eq_integral_sliceCoeff_mul measurePreserving_finTwoArrow_symm
      (u := fibreCoeff ψ f) (Ψ := planeTensor ψ' ψ'') (ψ := ψ') (χ := fun y ↦ (ψ'' y : ℂ))
      (fun _ ↦ rfl)
      (integrable_mul_of_sq_integrable (memLp_fibreCoeff hψc hψ hf)
        (memLp_planeTensor hψ'c hψ' hψ''c hψ''))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [planeCoeff_eq_sliceCoeff]
  exact mul_comm _ _

/-- Bessel's inequality for the iterated coefficients: for orthonormal `u_i`,
`∑_i |∫ ψ''(y) ∫ ψ'(s) ∫ ψ(r) u_i(r, s, y)|² ≤ ∫ ψ² · ∫ ψ'² · ∫ ψ''²`. -/
theorem sum_norm_coeff_fibreTensor_planeTensor_sq_le {ψ ψ' ψ'' : ℝ → ℝ} (hψc : Continuous ψ)
    (hψ : MemLp ψ 2 volume) (hψ'c : Continuous ψ') (hψ' : MemLp ψ' 2 volume)
    (hψ''c : Continuous ψ'') (hψ'' : MemLp ψ'' 2 volume) {N : ℕ} {u : Fin N → E3 → ℂ}
    (hu : ∀ i, MemLp (u i) 2) (ho : IsOrthonormalFamily u) :
    ∑ i, ‖∫ y, (ψ'' y : ℂ) * planeCoeff ψ' (fibreCoeff ψ (u i)) y‖ ^ 2 ≤
      (∫ s, ψ s ^ 2) * ((∫ s, ψ' s ^ 2) * ∫ s, ψ'' s ^ 2) := by
  have h := sum_norm_integral_mul_sq_le hu ho
    (memLp_fibreTensor_planeTensor hψc hψ hψ'c hψ' hψ''c hψ'')
  rw [integral_sq_norm_fibreTensor_planeTensor hψc hψ hψ'c hψ' hψ''c hψ''] at h
  have e1 : ∀ i, ∫ x, u i x * fibreTensor ψ (planeTensor ψ' ψ'') x =
      ∫ y, (ψ'' y : ℂ) * planeCoeff ψ' (fibreCoeff ψ (u i)) y := fun i ↦
    integral_mul_fibreTensor_planeTensor hψc hψ hψ'c hψ' hψ''c hψ'' (hu i)
  simp only [e1] at h
  exact h

/-- One level of weighted sums: if `∑_{i ∈ t} F_k(i) ≤ w_k B_k` with `w_k > 0` for every
`k ∈ s`, then `∑_{i ∈ t} ∑_{k ∈ s} F_k(i) / w_k ≤ ∑_{k ∈ s} B_k`. -/
theorem sum_sum_div_le {ι κ : Type*} (t : Finset ι) (s : Finset κ) (w : κ → ℝ)
    (F : κ → ι → ℝ) (B : κ → ℝ) (h : ∀ k ∈ s, 0 < w k ∧ ∑ i ∈ t, F k i ≤ w k * B k) :
    ∑ i ∈ t, ∑ k ∈ s, F k i / w k ≤ ∑ k ∈ s, B k := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  obtain ⟨hw, hF⟩ := h k hk
  rw [← Finset.sum_div, div_le_iff₀ hw]
  exact hF.trans_eq (mul_comm _ _)

/-- **The cube well through its levels.** For `g > 0`,
`Σ|λ_j(-Δ - g 1_{[0,1]³})| ≤ cubeLevelSum g = ∑_{m,l,j} d_j(d_l(d_m(g)))`. -/
theorem negEigenvalueSum_cube_le_cubeLevelSum {g : ℝ} (hg : 0 < g) :
    negEigenvalueSum (prodPot g ((Icc (0 : ℝ) 1).indicator 1)) ≤
      ENNReal.ofReal (cubeLevelSum g) := by
  have hV0 : ∀ x, 0 ≤ prodPot g ((Icc (0 : ℝ) 1).indicator 1) x :=
    prodPot_nonneg hg.le fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hVm : AEStronglyMeasurable (prodPot g ((Icc (0 : ℝ) 1).indicator 1)) volume := by
    rw [show prodPot g ((Icc (0 : ℝ) 1).indicator 1) =
        (cylSlab (Icc (0 : Fin 2 → ℝ) 1)).indicator (fun _ ↦ g) from
      funext (prodPot_unitInterval_eq_indicator g)]
    exact (measurable_const.indicator
      (measurableSet_cylSlab measurableSet_Icc)).aestronglyMeasurable
  refine negEigenvalueSum_le_of_form_bound hV0 hVm
    (fun u ↦ ∑ m ∈ Finset.Icc 1 (wellCount g),
      (∑ l ∈ Finset.Icc 1 (wellCount (wellDepth g m)),
        (∑ j ∈ Finset.Icc 1 (wellCount (wellDepth (wellDepth g m) l)),
          wellDepth (wellDepth (wellDepth g m) l) j *
            ‖∫ y, (unitWellState (wellDepth (wellDepth g m) l) j y : ℂ) *
              planeCoeff (unitWellState (wellDepth g m) l)
                (fibreCoeff (unitWellState g m) u) y‖ ^ 2 /
            (1 / 2 + 1 / √(wellDepth (wellDepth (wellDepth g m) l) j))) /
          (1 / 2 + 1 / √(wellDepth (wellDepth g m) l))) /
        (1 / 2 + 1 / √(wellDepth g m)))
    (fun u G hu ↦ cube_form_lower_bound hg hu) fun N u hu ho ↦ ?_
  rw [cubeLevelSum]
  refine sum_sum_div_le Finset.univ _ _ _ _ fun m hm ↦ ?_
  obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.1 hm
  have hg1 := wellDepth_pos hg hm1 hm2
  refine ⟨unitWellMass_pos hg hm1 hm2, ?_⟩
  rw [Finset.mul_sum]
  refine sum_sum_div_le Finset.univ _ _ _ _ fun l hl ↦ ?_
  obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.1 hl
  have hg2 := wellDepth_pos hg1 hl1 hl2
  refine ⟨unitWellMass_pos hg1 hl1 hl2, ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_sum_div_le Finset.univ _ _ _ _ fun j hj ↦ ?_
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
  refine ⟨unitWellMass_pos hg2 hj1 hj2, ?_⟩
  rw [← Finset.mul_sum]
  have hB := sum_norm_coeff_fibreTensor_planeTensor_sq_le
    (continuous_unitWellState hg hm1 hm2) (memLp_unitWellState hg hm1 hm2)
    (continuous_unitWellState hg1 hl1 hl2) (memLp_unitWellState hg1 hl1 hl2)
    (continuous_unitWellState hg2 hj1 hj2) (memLp_unitWellState hg2 hj1 hj2) hu ho
  rw [integral_unitWellState_sq hg hm1 hm2, integral_unitWellState_sq hg1 hl1 hl2,
    integral_unitWellState_sq hg2 hj1 hj2] at hB
  calc _ ≤ wellDepth (wellDepth (wellDepth g m) l) j *
        ((1 / 2 + 1 / √(wellDepth g m)) * ((1 / 2 + 1 / √(wellDepth (wellDepth g m) l)) *
          (1 / 2 + 1 / √(wellDepth (wellDepth (wellDepth g m) l) j)))) :=
        mul_le_mul_of_nonneg_left hB (wellDepth_pos hg2 hj1 hj2).le
    _ = _ := by ring

/-- **The semiclassical bound on the cube wells.** For `g > 0` and `V = g 1_{[0,1]³}`:
`Σ|λ_j(-Δ - V)| ≤ L^cl_{1,3} ∫ V^{5/2}`. -/
theorem negEigenvalueSum_cube_le_semiclassical {g : ℝ} (hg : 0 < g) :
    negEigenvalueSum (prodPot g ((Icc (0 : ℝ) 1).indicator 1)) ≤
      ENNReal.ofReal Lcl13 *
        ∫⁻ x, ENNReal.ofReal (prodPot g ((Icc (0 : ℝ) 1).indicator 1) x ^ ((5 : ℝ) / 2)) := by
  have ha : ∀ t, 0 ≤ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t :=
    fun t ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hA : MemLp ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)) (5 / 2) volume :=
    memLp_indicator_const (5 / 2) measurableSet_Icc (1 : ℝ) (Or.inr measure_Icc_lt_top.ne)
  have h1 : ∫⁻ t, ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t ^ ((5 : ℝ) / 2)) =
      1 := by
    have e : (fun t ↦ ENNReal.ofReal ((Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ) t ^ ((5 : ℝ) / 2))) =
        (Icc (0 : ℝ) 1).indicator 1 := by
      funext t
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
        simp
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht,
          Real.zero_rpow (by norm_num : ((5 : ℝ) / 2) ≠ 0), ENNReal.ofReal_zero]
    rw [e, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    norm_num
  rw [lintegral_prodPot_rpow hg.le ha hA, h1, one_pow, mul_one,
    ← ENNReal.ofReal_mul Lcl13_pos.le]
  refine (negEigenvalueSum_cube_le_cubeLevelSum hg).trans (ENNReal.ofReal_le_ofReal ?_)
  have h := cubeLevelSum_le_five_halves hg
  unfold Lcl13
  calc cubeLevelSum g ≤ g ^ ((5 : ℝ) / 2) / (15 * Real.pi ^ 2) := h
    _ = 1 / (15 * Real.pi ^ 2) * g ^ ((5 : ℝ) / 2) := by ring

end LiebThirringSum
