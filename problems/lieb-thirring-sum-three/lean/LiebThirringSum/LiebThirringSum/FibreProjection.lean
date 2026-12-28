import LiebThirringSum.FibreForm
import LiebThirringSum.ProductPotential

set_option autoImplicit false

/-!
# The fibre coefficients along the bound states of the unit well

For `t > 0` let `ψ_n`, `1 ≤ n ≤ wellCount t`, be the bound states of the unit well and
`m_n = ∫ ψ_n² = 1/2 + 1/√d_n` their masses (`integral_unitWellState_sq`).

* Bessel's inequality on the line (`sum_norm_integral_unitWellState_mul_sq_div_le`) and on the
  fibres of `ℝ³` (`sum_integral_fibreCoeff_sq_div_le`):
  `∑_n ∫ |∫ ψ_n(s) w(s, z) ds|² dz / m_n ≤ ∫ |w|²` for every `w ∈ L²(ℝ³)`; the functions
  `ψ_n / √m_n` are orthonormal in `L²(ℝ)`.
* For `u ∈ H¹(ℝ³)` with weak gradient `G` the fibre coefficient `c_n(z) = ∫ ψ_n(s) u(s, z) ds`
  lies in `H¹(ℝ²)` with weak gradient `(∫ ψ_n(s) G₁(s, ·) ds, ∫ ψ_n(s) G₂(s, ·) ds)`
  (`isH1WithGradientPlane_fibreCoeff`). The proof tests `u` against `ψ_n(x₁) φ(x₂, x₃)`,
  differentiable and square integrable with its transverse derivatives, through the
  mollifications of `u` and the integration by parts of mathlib.
* With the fibre form (`fibre_form_lower_bound`) the two give
  `∑_i ∫ |G_i|² - t ∫_{0 ≤ x₁ ≤ 1} |u|² ≥ ∑_n (∫ |∂₂ c_n|² + ∫ |∂₃ c_n|² - d_n ∫ |c_n|²) / m_n`
  (`fibre_form_projection_lower_bound`).
* The fibre form holds with the coupling `t 1_{[0,1]}(x₁) 1_A(x₂, x₃)` for every measurable
  `A ⊆ ℝ²` (`fibre_form_cylSlab_lower_bound`), with `∫_A |c_n|²` in place of `∫ |c_n|²`, and
  so does the lift (`fibre_lift_cylSlab_lower_bound`). For the cube well `prodPot g 1_{[0,1]}`
  (`A = [0, 1]²`) the form of `-Δ - g 1_{[0,1]³}` is bounded below by the forms of the square
  wells `-Δ - d_n(g) 1_{[0,1]²}` on the plane, weighted by `1/m_n` (`fibre_lift_cube_lower_bound`).
-/

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped Topology ENNReal Convolution ContDiff

namespace LiebThirringSum

/-- The inner product of two `L²` functions on the line. -/
theorem inner_toLp_line {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, starRingEnd ℂ (f x) * g x := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply']

/-- The square norm of an `L²` function on the line. -/
theorem norm_toLp_line_sq {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h1 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (hf.toLp f)
  rw [inner_toLp_line hf hf] at h1
  have h2 : ∫ x, starRingEnd ℂ (f x) * f x = ((∫ x, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [RCLike.conj_mul]
    norm_cast
  rw [h2] at h1
  apply Complex.ofReal_injective
  push_cast
  exact h1.symm

/-- The mass `1/2 + 1/√d_n` of a bound state is positive. -/
theorem unitWellMass_pos {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) (hN : n ≤ wellCount t) :
    0 < 1 / 2 + 1 / √(wellDepth t n) := by
  have := wellDepth_pos ht hn hN
  positivity

/-- **Bessel's inequality on the line.** For `t > 0` and `v ∈ L²(ℝ)`:
`∑_{n=1}^{N} |∫ ψ_n v|² / (1/2 + 1/√d_n) ≤ ∫ |v|²`, `N = wellCount t`. -/
theorem sum_norm_integral_unitWellState_mul_sq_div_le {t : ℝ} (ht : 0 < t) {v : ℝ → ℂ}
    (hv : MemLp v 2 volume) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), ‖∫ s, (unitWellState t n s : ℂ) * v s‖ ^ 2 /
        (1 / 2 + 1 / √(wellDepth t n)) ≤ ∫ s, ‖v s‖ ^ 2 := by
  classical
  set I := Finset.Icc 1 (wellCount t) with hI
  have hb : ∀ n : I, 1 ≤ (n : ℕ) ∧ (n : ℕ) ≤ wellCount t := fun n ↦ Finset.mem_Icc.1 n.2
  set a : I → ℝ := fun n ↦ (√(1 / 2 + 1 / √(wellDepth t n)))⁻¹ with ha
  have ha2 : ∀ n : I, a n ^ 2 * (1 / 2 + 1 / √(wellDepth t n)) = 1 := by
    intro n
    have hm := unitWellMass_pos ht (hb n).1 (hb n).2
    simp only [ha]
    rw [inv_pow, Real.sq_sqrt hm.le, inv_mul_cancel₀ hm.ne']
  have hmem : ∀ n : I, MemLp (fun s ↦ ((a n * unitWellState t n s : ℝ) : ℂ)) 2 volume :=
    fun n ↦ ((memLp_unitWellState ht (hb n).1 (hb n).2).const_mul (a n)).ofReal
  set e : I → Lp ℂ 2 (volume : Measure ℝ) := fun n ↦ (hmem n).toLp _ with he
  have hinner : ∀ n : I, inner ℂ (e n) (hv.toLp v) =
      ((a n : ℝ) : ℂ) * ∫ s, (unitWellState t n s : ℂ) * v s := by
    intro n
    rw [he, inner_toLp_line, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp only [Complex.conj_ofReal]
    push_cast
    ring
  have horth : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro n k
    rw [he, inner_toLp_line]
    have e1 : (fun s ↦ starRingEnd ℂ ((a n * unitWellState t n s : ℝ) : ℂ) *
        ((a k * unitWellState t k s : ℝ) : ℂ)) =
        fun s ↦ ((a n * a k * (unitWellState t n s * unitWellState t k s) : ℝ) : ℂ) := by
      funext s
      simp only [Complex.conj_ofReal]
      push_cast
      ring
    rw [e1, integral_complex_ofReal, integral_const_mul]
    by_cases h : n = k
    · subst h
      rw [if_pos rfl]
      have hsq : ∫ s, unitWellState t n s * unitWellState t n s =
          1 / 2 + 1 / √(wellDepth t n) := by
        rw [← integral_unitWellState_sq ht (hb n).1 (hb n).2]
        exact integral_congr_ae (ae_of_all _ fun s ↦ (sq _).symm)
      rw [hsq, ← sq, ha2 n, Complex.ofReal_one]
    · have hne : (n : ℕ) ≠ (k : ℕ) := fun h' ↦ h (Subtype.ext h')
      rw [integral_unitWellState_mul_eq_zero ht (hb n).1 (hb n).2 (hb k).1 (hb k).2 hne,
        mul_zero, Complex.ofReal_zero, if_neg h]
  have hB := horth.sum_inner_products_le (s := Finset.univ) (hv.toLp v)
  rw [norm_toLp_line_sq hv] at hB
  refine le_of_eq_of_le ?_ hB
  rw [← Finset.sum_coe_sort I]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hm := unitWellMass_pos ht (hb n).1 (hb n).2
  rw [hinner n, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [div_eq_iff hm.ne']
  linear_combination (-‖∫ s, (unitWellState t n s : ℂ) * v s‖ ^ 2) * ha2 n

/-- **Bessel's inequality on the fibres.** For `t > 0` and `w ∈ L²(ℝ³)`:
`∑_{n=1}^{N} ∫ |∫ ψ_n(s) w(s, z) ds|² dz / (1/2 + 1/√d_n) ≤ ∫ |w|²`, `N = wellCount t`. -/
theorem sum_integral_fibreCoeff_sq_div_le {t : ℝ} (ht : 0 < t) {w : E3 → ℂ} (hw : MemLp w 2) :
    ∑ n ∈ Finset.Icc 1 (wellCount t), (∫ z, ‖fibreCoeff (unitWellState t n) w z‖ ^ 2) /
        (1 / 2 + 1 / √(wellDepth t n)) ≤ ∫ x, ‖w x‖ ^ 2 := by
  have hw2 : Integrable fun x ↦ ‖w x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hw.1).1 hw
  have hci : ∀ n ∈ Finset.Icc 1 (wellCount t), Integrable fun z ↦
      ‖fibreCoeff (unitWellState t n) w z‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    exact (integrable_fibreCoeff_sq (continuous_unitWellState ht h1 h2)
      (memLp_unitWellState ht h1 h2) hw).1.div_const _
  have hpt : ∀ᵐ z, ∑ n ∈ Finset.Icc 1 (wellCount t),
      ‖fibreCoeff (unitWellState t n) w z‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) ≤
        ∫ s, ‖w (fibrePoint s z)‖ ^ 2 := by
    filter_upwards [ae_memLp_fibre hw] with z hz
    exact sum_norm_integral_unitWellState_mul_sq_div_le ht hz
  have hmono := integral_mono_ae (integrable_finsetSum _ hci) (integrable_integral_fibre hw2) hpt
  rw [integral_finsetSum _ hci, ← integral_fibre hw2] at hmono
  exact le_of_eq_of_le (Finset.sum_congr rfl fun n _ ↦ (integral_div _ _).symm) hmono

/-- `h` is the weak partial derivative of `c` on the plane in the direction of the `j`-th
coordinate: `∫ c ∂_j φ = -∫ h φ` for every smooth compactly supported test function `φ`. -/
def IsWeakPartialDerivPlane (c h : (Fin 2 → ℝ) → ℂ) (j : Fin 2) : Prop :=
  ∀ φ : (Fin 2 → ℝ) → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ z, c z * fderiv ℝ φ z (Pi.single j 1) = -∫ z, h z * φ z

/-- `c ∈ H¹(ℝ²)` with weak gradient `H`: `c` and each `H j` lie in `L²(ℝ²)` and `H j` is the weak
partial derivative of `c` in the `j`-th coordinate. -/
def IsH1WithGradientPlane (c : (Fin 2 → ℝ) → ℂ) (H : Fin 2 → (Fin 2 → ℝ) → ℂ) : Prop :=
  MemLp c 2 ∧ ∀ j : Fin 2, MemLp (H j) 2 ∧ IsWeakPartialDerivPlane c (H j) j

/-- The transverse coordinates `(x₂, x₃)` of a point of `ℝ³`. -/
noncomputable def transverseCLM : E3 →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j.succ

theorem transverseCLM_apply (x : E3) (j : Fin 2) : transverseCLM x j = x j.succ := rfl

theorem transverseCLM_fibrePoint (s : ℝ) (z : Fin 2 → ℝ) :
    transverseCLM (fibrePoint s z) = z := by
  funext j
  rw [transverseCLM_apply]
  simp [fibrePoint]

theorem transverseCLM_single (j : Fin 2) :
    transverseCLM (EuclideanSpace.single j.succ (1 : ℝ)) = Pi.single j 1 := by
  funext k
  rw [transverseCLM_apply, PiLp.single_apply, Pi.single_apply]
  simp only [Fin.succ_inj]

/-- The product `ψ(x₁) φ(x₂, x₃)` of a profile on the line and a function on the plane. -/
noncomputable def fibreTensor (ψ : ℝ → ℝ) (φ : (Fin 2 → ℝ) → ℂ) (x : E3) : ℂ :=
  (ψ (x 0) : ℂ) * φ (transverseCLM x)

theorem fibreTensor_fibrePoint (ψ : ℝ → ℝ) (φ : (Fin 2 → ℝ) → ℂ) (s : ℝ) (z : Fin 2 → ℝ) :
    fibreTensor ψ φ (fibrePoint s z) = (ψ s : ℂ) * φ z := by
  rw [fibreTensor, fibrePoint_apply_zero, transverseCLM_fibrePoint]

theorem continuous_fibreTensor {ψ : ℝ → ℝ} (hψ : Continuous ψ) {φ : (Fin 2 → ℝ) → ℂ}
    (hφ : Continuous φ) : Continuous (fibreTensor ψ φ) :=
  (Complex.continuous_ofReal.comp
    (hψ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)).mul
    (hφ.comp transverseCLM.continuous)

/-- `ψ(x₁) φ(x₂, x₃)` is square integrable when `ψ` and `φ` are. -/
theorem memLp_fibreTensor {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψ : MemLp ψ 2 volume)
    {φ : (Fin 2 → ℝ) → ℂ} (hφc : Continuous φ) (hφ : MemLp φ 2 volume) :
    MemLp (fibreTensor ψ φ) 2 volume := by
  have hm := (continuous_fibreTensor hψc hφc).aestronglyMeasurable (μ := volume)
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hprod : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ ψ p.1 ^ 2 * ‖φ p.2‖ ^ 2)
      (volume.prod volume) :=
    hψ.integrable_sq.mul_prod ((memLp_two_iff_integrable_sq_norm hφ.1).1 hφ)
  have e : (fun x ↦ ‖fibreTensor ψ φ x‖ ^ 2) ∘ fibreEquiv =
      fun p : ℝ × (Fin 2 → ℝ) ↦ ψ p.1 ^ 2 * ‖φ p.2‖ ^ 2 := by
    funext p
    simp only [comp_apply, fibreEquiv_apply, fibreTensor_fibrePoint, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← e] at hprod
  exact (measurePreserving_fibreEquiv.integrable_comp_emb fibreEquiv.measurableEmbedding).1 hprod

theorem hasFDerivAt_fibreTensor {ψ ψ' : ℝ → ℝ} (hψ : ∀ s, HasDerivAt ψ (ψ' s) s)
    {φ : (Fin 2 → ℝ) → ℂ} (hφ : Differentiable ℝ φ) (x : E3) :
    HasFDerivAt (fibreTensor ψ φ)
      ((ψ (x 0) : ℂ) • (fderiv ℝ φ (transverseCLM x)).comp transverseCLM +
        φ (transverseCLM x) •
          Complex.ofRealCLM.comp (ψ' (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x := by
  have h0 : HasFDerivAt (fun y : E3 ↦ ψ (y 0))
      (ψ' (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
    (hψ (x 0)).comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
  have h1 : HasFDerivAt (fun y : E3 ↦ (ψ (y 0) : ℂ))
      (Complex.ofRealCLM.comp (ψ' (x 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h0
  have h2 : HasFDerivAt (fun y : E3 ↦ φ (transverseCLM y))
      ((fderiv ℝ φ (transverseCLM x)).comp transverseCLM) x :=
    (hφ _).hasFDerivAt.comp x transverseCLM.hasFDerivAt
  exact h1.mul h2

theorem differentiable_fibreTensor {ψ ψ' : ℝ → ℝ} (hψ : ∀ s, HasDerivAt ψ (ψ' s) s)
    {φ : (Fin 2 → ℝ) → ℂ} (hφ : Differentiable ℝ φ) : Differentiable ℝ (fibreTensor ψ φ) :=
  fun x ↦ (hasFDerivAt_fibreTensor hψ hφ x).differentiableAt

/-- The transverse derivative of `ψ(x₁) φ(x₂, x₃)` is `ψ(x₁) ∂_j φ(x₂, x₃)`. -/
theorem fderiv_fibreTensor_single {ψ ψ' : ℝ → ℝ} (hψ : ∀ s, HasDerivAt ψ (ψ' s) s)
    {φ : (Fin 2 → ℝ) → ℂ} (hφ : Differentiable ℝ φ) (j : Fin 2) (x : E3) :
    fderiv ℝ (fibreTensor ψ φ) x (EuclideanSpace.single j.succ 1) =
      fibreTensor ψ (fun z ↦ fderiv ℝ φ z (Pi.single j 1)) x := by
  rw [(hasFDerivAt_fibreTensor hψ hφ x).fderiv]
  simp [fibreTensor, transverseCLM_single]

/-- The product of two `L²` functions on `ℝ³` is integrable. -/
theorem integrable_mul_of_memLp_two {a b : E3 → ℂ} (ha : MemLp a 2 volume)
    (hb : MemLp b 2 volume) : Integrable (fun x ↦ a x * b x) volume :=
  (integrable_norm_mul_norm ha hb).mono' (ha.1.mul hb.1) (ae_of_all _ fun _ ↦ (norm_mul _ _).le)

/-- Pairing with a fixed `L²` function is continuous along `L²` convergence. -/
theorem tendsto_integral_mul_of_tendsto_eLpNorm {a : ℕ → E3 → ℂ} {a₀ b : E3 → ℂ}
    (ha : ∀ k, MemLp (a k) 2 volume) (ha₀ : MemLp a₀ 2 volume) (hb : MemLp b 2 volume)
    (h : Tendsto (fun k ↦ eLpNorm (a k - a₀) 2 volume) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x, a k x * b x) atTop (𝓝 (∫ x, a₀ x * b x)) := by
  refine tendsto_integral_of_L1 _ (integrable_mul_of_memLp_two ha₀ hb).1
    (Eventually.of_forall fun k ↦ integrable_mul_of_memLp_two (ha k) hb) ?_
  have hle : ∀ k, ∫⁻ x, ‖a k x * b x - a₀ x * b x‖ₑ ≤
      eLpNorm (a k - a₀) 2 volume * eLpNorm b 2 volume := by
    intro k
    have e : ∀ x, ‖a k x * b x - a₀ x * b x‖ₑ = ‖(a k - a₀) x‖ₑ * ‖b x‖ₑ := fun x ↦ by
      rw [← sub_mul, enorm_mul, Pi.sub_apply]
    simp_rw [e]
    exact lintegral_enorm_mul_le_eLpNorm ((ha k).1.sub ha₀.1) hb.1
  have hlim : Tendsto (fun k ↦ eLpNorm (a k - a₀) 2 volume * eLpNorm b 2 volume) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const h (Or.inr hb.eLpNorm_lt_top.ne)
    rwa [zero_mul] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle

/-- Fubini along the first axis for complex integrands. -/
theorem integral_fibre_complex {F : E3 → ℂ} (hF : Integrable F) :
    ∫ x, F x = ∫ z, ∫ s, F (fibrePoint s z) := by
  rw [← measurePreserving_fibreEquiv.integral_comp' F]
  exact integral_prod_symm (fun p ↦ F (fibreEquiv p))
    ((measurePreserving_fibreEquiv.integrable_comp_emb fibreEquiv.measurableEmbedding).2 hF)

/-- Pairing with `ψ(x₁) χ(x₂, x₃)`: `∫ w(x) ψ(x₁) χ(x₂, x₃) dx = ∫ c(z) χ(z) dz`,
`c(z) = ∫ ψ(s) w(s, z) ds`. -/
theorem integral_mul_fibreTensor {w : E3 → ℂ} (hw : MemLp w 2 volume) {ψ : ℝ → ℝ}
    {χ : (Fin 2 → ℝ) → ℂ} (hT : MemLp (fibreTensor ψ χ) 2 volume) :
    ∫ x, w x * fibreTensor ψ χ x = ∫ z, fibreCoeff ψ w z * χ z := by
  rw [integral_fibre_complex (integrable_mul_of_memLp_two hw hT)]
  congr 1
  funext z
  simp only [fibreTensor_fibrePoint, fibreCoeff]
  rw [← integral_mul_const]
  congr 1
  funext s
  ring

/-- The fibre coefficient of an `L²` function is square integrable on the plane. -/
theorem memLp_fibreCoeff {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψ : MemLp ψ 2)
    {w : E3 → ℂ} (hw : MemLp w 2) : MemLp (fibreCoeff ψ w) 2 := by
  have hm : AEStronglyMeasurable (fun p : ℝ × (Fin 2 → ℝ) ↦
      (ψ p.1 : ℂ) * w (fibrePoint p.1 p.2)) (volume.prod volume) :=
    (Complex.continuous_ofReal.comp (hψc.comp continuous_fst)).aestronglyMeasurable.mul
      (hw.1.comp_measurePreserving measurePreserving_fibreEquiv)
  have hcm : AEStronglyMeasurable (fun z ↦ fibreCoeff ψ w z) volume :=
    hm.prod_swap.integral_prod_right'
  exact (memLp_two_iff_integrable_sq_norm hcm).2 (integrable_fibreCoeff_sq hψc hψ hw).1

/-- The weak identity of `u ∈ H¹(ℝ³)` against `ψ(x₁) φ(x₂, x₃)` in a transverse direction, for
`ψ` differentiable and square integrable and `φ` smooth with compact support. -/
theorem integral_mul_fibreTensor_deriv {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ}
    (hu : IsH1WithGradient u G) {ψ ψ' : ℝ → ℝ} (hψ : ∀ s, HasDerivAt ψ (ψ' s) s)
    (hψ2 : MemLp ψ 2 volume) {φ : (Fin 2 → ℝ) → ℂ} (hφd : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (j : Fin 2) :
    ∫ x, u x * fibreTensor ψ (fun z ↦ fderiv ℝ φ z (Pi.single j 1)) x =
      -∫ x, G j.succ x * fibreTensor ψ φ x := by
  obtain ⟨hG2, hGw⟩ := hu.2 j.succ
  have hloc : LocallyIntegrable u volume := hu.1.locallyIntegrable (by norm_num)
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun s ↦ (hψ s).continuousAt
  have hφdiff : Differentiable ℝ φ := hφd.differentiable (by simp)
  have hχc : Continuous fun z ↦ fderiv ℝ φ z (Pi.single j 1) :=
    (hφd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχs : HasCompactSupport fun z ↦ fderiv ℝ φ z (Pi.single j 1) :=
    (hφc.fderiv ℝ).comp_left (g := fun L : (Fin 2 → ℝ) →L[ℝ] ℂ ↦ L (Pi.single j 1)) (by simp)
  have hΨ : MemLp (fibreTensor ψ φ) 2 volume :=
    memLp_fibreTensor hψc hψ2 hφd.continuous (hφd.continuous.memLp_of_hasCompactSupport hφc)
  have hΨ' : MemLp (fibreTensor ψ fun z ↦ fderiv ℝ φ z (Pi.single j 1)) 2 volume :=
    memLp_fibreTensor hψc hψ2 hχc (hχc.memLp_of_hasCompactSupport hχs)
  set U : ℕ → E3 → ℂ := fun k ↦
    (mollBump k : ContDiffBump (0 : E3)).normed volume ⋆[lsmul ℝ ℝ, volume] u with hUdef
  set V : ℕ → E3 → ℂ := fun k ↦
    (mollBump k : ContDiffBump (0 : E3)).normed volume ⋆[lsmul ℝ ℝ, volume] G j.succ with hVdef
  have hUd : ∀ k, Differentiable ℝ (U k) := fun k ↦
    (contDiff_mollify hloc _).differentiable (by simp)
  have hDk : ∀ k x, fderiv ℝ (U k) x (EuclideanSpace.single j.succ 1) = V k x :=
    fun k x ↦ fderiv_mollify_apply hloc hGw _ x
  have hU2 : ∀ k, MemLp (U k) 2 volume := fun k ↦
    ⟨(hUd k).continuous.aestronglyMeasurable,
      (eLpNorm_convolution_le volume _ hu.1.1).trans_lt hu.1.2⟩
  have hV2 : ∀ k, MemLp (V k) 2 volume := by
    intro k
    refine ⟨?_, (eLpNorm_convolution_le volume _ hG2.1).trans_lt hG2.2⟩
    have := (measurable_fderiv_apply_const ℝ (U k)
      (EuclideanSpace.single j.succ (1 : ℝ))).aestronglyMeasurable (μ := volume)
    rwa [funext (hDk k)] at this
  have hIBP : ∀ k, ∫ x, U k x * fibreTensor ψ (fun z ↦ fderiv ℝ φ z (Pi.single j 1)) x =
      -∫ x, V k x * fibreTensor ψ φ x := by
    intro k
    have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := U k)
      (g := fibreTensor ψ φ) (v := EuclideanSpace.single j.succ 1) ?_ ?_ ?_
      (fun x _ ↦ hUd k x) (fun x _ ↦ differentiable_fibreTensor hψ hφdiff x)
    · simp_rw [fderiv_fibreTensor_single hψ hφdiff j, hDk k] at key
      exact key
    · simp_rw [hDk k]
      exact integrable_mul_of_memLp_two (hV2 k) hΨ
    · simp_rw [fderiv_fibreTensor_single hψ hφdiff j]
      exact integrable_mul_of_memLp_two (hU2 k) hΨ'
    · exact integrable_mul_of_memLp_two (hU2 k) hΨ
  have hL := tendsto_integral_mul_of_tendsto_eLpNorm hU2 hu.1 hΨ'
    (tendsto_eLpNorm_mollify_sub volume hu.1)
  have hR := tendsto_integral_mul_of_tendsto_eLpNorm hV2 hG2 hΨ
    (tendsto_eLpNorm_mollify_sub volume hG2)
  exact tendsto_nhds_unique (hL.congr hIBP) hR.neg

/-- **The fibre coefficients are in `H¹(ℝ²)`.** For `t > 0`, `1 ≤ n ≤ wellCount t` and
`u ∈ H¹(ℝ³)` with weak gradient `G`, `c_n(z) = ∫ ψ_n(s) u(s, z) ds` lies in `L²(ℝ²)` with weak
partial derivatives `∫ ψ_n(s) G_{j+1}(s, z) ds`, `j = 0, 1`. -/
theorem isH1WithGradientPlane_fibreCoeff {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n)
    (hN : n ≤ wellCount t) {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    IsH1WithGradientPlane (fibreCoeff (unitWellState t n) u)
      (fun j ↦ fibreCoeff (unitWellState t n) (G j.succ)) := by
  have hψc := continuous_unitWellState ht hn hN
  have hψ := memLp_unitWellState ht hn hN
  refine ⟨memLp_fibreCoeff hψc hψ hu.1, fun j ↦ ⟨memLp_fibreCoeff hψc hψ (hu.2 j.succ).1, ?_⟩⟩
  intro φ hφd hφc
  have hχc : Continuous fun z ↦ fderiv ℝ φ z (Pi.single j 1) :=
    (hφd.continuous_fderiv (by simp)).clm_apply continuous_const
  have hχs : HasCompactSupport fun z ↦ fderiv ℝ φ z (Pi.single j 1) :=
    (hφc.fderiv ℝ).comp_left (g := fun L : (Fin 2 → ℝ) →L[ℝ] ℂ ↦ L (Pi.single j 1)) (by simp)
  rw [← integral_mul_fibreTensor hu.1
      (memLp_fibreTensor hψc hψ hχc (hχc.memLp_of_hasCompactSupport hχs)),
    ← integral_mul_fibreTensor (hu.2 j.succ).1
      (memLp_fibreTensor hψc hψ hφd.continuous (hφd.continuous.memLp_of_hasCompactSupport hφc))]
  exact integral_mul_fibreTensor_deriv hu (hasDerivAt_unitWellState ht hn hN) hψ hφd hφc j

/-- **The fibre form with the projections of the transverse gradient.** For `t > 0` and
`u ∈ H¹(ℝ³)` with weak gradient `G`:
`∑_n (∫ |∂₂ c_n|² + ∫ |∂₃ c_n|² - d_n ∫ |c_n|²) / m_n ≤ ∑_i ∫ |G_i|² - t ∫_{0 ≤ x₁ ≤ 1} |u|²`,
with `∂_{j+1} c_n = ∫ ψ_n(s) G_{j+1}(s, ·) ds` the weak derivatives of
`isH1WithGradientPlane_fibreCoeff`. -/
theorem fibre_form_projection_lower_bound {t : ℝ} (ht : 0 < t) {u : E3 → ℂ}
    {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    ∑ n ∈ Finset.Icc 1 (wellCount t),
        ((∫ z, ‖fibreCoeff (unitWellState t n) (G 1) z‖ ^ 2) +
          (∫ z, ‖fibreCoeff (unitWellState t n) (G 2) z‖ ^ 2) -
          wellDepth t n * ∫ z, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) /
        (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) - t * ∫ x in unitSlab, ‖u x‖ ^ 2 := by
  have h0 := fibre_form_lower_bound ht hu
  have h1 := sum_integral_fibreCoeff_sq_div_le ht (hu.2 1).1
  have h2 := sum_integral_fibreCoeff_sq_div_le ht (hu.2 2).1
  rw [Fin.sum_univ_three]
  simp only [sub_div, add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- The slab `0 ≤ x₁ ≤ 1` over a set `A` of the transverse plane: `[0, 1] × A`. -/
def cylSlab (A : Set (Fin 2 → ℝ)) : Set E3 := {x | x 0 ∈ Icc (0 : ℝ) 1 ∧ transverseCLM x ∈ A}

theorem measurableSet_cylSlab {A : Set (Fin 2 → ℝ)} (hA : MeasurableSet A) :
    MeasurableSet (cylSlab A) :=
  (measurableSet_Icc.preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable).inter
      (hA.preimage transverseCLM.continuous.measurable)

theorem cylSlab_indicator_fibrePoint {A : Set (Fin 2 → ℝ)} (F : E3 → ℝ) (s : ℝ)
    {z : Fin 2 → ℝ} (hz : z ∈ A) :
    (cylSlab A).indicator F (fibrePoint s z) = unitSlab.indicator F (fibrePoint s z) := by
  by_cases h : fibrePoint s z ∈ unitSlab
  · have h' : fibrePoint s z ∈ cylSlab A := ⟨h, by rw [transverseCLM_fibrePoint]; exact hz⟩
    rw [indicator_of_mem h, indicator_of_mem h']
  · have h' : fibrePoint s z ∉ cylSlab A := fun h'' ↦ h h''.1
    rw [indicator_of_notMem h, indicator_of_notMem h']

theorem cylSlab_indicator_fibrePoint_of_notMem {A : Set (Fin 2 → ℝ)} (F : E3 → ℝ) (s : ℝ)
    {z : Fin 2 → ℝ} (hz : z ∉ A) : (cylSlab A).indicator F (fibrePoint s z) = 0 := by
  simp only [indicator, cylSlab, Set.mem_ofPred_eq, transverseCLM_fibrePoint, hz, and_false,
    if_false]

/-- **The fibre form over a transverse set, differentiable case.** For `t > 0`, `A ⊆ ℝ²`
measurable and `U` differentiable with `U, ∂₁U ∈ L²`:
`∫ |∂₁U|² - t ∫_{[0,1] × A} |U|² ≥ -∑_n d_n ∫_A |∫ ψ_n(s) U(s, z) ds|² dz / (1/2 + 1/√d_n)`. -/
theorem fibre_form_cylSlab_of_differentiable {t : ℝ} (ht : 0 < t) {A : Set (Fin 2 → ℝ)}
    (hA : MeasurableSet A) {U : E3 → ℂ} (hU : Differentiable ℝ U) (hU2 : MemLp U 2)
    (hD2 : MemLp (fun x ↦ fderiv ℝ U x (EuclideanSpace.single 0 1)) 2) :
    -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ z in A, ‖fibreCoeff (unitWellState t n) U z‖ ^ 2) / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ x, ‖fderiv ℝ U x (EuclideanSpace.single 0 1)‖ ^ 2) -
        t * ∫ x in cylSlab A, ‖U x‖ ^ 2 := by
  have hU2i : Integrable fun x ↦ ‖U x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hU2.1).1 hU2
  have hD2i : Integrable fun x ↦ ‖fderiv ℝ U x (EuclideanSpace.single 0 1)‖ ^ 2 :=
    (memLp_two_iff_integrable_sq_norm hD2.1).1 hD2
  have hSi : Integrable ((cylSlab A).indicator fun x ↦ ‖U x‖ ^ 2) :=
    hU2i.indicator (measurableSet_cylSlab hA)
  have hDm : Measurable fun x ↦ fderiv ℝ U x (EuclideanSpace.single 0 1) :=
    measurable_fderiv_apply_const ℝ U _
  have hfib : ∀ᵐ z, MemLp (fun s ↦ U (fibrePoint s z)) 2 ∧
      MemLp (fun s ↦ fderiv ℝ U (fibrePoint s z) (EuclideanSpace.single 0 1)) 2 := by
    filter_upwards [ae_integrable_fibre hU2i, ae_integrable_fibre hD2i] with z h1 h2
    exact ⟨(memLp_two_iff_integrable_sq_norm
        (hU.continuous.comp (continuous_fibrePoint z)).aestronglyMeasurable).2 h1,
      (memLp_two_iff_integrable_sq_norm
        (hDm.comp (continuous_fibrePoint z).measurable).aestronglyMeasurable).2 h2⟩
  set F : (Fin 2 → ℝ) → ℝ := fun z ↦ -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
    ‖fibreCoeff (unitWellState t n) U z‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) with hFdef
  have hpt : ∀ᵐ z, A.indicator F z ≤
      (∫ s, ‖fderiv ℝ U (fibrePoint s z) (EuclideanSpace.single 0 1)‖ ^ 2) -
        t * ∫ s, (cylSlab A).indicator (fun x ↦ ‖U x‖ ^ 2) (fibrePoint s z) := by
    filter_upwards [hfib] with z hz
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA]
      simp_rw [cylSlab_indicator_fibrePoint _ _ hzA]
      rw [← intervalIntegral_fibre_eq]
      exact unitWell_form_lower_bound_complex (f := fun s ↦ U (fibrePoint s z))
        (f' := fun s ↦ fderiv ℝ U (fibrePoint s z) (EuclideanSpace.single 0 1)) ht
        (fun s ↦ hasDerivAt_slice hU 0 z s) hz.1 hz.2
    · rw [indicator_of_notMem hzA]
      simp_rw [cylSlab_indicator_fibrePoint_of_notMem _ _ hzA]
      rw [integral_zero, mul_zero, sub_zero]
      exact integral_nonneg fun s ↦ by positivity
  have hci : ∀ n ∈ Finset.Icc 1 (wellCount t),
      Integrable fun z ↦ ‖fibreCoeff (unitWellState t n) U z‖ ^ 2 := by
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    exact (integrable_fibreCoeff_sq (continuous_unitWellState ht h1 h2)
      (memLp_unitWellState ht h1 h2) hU2).1
  have hci' : ∀ n ∈ Finset.Icc 1 (wellCount t), Integrable fun z ↦ wellDepth t n *
      ‖fibreCoeff (unitWellState t n) U z‖ ^ 2 / (1 / 2 + 1 / √(wellDepth t n)) :=
    fun n hn ↦ ((hci n hn).const_mul _).div_const _
  have hFi : Integrable F := (integrable_finsetSum _ hci').neg
  have hA' := integrable_integral_fibre hD2i
  have hB := (integrable_integral_fibre hSi).const_mul t
  have hR : Integrable fun z ↦
      (∫ s, ‖fderiv ℝ U (fibrePoint s z) (EuclideanSpace.single 0 1)‖ ^ 2) -
        t * ∫ s, (cylSlab A).indicator (fun x ↦ ‖U x‖ ^ 2) (fibrePoint s z) := hA'.sub hB
  have hmono := integral_mono_ae (hFi.indicator hA) hR hpt
  rw [integral_indicator hA, integral_sub hA' hB, integral_const_mul, ← integral_fibre hD2i,
    ← integral_fibre hSi, integral_indicator (measurableSet_cylSlab hA)] at hmono
  refine le_of_eq_of_le ?_ hmono
  rw [hFdef, integral_neg, integral_finsetSum _ fun n hn ↦ (hci' n hn).integrableOn]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_div, integral_const_mul]

/-- **The fibre form over a transverse set.** For `t > 0`, `A ⊆ ℝ²` measurable and
`u ∈ H¹(ℝ³)` with weak gradient `G`:
`∫ |G₀|² - t ∫_{[0,1] × A} |u|² ≥ -∑_n d_n ∫_A |∫ ψ_n(s) u(s, z) ds|² dz / (1/2 + 1/√d_n)`,
`N = wellCount t`: the coupling `t 1_{[0,1]}(x₁) 1_A(x₂, x₃)`. -/
theorem fibre_form_cylSlab_lower_bound {t : ℝ} (ht : 0 < t) {A : Set (Fin 2 → ℝ)}
    (hA : MeasurableSet A) {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    -∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ z in A, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) / (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∫ x, ‖G 0 x‖ ^ 2) - t * ∫ x in cylSlab A, ‖u x‖ ^ 2 := by
  obtain ⟨hG2, hGw⟩ := hu.2 0
  have hloc : LocallyIntegrable u volume := hu.1.locallyIntegrable (by norm_num)
  set U : ℕ → E3 → ℂ := fun k ↦
    (mollBump k : ContDiffBump (0 : E3)).normed volume ⋆[lsmul ℝ ℝ, volume] u with hUdef
  have hUd : ∀ k, Differentiable ℝ (U k) := fun k ↦
    (contDiff_mollify hloc _).differentiable (by simp)
  have hDk : ∀ k x, fderiv ℝ (U k) x (EuclideanSpace.single 0 1) =
      ((mollBump k : ContDiffBump (0 : E3)).normed volume ⋆[lsmul ℝ ℝ, volume] G 0) x :=
    fun k x ↦ fderiv_mollify_apply hloc hGw _ x
  have hU2 : ∀ k, MemLp (U k) 2 := fun k ↦
    ⟨(hUd k).continuous.aestronglyMeasurable,
      (eLpNorm_convolution_le volume _ hu.1.1).trans_lt hu.1.2⟩
  have hD2 : ∀ k, MemLp (fun x ↦ fderiv ℝ (U k) x (EuclideanSpace.single 0 1)) 2 := by
    intro k
    refine ⟨(measurable_fderiv_apply_const ℝ (U k) _).aestronglyMeasurable, ?_⟩
    simp_rw [hDk k]
    exact (eLpNorm_convolution_le volume _ hG2.1).trans_lt hG2.2
  have hK : ∀ k, ∫ x, ‖fderiv ℝ (U k) x (EuclideanSpace.single 0 1)‖ ^ 2 ≤
      ∫ x, ‖G 0 x‖ ^ 2 := by
    intro k
    have hm : AEStronglyMeasurable
        ((mollBump k : ContDiffBump (0 : E3)).normed volume ⋆[lsmul ℝ ℝ, volume] G 0) volume := by
      have := (measurable_fderiv_apply_const ℝ (U k)
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).aestronglyMeasurable (μ := volume)
      rwa [funext (hDk k)] at this
    simp_rw [hDk k]
    rw [integral_norm_sq_eq_toReal hm, integral_norm_sq_eq_toReal hG2.1]
    refine ENNReal.toReal_mono ?_ (lintegral_enorm_convolution_sq_le volume _ hG2.1)
    rw [lintegral_enorm_sq_eq_eLpNorm_sq]
    exact ENNReal.pow_ne_top hG2.2.ne
  set δ : ℕ → ℝ := fun k ↦ ∫ x, ‖(U k - u) x‖ ^ 2 with hδdef
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have h := tendsto_eLpNorm_mollify_sub volume hu.1
    have h2 : Tendsto (fun k ↦ eLpNorm (U k - u) 2 volume ^ 2) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.pow (n := 2) h
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2).congr fun k ↦ ?_
    rw [Function.comp_apply, ← lintegral_enorm_sq_eq_eLpNorm_sq,
      ← integral_norm_sq_eq_toReal ((hU2 k).1.sub hu.1.1)]
  have hu2i : Integrable fun x ↦ ‖u x‖ ^ 2 := (memLp_two_iff_integrable_sq_norm hu.1.1).1 hu.1
  have hUi : ∀ k, Integrable fun x ↦ ‖U k x‖ ^ 2 := fun k ↦
    (memLp_two_iff_integrable_sq_norm (hU2 k).1).1 (hU2 k)
  have hdi : ∀ k, Integrable fun x ↦ ‖(U k - u) x‖ ^ 2 := fun k ↦
    (memLp_two_iff_integrable_sq_norm ((hU2 k).sub hu.1).1).1 ((hU2 k).sub hu.1)
  have hS : ∀ k, ∀ ε > 0, ∫ x in cylSlab A, ‖u x‖ ^ 2 ≤
      (1 + ε) * (∫ x in cylSlab A, ‖U k x‖ ^ 2) + (1 + ε⁻¹) * δ k := by
    intro k ε hε
    have hpt : (fun x ↦ ‖u x‖ ^ 2) ≤
        fun x ↦ (1 + ε) * ‖U k x‖ ^ 2 + (1 + ε⁻¹) * ‖(U k - u) x‖ ^ 2 :=
      fun x ↦ norm_sq_le_add_of_pos hε (u x) (U k x)
    have hle : ∫ x in cylSlab A, ‖(U k - u) x‖ ^ 2 ≤ δ k :=
      setIntegral_le_integral (hdi k) (ae_of_all _ fun x ↦ by positivity)
    calc ∫ x in cylSlab A, ‖u x‖ ^ 2
        ≤ ∫ x in cylSlab A, ((1 + ε) * ‖U k x‖ ^ 2 + (1 + ε⁻¹) * ‖(U k - u) x‖ ^ 2) :=
          setIntegral_mono hu2i.integrableOn
            (((hUi k).const_mul _).add ((hdi k).const_mul _)).integrableOn hpt
      _ = (1 + ε) * (∫ x in cylSlab A, ‖U k x‖ ^ 2) +
          (1 + ε⁻¹) * ∫ x in cylSlab A, ‖(U k - u) x‖ ^ 2 := by
          rw [integral_add ((hUi k).const_mul _).integrableOn ((hdi k).const_mul _).integrableOn,
            integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hle (add_pos one_pos (inv_pos.2 hε)).le)
  have hP : ∀ k, ∀ ε > 0, ∀ n ∈ Finset.Icc 1 (wellCount t),
      ∫ z in A, ‖fibreCoeff (unitWellState t n) (U k) z‖ ^ 2 ≤
        (1 + ε) * (∫ z in A, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) +
          (1 + ε⁻¹) * ((∫ s, unitWellState t n s ^ 2) * δ k) := by
    intro k ε hε n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have hψc := continuous_unitWellState ht h1 h2
    have hψ := memLp_unitWellState ht h1 h2
    obtain ⟨iU, -⟩ := integrable_fibreCoeff_sq hψc hψ (hU2 k)
    obtain ⟨iu, -⟩ := integrable_fibreCoeff_sq hψc hψ hu.1
    obtain ⟨id, bd⟩ := integrable_fibreCoeff_sq hψc hψ (hu.1.sub (hU2 k))
    have hpt : ∀ᵐ z, ‖fibreCoeff (unitWellState t n) (U k) z‖ ^ 2 ≤
        (1 + ε) * ‖fibreCoeff (unitWellState t n) u z‖ ^ 2 +
          (1 + ε⁻¹) * ‖fibreCoeff (unitWellState t n) (u - U k) z‖ ^ 2 := by
      filter_upwards [ae_memLp_fibre hu.1, ae_memLp_fibre (hU2 k)] with z hz1 hz2
      have e : fibreCoeff (unitWellState t n) (u - U k) z =
          fibreCoeff (unitWellState t n) u z - fibreCoeff (unitWellState t n) (U k) z := by
        simp only [fibreCoeff, Pi.sub_apply, mul_sub]
        exact integral_sub (integrable_ofReal_mul hψc hψ hz1) (integrable_ofReal_mul hψc hψ hz2)
      rw [e]
      exact norm_sq_le_add_of_pos hε _ _
    have hd : ∫ x, ‖(u - U k) x‖ ^ 2 = δ k :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, norm_sub_rev])
    have hA2 : ∫ z in A, ‖fibreCoeff (unitWellState t n) (u - U k) z‖ ^ 2 ≤
        (∫ s, unitWellState t n s ^ 2) * δ k := by
      rw [← hd]
      exact (setIntegral_le_integral id (ae_of_all _ fun z ↦ by positivity)).trans bd
    have hI2 : Integrable fun z ↦ (1 + ε) * ‖fibreCoeff (unitWellState t n) u z‖ ^ 2 +
        (1 + ε⁻¹) * ‖fibreCoeff (unitWellState t n) (u - U k) z‖ ^ 2 :=
      (iu.const_mul _).add (id.const_mul _)
    calc ∫ z in A, ‖fibreCoeff (unitWellState t n) (U k) z‖ ^ 2
        ≤ ∫ z in A, ((1 + ε) * ‖fibreCoeff (unitWellState t n) u z‖ ^ 2 +
          (1 + ε⁻¹) * ‖fibreCoeff (unitWellState t n) (u - U k) z‖ ^ 2) :=
          integral_mono_ae iU.integrableOn hI2.integrableOn (ae_restrict_of_ae hpt)
      _ = (1 + ε) * (∫ z in A, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) +
          (1 + ε⁻¹) * ∫ z in A, ‖fibreCoeff (unitWellState t n) (u - U k) z‖ ^ 2 := by
          rw [integral_add (iu.const_mul _).integrableOn (id.const_mul _).integrableOn,
            integral_const_mul, integral_const_mul]
      _ ≤ _ := add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hA2 (add_pos one_pos (inv_pos.2 hε)).le)
  have hPi : ∀ k, ∀ ε > 0, ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ z in A, ‖fibreCoeff (unitWellState t n) (U k) z‖ ^ 2) /
          (1 / 2 + 1 / √(wellDepth t n)) ≤
      (1 + ε) * (∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ z in A, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) / (1 / 2 + 1 / √(wellDepth t n))) +
      (1 + ε⁻¹) * (∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ s, unitWellState t n s ^ 2) / (1 / 2 + 1 / √(wellDepth t n))) * δ k := by
    intro k ε hε
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hn
    have hd := wellDepth_pos ht h1 h2
    have hm : 0 < 1 / 2 + 1 / √(wellDepth t n) := by positivity
    calc wellDepth t n * (∫ z in A, ‖fibreCoeff (unitWellState t n) (U k) z‖ ^ 2) /
          (1 / 2 + 1 / √(wellDepth t n))
        ≤ wellDepth t n * ((1 + ε) * (∫ z in A, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) +
          (1 + ε⁻¹) * ((∫ s, unitWellState t n s ^ 2) * δ k)) /
          (1 / 2 + 1 / √(wellDepth t n)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hP k ε hε n hn) hd.le) hm.le
      _ = _ := by ring
  have key : t * ∫ x in cylSlab A, ‖u x‖ ^ 2 ≤ (∫ x, ‖G 0 x‖ ^ 2) +
      ∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ z in A, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) / (1 / 2 + 1 / √(wellDepth t n)) := by
    refine le_add_of_forall_approx hδ fun ε hε ↦ ⟨(1 + ε) * (1 + ε⁻¹) *
      (∑ n ∈ Finset.Icc 1 (wellCount t), wellDepth t n *
        (∫ s, unitWellState t n s ^ 2) / (1 / 2 + 1 / √(wellDepth t n))) + t * (1 + ε⁻¹),
      fun k ↦ ?_⟩
    have hA := fibre_form_cylSlab_of_differentiable ht hA (hUd k) (hU2 k) (hD2 k)
    have hε1 : 0 ≤ 1 + ε := by positivity
    have i1 := mul_le_mul_of_nonneg_left (hS k ε hε) ht.le
    have i2 := mul_le_mul_of_nonneg_left (hK k) hε1
    have i3 := mul_le_mul_of_nonneg_left (hPi k ε hε) hε1
    have i4 := mul_le_mul_of_nonneg_left hA hε1
    nlinarith [i1, i2, i3, i4]
  linarith

/-- **One step of the lift over a transverse set.** For `t > 0`, `A ⊆ ℝ²` measurable and
`u ∈ H¹(ℝ³)` with weak gradient `G`:
`∑_n (∫ |∂₂ c_n|² + ∫ |∂₃ c_n|² - d_n ∫_A |c_n|²) / m_n ≤ ∑_i ∫ |G_i|² - t ∫_{[0,1] × A} |u|²`,
`c_n = fibreCoeff ψ_n u` with the weak derivatives of `isH1WithGradientPlane_fibreCoeff`:
the form of `-Δ - t 1_{[0,1] × A}` is bounded below by the forms of `-Δ - d_n 1_A` on the
plane. -/
theorem fibre_lift_cylSlab_lower_bound {t : ℝ} (ht : 0 < t) {A : Set (Fin 2 → ℝ)}
    (hA : MeasurableSet A) {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G) :
    ∑ n ∈ Finset.Icc 1 (wellCount t),
        ((∫ z, ‖fibreCoeff (unitWellState t n) (G 1) z‖ ^ 2) +
          (∫ z, ‖fibreCoeff (unitWellState t n) (G 2) z‖ ^ 2) -
          wellDepth t n * ∫ z in A, ‖fibreCoeff (unitWellState t n) u z‖ ^ 2) /
        (1 / 2 + 1 / √(wellDepth t n)) ≤
      (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) - t * ∫ x in cylSlab A, ‖u x‖ ^ 2 := by
  have h0 := fibre_form_cylSlab_lower_bound ht hA hu
  have h1 := sum_integral_fibreCoeff_sq_div_le ht (hu.2 1).1
  have h2 := sum_integral_fibreCoeff_sq_div_le ht (hu.2 2).1
  rw [Fin.sum_univ_three]
  simp only [sub_div, add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- The cube well: `g 1_{[0,1]}(x₁) 1_{[0,1]}(x₂) 1_{[0,1]}(x₃)` is `g` on `[0, 1] × [0, 1]²`
and `0` off it. -/
theorem prodPot_unitInterval_eq_indicator (g : ℝ) (x : E3) :
    prodPot g ((Icc (0 : ℝ) 1).indicator 1) x =
      (cylSlab (Icc (0 : Fin 2 → ℝ) 1)).indicator (fun _ ↦ g) x := by
  have hT : transverseCLM x ∈ Icc (0 : Fin 2 → ℝ) 1 ↔
      x 1 ∈ Icc (0 : ℝ) 1 ∧ x 2 ∈ Icc (0 : ℝ) 1 := by
    rw [mem_Icc, mem_Icc, mem_Icc, Pi.le_def, Pi.le_def, Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [transverseCLM_apply, Pi.zero_apply, Pi.one_apply, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    tauto
  have hC : x ∈ cylSlab (Icc (0 : Fin 2 → ℝ) 1) ↔
      x 0 ∈ Icc (0 : ℝ) 1 ∧ x 1 ∈ Icc (0 : ℝ) 1 ∧ x 2 ∈ Icc (0 : ℝ) 1 := by
    change x 0 ∈ Icc (0 : ℝ) 1 ∧ transverseCLM x ∈ Icc (0 : Fin 2 → ℝ) 1 ↔ _
    rw [hT]
  rw [prodPot, Fin.prod_univ_three]
  by_cases h0 : x 0 ∈ Icc (0 : ℝ) 1 <;> by_cases h1 : x 1 ∈ Icc (0 : ℝ) 1 <;>
    by_cases h2 : x 2 ∈ Icc (0 : ℝ) 1 <;> simp [indicator, hC, h0, h1, h2]

/-- `∫ g 1_{[0,1]³} |u|² = g ∫_{[0,1] × [0,1]²} |u|²`. -/
theorem integral_prodPot_unitInterval_mul (g : ℝ) (u : E3 → ℂ) :
    ∫ x, prodPot g ((Icc (0 : ℝ) 1).indicator 1) x * ‖u x‖ ^ 2 =
      g * ∫ x in cylSlab (Icc (0 : Fin 2 → ℝ) 1), ‖u x‖ ^ 2 := by
  have e : (fun x ↦ prodPot g ((Icc (0 : ℝ) 1).indicator 1) x * ‖u x‖ ^ 2) =
      (cylSlab (Icc (0 : Fin 2 → ℝ) 1)).indicator fun x ↦ g * ‖u x‖ ^ 2 := by
    funext x
    rw [prodPot_unitInterval_eq_indicator]
    by_cases hx : x ∈ cylSlab (Icc (0 : Fin 2 → ℝ) 1)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  rw [e, integral_indicator (measurableSet_cylSlab measurableSet_Icc), integral_const_mul]

/-- **The first step of the lift for the cube well.** For `g > 0` and `u ∈ H¹(ℝ³)` with weak
gradient `G`, the form `q_g(u) = ∑_i ∫ |G_i|² - ∫ g 1_{[0,1]³} |u|²` satisfies
`q_g(u) ≥ ∑_n (∫ |∂₂ c_n|² + ∫ |∂₃ c_n|² - d_n(g) ∫_{[0,1]²} |c_n|²) / m_n`,
`c_n = fibreCoeff ψ_n u ∈ H¹(ℝ²)` (`isH1WithGradientPlane_fibreCoeff`): each term is the form of
the square well of depth `d_n(g)` on the plane. -/
theorem fibre_lift_cube_lower_bound {g : ℝ} (hg : 0 < g) {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ}
    (hu : IsH1WithGradient u G) :
    ∑ n ∈ Finset.Icc 1 (wellCount g),
        ((∫ z, ‖fibreCoeff (unitWellState g n) (G 1) z‖ ^ 2) +
          (∫ z, ‖fibreCoeff (unitWellState g n) (G 2) z‖ ^ 2) -
          wellDepth g n *
            ∫ z in Icc (0 : Fin 2 → ℝ) 1, ‖fibreCoeff (unitWellState g n) u z‖ ^ 2) /
        (1 / 2 + 1 / √(wellDepth g n)) ≤
      (∑ i : Fin 3, ∫ x, ‖G i x‖ ^ 2) -
        ∫ x, prodPot g ((Icc (0 : ℝ) 1).indicator 1) x * ‖u x‖ ^ 2 := by
  rw [integral_prodPot_unitInterval_mul]
  exact fibre_lift_cylSlab_lower_bound hg measurableSet_Icc hu

end LiebThirringSum
