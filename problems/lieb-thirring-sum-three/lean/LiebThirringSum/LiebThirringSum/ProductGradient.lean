import LiebThirringSum.FrameCut

set_option autoImplicit false

/-!
# Weak derivatives of coordinate products on `ℝ³`

For factors `f k : ℝ → ℂ`, `k : Fin 3`, the coordinate product `x ↦ ∏_k f_k(x_k)` on `E3`:

* its integral is the product of the integrals of the factors (`integral_coordProd`);
* it lies in `L²` when every factor and its squared modulus are integrable (`memLp_coordProd`);
* if the factor of the axis `i` is continuous, vanishes off `(a, b)` and is differentiable on
  `(a, b)` off a countable set, with an interval-integrable derivative `f'_i` vanishing off
  `[a, b]`, then `∏_k (if k = i then f'_k else f_k)(x_k)` is its weak partial derivative along
  `i` (`isWeakPartialDeriv_coordProd`). The proof slices `E3 = ℝ × ℝ²` at the axis `i` (Fubini
  with the line inside) and uses on every line the fundamental theorem of calculus off a
  countable set.
-/

open MeasureTheory Set Finset

namespace LiebThirringSum

/-- A function vanishing off `[a, b]` integrates over the line as over `[a, b]`. -/
theorem integral_eq_intervalIntegral_of_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hz : ∀ x ∉ Icc a b, g x = 0) :
    ∫ x, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm

/-- A function vanishing off `[a, b]` and interval integrable on `[a, b]` is integrable. -/
theorem integrable_of_intervalIntegrable_of_zero {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hi : IntervalIntegrable g volume a b)
    (hz : ∀ x ∉ Icc a b, g x = 0) : Integrable g := by
  have h1 : IntegrableOn g (Icc a b) := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hi
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).1 h1
  by_contra h
  exact hx (hz x h)

/-- Integration by parts on the line: for `f` continuous, vanishing off `(a, b)`, differentiable
on `(a, b)` off a countable set with an interval-integrable derivative `f'` vanishing off
`[a, b]`, and `ψ` with a continuous derivative `ψ'`, `∫ f ψ' = -∫ f' ψ`. -/
theorem integral_mul_deriv_off_countable {f f' ψ ψ' : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    {S : Set ℝ} (hS : S.Countable) (hf : Continuous f)
    (hd : ∀ x ∈ Ioo a b \ S, HasDerivAt f (f' x) x) (hi : IntervalIntegrable f' volume a b)
    (hz : ∀ x ∉ Ioo a b, f x = 0) (hz' : ∀ x ∉ Icc a b, f' x = 0)
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : Continuous ψ') :
    ∫ x, f x * ψ' x = -∫ x, f' x * ψ x := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x ↦ (hψ x).continuousAt
  have e1 : ∫ x, f x * ψ' x = ∫ x in a..b, f x * ψ' x :=
    integral_eq_intervalIntegral_of_zero hab fun x hx ↦ by
      rw [hz x fun h ↦ hx (Ioo_subset_Icc_self h), zero_mul]
  have e2 : ∫ x, f' x * ψ x = ∫ x in a..b, f' x * ψ x :=
    integral_eq_intervalIntegral_of_zero hab fun x hx ↦ by rw [hz' x hx, zero_mul]
  have hi1 : IntervalIntegrable (fun x ↦ f' x * ψ x) volume a b :=
    hi.mul_continuousOn hψc.continuousOn
  have hi2 : IntervalIntegrable (fun x ↦ f x * ψ' x) volume a b :=
    (hf.mul hψ').intervalIntegrable a b
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le (fun x ↦ f x * ψ x)
    (fun x ↦ f' x * ψ x + f x * ψ' x) hab hS (hf.mul hψc).continuousOn
    (fun x hx ↦ (hd x hx).mul (hψ x)) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  have ha : f a = 0 := hz a fun h ↦ lt_irrefl a h.1
  have hb : f b = 0 := hz b fun h ↦ lt_irrefl b h.2
  simp only [ha, hb, zero_mul, sub_self] at hftc
  rw [e1, e2]
  linear_combination hftc

/-- The coordinates of `E3` preserve the volume. -/
theorem measurePreserving_coord : MeasurePreserving (WithLp.ofLp : E3 → (Fin 3 → ℝ)) :=
  PiLp.volume_preserving_ofLp (Fin 3)

/-- The integral of a coordinate product is the product of the integrals of its factors. -/
theorem integral_coordProd {𝕜 : Type*} [RCLike 𝕜] (h : Fin 3 → ℝ → 𝕜) :
    ∫ x : E3, ∏ k, h k (x k) = ∏ k, ∫ t, h k t := by
  rw [← integral_fintype_prod_volume_eq_prod (E := fun _ : Fin 3 ↦ ℝ) h]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (fun y : Fin 3 → ℝ ↦ ∏ k, h k (y k))

/-- A coordinate product of integrable factors is integrable. -/
theorem integrable_coordProd {𝕜 : Type*} [RCLike 𝕜] {h : Fin 3 → ℝ → 𝕜}
    (h1 : ∀ k, Integrable (h k)) : Integrable (fun x : E3 ↦ ∏ k, h k (x k)) := by
  have hp : MemLp (fun y : Fin 3 → ℝ ↦ ∏ k, h k (y k)) 1 :=
    memLp_one_iff_integrable.2 (Integrable.fintype_prod (μ := fun _ ↦ volume) h1)
  exact memLp_one_iff_integrable.1 (hp.comp_measurePreserving measurePreserving_coord)

/-- A coordinate product of factors that are integrable with integrable squared modulus lies
in `L²(ℝ³)`. -/
theorem memLp_coordProd {𝕜 : Type*} [RCLike 𝕜] {h : Fin 3 → ℝ → 𝕜}
    (h1 : ∀ k, Integrable (h k)) (h2 : ∀ k, Integrable fun t ↦ ‖h k t‖ ^ 2) :
    MemLp (fun x : E3 ↦ ∏ k, h k (x k)) 2 := by
  have hm : AEStronglyMeasurable (fun y : Fin 3 → ℝ ↦ ∏ k, h k (y k)) :=
    (Integrable.fintype_prod (μ := fun _ ↦ volume) h1).1
  have hs : Integrable (fun y : Fin 3 → ℝ ↦ ∏ k, ‖h k (y k)‖ ^ 2) :=
    Integrable.fintype_prod (μ := fun _ ↦ volume) (f := fun k t ↦ ‖h k t‖ ^ 2) h2
  have hp : MemLp (fun y : Fin 3 → ℝ ↦ ∏ k, h k (y k)) 2 := by
    refine (memLp_two_iff_integrable_sq_norm hm).2
      (hs.congr (Filter.Eventually.of_forall fun y ↦ ?_))
    simp only [norm_prod, Finset.prod_pow]
  exact hp.comp_measurePreserving measurePreserving_coord

/-- Fubini through the axis `i`: the integral over `E3` is the integral over the transverse
coordinates of the integrals along the lines parallel to the axis `i`. -/
theorem integral_slice (i : Fin 3) {F : E3 → ℂ} (hF : Integrable F) :
    ∫ x, F x = ∫ z : Fin 2 → ℝ, ∫ t : ℝ,
      F (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t z)) := by
  let e : ℝ × (Fin 2 → ℝ) ≃ᵐ E3 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i).symm
  have hFe : Integrable (fun p ↦ F (e p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).2 hF
  rw [← hmp.integral_comp' F]
  exact integral_prod_symm (fun p ↦ F (e p)) hFe

/-- Along the lines parallel to the axis `i`, a differentiable `φ` has the partial derivative
`∂_i φ` as derivative. -/
theorem hasDerivAt_slice {φ : E3 → ℂ} (hφ : Differentiable ℝ φ) (i : Fin 3)
    (z : Fin 2 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i s z)))
      (fderiv ℝ φ (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t z))
        (EuclideanSpace.single i 1)) t := by
  have e : (fun s : ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i s z) =
      Function.update (Fin.insertNth (α := fun _ ↦ ℝ) i 0 z) i :=
    funext fun s ↦ (Fin.update_insertNth (α := fun _ ↦ ℝ) i 0 s z).symm
  have h1 : HasDerivAt (fun s : ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i s z)
      (Pi.single i 1) t := by
    rw [e]
    exact hasDerivAt_update _ i t
  have h2 : HasDerivAt (fun s : ℝ ↦ (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i s z) : E3))
      (EuclideanSpace.single i 1) t :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.hasFDerivAt.comp_hasDerivAt t h1
  exact (hφ _).hasFDerivAt.comp_hasDerivAt t h2

/-- On one line the slice identity: `∫ f c ψ' = -∫ f' c ψ` for a constant `c`. -/
theorem slice_identity {f f' ψ ψ' : ℝ → ℂ} (c : ℂ)
    (key : ∫ x, f x * ψ' x = -∫ x, f' x * ψ x) :
    ∫ x, f x * c * ψ' x = -∫ x, f' x * c * ψ x := by
  have h1 : ∀ x, f x * c * ψ' x = c * (f x * ψ' x) := fun x ↦ by ring
  have h2 : ∀ x, f' x * c * ψ x = c * (f' x * ψ x) := fun x ↦ by ring
  simp only [h1, h2, integral_const_mul, key, mul_neg]

/-- The weak partial derivative of a coordinate product along the axis `i`. -/
theorem isWeakPartialDeriv_coordProd (f f' : Fin 3 → ℝ → ℂ) (i : Fin 3) {a b : ℝ}
    (hab : a ≤ b) {S : Set ℝ} (hS : S.Countable) (hf : Continuous (f i))
    (hd : ∀ x ∈ Ioo a b \ S, HasDerivAt (f i) (f' i x) x)
    (hi : IntervalIntegrable (f' i) volume a b)
    (hz : ∀ x ∉ Ioo a b, f i x = 0) (hz' : ∀ x ∉ Icc a b, f' i x = 0)
    (hu : MemLp (fun x : E3 ↦ ∏ k, f k (x k)) 2)
    (hg : MemLp (fun x : E3 ↦ ∏ k, (if k = i then f' k else f k) (x k)) 2) :
    IsWeakPartialDeriv (fun x ↦ ∏ k, f k (x k))
      (fun x ↦ ∏ k, (if k = i then f' k else f k) (x k)) i := by
  intro φ hφ hφc
  have hL := integrable_weak_left hu hφ hφc i
  have hR := integrable_weak_right hg hφ hφc
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφ' : Continuous fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [integral_slice i hL, integral_slice i hR, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  have hline : Continuous fun t : ℝ ↦
      (WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) i t z) : E3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun j ↦ by
        refine Fin.succAboveCases i ?_ (fun j ↦ ?_) j
        · simpa only [Fin.insertNth_apply_same] using continuous_id'
        · simpa only [Fin.insertNth_apply_succAbove] using continuous_const)
  have key := integral_mul_deriv_off_countable hab hS hf hd hi hz hz'
    (hasDerivAt_slice hφd i z) (hφ'.comp hline)
  have hc := slice_identity (∏ j : Fin 2, f (i.succAbove j) (z j)) key
  simp only [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, if_pos, Fin.succAbove_ne, if_false] at hc ⊢
  simpa only [ite_true] using hc

end LiebThirringSum
