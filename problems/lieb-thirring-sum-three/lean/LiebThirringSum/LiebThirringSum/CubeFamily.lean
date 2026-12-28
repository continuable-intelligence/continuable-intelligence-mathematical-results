import LiebThirringSum.ProductGradient
import LiebThirringSum.BlochJoint

set_option autoImplicit false

/-!
# The product of three torus states cut to its own cube

A torus state `(u_a, u'_a, ν_a)_{a < m}` of `n` periods in the class of `JointLimit` (continuous
factors, derivatives off a countable set, orthonormal in `L²(0, n)`) gives on `ℝ³` the family
indexed by `σ : Fin 3 → Fin m`:

* `F_σ(x) = ∏_k 1_{[0, n]}(x_k) u_{σ k}(x_k)`, orthonormal in `L²(ℝ³)` (`cubeProduct_orthonormal`);
* with the trapezoid `θ = cubeCut n ℓ` (`0` off `(0, n)`, `1` on `[ℓ, n - ℓ]`, slope `1/ℓ` on
  the ramps) and `χ(x) = ∏_k θ(x_k)`, the cut family `cutFamily F (∏_k ν_{σ k}) χ` is the
  coordinate product `cubeState`, `√ν_σ ∏_k (θ u_{σ k})(x_k)` (`cutFamily_cubeProduct`); it lies in
  `H¹(ℝ³)` with the gradient `cubeGrad`,
  `√ν_σ ∏_k (if k = i then (θ u_{σ k})' else θ u_{σ k})(x_k)`,
  `(θ u)' = θ' u + θ u'` (`isH1_cubeState`), and satisfies the frame bound (`frame_cubeState`);
* its density is `∏_k θ(x_k)² ρ(x_k)`, `ρ = ∑_a ν_a |u_a|²` (`sum_norm_sq_cubeState`), and its
  kinetic energy is `3 (∑_a ν_a A_a)(∑_a ν_a B_a)²`, `A_a = ∫ |(θ u_a)'|²`, `B_a = ∫ |θ u_a|²`
  (`sum_kinetic_cubeGrad`);
* so the kinetic energy inequality for every number of functions bounds the kinetic energy of the
  three-dimensional state below by its density (`kinetic_cubeState`).
-/

open MeasureTheory Set Finset

namespace LiebThirringSum

/-- The pointwise bound `|a + b|² ≤ (1 + η)|b|² + (1 + 1/η)|a|²`, `η > 0`. -/
theorem norm_sq_add_le {η : ℝ} (hη : 0 < η) (a b : ℂ) :
    ‖a + b‖ ^ 2 ≤ (1 + η) * ‖b‖ ^ 2 + (1 + 1 / η) * ‖a‖ ^ 2 := by
  have hx := norm_nonneg a
  have hy := norm_nonneg b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h0 : 0 ≤ (η * ‖b‖ - ‖a‖) ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  have e : (η * ‖b‖ - ‖a‖) ^ 2 / η = η * ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ + 1 / η * ‖a‖ ^ 2 := by
    field_simp
    ring
  have e2 : (‖a‖ + ‖b‖) ^ 2 = ‖a‖ ^ 2 + 2 * ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by ring
  nlinarith

section Cut

variable {n ℓ : ℝ}

/-- The trapezoid cut-off of `[0, n]` with ramps of length `ℓ`. -/
noncomputable def cubeCut (n ℓ t : ℝ) : ℝ :=
  max 0 (min 1 (min (t / ℓ) ((n - t) / ℓ)))

/-- The derivative of `cubeCut n ℓ` off `{0, ℓ, n - ℓ, n}`. -/
noncomputable def cubeCutDeriv (n ℓ t : ℝ) : ℝ :=
  (Icc 0 ℓ).indicator (fun _ ↦ 1 / ℓ) t - (Ioc (n - ℓ) n).indicator (fun _ ↦ 1 / ℓ) t

theorem continuous_cubeCut (n ℓ : ℝ) : Continuous (cubeCut n ℓ) :=
  continuous_const.max (continuous_const.min ((continuous_id.div_const ℓ).min
    ((continuous_const.sub continuous_id).div_const ℓ)))

theorem cubeCut_nonneg (n ℓ t : ℝ) : 0 ≤ cubeCut n ℓ t := le_max_left _ _

theorem cubeCut_le_one (n ℓ t : ℝ) : cubeCut n ℓ t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cubeCut_eq_zero (hℓ : 0 < ℓ) {t : ℝ} (ht : t ∉ Ioo 0 n) : cubeCut n ℓ t = 0 := by
  refine max_eq_left ?_
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  rcases ht with h | h
  · have : t / ℓ ≤ 0 := by rw [div_le_iff₀ hℓ]; linarith
    exact (min_le_right _ _).trans ((min_le_left _ _).trans this)
  · have : (n - t) / ℓ ≤ 0 := by rw [div_le_iff₀ hℓ]; linarith
    exact (min_le_right _ _).trans ((min_le_right _ _).trans this)

theorem cubeCut_eq_one (hℓ : 0 < ℓ) {t : ℝ} (h1 : ℓ ≤ t) (h2 : t ≤ n - ℓ) :
    cubeCut n ℓ t = 1 := by
  have a : 1 ≤ t / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  have b : 1 ≤ (n - t) / ℓ := by rw [le_div_iff₀ hℓ]; linarith
  rw [cubeCut, min_eq_left (le_min a b), max_eq_right zero_le_one]

theorem hasDerivAt_cubeCut (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n) {t : ℝ}
    (ht : t ∈ Ioo 0 n \ {ℓ, n - ℓ}) : HasDerivAt (cubeCut n ℓ) (cubeCutDeriv n ℓ t) t := by
  obtain ⟨⟨h0, hn⟩, hne⟩ := ht
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  rcases lt_or_gt_of_ne hne.1 with h | h
  · have hv : cubeCutDeriv n ℓ t = 1 / ℓ := by
      rw [cubeCutDeriv, indicator_of_mem (show t ∈ Icc 0 ℓ from ⟨h0.le, h.le⟩),
        indicator_of_notMem (show t ∉ Ioc (n - ℓ) n from fun hm ↦ by linarith [hm.1]), sub_zero]
    have heq : cubeCut n ℓ =ᶠ[nhds t] fun s ↦ s / ℓ := by
      filter_upwards [Ioo_mem_nhds h0 h] with s hs
      have a : s / ℓ ≤ (n - s) / ℓ := div_le_div_of_nonneg_right (by linarith [hs.2]) hℓ.le
      have b : s / ℓ ≤ 1 := by rw [div_le_iff₀ hℓ]; linarith [hs.2]
      rw [cubeCut, min_eq_left a, min_eq_right b, max_eq_right (div_nonneg hs.1.le hℓ.le)]
    rw [hv]
    exact ((hasDerivAt_id' t).div_const ℓ).congr_of_eventuallyEq heq
  · rcases lt_or_gt_of_ne hne.2 with h' | h'
    · have hv : cubeCutDeriv n ℓ t = 0 := by
        rw [cubeCutDeriv, indicator_of_notMem (show t ∉ Icc 0 ℓ from fun hm ↦ by linarith [hm.2]),
          indicator_of_notMem (show t ∉ Ioc (n - ℓ) n from fun hm ↦ by linarith [hm.1]),
          sub_zero]
      have heq : cubeCut n ℓ =ᶠ[nhds t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds h h'] with s hs
        exact cubeCut_eq_one hℓ hs.1.le hs.2.le
      rw [hv]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq heq
    · have hv : cubeCutDeriv n ℓ t = -1 / ℓ := by
        rw [cubeCutDeriv, indicator_of_notMem (show t ∉ Icc 0 ℓ from fun hm ↦ by linarith [hm.2]),
          indicator_of_mem (show t ∈ Ioc (n - ℓ) n from ⟨h', hn.le⟩)]
        ring
      have heq : cubeCut n ℓ =ᶠ[nhds t] fun s ↦ (n - s) / ℓ := by
        filter_upwards [Ioo_mem_nhds h' hn] with s hs
        have a : (n - s) / ℓ ≤ s / ℓ := div_le_div_of_nonneg_right (by linarith [hs.1]) hℓ.le
        have b : (n - s) / ℓ ≤ 1 := by rw [div_le_iff₀ hℓ]; linarith [hs.1]
        rw [cubeCut, min_eq_right a, min_eq_right b,
          max_eq_right (div_nonneg (by linarith [hs.2]) hℓ.le)]
      rw [hv]
      exact (((hasDerivAt_id' t).const_sub n).div_const ℓ).congr_of_eventuallyEq heq

theorem cubeCutDeriv_eq_zero (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n) {t : ℝ} (ht : t ∉ Icc 0 n) :
    cubeCutDeriv n ℓ t = 0 := by
  rw [cubeCutDeriv, indicator_of_notMem (fun hm ↦ ht ⟨hm.1, by linarith [hm.2]⟩),
    indicator_of_notMem (fun hm ↦ ht ⟨by linarith [hm.1], hm.2⟩), sub_zero]

theorem measurable_cubeCutDeriv (n ℓ : ℝ) : Measurable (cubeCutDeriv n ℓ) := by
  unfold cubeCutDeriv
  exact (measurable_const.indicator measurableSet_Icc).sub
    (measurable_const.indicator measurableSet_Ioc)

theorem abs_cubeCutDeriv_le (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n) (t : ℝ) :
    |cubeCutDeriv n ℓ t| ≤ 1 / ℓ := by
  have hd : 0 < 1 / ℓ := by positivity
  by_cases h1 : t ∈ Icc 0 ℓ
  · have h3 : t ∉ Ioc (n - ℓ) n := fun hm ↦ by linarith [hm.1, h1.2]
    rw [cubeCutDeriv, indicator_of_mem h1, indicator_of_notMem h3, sub_zero, abs_of_pos hd]
  · rw [cubeCutDeriv, indicator_of_notMem h1, zero_sub, abs_neg]
    by_cases h3 : t ∈ Ioc (n - ℓ) n
    · rw [indicator_of_mem h3, abs_of_pos hd]
    · rw [indicator_of_notMem h3, abs_zero]
      exact hd.le

/-- The cut factor `θ v`. -/
noncomputable def cutFactor (n ℓ : ℝ) (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  (cubeCut n ℓ t : ℂ) * v t

/-- The derivative `θ' v + θ v'` of the cut factor. -/
noncomputable def cutFactorDeriv (n ℓ : ℝ) (v v' : ℝ → ℂ) (t : ℝ) : ℂ :=
  (cubeCutDeriv n ℓ t : ℂ) * v t + (cubeCut n ℓ t : ℂ) * v' t

theorem continuous_cutFactor (n ℓ : ℝ) {v : ℝ → ℂ} (hv : Continuous v) :
    Continuous (cutFactor n ℓ v) :=
  (Complex.continuous_ofReal.comp (continuous_cubeCut n ℓ)).mul hv

theorem cutFactor_eq_zero (hℓ : 0 < ℓ) (v : ℝ → ℂ) {t : ℝ} (ht : t ∉ Ioo 0 n) :
    cutFactor n ℓ v t = 0 := by
  rw [cutFactor, cubeCut_eq_zero hℓ ht, Complex.ofReal_zero, zero_mul]

theorem cutFactorDeriv_eq_zero (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n) (v v' : ℝ → ℂ) {t : ℝ}
    (ht : t ∉ Icc 0 n) : cutFactorDeriv n ℓ v v' t = 0 := by
  rw [cutFactorDeriv, cubeCutDeriv_eq_zero hℓ h2 ht,
    cubeCut_eq_zero hℓ fun h ↦ ht (Ioo_subset_Icc_self h)]
  simp

theorem hasDerivAt_cutFactor (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n) {v v' : ℝ → ℂ} {S : Set ℝ}
    (hd : ∀ x ∉ S, HasDerivAt v (v' x) x) {t : ℝ} (ht : t ∈ Ioo 0 n \ (S ∪ {ℓ, n - ℓ})) :
    HasDerivAt (cutFactor n ℓ v) (cutFactorDeriv n ℓ v v' t) t := by
  have h1 : t ∈ Ioo 0 n \ {ℓ, n - ℓ} := ⟨ht.1, fun h ↦ ht.2 (Or.inr h)⟩
  have h3 : t ∉ S := fun h ↦ ht.2 (Or.inl h)
  exact (hasDerivAt_cubeCut hℓ h2 h1).ofReal_comp.mul (hd t h3)

theorem intervalIntegrable_cutFactorDeriv (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n) {v v' : ℝ → ℂ}
    (hv : Continuous v) (hi : IntervalIntegrable v' volume 0 n) :
    IntervalIntegrable (cutFactorDeriv n ℓ v v') volume 0 n := by
  have hθ' : IntervalIntegrable (fun t ↦ (cubeCutDeriv n ℓ t : ℂ)) volume 0 n := by
    refine (intervalIntegrable_const :
      IntervalIntegrable (fun _ ↦ (1 / ℓ : ℝ)) volume 0 n).mono_fun'
      (Complex.measurable_ofReal.comp (measurable_cubeCutDeriv n ℓ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Complex.norm_real, Real.norm_eq_abs]
    exact abs_cubeCutDeriv_le hℓ h2 t
  exact (hθ'.mul_continuousOn hv.continuousOn).add
    (hi.continuousOn_mul (Complex.continuous_ofReal.comp (continuous_cubeCut n ℓ)).continuousOn)

theorem norm_sq_cutFactorDeriv_le {η : ℝ} (hη : 0 < η) (v v' : ℝ → ℂ) (t : ℝ) :
    ‖cutFactorDeriv n ℓ v v' t‖ ^ 2 ≤
      (1 + η) * ‖v' t‖ ^ 2 + (1 + 1 / η) * (cubeCutDeriv n ℓ t ^ 2 * ‖v t‖ ^ 2) := by
  have h := norm_sq_add_le hη ((cubeCutDeriv n ℓ t : ℂ) * v t) ((cubeCut n ℓ t : ℂ) * v' t)
  have hb : ‖(cubeCut n ℓ t : ℂ) * v' t‖ ^ 2 ≤ ‖v' t‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (cubeCut_nonneg n ℓ t) (cubeCut_le_one n ℓ t))
  have ha : ‖(cubeCutDeriv n ℓ t : ℂ) * v t‖ ^ 2 = cubeCutDeriv n ℓ t ^ 2 * ‖v t‖ ^ 2 := by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [ha] at h
  rw [cutFactorDeriv]
  have h1 : 0 ≤ 1 + η := by linarith
  linarith [mul_le_mul_of_nonneg_left hb h1]

theorem intervalIntegrable_norm_sq_cutFactorDeriv (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n)
    {v v' : ℝ → ℂ} (hv : Continuous v) (hi : IntervalIntegrable v' volume 0 n)
    (hi2 : IntervalIntegrable (fun t ↦ ‖v' t‖ ^ 2) volume 0 n) :
    IntervalIntegrable (fun t ↦ ‖cutFactorDeriv n ℓ v v' t‖ ^ 2) volume 0 n := by
  have hg : IntervalIntegrable
      (fun t ↦ (1 + 1) * ‖v' t‖ ^ 2 + (1 + 1 / 1) * ((1 / ℓ) ^ 2 * ‖v t‖ ^ 2)) volume 0 n :=
    (hi2.const_mul _).add ((((hv.norm.pow 2).intervalIntegrable 0 n).const_mul _).const_mul _)
  refine hg.mono_fun'
    ((intervalIntegrable_cutFactorDeriv hℓ h2 hv hi).def'.aestronglyMeasurable.norm.pow 2)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  have h := norm_sq_cutFactorDeriv_le (n := n) (ℓ := ℓ) one_pos v v' t
  have hd : cubeCutDeriv n ℓ t ^ 2 ≤ (1 / ℓ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_cubeCutDeriv_le hℓ h2 t) 2
  simp only [norm_pow, norm_norm]
  nlinarith [mul_le_mul_of_nonneg_right hd (sq_nonneg ‖v t‖)]

end Cut

/-- A constant multiple of an `H¹` function. -/
theorem isH1_const_mul (c : ℂ) {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (h : IsH1WithGradient u G) :
    IsH1WithGradient (fun x ↦ c * u x) (fun i x ↦ c * G i x) :=
  ⟨h.1.const_mul c, fun i ↦ ⟨(h.2 i).1.const_mul c, isWeakPartialDeriv_const_mul c (h.2 i).2⟩⟩

/-- A coordinate product of one-dimensional factors, each continuous, zero off `(a, b)` and
differentiable on `(a, b)` off one countable set with a derivative in `L²(a, b)` vanishing off
`[a, b]`, lies in `H¹(ℝ³)` with the gradient `(∏_k (if k = i then f'_k else f_k)(x_k))_i`. -/
theorem isH1_coordProd (f f' : Fin 3 → ℝ → ℂ) {a b : ℝ} (hab : a ≤ b) {S : Set ℝ}
    (hS : S.Countable) (hf : ∀ k, Continuous (f k))
    (hd : ∀ k, ∀ x ∈ Ioo a b \ S, HasDerivAt (f k) (f' k x) x)
    (hi : ∀ k, IntervalIntegrable (f' k) volume a b)
    (hi2 : ∀ k, IntervalIntegrable (fun t ↦ ‖f' k t‖ ^ 2) volume a b)
    (hz : ∀ k, ∀ x ∉ Ioo a b, f k x = 0) (hz' : ∀ k, ∀ x ∉ Icc a b, f' k x = 0) :
    IsH1WithGradient (fun x ↦ ∏ k, f k (x k))
      (fun i x ↦ ∏ k, (if k = i then f' k else f k) (x k)) := by
  have hzc : ∀ k, ∀ x ∉ Icc a b, f k x = 0 := fun k x hx ↦
    hz k x fun h ↦ hx (Ioo_subset_Icc_self h)
  have hf1 : ∀ k, Integrable (f k) := fun k ↦
    integrable_of_intervalIntegrable_of_zero hab ((hf k).intervalIntegrable a b) (hzc k)
  have hf2 : ∀ k, Integrable fun t ↦ ‖f k t‖ ^ 2 := fun k ↦
    integrable_of_intervalIntegrable_of_zero hab (((hf k).norm.pow 2).intervalIntegrable a b)
      fun x hx ↦ by simp [hzc k x hx]
  have hg1 : ∀ k, Integrable (f' k) := fun k ↦
    integrable_of_intervalIntegrable_of_zero hab (hi k) (hz' k)
  have hg2 : ∀ k, Integrable fun t ↦ ‖f' k t‖ ^ 2 := fun k ↦
    integrable_of_intervalIntegrable_of_zero hab (hi2 k) fun x hx ↦ by simp [hz' k x hx]
  have hu := memLp_coordProd hf1 hf2
  refine ⟨hu, fun i ↦ ?_⟩
  have hh1 : ∀ k, Integrable (if k = i then f' k else f k) := fun k ↦ by
    split_ifs
    exacts [hg1 k, hf1 k]
  have hh2 : ∀ k, Integrable fun t ↦ ‖(if k = i then f' k else f k) t‖ ^ 2 := fun k ↦ by
    split_ifs
    exacts [hg2 k, hf2 k]
  have hg := memLp_coordProd hh1 hh2
  exact ⟨hg, isWeakPartialDeriv_coordProd f f' i hab hS (hf i) (hd i) (hi i) (hz i) (hz' i) hu hg⟩

section Cube

variable {n ℓ : ℝ} {m : ℕ}

/-- The product `F_σ(x) = ∏_k 1_{[0, n]}(x_k) u_{σ k}(x_k)` of a torus state of `n` periods. -/
noncomputable def cubeProduct (n : ℝ) (u : Fin m → ℝ → ℂ) (σ : Fin 3 → Fin m) (x : E3) : ℂ :=
  ∏ k, (Icc 0 n).indicator (u (σ k)) (x k)

/-- The occupation `ν_σ = ∏_k ν_{σ k}`. -/
noncomputable def cubeWeight (ν : Fin m → ℝ) (σ : Fin 3 → Fin m) : ℝ :=
  ∏ k, ν (σ k)

/-- The cut-off `χ(x) = ∏_k θ(x_k)` of the cube `[0, n]³`. -/
noncomputable def cubeChi (n ℓ : ℝ) (x : E3) : ℝ :=
  ∏ k, cubeCut n ℓ (x k)

/-- The cut three-dimensional state `√ν_σ ∏_k (θ u_{σ k})(x_k)`. -/
noncomputable def cubeState (n ℓ : ℝ) (u : Fin m → ℝ → ℂ) (ν : Fin m → ℝ) (σ : Fin 3 → Fin m)
    (x : E3) : ℂ :=
  (Real.sqrt (cubeWeight ν σ) : ℂ) * ∏ k, cutFactor n ℓ (u (σ k)) (x k)

/-- The gradient of the cut state. -/
noncomputable def cubeGrad (n ℓ : ℝ) (u u' : Fin m → ℝ → ℂ) (ν : Fin m → ℝ)
    (σ : Fin 3 → Fin m) (i : Fin 3) (x : E3) : ℂ :=
  (Real.sqrt (cubeWeight ν σ) : ℂ) *
    ∏ k, (if k = i then cutFactorDeriv n ℓ (u (σ k)) (u' (σ k)) else cutFactor n ℓ (u (σ k)))
      (x k)

theorem integral_indicator_inner (hn : 0 ≤ n) (v w : ℝ → ℂ) :
    ∫ t, starRingEnd ℂ ((Icc 0 n).indicator v t) * (Icc 0 n).indicator w t =
      ∫ t in (0 : ℝ)..n, starRingEnd ℂ (v t) * w t := by
  rw [integral_eq_intervalIntegral_of_zero hn fun t ht ↦ by simp [indicator_of_notMem ht]]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le hn] at ht
  simp only [indicator_of_mem ht]

/-- The products of a torus state are orthonormal in `L²(ℝ³)`. -/
theorem cubeProduct_orthonormal (hn : 0 ≤ n) {u : Fin m → ℝ → ℂ}
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    (σ τ : Fin 3 → Fin m) :
    l2Inner (cubeProduct n u σ) (cubeProduct n u τ) = if σ = τ then 1 else 0 := by
  have e : ∀ x : E3, starRingEnd ℂ (cubeProduct n u σ x) * cubeProduct n u τ x =
      ∏ k, starRingEnd ℂ ((Icc 0 n).indicator (u (σ k)) (x k)) *
        (Icc 0 n).indicator (u (τ k)) (x k) := fun x ↦ by
    rw [cubeProduct, cubeProduct, map_prod, ← prod_mul_distrib]
  rw [l2Inner]
  simp only [e]
  rw [integral_coordProd (fun k t ↦ starRingEnd ℂ ((Icc 0 n).indicator (u (σ k)) t) *
    (Icc 0 n).indicator (u (τ k)) t)]
  simp only [integral_indicator_inner hn, horth]
  rw [Fintype.prod_boole]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [if_neg h, if_neg]
    exact fun h' ↦ h (funext h')

theorem memLp_cubeProduct {u : Fin m → ℝ → ℂ} (hu : ∀ j, Continuous (u j))
    (σ : Fin 3 → Fin m) : MemLp (cubeProduct n u σ) 2 := by
  have h1 : ∀ k, Integrable ((Icc 0 n).indicator (u (σ k))) := fun k ↦
    ((hu (σ k)).integrableOn_Icc).integrable_indicator measurableSet_Icc
  have h2 : ∀ k, Integrable fun t ↦ ‖(Icc 0 n).indicator (u (σ k)) t‖ ^ 2 := fun k ↦ by
    refine ((((hu (σ k)).norm.pow 2).integrableOn_Icc (a := 0) (b := n)).integrable_indicator
      measurableSet_Icc).congr (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Icc 0 n <;> simp [ht]
  exact memLp_coordProd h1 h2

theorem cutFamily_cubeProduct (hℓ : 0 < ℓ) (u : Fin m → ℝ → ℂ) (ν : Fin m → ℝ)
    (σ : Fin 3 → Fin m) (x : E3) :
    ((Real.sqrt (cubeWeight ν σ) * cubeChi n ℓ x : ℝ) : ℂ) * cubeProduct n u σ x =
      cubeState n ℓ u ν σ x := by
  rw [cubeState, Complex.ofReal_mul, mul_assoc, cubeChi, cubeProduct, Complex.ofReal_prod,
    ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k _ ↦ ?_
  rw [cutFactor]
  by_cases hk : x k ∈ Icc 0 n
  · rw [indicator_of_mem hk]
  · rw [indicator_of_notMem hk, cubeCut_eq_zero hℓ fun h ↦ hk (Ioo_subset_Icc_self h)]
    simp

theorem continuous_cubeChi (n ℓ : ℝ) : Continuous (cubeChi n ℓ) :=
  continuous_finsetProd _ fun k _ ↦
    (continuous_cubeCut n ℓ).comp (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k)

/-- The frame bound of the cut state: `∑_σ |⟨g_σ, h⟩|² ≤ ‖h‖²`. -/
theorem frame_cubeState (hℓ : 0 < ℓ) (hn : 0 ≤ n) {u : Fin m → ℝ → ℂ}
    (hu : ∀ j, Continuous (u j))
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    {ν : Fin m → ℝ} (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1) (h : E3 → ℂ) (hh : MemLp h 2) :
    ∑ σ, ‖l2Inner (cubeState n ℓ u ν σ) h‖ ^ 2 ≤ ∫ x, ‖h x‖ ^ 2 := by
  set e := Fintype.equivFin (Fin 3 → Fin m)
  have hO : IsOrthonormalFamily fun j ↦ cubeProduct n u (e.symm j) := fun j k ↦ by
    rw [cubeProduct_orthonormal hn horth]
    simp only [e.symm.injective.eq_iff]
  have hν' : ∀ j, 0 ≤ cubeWeight ν (e.symm j) ∧ cubeWeight ν (e.symm j) ≤ 1 := fun j ↦
    ⟨prod_nonneg fun k _ ↦ (hν _).1, prod_le_one (fun k _ ↦ (hν _).1) fun k _ ↦ (hν _).2⟩
  have hχ : ∀ x, 0 ≤ cubeChi n ℓ x ∧ cubeChi n ℓ x ≤ 1 := fun x ↦
    ⟨prod_nonneg fun k _ ↦ cubeCut_nonneg n ℓ _,
      prod_le_one (fun k _ ↦ cubeCut_nonneg n ℓ _) fun k _ ↦ cubeCut_le_one n ℓ _⟩
  have hfr := frame_cutFamily (fun j ↦ memLp_cubeProduct hu (e.symm j)) hO hν'
    (continuous_cubeChi n ℓ).aestronglyMeasurable hχ h hh
  have heq : ∀ j, cutFamily (fun j ↦ cubeProduct n u (e.symm j))
      (fun j ↦ cubeWeight ν (e.symm j)) (cubeChi n ℓ) j = cubeState n ℓ u ν (e.symm j) :=
    fun j ↦ funext fun x ↦ cutFamily_cubeProduct hℓ u ν (e.symm j) x
  simp only [heq] at hfr
  rwa [← e.symm.sum_comp]

/-- The cut state lies in `H¹(ℝ³)` with the gradient `cubeGrad`. -/
theorem isH1_cubeState (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n) {u u' : Fin m → ℝ → ℂ} {S : Set ℝ}
    (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun t ↦ ‖u' j t‖ ^ 2) volume 0 n) (ν : Fin m → ℝ)
    (σ : Fin 3 → Fin m) :
    IsH1WithGradient (cubeState n ℓ u ν σ) (cubeGrad n ℓ u u' ν σ) := by
  have h0n : (0 : ℝ) ≤ n := by linarith
  have hS' : (S ∪ {ℓ, n - ℓ}).Countable := hS.union ((countable_singleton _).insert _)
  have h := isH1_coordProd (fun k ↦ cutFactor n ℓ (u (σ k)))
    (fun k ↦ cutFactorDeriv n ℓ (u (σ k)) (u' (σ k))) h0n hS'
    (fun k ↦ continuous_cutFactor n ℓ (hu _))
    (fun k x hx ↦ hasDerivAt_cutFactor hℓ h2 (hd _) hx)
    (fun k ↦ intervalIntegrable_cutFactorDeriv hℓ h2 (hu _) (hi _))
    (fun k ↦ intervalIntegrable_norm_sq_cutFactorDeriv hℓ h2 (hu _) (hi _) (hi2 _))
    (fun k x hx ↦ cutFactor_eq_zero hℓ _ hx) (fun k x hx ↦ cutFactorDeriv_eq_zero hℓ h2 _ _ hx)
  exact isH1_const_mul _ h

/-- The density of the cut state is `∏_k θ(x_k)² ρ(x_k)`. -/
theorem sum_norm_sq_cubeState (n ℓ : ℝ) (u : Fin m → ℝ → ℂ) {ν : Fin m → ℝ}
    (hν : ∀ j, 0 ≤ ν j) (x : E3) :
    ∑ σ, ‖cubeState n ℓ u ν σ x‖ ^ 2 =
      ∏ k, (cubeCut n ℓ (x k) ^ 2 * ∑ a, ν a * ‖u a (x k)‖ ^ 2) := by
  have e : ∀ σ : Fin 3 → Fin m, ‖cubeState n ℓ u ν σ x‖ ^ 2 =
      ∏ k, (ν (σ k) * (cubeCut n ℓ (x k) ^ 2 * ‖u (σ k) (x k)‖ ^ 2)) := by
    intro σ
    rw [cubeState, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (show 0 ≤ cubeWeight ν σ from prod_nonneg fun k _ ↦ hν _), norm_prod,
      ← Finset.prod_pow, cubeWeight,
      ← prod_mul_distrib]
    refine prod_congr rfl fun k _ ↦ ?_
    rw [cutFactor, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [e]
  rw [← Fintype.prod_sum (fun k a ↦ ν a * (cubeCut n ℓ (x k) ^ 2 * ‖u a (x k)‖ ^ 2))]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun a _ ↦ by ring

/-- The kinetic energy of the cut state factorises over the coordinates. -/
theorem kinetic_cubeGrad (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n) {u u' : Fin m → ℝ → ℂ} {S : Set ℝ}
    (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun t ↦ ‖u' j t‖ ^ 2) volume 0 n) {ν : Fin m → ℝ}
    (hν : ∀ j, 0 ≤ ν j) (σ : Fin 3 → Fin m) :
    kinetic (cubeGrad n ℓ u u' ν σ) = ENNReal.ofReal (∑ i : Fin 3, ∏ k, (ν (σ k) *
      if k = i then ∫ t, ‖cutFactorDeriv n ℓ (u (σ k)) (u' (σ k)) t‖ ^ 2
      else ∫ t, ‖cutFactor n ℓ (u (σ k)) t‖ ^ 2)) := by
  rw [kinetic_eq_ofReal (isH1_cubeState hℓ h2 hS hu hd hi hi2 ν σ)]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have e : ∀ x : E3, ‖cubeGrad n ℓ u u' ν σ i x‖ ^ 2 = ∏ k, (ν (σ k) *
      ‖(if k = i then cutFactorDeriv n ℓ (u (σ k)) (u' (σ k)) else cutFactor n ℓ (u (σ k)))
        (x k)‖ ^ 2) := by
    intro x
    rw [cubeGrad, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (show 0 ≤ cubeWeight ν σ from prod_nonneg fun k _ ↦ hν _), norm_prod,
      ← Finset.prod_pow, cubeWeight,
      ← prod_mul_distrib]
  simp only [e]
  rw [integral_coordProd (fun k t ↦ ν (σ k) *
    ‖(if k = i then cutFactorDeriv n ℓ (u (σ k)) (u' (σ k)) else cutFactor n ℓ (u (σ k))) t‖ ^ 2)]
  refine prod_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]
  split_ifs <;> rfl

/-- The sum over the three-dimensional family:
`∑_σ ∑_i ∏_k ν_{σ k} c_{ik}(σ k) = 3 (∑ ν A)(∑ ν B)²`. -/
theorem sum_cube_kinetic (ν A B : Fin m → ℝ) :
    ∑ σ : Fin 3 → Fin m, ∑ i : Fin 3, ∏ k, (ν (σ k) * if k = i then A (σ k) else B (σ k)) =
      3 * (∑ a, ν a * A a) * (∑ a, ν a * B a) ^ 2 := by
  have hs : ∀ i : Fin 3, ∑ σ : Fin 3 → Fin m, ∏ k, (ν (σ k) * if k = i then A (σ k) else B (σ k))
      = ∏ k, ∑ a, (ν a * if k = i then A a else B a) := fun i ↦
    (Fintype.prod_sum (fun k a ↦ ν a * if k = i then A a else B a)).symm
  rw [Finset.sum_comm, Fin.sum_univ_three, hs, hs, hs]
  simp only [Fin.prod_univ_three]
  simp
  ring

/-- The kinetic energy inequality for every number of functions, applied to the cut product of
a torus state: `K₃^cl ∫ (∏_k θ² ρ (x_k))^{5/3} ≤ 3 (∑_a ν_a A_a)(∑_a ν_a B_a)²`. -/
theorem kinetic_cubeState (hK : ∀ N, KineticInequality N) (hℓ : 0 < ℓ) (h2 : 2 * ℓ ≤ n)
    {u u' : Fin m → ℝ → ℂ} {S : Set ℝ} (hS : S.Countable) (hu : ∀ j, Continuous (u j))
    (hd : ∀ j, ∀ x ∉ S, HasDerivAt (u j) (u' j x) x)
    (hi : ∀ j, IntervalIntegrable (u' j) volume 0 n)
    (hi2 : ∀ j, IntervalIntegrable (fun t ↦ ‖u' j t‖ ^ 2) volume 0 n)
    (horth : ∀ i j, ∫ x in (0 : ℝ)..n, starRingEnd ℂ (u i x) * u j x = if i = j then 1 else 0)
    {ν : Fin m → ℝ} (hν : ∀ j, 0 ≤ ν j ∧ ν j ≤ 1) :
    ENNReal.ofReal Kcl3 * ∫⁻ x : E3, ENNReal.ofReal
        ((∏ k, (cubeCut n ℓ (x k) ^ 2 * ∑ a, ν a * ‖u a (x k)‖ ^ 2)) ^ ((5 : ℝ) / 3)) ≤
      ENNReal.ofReal (3 * (∑ a, ν a * ∫ t, ‖cutFactorDeriv n ℓ (u a) (u' a) t‖ ^ 2) *
        (∑ a, ν a * ∫ t, ‖cutFactor n ℓ (u a) t‖ ^ 2) ^ 2) := by
  have h0n : (0 : ℝ) ≤ n := by linarith
  have hk := kinetic_of_frame hK (fun σ ↦ isH1_cubeState hℓ h2 hS hu hd hi hi2 ν σ)
    (frame_cubeState hℓ h0n hu horth hν)
  simp only [sum_norm_sq_cubeState n ℓ u (fun j ↦ (hν j).1)] at hk
  refine hk.trans_eq ?_
  rw [← sum_cube_kinetic, ENNReal.ofReal_sum_of_nonneg]
  · exact sum_congr rfl fun σ _ ↦ kinetic_cubeGrad hℓ h2 hS hu hd hi hi2 (fun j ↦ (hν j).1) σ
  · intro σ _
    refine sum_nonneg fun i _ ↦ prod_nonneg fun k _ ↦ mul_nonneg (hν _).1 ?_
    split_ifs
    exacts [integral_nonneg fun t ↦ sq_nonneg _, integral_nonneg fun t ↦ sq_nonneg _]

end Cube

end LiebThirringSum
