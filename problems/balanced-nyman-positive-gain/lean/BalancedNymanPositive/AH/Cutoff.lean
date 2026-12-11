import Mathlib

/-! The positive reciprocal-integer cutoff on the whole positive half-line. -/

namespace ArithmeticHeight.Cutoff
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology BigOperators

noncomputable section

/-- Lebesgue measure on the positive half-line, using its restriction to ℝ. -/
abbrev μ : Measure ℝ := volume.restrict (Ioi 0)
abbrev H := Lp ℝ 2 μ

def scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

def generatorFn (n : ℕ) (t : ℝ) : ℝ := Int.fract (scale n / t)

theorem generator_memLp (n : ℕ) : MemLp (generatorFn n) 2 μ := by
  have hm : Measurable (generatorFn n) := measurable_fract.comp (measurable_const.div measurable_id)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  change IntegrableOn (fun t => generatorFn n t ^ 2) (Ioi 0)
  have hu : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by ext; simp only [mem_Ioi, mem_union, mem_Ioc]; grind
  rw [hu, integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) := integrableOn_const (by simp)
    refine hi.mono' ((hm.pow_const 2).aestronglyMeasurable) (ae_of_all _ (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h₁ := Int.fract_nonneg (scale n / t)
    have h₂ := Int.fract_lt_one (scale n / t)
    dsimp [generatorFn]
    nlinarith [mul_nonneg h₁ (sub_nonneg.mpr h₂.le)]
  · have hi : IntegrableOn (fun t : ℝ => scale n ^ 2 * t ^ (-2 : ℝ)) (Ioi 1)
      := (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (c := 1)
      (by norm_num) (by norm_num)).const_mul (scale n ^ 2)
    refine hi.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht' : 1 < t := ht
    have hs : 0 < scale n := by unfold scale; positivity
    have hs' : scale n ≤ 1 := by
      unfold scale
      exact (inv_le_one₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hh : 0 ≤ scale n / t := div_nonneg hs.le (by linarith)
    have hh' : scale n / t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hr : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by linarith)]
      norm_cast
    change scale n ^ 2 * t ^ (-2 : ℝ) = generatorFn n t ^ 2
    rw [generatorFn, Int.fract_eq_self.mpr ⟨hh,hh'⟩, hr, div_pow, div_eq_mul_inv]

def generator (n : ℕ) : H := (generator_memLp n).toLp (generatorFn n)

private theorem indicatorFinite : μ (Ioo (0:ℝ) 1) ≠ ∞ :=
  ne_top_of_le_ne_top (show volume (Ioo (0:ℝ) 1) ≠ ∞ by simp) (Measure.restrict_le_self (Ioo 0 1))

def target : H := indicatorConstLp 2 measurableSet_Ioo indicatorFinite (1:ℝ)

def residual (N : ℕ) (c : Fin N → ℝ) : H :=
  target - ∑ j, c j • generator j.val

def positive (f : H) : Prop := ∀ᵐ t ∂μ, 0 ≤ f t

def energy (N : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ c : Fin N → ℝ, positive (residual N c) ∧ v = ‖residual N c‖ ^ 2}

def lowerCoefficient : ℝ≥0∞ :=
  liminf (fun N : ℕ => ENNReal.ofReal (Real.log N * energy N)) atTop

theorem target_positive : positive target := by
  have h : ⇑target =ᵐ[μ] (Ioo (0:ℝ) 1).indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  filter_upwards [h] with t ht
  rw [ht]
  exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem clipped_inner_bound {r : H} (hr : positive r) (v : H) :
    ⟪r, v⟫_ℝ ≤ ‖r‖ * ‖Lp.posPart v‖ := by
  refine le_trans ?_ (real_inner_le_norm r (Lp.posPart v))
  rw [L2.inner_def, L2.inner_def]
  apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) r v) (L2.integrable_inner r (Lp.posPart v))
  filter_upwards [hr, Lp.coeFn_posPart v] with x hx hv
  simpa [Real.inner_apply, hv] using mul_le_mul_of_nonneg_right (le_max_left (v x) 0) hx

theorem reciprocal_cutoff_witness (N : ℕ) (v : H)
    (hann : ∀ j : Fin N, ⟪generator j.val, v⟫_ℝ = 0)
    (hp : 0 < ⟪target, v⟫_ℝ) :
    ⟪target, v⟫_ℝ ^ 2 / ‖Lp.posPart v‖ ^ 2 ≤ energy N := by
  apply le_csInf
  · refine ⟨‖target‖ ^ 2, fun _ => 0, ?_⟩
    simpa [residual] using target_positive
  · rintro E ⟨c, hc, rfl⟩
    have heq : ⟪residual N c, v⟫_ℝ = ⟪target, v⟫_ℝ := by
      simp [residual, inner_sub_left, sum_inner, real_inner_smul_left, hann]
    have h := clipped_inner_bound hc v
    rw [heq] at h
    have hv : 0 < ‖Lp.posPart v‖ := by
      by_contra! hneg
      have hzero := le_antisymm hneg (norm_nonneg _)
      rw [hzero, mul_zero] at h
      linarith
    apply (div_le_iff₀ (sq_pos_of_pos hv)).mpr
    simpa [mul_pow] using pow_le_pow_left₀ hp.le h 2

/-- The cutoff transfer in §21, up to the construction of the individual
annihilating packets. The two limits have independent, directly measurable
inputs: the target pairing and the positive-part energy per unit log length. -/
theorem logarithmic_transfer (v : ℕ → H) {a I : ℝ} (ha : 0 < a) (hI : 0 < I)
    (hann : ∀ᶠ N in atTop, ∀ j : Fin N, ⟪generator j.val, v N⟫_ℝ = 0)
    (htarget : Tendsto (fun N => ⟪target, v N⟫_ℝ) atTop (𝓝 a))
    (hclip : Tendsto (fun N : ℕ => ‖Lp.posPart (v N)‖ ^ 2 / Real.log N) atTop (𝓝 I)) :
    ENNReal.ofReal (a ^ 2 / I) ≤ lowerCoefficient := by
  have hratio := (htarget.pow 2).div hclip hI.ne'
  have hlim := (ENNReal.continuous_ofReal.tendsto _).comp hratio
  rw [← hlim.liminf_eq]
  refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  have htgt := htarget.eventually (Ioi_mem_nhds ha)
  filter_upwards [hann, htgt, eventually_ge_atTop 2] with N hN hp htwo
  apply ENNReal.ofReal_le_ofReal
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hw := mul_le_mul_of_nonneg_left (reciprocal_cutoff_witness N (v N) hN hp) hlog
  change ⟪target, v N⟫_ℝ ^ 2 / (‖Lp.posPart (v N)‖ ^ 2 / Real.log N) ≤ _
  rw [div_div_eq_mul_div]
  simpa only [mul_div_assoc, mul_comm] using hw

end

end ArithmeticHeight.Cutoff
