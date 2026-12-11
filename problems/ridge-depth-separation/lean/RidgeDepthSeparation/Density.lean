import Mathlib
import RidgeDepthSeparation.Core

set_option autoImplicit false

/-!
# The ridge inequality for square integrable functions
-/

namespace RidgeDepthSeparation

open MeasureTheory Filter Topology

/-- If `g ∘ f` is almost everywhere measurable, with `f` continuous, then `g` may be replaced by a
Borel function. -/
theorem exists_measurable_profile {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ}
    (hf : Continuous f) {g : ℝ → ℝ} (hg : AEStronglyMeasurable (fun x => g (f x)) μ) :
    ∃ g' : ℝ → ℝ, Measurable g' ∧ ∀ᵐ x ∂μ, g (f x) = g' (f x) := by
  obtain ⟨h, hh, hgh⟩ := hg
  obtain ⟨v, hv, hvh⟩ := eventually_iff_exists_mem.1 hgh
  set s : Set E := (toMeasurable μ vᶜ)ᶜ with hsdef
  have hs : ∀ x ∈ s, g (f x) = h x := fun x hx => hvh x (by
    by_contra hxv; exact hx (subset_toMeasurable μ vᶜ hxv))
  have hsm : MeasurableSet s := (measurableSet_toMeasurable μ vᶜ).compl
  have hs0 : μ sᶜ = 0 := by rw [hsdef, compl_compl, measure_toMeasurable]; exact hv
  have hK : ∀ n : ℕ, ∃ K ⊆ s, IsCompact K ∧ μ (s \ K) < (n + 1 : ENNReal)⁻¹ := fun n =>
    hsm.exists_isCompact_sdiff_lt (measure_ne_top μ s) (by simp)
  choose K hKs hKc hKμ using hK
  set T : Set E := ⋃ n, K n with hT
  have hTm : MeasurableSet T := MeasurableSet.iUnion fun n => (hKc n).isClosed.measurableSet
  have hTs : T ⊆ s := Set.iUnion_subset hKs
  have hT0 : μ Tᶜ = 0 := by
    have h1 : μ (s \ T) = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := ε) (by simpa using hε.ne')
      rw [zero_add]
      calc μ (s \ T) ≤ μ (s \ K n) := measure_mono (Set.sdiff_subset_sdiff_right
            (Set.subset_iUnion K n))
        _ ≤ (n + 1 : ENNReal)⁻¹ := (hKμ n).le
        _ ≤ (n : ENNReal)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
        _ ≤ ε := hn.le
    refine measure_mono_null (t := sᶜ ∪ s \ T) (fun x hx => ?_) (measure_union_null hs0 h1)
    by_cases hxs : x ∈ s
    · exact Or.inr ⟨hxs, hx⟩
    · exact Or.inl hxs
  have : StandardBorelSpace T := hTm.standardBorel
  set F : T → ℝ := fun x => f x
  have hF : Measurable F := hf.measurable.comp measurable_subtype_coe
  have hrange : MeasurableSet (Set.range F) := by
    have h1 : Set.range F = ⋃ n, f '' K n := by
      rw [← Set.image_iUnion, ← hT]
      ext y; simp [F]
    rw [h1]
    exact MeasurableSet.iUnion fun n => ((hKc n).image hf).isClosed.measurableSet
  have h2 : Measurable (g ∘ F) := by
    have h3 : g ∘ F = fun x : T => h x := funext fun x => hs x (hTs x.2)
    rw [h3]
    exact hh.measurable.comp measurable_subtype_coe
  have h4 := hF.measurable_comp_iff_restrict.1 h2
  refine ⟨Function.extend Subtype.val (Set.domRestrict (Set.range F) g) fun _ => 0,
    (MeasurableEmbedding.subtype_coe hrange).measurable_extend h4 measurable_const, ?_⟩
  have h5 : ∀ᵐ x ∂μ, x ∈ T := hT0
  filter_upwards [h5] with x hx
  have h6 := (Subtype.val_injective (p := (· ∈ Set.range F))).extend_apply
    (Set.domRestrict (Set.range F) g) (fun _ => 0) ⟨f x, ⟨⟨x, hx⟩, rfl⟩⟩
  exact h6.symm

/-- Polynomials are dense among the square integrable functions of a bounded continuous function. -/
theorem exists_polynomial_profile {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] {f : E → ℝ}
    (hf : Continuous f) {R : ℝ} (hR : ∀ᵐ x ∂μ, f x ∈ Set.Icc (-R) R) {g : ℝ → ℝ}
    (hg : MemLp (fun x => g (f x)) 2 μ) {ε : ENNReal} (hε : ε ≠ 0) :
    ∃ p : Polynomial ℝ, eLpNorm (fun x => g (f x) - p.eval (f x)) 2 μ ≤ ε := by
  obtain ⟨g', hg', hgg⟩ := exists_measurable_profile hf hg.1
  have h1 : MemLp g' 2 (μ.map f) := by
    rw [memLp_map_measure_iff hg'.aestronglyMeasurable hf.aemeasurable]
    exact (memLp_congr_ae hgg).1 hg
  have hε2 : ε / 2 ≠ 0 := by simpa using hε
  obtain ⟨b, hb, -⟩ := h1.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofNat_ne_top hε2
  set c : ENNReal := μ Set.univ ^ (2 : ENNReal).toReal⁻¹ with hc
  have hctop : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ c * ENNReal.ofReal δ ≤ ε / 2 := by
    obtain ⟨n, hn, hn'⟩ := ENNReal.exists_nnreal_pos_mul_lt hctop hε2
    exact ⟨n, by exact_mod_cast hn, by rw [mul_comm, ENNReal.ofReal_coe_nnreal]; exact hn'.le⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-R) R b b.continuous.continuousOn δ hδ
  refine ⟨p, ?_⟩
  have h2 : eLpNorm (fun x => g (f x) - b (f x)) 2 μ ≤ ε / 2 := by
    have h3 : eLpNorm (g' - ⇑b) 2 (μ.map f) = eLpNorm ((g' - ⇑b) ∘ f) 2 μ :=
      eLpNorm_map_measure (hg'.sub b.continuous.measurable).aestronglyMeasurable hf.aemeasurable
    rw [h3] at hb
    refine le_trans (le_of_eq (eLpNorm_congr_ae ?_)) hb
    filter_upwards [hgg] with x hx
    simp [hx]
  have h4 : eLpNorm (fun x => b (f x) - p.eval (f x)) 2 μ ≤ ε / 2 := by
    refine (eLpNorm_le_of_ae_bound (C := δ) ?_).trans hδε
    filter_upwards [hR] with x hx
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hp _ hx).le
  have h5 : (fun x => g (f x) - p.eval (f x)) =
      (fun x => g (f x) - b (f x)) + fun x => b (f x) - p.eval (f x) := by
    ext x; simp
  rw [h5]
  refine (eLpNorm_add_le (hg.1.sub (b.continuous.comp hf).aestronglyMeasurable)
    ((b.continuous.comp hf).sub (p.continuous.comp hf)).aestronglyMeasurable
    (by norm_num)).trans ?_
  calc _ ≤ ε / 2 + ε / 2 := add_le_add h2 h4
    _ = ε := ENNReal.add_halves ε

/-- The norm of `L²` as a real number. -/
noncomputable def nrm {E : Type*} [MeasurableSpace E] (μ : Measure E) (f : E → ℝ) : ℝ :=
  (eLpNorm f 2 μ).toReal

section nrm

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

theorem nrm_nonneg (f : E → ℝ) : 0 ≤ nrm μ f := ENNReal.toReal_nonneg

theorem integral_sq_eq_nrm_sq {f : E → ℝ} (hf : MemLp f 2 μ) : ∫ x, f x ^ 2 ∂μ = nrm μ f ^ 2 := by
  have h0 : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  rw [nrm, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

theorem nrm_add_le {f g : E → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    nrm μ (f + g) ≤ nrm μ f + nrm μ g := by
  rw [nrm, nrm, nrm, ← ENNReal.toReal_add hf.2.ne hg.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.2.ne, hg.2.ne⟩)
    (eLpNorm_add_le hf.1 hg.1 (by norm_num))

theorem nrm_sum_le {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    nrm μ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nrm μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nrm]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (nrm_add_le (hf a (by simp)) (memLp_finsetSum' s fun i hi => hf i (by simp [hi]))).trans
      ?_
    gcongr
    exact ih fun i hi => hf i (by simp [hi])

theorem nrm_neg (f : E → ℝ) : nrm μ (-f) = nrm μ f := by rw [nrm, nrm, eLpNorm_neg]

end nrm

variable {d : ℕ}

/-- The ridge inequality: if a square integrable radial function on the unit ball has squared
distance at least `A₀` from the radial polynomials of degree `< m` in `|x|²`, its squared distance
from any sum of `r` square integrable ridge functions is at least `(1 - r / N) A₀`, with `N` the
dimension of the homogeneous polynomials of degree `m`. -/
theorem ridge_memLp (hd : 1 ≤ d) (m : ℕ) {φ : ℝ → ℝ}
    (hφ : MemLp (fun x : EuclideanSpace ℝ (Fin d) => φ ‖x‖) 2
      (volume.restrict (Metric.closedBall 0 1))) {r : ℕ} (w : Fin r → EuclideanSpace ℝ (Fin d))
    (g : Fin r → ℝ → ℝ)
    (hg : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2
      (volume.restrict (Metric.closedBall 0 1))) {A₀ : ℝ} (hA₀ : 0 ≤ A₀)
    (h : ∀ q : Polynomial ℝ, q.degree < m → A₀ ≤
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        (φ ‖x‖ - q.eval (‖x‖ ^ 2)) ^ 2) :
    (1 - r / (d + m - 1).choose m : ℝ) * A₀ ≤
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 := by
  set μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Metric.closedBall 0 1) with hμ
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hmem : ∀ᵐ x ∂μ, ‖x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with x hx
    simpa using hx
  have hcont : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → MemLp f 2 μ := by
    intro f hf
    obtain ⟨c, hc⟩ := (isCompact_closedBall
      (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn hf.continuousOn
    refine MemLp.of_bound hf.aestronglyMeasurable c ?_
    filter_upwards [hmem] with x hx
    exact hc x (by simpa using hx)
  set θ : ℝ := 1 - r / (d + m - 1).choose m
  rcases le_or_gt θ 0 with hθ | hθ
  · exact (mul_nonpos_of_nonpos_of_nonneg hθ hA₀).trans (integral_nonneg fun x => sq_nonneg _)
  set F : EuclideanSpace ℝ (Fin d) → ℝ := fun x => φ ‖x‖ with hF
  set G : Fin r → EuclideanSpace ℝ (Fin d) → ℝ := fun j x => g j (inner ℝ (w j) x) with hG
  have hFG : MemLp (F - ∑ j, G j) 2 μ := hφ.sub (memLp_finsetSum' _ fun j _ => hg j)
  have hX : ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2 ∂μ = nrm μ (F - ∑ j, G j) ^ 2 := by
    rw [← integral_sq_eq_nrm_sq hFG]
    simp [hF, hG]
  rw [hX]
  set a := √A₀ with ha
  set X := nrm μ (F - ∑ j, G j) with hXd
  have key : ∀ ε : ℝ, 0 < ε → θ * (max (a - ε) 0) ^ 2 ≤ (X + (r + 1) * ε) ^ 2 := by
    intro ε hε
    have hε' : ENNReal.ofReal ε ≠ 0 := by simpa using hε
    obtain ⟨p, hp⟩ := exists_polynomial_profile (μ := μ) (f := fun x => ‖x‖ ^ 2) (by fun_prop)
      (R := 1) (by
        filter_upwards [hmem] with x hx
        have := norm_nonneg x
        constructor <;> nlinarith) (g := fun t => φ √t)
      (by simpa only [Real.sqrt_sq (norm_nonneg _)] using hφ) hε'
    simp only [Real.sqrt_sq (norm_nonneg _)] at hp
    have hP : ∀ j, ∃ P : Polynomial ℝ,
        eLpNorm (fun x => g j (inner ℝ (w j) x) - P.eval (inner ℝ (w j) x)) 2 μ ≤
          ENNReal.ofReal ε := fun j =>
      exists_polynomial_profile (μ := μ) (f := fun x => inner ℝ (w j) x) (by fun_prop)
        (R := ‖w j‖) (by
          filter_upwards [hmem] with x hx
          have h1 := abs_real_inner_le_norm (w j) x
          have h2 : ‖w j‖ * ‖x‖ ≤ ‖w j‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
          exact abs_le.1 (by linarith)) (hg j) hε'
    choose P hP using hP
    set f₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => p.eval (‖x‖ ^ 2) with hf₀
    set H : Fin r → EuclideanSpace ℝ (Fin d) → ℝ := fun j x => (P j).eval (inner ℝ (w j) x) with hH
    have hf₀m : MemLp f₀ 2 μ := hcont _ (p.continuous.comp (by fun_prop))
    have hHm : ∀ j, MemLp (H j) 2 μ := fun j => hcont _ ((P j).continuous.comp (by fun_prop))
    have e1 : nrm μ (F - f₀) ≤ ε := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hp
      rwa [ENNReal.toReal_ofReal hε.le] at this
    have e2 : ∀ j, nrm μ (G j - H j) ≤ ε := fun j => by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hP j)
      rwa [ENNReal.toReal_ofReal hε.le] at this
    have h1 := ridge_polynomial hd m w p P (A₀ := (max (a - ε) 0) ^ 2) (sq_nonneg _) (by
      intro q hq
      set f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => q.eval (‖x‖ ^ 2) with hf₁
      have hf₁m : MemLp f₁ 2 μ := hcont _ (q.continuous.comp (by fun_prop))
      have h2 := h q hq
      have h3 : ∫ x, (φ ‖x‖ - q.eval (‖x‖ ^ 2)) ^ 2 ∂μ = nrm μ (F - f₁) ^ 2 :=
        integral_sq_eq_nrm_sq (hφ.sub hf₁m)
      have h4 : ∫ x, (p.eval (‖x‖ ^ 2) - q.eval (‖x‖ ^ 2)) ^ 2 ∂μ = nrm μ (f₀ - f₁) ^ 2 :=
        integral_sq_eq_nrm_sq (hf₀m.sub hf₁m)
      rw [h4]
      have h5 : a ≤ nrm μ (F - f₁) := by
        rw [h3] at h2
        exact Real.sqrt_le_iff.2 ⟨nrm_nonneg _, h2⟩
      have h6 : nrm μ (F - f₁) ≤ nrm μ (F - f₀) + nrm μ (f₀ - f₁) := by
        have := nrm_add_le (hφ.sub hf₀m) (hf₀m.sub hf₁m)
        rwa [sub_add_sub_cancel] at this
      exact pow_le_pow_left₀ (le_max_right _ _)
        (max_le (by linarith) (nrm_nonneg _)) 2)
    refine h1.trans ?_
    have h7 : ∫ x, (p.eval (‖x‖ ^ 2) - ∑ j, (P j).eval (inner ℝ (w j) x)) ^ 2 ∂μ =
        nrm μ (f₀ - ∑ j, H j) ^ 2 := by
      rw [← integral_sq_eq_nrm_sq (hf₀m.sub (memLp_finsetSum' _ fun j _ => hHm j))]
      simp [hf₀, hH]
    rw [h7]
    refine pow_le_pow_left₀ (nrm_nonneg _) ?_ 2
    have h8 : f₀ - ∑ j, H j = -(F - f₀) + ((F - ∑ j, G j) + ∑ j, (G j - H j)) := by
      rw [Finset.sum_sub_distrib]; abel
    have hGH : MemLp (∑ j, (G j - H j)) 2 μ :=
      memLp_finsetSum' _ fun j _ => (hg j).sub (hHm j)
    rw [h8]
    have h9 := nrm_add_le (hφ.sub hf₀m).neg (hFG.add hGH)
    have h10 := nrm_add_le hFG hGH
    have h11 := nrm_sum_le (μ := μ) Finset.univ (f := fun j => G j - H j)
      fun j _ => (hg j).sub (hHm j)
    have h12 : ∑ j, nrm μ (G j - H j) ≤ r * ε := by
      refine (Finset.sum_le_sum fun j _ => e2 j).trans (by simp)
    rw [nrm_neg] at h9
    linarith
  have hlim1 : Tendsto (fun ε : ℝ => θ * (max (a - ε) 0) ^ 2) (𝓝[>] 0)
      (𝓝 (θ * (max (a - 0) 0) ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun ε : ℝ => (X + (r + 1) * ε) ^ 2) (𝓝[>] 0)
      (𝓝 ((X + (r + 1) * 0) ^ 2)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto hlim1 hlim2 (eventually_nhdsWithin_of_forall key)
  rwa [sub_zero, max_eq_left (Real.sqrt_nonneg _), Real.sq_sqrt hA₀, mul_zero, add_zero] at this

/-- The ridge inequality under the uniform law on the unit ball. -/
theorem ridge_uniform (d m r : ℕ) (hd : 1 ≤ d) (φ : ℝ → ℝ)
    (hφ : MemLp (fun x : EuclideanSpace ℝ (Fin d) => φ ‖x‖) 2
      (ProbabilityTheory.cond volume (Metric.closedBall 0 1)))
    (w : Fin r → EuclideanSpace ℝ (Fin d)) (g : Fin r → ℝ → ℝ)
    (hg : ∀ j, MemLp (fun x => g j (inner ℝ (w j) x)) 2
      (ProbabilityTheory.cond volume (Metric.closedBall 0 1))) :
    (1 - r / (m + d - 1).choose m : ℝ) *
        (⨅ q : Polynomial.degreeLT ℝ m,
          ∫ x, (φ ‖x‖ - (q : Polynomial ℝ).eval (‖x‖ ^ 2)) ^ 2
            ∂ProbabilityTheory.cond volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ≤
      ∫ x, (φ ‖x‖ - ∑ j, g j (inner ℝ (w j) x)) ^ 2
        ∂ProbabilityTheory.cond volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  set c : ENNReal := (volume B)⁻¹ with hc
  have hB0 : volume B ≠ 0 := (Metric.measure_closedBall_pos volume 0 one_pos).ne'
  have hBt : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.2 hBt
  have hct : c ≠ ⊤ := ENNReal.inv_ne_top.2 hB0
  have hcr : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  have hcond : ProbabilityTheory.cond volume B = c • volume.restrict B := rfl
  have hres : volume.restrict B = c⁻¹ • ProbabilityTheory.cond volume B := by
    rw [hcond, smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
  have hmem : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, MemLp f 2 (ProbabilityTheory.cond volume B) →
      MemLp f 2 (volume.restrict B) := fun f hf => by
    rw [hres]; exact hf.smul_measure (ENNReal.inv_ne_top.2 hc0)
  set I := ⨅ q : Polynomial.degreeLT ℝ m,
    ∫ x, (φ ‖x‖ - (q : Polynomial ℝ).eval (‖x‖ ^ 2)) ^ 2 ∂ProbabilityTheory.cond volume B with hI
  have hI0 : 0 ≤ I := Real.iInf_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
  have h := ridge_memLp hd m (hmem _ hφ) w g (fun j => hmem _ (hg j)) (A₀ := I / c.toReal)
    (by positivity) (by
      intro q hq
      rw [div_le_iff₀ hcr, mul_comm, ← smul_eq_mul, ← integral_smul_measure, ← hcond]
      exact ciInf_le (f := fun q : Polynomial.degreeLT ℝ m =>
        ∫ x, (φ ‖x‖ - (q : Polynomial ℝ).eval (‖x‖ ^ 2)) ^ 2 ∂ProbabilityTheory.cond volume B)
        ⟨0, by rintro _ ⟨q, rfl⟩; exact integral_nonneg fun _ => sq_nonneg _⟩
        ⟨q, Polynomial.mem_degreeLT.2 hq⟩)
  rw [← mul_div_assoc, div_le_iff₀ hcr, mul_comm (∫ _, _ ∂_), ← smul_eq_mul (c.toReal),
    ← integral_smul_measure, ← hcond, add_comm d m] at h
  exact h

end RidgeDepthSeparation
