import LiebThirringSum.MollifierLipschitz

set_option autoImplicit false

/-!
# Compactness on the support of a bounded potential

For `0 ≤ V ≤ M` with `V = 0` outside the ball `‖x‖ ≤ R`, every sequence `vₙ` bounded in `H¹(ℝ³)`
(`∫ |vₙ|² ≤ A`, `∫ |∇vₙ|² ≤ K`) has a subsequence along which `∫ V |v_{ψ m} - v_{ψ n}|² → 0`
(`exists_strictMono_lintegral_potential_sub_lt`).

The law is the Kolmogorov–Riesz scheme on the ball `B`, with no Fourier transform and no weak
limit. The ball is a compact space with the restriction of Lebesgue measure, and `L²(B)` is
complete. For one normed bump `ρ` of outer radius `r`:
* `vₙ` lies within `r K^{1/2}` of `ρ ⋆ vₙ` in `L²` (`eLpNorm_sub_mollify_le`, from the
  mollification rate `lintegral_mollify_sub_le`);
* the restrictions of `ρ ⋆ vₙ` to `B` are uniformly bounded and equi-Lipschitz
  (`norm_mollify_le`, `dist_mollify_le`), so by Arzelà–Ascoli they form a totally bounded set of
  bounded continuous functions, whose image in `L²(B)` is totally bounded
  (`totallyBounded_range_toLp_ballRestrict`).
A set within every `ε` of a totally bounded set is totally bounded
(`totallyBounded_of_forall_approx`), and in the complete space `L²(B)` a sequence with totally
bounded range has a Cauchy subsequence (`exists_strictMono_cauchySeq_of_totallyBounded`); this is
`exists_strictMono_eLpNorm_ball_lt`. The bound `∫ V |g|² ≤ M ∫_B |g|²` turns it into the
statement for `V`.

The class of potentials lies in the class of `Statement` (`memLp_of_le_of_eq_zero`), and the
hypotheses are met by a nonzero fixed sequence (`exists_potential_and_bounded_sequence`).
-/

open MeasureTheory Filter Set Function ContinuousLinearMap
open scoped Topology ENNReal NNReal Convolution ContDiff BoundedContinuousFunction

namespace LiebThirringSum

/-- A set lying within every positive distance of a totally bounded set is totally bounded. -/
theorem totallyBounded_of_forall_approx {X : Type*} [PseudoEMetricSpace X] {s : Set X}
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ t : Set X, TotallyBounded t ∧ ∀ x ∈ s, ∃ y ∈ t, edist x y < ε) :
    TotallyBounded s := by
  rw [EMetric.totallyBounded_iff]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨t, ht, hst⟩ := h (ε / 2) hε2
  obtain ⟨c, hcf, hc⟩ := EMetric.totallyBounded_iff.1 ht (ε / 2) hε2
  refine ⟨c, hcf, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hst x hx
  have hy' := hc hy
  simp only [Set.mem_iUnion] at hy' ⊢
  obtain ⟨z, hz, hyz⟩ := hy'
  refine ⟨z, hz, ?_⟩
  rw [Metric.mem_eball] at hyz ⊢
  calc edist x z ≤ edist x y + edist y z := edist_triangle _ _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hxy hyz
    _ = ε := ENNReal.add_halves ε

/-- In a complete metric space a sequence with totally bounded range has a Cauchy
subsequence. -/
theorem exists_strictMono_cauchySeq_of_totallyBounded {X : Type*} [MetricSpace X]
    [CompleteSpace X] {w : ℕ → X} (hw : TotallyBounded (range w)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ CauchySeq (w ∘ ψ) := by
  have hK : IsCompact (closure (range w)) := hw.closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨a, -, ψ, hψ, hlim⟩ := hK.tendsto_subseq fun n ↦ subset_closure (mem_range_self n)
  exact ⟨ψ, hψ, hlim.cauchySeq⟩

/-- `‖g‖₂² = ∫ |g|²`. -/
theorem eLpNorm_two_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) (g : α → ℂ) :
    eLpNorm g 2 μ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `‖g‖₂ ≤ c` from `∫ |g|² ≤ c²`. -/
theorem eLpNorm_two_le_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∫⁻ x, ‖g x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (c ^ 2)) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal c := by
  have h2 : eLpNorm g 2 μ ^ 2 ≤ ENNReal.ofReal c ^ 2 := by
    rw [eLpNorm_two_sq, ← ENNReal.ofReal_pow hc]
    exact h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2

/-- `∫ |u|²` as a real number for `u ∈ L²`. -/
theorem lintegral_enorm_sq_eq_ofReal {u : E3 → ℂ} (hu : MemLp u 2 volume) :
    ∫⁻ x, ‖u x‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖u x‖ ^ 2) := by
  have e : ∀ x, ‖u x‖ₑ ^ 2 = ENNReal.ofReal (‖u x‖ ^ 2) := by
    intro x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e]
  rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hu.1).1 hu)
    (Eventually.of_forall fun x ↦ sq_nonneg _)]

/-- The normed bump of outer radius `r` and inner radius `r / 2`. -/
noncomputable def bumpOfRadius {r : ℝ} (hr : 0 < r) : ContDiffBump (0 : E3) where
  rIn := r / 2
  rOut := r
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- A bump whose outer radius times a given `c ≥ 0` is below a given `η > 0`. -/
theorem exists_bump_rOut_mul_lt {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) :
    ∃ φ : ContDiffBump (0 : E3), φ.rOut * c < η := by
  have hr : 0 < η / (c + 1) := by positivity
  refine ⟨bumpOfRadius hr, ?_⟩
  change η / (c + 1) * c < η
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The mollification rate in `L²` form: `‖u - ρ ⋆ u‖₂ ≤ r K^{1/2}` under `∫ |∇u|² ≤ K`. -/
theorem eLpNorm_sub_mollify_le {u : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hu : IsH1WithGradient u G)
    (φ : ContDiffBump (0 : E3)) {K : ℝ} (hK0 : 0 ≤ K) (hK : kinetic G ≤ ENNReal.ofReal K) :
    eLpNorm (u - φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) 2 volume ≤
      ENNReal.ofReal (φ.rOut * Real.sqrt K) := by
  refine eLpNorm_two_le_of_lintegral_le (mul_nonneg φ.rOut_pos.le (Real.sqrt_nonneg K)) ?_
  have e : ∀ x, ‖(u - φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x‖ₑ ^ 2 =
      ‖(φ.normed volume ⋆[lsmul ℝ ℝ, volume] u) x - u x‖ₑ ^ 2 := by
    intro x
    rw [Pi.sub_apply, enorm_sub_rev]
  simp only [e]
  calc _ ≤ ENNReal.ofReal (φ.rOut ^ 2) * kinetic G := lintegral_mollify_sub_le hu φ
    _ ≤ ENNReal.ofReal (φ.rOut ^ 2) * ENNReal.ofReal K := by gcongr
    _ = ENNReal.ofReal ((φ.rOut * Real.sqrt K) ^ 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, Real.sq_sqrt hK0]

section Ball

variable (R : ℝ)

/-- Lebesgue measure on the closed ball `‖x‖ ≤ R`, as a measure on the ball. -/
noncomputable def ballVolume : Measure (Metric.closedBall (0 : E3) R) :=
  (volume : Measure E3).comap Subtype.val

theorem measurePreserving_ballVolume :
    MeasurePreserving (Subtype.val : Metric.closedBall (0 : E3) R → E3) (ballVolume R)
      ((volume : Measure E3).restrict (Metric.closedBall 0 R)) :=
  measurePreserving_subtype_coe measurableSet_closedBall

instance isFiniteMeasure_ballVolume : IsFiniteMeasure (ballVolume R) where
  measure_univ_lt_top := by
    rw [← Set.preimage_univ (f := (Subtype.val : Metric.closedBall (0 : E3) R → E3)),
      (measurePreserving_ballVolume R).measure_preimage MeasurableSet.univ.nullMeasurableSet,
      Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top

/-- The class in `L²` of the ball of a function of `L²(ℝ³)`. -/
noncomputable def ballLp {g : E3 → ℂ} (hg : MemLp g 2 volume) : Lp ℂ 2 (ballVolume R) :=
  ((hg.restrict (Metric.closedBall (0 : E3) R)).comp_measurePreserving
    (measurePreserving_ballVolume R)).toLp (g ∘ Subtype.val)

theorem coeFn_ballLp {g : E3 → ℂ} (hg : MemLp g 2 volume) :
    ballLp R hg =ᵐ[ballVolume R] g ∘ Subtype.val :=
  MemLp.coeFn_toLp _

/-- The restriction to the ball of a continuous function, as a bounded continuous function. -/
noncomputable def ballRestrict {f : E3 → ℂ} (hf : Continuous f) :
    Metric.closedBall (0 : E3) R →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x ↦ f x, hf.comp continuous_subtype_val⟩

theorem ballRestrict_apply {f : E3 → ℂ} (hf : Continuous f) (x : Metric.closedBall (0 : E3) R) :
    ballRestrict R hf x = f x :=
  rfl

theorem eLpNorm_comp_val {g : E3 → ℂ} (hg : AEStronglyMeasurable g volume) :
    eLpNorm (g ∘ Subtype.val) 2 (ballVolume R) =
      eLpNorm g 2 ((volume : Measure E3).restrict (Metric.closedBall 0 R)) :=
  eLpNorm_comp_measurePreserving hg.restrict (measurePreserving_ballVolume R)

theorem edist_ballLp {g h : E3 → ℂ} (hg : MemLp g 2 volume) (hh : MemLp h 2 volume) :
    edist (ballLp R hg) (ballLp R hh) =
      eLpNorm (g - h) 2 ((volume : Measure E3).restrict (Metric.closedBall 0 R)) := by
  rw [Lp.edist_def, eLpNorm_congr_ae ((coeFn_ballLp R hg).sub (coeFn_ballLp R hh))]
  have e : g ∘ Subtype.val - h ∘ Subtype.val =
      (g - h) ∘ (Subtype.val : Metric.closedBall (0 : E3) R → E3) := rfl
  rw [e]
  exact eLpNorm_comp_val R (hg.aestronglyMeasurable.sub hh.aestronglyMeasurable)

theorem edist_ballLp_toLp_le {g f : E3 → ℂ} (hg : MemLp g 2 volume) (hf : Continuous f) :
    edist (ballLp R hg)
        (BoundedContinuousFunction.toLp (E := ℂ) 2 (ballVolume R) ℂ (ballRestrict R hf)) ≤
      eLpNorm (g - f) 2 volume := by
  rw [Lp.edist_def]
  have hae : (⇑(ballLp R hg) -
      ⇑(BoundedContinuousFunction.toLp (E := ℂ) 2 (ballVolume R) ℂ (ballRestrict R hf)))
      =ᵐ[ballVolume R] (g - f) ∘ Subtype.val := by
    filter_upwards [coeFn_ballLp R hg,
      BoundedContinuousFunction.coeFn_toLp 2 (ballVolume R) ℂ (ballRestrict R hf)] with x h1 h2
    rw [Pi.sub_apply, h1, h2]
    rfl
  rw [eLpNorm_congr_ae hae,
    eLpNorm_comp_val R (hg.aestronglyMeasurable.sub hf.aestronglyMeasurable)]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

/-- **Arzelà–Ascoli on the ball, read in `L²(B)`.** Uniformly bounded, equi-Lipschitz continuous
functions have a totally bounded set of restrictions in `L²` of the ball. -/
theorem totallyBounded_range_toLp_ballRestrict {f : ℕ → E3 → ℂ} (hf : ∀ n, Continuous (f n))
    {C : ℝ} (hC : ∀ n x, ‖f n x‖ ≤ C) {L : ℝ≥0}
    (hL : ∀ n x y, dist (f n x) (f n y) ≤ L * dist x y) :
    TotallyBounded (range fun n ↦
      BoundedContinuousFunction.toLp (E := ℂ) 2 (ballVolume R) ℂ (ballRestrict R (hf n))) := by
  set F : ℕ → (Metric.closedBall (0 : E3) R →ᵇ ℂ) := fun n ↦ ballRestrict R (hf n) with hF
  have hequi : Equicontinuous ((↑) : range F → Metric.closedBall (0 : E3) R → ℂ) := by
    refine (LipschitzWith.uniformEquicontinuous _ L fun g ↦ ?_).equicontinuous
    obtain ⟨n, hn⟩ := g.2
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [← hn, hF, ballRestrict_apply, ballRestrict_apply, Subtype.dist_eq]
    exact hL n x y
  have hin : ∀ (g : Metric.closedBall (0 : E3) R →ᵇ ℂ) (x : Metric.closedBall (0 : E3) R),
      g ∈ range F → g x ∈ Metric.closedBall (0 : ℂ) C := by
    rintro g x ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, hF, ballRestrict_apply]
    exact hC n x
  have hcpt :=
    BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall (0 : ℂ) C) _ hin hequi
  have hTBF : TotallyBounded (range F) := hcpt.totallyBounded.subset subset_closure
  have h := hTBF.image
    (BoundedContinuousFunction.toLp (E := ℂ) 2 (ballVolume R) ℂ).uniformContinuous
  rw [← range_comp] at h
  exact h

end Ball

/-- **Compactness on a ball.** A sequence bounded in `H¹(ℝ³)` has a subsequence that is Cauchy in
`L²` of the ball `‖x‖ ≤ R`. -/
theorem exists_strictMono_eLpNorm_ball_lt (R A K : ℝ) {v : ℕ → E3 → ℂ}
    {G : ℕ → Fin 3 → E3 → ℂ} (hv : ∀ n, IsH1WithGradient (v n) (G n))
    (hA : ∀ n, ∫⁻ x, ‖v n x‖ₑ ^ 2 ≤ ENNReal.ofReal A)
    (hK : ∀ n, kinetic (G n) ≤ ENNReal.ofReal K) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ N0 : ℕ, ∀ m ≥ N0, ∀ n ≥ N0,
      eLpNorm (v (ψ m) - v (ψ n)) 2
        ((volume : Measure E3).restrict (Metric.closedBall 0 R)) < ε := by
  have hA' : ∀ n, ∫⁻ x, ‖v n x‖ₑ ^ 2 ≤ ENNReal.ofReal (max A 0) := fun n ↦
    (hA n).trans (ENNReal.ofReal_le_ofReal (le_max_left A 0))
  have hK' : ∀ n, kinetic (G n) ≤ ENNReal.ofReal (max K 0) := fun n ↦
    (hK n).trans (ENNReal.ofReal_le_ofReal (le_max_left K 0))
  have hTB : TotallyBounded (range fun n ↦ ballLp R (hv n).1) := by
    refine totallyBounded_of_forall_approx fun ε hε ↦ ?_
    obtain ⟨η, -, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hη0 : 0 < η := ENNReal.ofReal_pos.1 hη
    obtain ⟨φ, hφ⟩ := exists_bump_rOut_mul_lt (Real.sqrt_nonneg (max K 0)) hη0
    have hfc : ∀ n, Continuous (φ.normed volume ⋆[lsmul ℝ ℝ, volume] v n) := fun n ↦
      (contDiff_mollify ((hv n).1.locallyIntegrable (by norm_num)) φ).continuous
    refine ⟨_, totallyBounded_range_toLp_ballRestrict R hfc
      (fun n x ↦ norm_mollify_le φ (hv n).1.aestronglyMeasurable (le_max_right A 0) (hA' n) x)
      (L := ⟨_, Real.sqrt_nonneg _⟩)
      (fun n x y ↦ dist_mollify_le (hv n) φ (le_max_right K 0) (hK' n) x y), ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ⟨_, mem_range_self n, ?_⟩
    calc _ ≤ eLpNorm (v n - φ.normed volume ⋆[lsmul ℝ ℝ, volume] v n) 2 volume :=
          edist_ballLp_toLp_le R (hv n).1 (hfc n)
      _ ≤ ENNReal.ofReal (φ.rOut * Real.sqrt (max K 0)) :=
          eLpNorm_sub_mollify_le (hv n) φ (le_max_right K 0) (hK' n)
      _ < ENNReal.ofReal η := (ENNReal.ofReal_lt_ofReal_iff hη0).2 hφ
      _ < ε := hηε
  obtain ⟨ψ, hψ, hcau⟩ := exists_strictMono_cauchySeq_of_totallyBounded hTB
  refine ⟨ψ, hψ, fun ε hε ↦ ?_⟩
  obtain ⟨N0, hN0⟩ := EMetric.cauchySeq_iff.1 hcau ε hε
  refine ⟨N0, fun m hm n hn ↦ ?_⟩
  have h := hN0 m hm n hn
  rw [Function.comp_apply, Function.comp_apply, edist_ballLp] at h
  exact h

/-- **Compactness on the support of a bounded potential.** For `0 ≤ V ≤ M` with `V = 0` outside
the ball `‖x‖ ≤ R`, every sequence `vₙ` with `IsH1WithGradient (v n) (G n)`, `∫ |vₙ|² ≤ A` and
`kinetic (G n) ≤ K` has a strictly increasing `ψ` along which `∫ V |v_{ψ m} - v_{ψ n}|² → 0`. -/
theorem exists_strictMono_lintegral_potential_sub_lt {V : E3 → ℝ} {M R : ℝ}
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) (hVR : ∀ x, R < ‖x‖ → V x = 0)
    {A K : ℝ} {v : ℕ → E3 → ℂ} {G : ℕ → Fin 3 → E3 → ℂ}
    (hv : ∀ n, IsH1WithGradient (v n) (G n)) (hA : ∀ n, ∫⁻ x, ‖v n x‖ₑ ^ 2 ≤ ENNReal.ofReal A)
    (hK : ∀ n, kinetic (G n) ≤ ENNReal.ofReal K) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ m ≥ N0, ∀ n ≥ N0,
      ∫⁻ x, ENNReal.ofReal (V x) * ‖v (ψ m) x - v (ψ n) x‖ₑ ^ 2 < ENNReal.ofReal ε := by
  obtain ⟨ψ, hψ, hc⟩ := exists_strictMono_eLpNorm_ball_lt R A K hv hA hK
  refine ⟨ψ, hψ, fun ε hε ↦ ?_⟩
  have hM : 0 ≤ M := (hV0 0).trans (hVM 0)
  have hδ : 0 < ε / (M + 1) := by positivity
  obtain ⟨N0, hN0⟩ := hc (ENNReal.ofReal (Real.sqrt (ε / (M + 1))))
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 hδ))
  refine ⟨N0, fun m hm n hn ↦ ?_⟩
  have h1 := hN0 m hm n hn
  have h2 : ∫⁻ x in Metric.closedBall (0 : E3) R, ‖v (ψ m) x - v (ψ n) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (ε / (M + 1)) := by
    have e := eLpNorm_two_sq ((volume : Measure E3).restrict (Metric.closedBall 0 R))
      (v (ψ m) - v (ψ n))
    simp only [Pi.sub_apply] at e
    rw [← e]
    calc _ ≤ ENNReal.ofReal (Real.sqrt (ε / (M + 1))) ^ 2 := by gcongr
      _ = ENNReal.ofReal (ε / (M + 1)) := by
          rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hδ.le]
  have h3 : ∫⁻ x, ENNReal.ofReal (V x) * ‖v (ψ m) x - v (ψ n) x‖ₑ ^ 2 ≤
      ENNReal.ofReal M * ∫⁻ x in Metric.closedBall (0 : E3) R, ‖v (ψ m) x - v (ψ n) x‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator measurableSet_closedBall]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ Metric.closedBall (0 : E3) R
    · rw [indicator_of_mem hx]
      gcongr
      exact hVM x
    · rw [indicator_of_notMem hx, hVR x (not_le.1 (by simpa using hx)), ENNReal.ofReal_zero,
        zero_mul]
  calc _ ≤ _ := h3
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (ε / (M + 1)) := by gcongr
    _ = ENNReal.ofReal (M * (ε / (M + 1))) := (ENNReal.ofReal_mul hM).symm
    _ < ENNReal.ofReal ε := by
        rw [ENNReal.ofReal_lt_ofReal_iff hε, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- A bounded potential vanishing outside a ball lies in `L^{5/2}(ℝ³)`: the class of potentials
above lies in the class of `Statement`. -/
theorem memLp_of_le_of_eq_zero {V : E3 → ℝ} {M R : ℝ} (hVm : AEStronglyMeasurable V volume)
    (hV0 : ∀ x, 0 ≤ V x) (hVM : ∀ x, V x ≤ M) (hVR : ∀ x, R < ‖x‖ → V x = 0) :
    MemLp V (5 / 2) := by
  have hind : V = (Metric.closedBall (0 : E3) R).indicator V := by
    funext x
    by_cases hx : x ∈ Metric.closedBall (0 : E3) R
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hVR x (not_le.1 (by simpa using hx))]
  rw [hind, memLp_indicator_iff_restrict measurableSet_closedBall]
  have : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.closedBall 0 R)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine MemLp.of_bound hVm.restrict M (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hV0 x)]
  exact hVM x

/-- The hypotheses of `exists_strictMono_lintegral_potential_sub_lt` are met at once by the
indicator of the unit ball and the constant sequence of one nonzero smooth compactly supported
function. -/
theorem exists_potential_and_bounded_sequence :
    ∃ (V : E3 → ℝ) (M R A K : ℝ) (v : ℕ → E3 → ℂ) (G : ℕ → Fin 3 → E3 → ℂ),
      (∀ x, 0 ≤ V x) ∧ (∀ x, V x ≤ M) ∧ (∀ x, R < ‖x‖ → V x = 0) ∧ MemLp V (5 / 2) ∧
      (∀ n, IsH1WithGradient (v n) (G n)) ∧ (∀ n, ∫⁻ x, ‖v n x‖ₑ ^ 2 ≤ ENNReal.ofReal A) ∧
      (∀ n, kinetic (G n) ≤ ENNReal.ofReal K) ∧ v 0 ≠ 0 := by
  set b : ContDiffBump (0 : E3) := bumpOfRadius one_pos with hb
  set φ : E3 → ℂ := fun x ↦ ((b.normed volume x : ℝ) : ℂ) with hφ
  have hc : ContDiff ℝ ∞ φ := Complex.ofRealCLM.contDiff.comp b.contDiff_normed
  have hs : HasCompactSupport φ := b.hasCompactSupport_normed.comp_left Complex.ofReal_zero
  have hH := isH1_of_contDiff hc hs
  refine ⟨V₀, 1, 1, ∫ x, ‖φ x‖ ^ 2,
    ∑ i : Fin 3, ∫ x, ‖fderiv ℝ φ x (EuclideanSpace.single i 1)‖ ^ 2, fun _ ↦ φ,
    fun _ i x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1), V₀_nonneg, fun x ↦ ?_, fun x hx ↦ ?_,
    V₀_memLp, fun _ ↦ hH, fun _ ↦ (lintegral_enorm_sq_eq_ofReal hH.1).le,
    fun _ ↦ (kinetic_eq_ofReal hH).le, ?_⟩
  · unfold V₀
    by_cases hx : x ∈ Metric.ball (0 : E3) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      norm_num
  · unfold V₀
    have hx' : x ∉ Metric.ball (0 : E3) 1 := by
      rw [mem_ball_zero_iff]
      linarith
    rw [indicator_of_notMem hx']
  · intro h0
    have h0' : φ = 0 := h0
    have h1 : φ 0 = 0 := by rw [h0']; rfl
    have h2 : b.normed volume (0 : E3) ≠ 0 := by
      rw [← Function.mem_support, b.support_normed_eq]
      exact Metric.mem_ball_self b.rOut_pos
    exact h2 (by simpa [hφ] using h1)

end LiebThirringSum
