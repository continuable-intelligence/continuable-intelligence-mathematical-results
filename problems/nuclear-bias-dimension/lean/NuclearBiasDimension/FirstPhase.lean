import NuclearBiasDimension.FirstPhaseRank
import NuclearBiasDimension.FirstPhaseLimit

set_option autoImplicit false

/-!
# The first phase

`force A y 0` has a simple top eigenvalue `μ₁ > 0` with unit eigenvector `e`. Along every
ultrafilter `α → 0+` the flows from `α Xinit`, shifted to the first time at which the trace is `δ`,
converge to `x xᵀ`, where `x` is a trajectory of `x' = M x` on the whole line that leaves the origin
in the direction `e`.
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix
open scoped Matrix.Norms.Frobenius

variable {n m : ℕ} {A : Fin m → Mat n} {y : Fin m → ℝ} {e : Fin n → ℝ} {μ₁ μ₂ : ℝ}

theorem up_pos (he : e ⬝ᵥ e = 1) {U : Mat n} (hU : ∀ w, w ≠ 0 → U *ᵥ w ≠ 0) : 0 < up e U := by
  refine lt_of_le_of_ne (up_nonneg e U) fun h => ?_
  have h1 : ‖proj e * U‖ = 0 := by
    rw [up] at h
    exact pow_eq_zero_iff two_ne_zero |>.1 h.symm
  have h2 : e ᵥ* U = 0 := by
    have h3 : e ᵥ* (proj e * U) = e ᵥ* U := by
      rw [← vecMul_vecMul, proj, vecMul_vecMulVec, he, one_smul]
    rw [← h3, norm_eq_zero.1 h1, vecMul_zero]
  have h3 : U.det = 0 := exists_vecMul_eq_zero_iff.1 ⟨e, fun h0 => by simp [h0] at he, h2⟩
  obtain ⟨w, hw, hw0⟩ := exists_mulVec_eq_zero_iff.2 h3
  exact hU w hw hw0

theorem exists_delta {c K g μ : ℝ} (hc : 0 ≤ c) (hK : 0 < K) (hg : 0 < g) (hμ : 0 < μ) :
    ∃ δ, 0 < δ ∧ c * δ * (1 + K) ^ 2 < g * K ∧ 2 * c * δ * (1 + K) ≤ μ := by
  set d₁ := g * K / (2 * ((c + 1) * (1 + K) ^ 2)) with hd₁
  set d₂ := μ / (2 * ((c + 1) * (1 + K))) with hd₂
  have h1 : 0 < d₁ := by positivity
  have h2 : 0 < d₂ := by positivity
  have h3 : d₁ * (2 * ((c + 1) * (1 + K) ^ 2)) = g * K := div_mul_cancel₀ _ (by positivity)
  have h4 : d₂ * (2 * ((c + 1) * (1 + K))) = μ := div_mul_cancel₀ _ (by positivity)
  refine ⟨min d₁ d₂, lt_min h1 h2, ?_, ?_⟩
  · calc c * min d₁ d₂ * (1 + K) ^ 2 ≤ c * d₁ * (1 + K) ^ 2 := by
          gcongr
          exact min_le_left _ _
      _ < d₁ * (2 * ((c + 1) * (1 + K) ^ 2)) := by
          have : 0 < d₁ * (1 + K) ^ 2 := by positivity
          nlinarith [mul_nonneg hc this.le]
      _ = g * K := h3
  · calc 2 * c * min d₁ d₂ * (1 + K) ≤ 2 * c * d₂ * (1 + K) := by
          gcongr
          exact min_le_right _ _
      _ ≤ d₂ * (2 * ((c + 1) * (1 + K))) := by
          have : 0 < d₂ * (1 + K) := by positivity
          nlinarith
      _ = μ := h4

section Hit

variable {U₀ : Mat n} {U : ℝ → Mat n} {K δ : ℝ}

/-- The first time at which the trace is `δ`. -/
theorem TopEig.exists_hit (h : TopEig A y e μ₁ μ₂) (hU : IsRoot A y U₀ U)
    (hpos : ∀ t, 0 ≤ t → 0 < up e (U t)) (hK : 0 < K) (hδ : 0 < δ)
    (h1 : forceC A * δ * (1 + K) ^ 2 < (μ₁ - μ₂) * K) (h2 : 2 * forceC A * δ * (1 + K) ≤ μ₁)
    (ha : vp e U₀ ≤ K * up e U₀) (hlt : ‖U₀‖ ^ 2 < δ) :
    ∃ T, 0 < T ∧ ‖U T‖ ^ 2 = δ ∧ SmallOn A y e U 0 T δ := by
  have hμ := h.pos
  have hcont : ContinuousOn (fun t => ‖U t‖ ^ 2) (Ici 0) := hU.continuousOn.norm.pow 2
  obtain ⟨T, hT0, hT⟩ : ∃ T, 0 ≤ T ∧ δ ≤ ‖U T‖ ^ 2 := by
    by_contra hcon
    push Not at hcon
    have hu0 := hpos 0 le_rfl
    set T := δ / (up e (U 0) * μ₁) with hTdef
    have hT0 : 0 ≤ T := by positivity
    have hs : SmallOn A y e U 0 T δ :=
      ⟨fun t ht => hU.ode_Icc ht, fun t ht => hpos t ht.1, fun t ht => (hcon t ht.1).le⟩
    have hr : ∀ t ∈ Icc 0 T, vp e (U t) ≤ K * up e (U t) := fun t ht =>
      h.ratio_le hs h1 (by rw [hU.1]; exact ha) ht
    have h3 := h.up_growth hs hK.le h2 hr (s := 0) (t := T) ⟨le_rfl, hT0⟩ ⟨hT0, le_rfl⟩ hT0
    have h4 : up e (U T) ≤ δ := by
      linarith [up_add_vp h.unit (U T), vp_nonneg e (U T), hcon T hT0]
    have h5 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (μ₁ * T)).le
    rw [mul_assoc, ← Real.exp_add, mul_zero, zero_sub, neg_add_cancel, Real.exp_zero,
      mul_one] at h5
    have h6 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (μ₁ * T)) hu0.le
    have h7 : up e (U 0) * (μ₁ * T) = δ := by
      rw [hTdef]
      field_simp
    rw [mul_add, h7] at h6
    linarith
  have hc : IsCompact (Icc 0 T ∩ (fun t => ‖U t‖ ^ 2) ⁻¹' Ici δ) :=
    isCompact_Icc.of_isClosed_subset ((hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨t, ⟨ht, htδ⟩, hleast⟩ := hc.exists_isLeast ⟨T, ⟨hT0, le_rfl⟩, hT⟩
  have hbelow : ∀ s, 0 ≤ s → s < t → ‖U s‖ ^ 2 < δ := fun s hs hst => by
    by_contra hcon
    exact absurd (hleast ⟨⟨hs, hst.le.trans ht.2⟩, not_lt.1 hcon⟩) (not_le.2 hst)
  have heq : ‖U t‖ ^ 2 = δ := by
    obtain ⟨s, hs, hsδ⟩ := intermediate_value_Icc ht.1 (hcont.mono Icc_subset_Ici_self)
      (show δ ∈ Icc (‖U 0‖ ^ 2) (‖U t‖ ^ 2) from ⟨by rw [hU.1]; exact hlt.le, htδ⟩)
    have : t ≤ s := hleast ⟨⟨hs.1, hs.2.trans ht.2⟩, hsδ.ge⟩
    rwa [← le_antisymm hs.2 this]
  refine ⟨t, lt_of_le_of_ne ht.1 fun h0 => ?_, heq, fun s hs => hU.ode_Icc hs,
    fun s hs => hpos s hs.1, fun s hs => ?_⟩
  · rw [← h0, hU.1] at heq
    exact hlt.ne heq
  · rcases hs.2.lt_or_eq with h3 | h3
    · exact (hbelow s hs.1 h3).le
    · rw [h3, heq]

/-- The trace grows at most exponentially while it is small. -/
theorem normSq_growth (hU : IsRoot A y U₀ U) {T : ℝ} (hs : SmallOn A y e U 0 T δ) (hT : 0 ≤ T) :
    ‖U T‖ ^ 2 ≤ ‖U₀‖ ^ 2 * Real.exp (2 * (‖force A y 0‖ + forceC A * δ) * T) := by
  have h1 := exp_growth (f := fun t => -‖U t‖ ^ 2) (a := 0) (b := T)
    (g := fun t => 2 * (‖force A y 0‖ + forceC A * δ) * t)
    (g' := fun _ => 2 * (‖force A y 0‖ + forceC A * δ))
    (fun t ht => (NuclearBiasDimension.hasDeriv_normSq (hs.ode t ht)).neg)
    (fun t => by simpa using (hasDerivAt_id t).const_mul (2 * (‖force A y 0‖ + forceC A * δ)))
    (fun t ht => ?_) (s := 0) (t := T) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  · simp only [mul_zero, zero_sub, neg_mul, neg_le_neg_iff, hU.1] at h1
    have h2 := mul_le_mul_of_nonneg_right h1
      (Real.exp_pos (2 * (‖force A y 0‖ + forceC A * δ) * T)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
  · have h2 : ‖force A y (U t * (U t)ᵀ)‖ ≤ ‖force A y 0‖ + forceC A * δ := by
      have h3 := force_gram_sub_zero A y (U t)
      have h4 := norm_le_norm_add_norm_sub' (force A y (U t * (U t)ᵀ)) (force A y 0)
      have h5 := mul_le_mul_of_nonneg_left (hs.small t ht) (forceC_nonneg A)
      linarith
    have h3 : ip (U t) (rootField A y (U t)) ≤
        ‖U t‖ * ((‖force A y 0‖ + forceC A * δ) * ‖U t‖) :=
      (le_abs_self _).trans <| (abs_ip_le _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))) (norm_nonneg _))
    nlinarith

end Hit

/-- The shifted trajectories converge to a trajectory that leaves the origin. -/
theorem TopEig.exists_leaves (h : TopEig A y e μ₁ μ₂) {Xinit : Mat n} (hX0 : Xinit.PosDef)
    {X : ℝ → ℝ → Mat n} (hX : ∀ α : ℝ, 0 < α → IsFlow A y (α • Xinit) (X α)) (F : Ultrafilter ℝ)
    (hF : (F : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ (T : ℝ → ℝ) (V : ℝ → Mat n) (K δ D : ℝ), Tendsto T F atTop ∧
      (∀ s, Tendsto (fun α => X α (T α + s)) F (𝓝 (V s * (V s)ᵀ))) ∧
      Leaves A y e μ₁ V K δ ∧ ∀ s ≤ 0, vp e (V s) ≤ D * Real.exp (μ₁ * s) * up e (V s) := by
  have hC := forceC_nonneg A
  have hμ := h.pos
  obtain ⟨S, rfl⟩ := exists_root hX0.posSemidef
  have hS : ∀ w, w ≠ 0 → S *ᵥ w ≠ 0 := fun w hw h0 => by
    have h1 : S.det = 0 := exists_mulVec_eq_zero_iff.1 ⟨w, hw, h0⟩
    have h2 := hX0.det_pos
    rw [det_mul, h1, zero_mul] at h2
    exact lt_irrefl _ h2
  have hroot : ∀ α : ℝ, 0 < α → (√α • S) * (√α • S)ᵀ = α • (S * Sᵀ) := fun α hα => by
    rw [transpose_smul, smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hα.le]
  have hex : ∀ α : ℝ, ∃ U : ℝ → Mat n, 0 < α → IsRoot A y (√α • S) U ∧
      ∀ t, 0 ≤ t → X α t = U t * (U t)ᵀ := fun α => by
    by_cases hα : 0 < α
    · have h1 := hX α hα
      rw [← hroot α hα] at h1
      obtain ⟨U, hU⟩ := flow_root h.symm h1
      exact ⟨U, fun _ => hU⟩
    · exact ⟨0, fun h1 => absurd h1 hα⟩
  choose U hU using hex
  have hpos : ∀ α, 0 < α → ∀ t, 0 ≤ t → 0 < up e (U α t) := fun α hα t ht =>
    up_pos h.unit fun w hw => (hU α hα).1.mulVec_ne_zero ht (by
      rw [smul_mulVec]
      exact smul_ne_zero (Real.sqrt_pos.2 hα).ne' (hS w hw))
  have hup : ∀ α : ℝ, 0 < α → up e (√α • S) = α * up e S := fun α hα => by
    rw [up, up, Matrix.mul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hα.le]
  have hvp : ∀ α : ℝ, 0 < α → vp e (√α • S) = α * vp e S := fun α hα => by
    rw [vp, vp, Matrix.mul_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hα.le]
  have hnS : ∀ α : ℝ, 0 < α → ‖√α • S‖ ^ 2 = α * ‖S‖ ^ 2 := fun α hα => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hα.le]
  have hu0 := up_pos h.unit hS
  set K := vp e S / up e S + 1 with hKdef
  have hK : 0 < K := by
    have := div_nonneg (vp_nonneg e S) (up_nonneg e S)
    positivity
  have hKS : vp e S ≤ K * up e S := by
    rw [hKdef, add_mul, div_mul_cancel₀ _ hu0.ne']
    linarith
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := exists_delta hC hK (sub_pos.2 h.lt) hμ
  have hhit : ∀ α : ℝ, ∃ T, (0 < α ∧ α * ‖S‖ ^ 2 < δ) →
      0 < T ∧ ‖U α T‖ ^ 2 = δ ∧ SmallOn A y e (U α) 0 T δ := fun α => by
    by_cases hα : 0 < α ∧ α * ‖S‖ ^ 2 < δ
    · obtain ⟨T, hT⟩ := h.exists_hit (hU α hα.1).1 (hpos α hα.1) hK hδ hδ1 hδ2
        (by rw [hup α hα.1, hvp α hα.1]; nlinarith [hα.1]) (by rw [hnS α hα.1]; exact hα.2)
      exact ⟨T, fun _ => hT⟩
    · exact ⟨0, fun h1 => absurd h1 hα⟩
  choose T hT using hhit
  have hgood : ∀ c : ℝ, ∀ᶠ α in (F : Filter ℝ), 0 < α ∧ α * c < δ := fun c => by
    refine hF (eventually_mem_nhdsWithin.and ?_)
    have h1 : Tendsto (fun α : ℝ => α * c) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Continuous fun α : ℝ => α * c := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    exact h1.eventually_lt_const hδ
  have hTtop : Tendsto T F atTop := by
    refine tendsto_atTop.2 fun L => ?_
    set c := 2 * (‖force A y 0‖ + forceC A * δ) with hc
    have hc0 : 0 ≤ c := by positivity
    filter_upwards [hgood (‖S‖ ^ 2), hgood (‖S‖ ^ 2 * Real.exp (c * L))] with α h1 h2
    obtain ⟨hT0, hTδ, hTs⟩ := hT α h1
    by_contra hcon
    have h3 := normSq_growth (hU α h1.1).1 hTs hT0.le
    rw [hTδ, hnS α h1.1, ← hc] at h3
    have h4 : Real.exp (c * T α) ≤ Real.exp (c * L) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (not_le.1 hcon).le hc0)
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ α * ‖S‖ ^ 2 by have := h1.1; positivity)
    have h6 := h2.2
    rw [← mul_assoc] at h6
    linarith
  have hgoodT : ∀ L : ℝ, ∀ᶠ α in (F : Filter ℝ), (0 < α ∧ α * ‖S‖ ^ 2 < δ) ∧ L < T α :=
    fun L => (hgood _).and (hTtop.eventually_gt_atTop L)
  obtain ⟨V, hV, hVode⟩ := ode_limit (contDiff_rootField A y) F
    (W := fun α s => U α (T α + s)) (fun L => ⟨δ + (∑ i, y i ^ 2) / 2 * |L| + 1, by
      filter_upwards [hgoodT |L|] with α hα s hs
      have hs1 : |s| ≤ |L| := (abs_le.2 hs).trans (le_abs_self L)
      have hs2 := (abs_le.1 hs1).1
      have h0 : 0 < T α + s := by linarith [hα.2]
      refine ⟨by simpa using ((hU α hα.1.1).1.hasDerivAt h0).comp_const_add (T α) s, ?_⟩
      obtain ⟨hT0, hTδ, hTs⟩ := hT α hα.1
      have h1 : ‖U α (T α + s)‖ ^ 2 ≤ δ + (∑ i, y i ^ 2) / 2 * |L| := by
        rcases le_total s 0 with h2 | h2
        · have h3 := hTs.small (T α + s) ⟨h0.le, by linarith⟩
          have h4 : 0 ≤ (∑ i, y i ^ 2) / 2 * |L| := by positivity
          linarith
        · have h3 := (hU α hα.1.1).1.normSq_le hT0.le (show T α ≤ T α + s by linarith)
          rw [hTδ, add_sub_cancel_left] at h3
          have h4 : s ≤ |L| := (le_abs_self s).trans hs1
          have h5 := mul_le_mul_of_nonneg_left h4
            (show 0 ≤ (∑ i, y i ^ 2) / 2 by positivity)
          linarith
      nlinarith [norm_nonneg (U α (T α + s)), sq_nonneg (‖U α (T α + s)‖ - 1)]⟩)
  have hupV : ∀ s, Tendsto (fun α => up e (U α (T α + s))) F (𝓝 (up e (V s))) := fun s =>
    ((continuous_up e).tendsto _).comp (hV s)
  have hvpV : ∀ s, Tendsto (fun α => vp e (U α (T α + s))) F (𝓝 (vp e (V s))) := fun s =>
    ((continuous_vp e).tendsto _).comp (hV s)
  have hratio : ∀ α, (0 < α ∧ α * ‖S‖ ^ 2 < δ) → ∀ t ∈ Icc 0 (T α),
      vp e (U α t) ≤ K * up e (U α t) := fun α hα t ht =>
    h.ratio_le (hT α hα).2.2 hδ1 (by
      rw [(hU α hα.1).1.1, hup α hα.1, hvp α hα.1]
      nlinarith [hα.1]) ht
  set D := (2 * forceC A * (1 + K) ^ 3 * δ + 1) / (2 * (μ₁ - μ₂)) with hDdef
  refine ⟨T, V, K, δ, D, hTtop, fun s => ?_, ⟨hVode, hK, hδ, ?_, fun s hs => ?_, fun s hs => ?_⟩,
    fun s hs => ?_⟩
  · have hc : Continuous fun W : Mat n => W * Wᵀ := continuous_id.mul transposeL.continuous
    refine ((hc.tendsto (V s)).comp (hV s)).congr' ?_
    filter_upwards [hgoodT |s|] with α hα
    exact ((hU α hα.1.1).2 _ (by linarith [hα.2, neg_abs_le s])).symm
  · refine tendsto_nhds_unique ((hV 0).norm.pow 2) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hgood (‖S‖ ^ 2)] with α hα
    rw [add_zero, (hT α hα).2.1]
  · refine le_of_tendsto_of_tendsto (hvpV s) ((hupV s).const_mul K) ?_
    filter_upwards [hgoodT |s|] with α hα
    exact hratio α hα.1 _ ⟨by linarith [hα.2, neg_abs_le s], by linarith⟩
  · refine le_of_tendsto (hupV s) ?_
    filter_upwards [hgoodT |s|] with α hα
    have hm : T α + s ∈ Icc 0 (T α) := ⟨by linarith [hα.2, neg_abs_le s], by linarith⟩
    have hTm : T α ∈ Icc 0 (T α) := ⟨(hT α hα.1).1.le, le_rfl⟩
    have h1 := h.up_growth (hT α hα.1).2.2 hK.le hδ2 (hratio α hα.1) hm hTm hm.2
    have h2 : up e (U α (T α)) ≤ δ := by
      linarith [up_add_vp h.unit (U α (T α)), vp_nonneg e (U α (T α)), (hT α hα.1).2.1]
    rw [show μ₁ * (T α + s) - μ₁ * T α = μ₁ * s by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)
  · have hγ : 0 < μ₁ - μ₂ := sub_pos.2 h.lt
    have hlim : Tendsto (fun α => (K * Real.exp (-2 * (μ₁ - μ₂) * (T α + s - 0)) +
        D * Real.exp (μ₁ * (T α + s - T α))) * up e (U α (T α + s))) F
        (𝓝 ((K * 0 + D * Real.exp (μ₁ * s)) * up e (V s))) := by
      refine (((Real.tendsto_exp_atBot.comp ?_).const_mul K).add ?_).mul (hupV s)
      · refine (tendsto_const_mul_atBot_of_neg (by linarith)).2 ?_
        simp only [sub_zero]
        exact tendsto_atTop_add_const_right _ s hTtop
      · simp only [add_sub_cancel_left]
        exact tendsto_const_nhds
    rw [mul_zero, zero_add] at hlim
    refine le_of_tendsto_of_tendsto (hvpV s) hlim ?_
    filter_upwards [hgoodT |s|] with α hα
    exact h.ratio_decay (hT α hα.1).2.2 hK hδ2 (hratio α hα.1)
      ⟨by linarith [hα.2, neg_abs_le s], by linarith⟩

/-! ## The vector trajectory -/

theorem up_vecMulVec (he : e ⬝ᵥ e = 1) {x l : Fin n → ℝ} (hl : l ⬝ᵥ l = 1) :
    up e (vecMulVec x l) = (x ⬝ᵥ e) ^ 2 := by
  rw [up, proj, vecMulVec_mul_vecMulVec, ← trace_mul_transpose_self, vecMulVec_smul,
    transpose_smul, transpose_vecMulVec, smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hl,
    one_smul, trace_smul, trace_smul, trace_vecMulVec, he, dotProduct_comm e x]
  simp [pow_two]

theorem normSq_vecMulVec {x l : Fin n → ℝ} (hl : l ⬝ᵥ l = 1) :
    ‖vecMulVec x l‖ ^ 2 = x ⬝ᵥ x := by
  rw [← trace_mul_transpose_self, transpose_vecMulVec, vecMulVec_mul_vecMulVec, hl, one_smul,
    trace_vecMulVec]

theorem abs_apply_le_of_dotProduct {x : Fin n → ℝ} {c : ℝ} (h : x ⬝ᵥ x ≤ c) (i : Fin n) :
    |x i| ≤ √c := by
  refine Real.abs_le_sqrt (le_trans ?_ h)
  rw [pow_two]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
    (Finset.mem_univ i)

theorem pos_of_ne {g : ℝ → ℝ} (hg : Continuous g) (hne : ∀ s ≤ 0, g s ≠ 0) (h0 : 0 < g 0) :
    ∀ s ≤ 0, 0 < g s := fun s hs => by
  by_contra hcon
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hs hg.continuousOn
    (show (0 : ℝ) ∈ Icc (g s) (g 0) from ⟨not_lt.1 hcon, h0.le⟩)
  exact hne r hr.2 hr0

theorem tendsto_zero_of_dotProduct {x : ℝ → Fin n → ℝ} {c μ : ℝ} (hμ : 0 < μ)
    (h : ∀ s ≤ 0, x s ⬝ᵥ x s ≤ c * Real.exp (μ * s)) : Tendsto x atBot (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have h1 : Tendsto (fun s : ℝ => √(c * Real.exp (μ * s))) atBot (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => Real.exp (μ * s)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hμ).2 tendsto_id)
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto _).comp (h2.const_mul c)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_le_atBot 0] with s hs
  exact abs_apply_le_of_dotProduct (h s hs) i

theorem Leaves.up_pos {V : ℝ → Mat n} {K δ : ℝ} (hV : Leaves A y e μ₁ V K δ)
    (h : TopEig A y e μ₁ μ₂) {s : ℝ} (hs : s ≤ 0) : 0 < up e (V s) := by
  have hc : Continuous V := continuous_iff_continuousAt.2 fun s => (hV.ode s).continuousAt
  refine lt_of_le_of_ne (up_nonneg _ _) fun h0 => ?_
  have h1 := hV.ratio s hs
  have h2 := up_add_vp h.unit (V s)
  rw [← h0, mul_zero] at h1
  have h3 : ‖V s‖ = 0 := by
    have h5 := vp_nonneg e (V s)
    have h6 : ‖V s‖ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 h6
  have h4 := zero_line (z := V) (z' := fun s => rootField A y (V s))
    (K := fun s => ‖force A y (V s * (V s)ᵀ)‖) hV.ode
    ((continuous_force_gram A y).comp hc).norm (fun s => norm_mul_le _ _)
    (norm_eq_zero.1 h3) 0
  have h5 := hV.norm_zero
  rw [h4, _root_.norm_zero, zero_pow two_ne_zero] at h5
  exact hV.δ_pos.ne h5

/-- The loss is below its value at the origin. -/
theorem Leaves.loss_lt {V : ℝ → Mat n} {K δ : ℝ} (hV : Leaves A y e μ₁ V K δ)
    (h : TopEig A y e μ₁ μ₂) (s : ℝ) : loss A y (V s * (V s)ᵀ) < loss A y 0 := by
  set f : ℝ → ℝ := fun s => loss A y (V s * (V s)ᵀ) with hf
  have hd : ∀ s, HasDerivAt f (-2 * ‖rootField A y (V s)‖ ^ 2) s := fun s =>
    hasDerivWithinAt_univ.1 (hasDeriv_loss h.symm (hV.ode s).hasDerivWithinAt)
  have hanti : Antitone f := antitone_of_hasDerivAt_nonpos hd fun s => by
    rw [Pi.zero_apply]
    nlinarith [sq_nonneg ‖rootField A y (V s)‖]
  have hV0 : Tendsto (fun s => V s * (V s)ᵀ) atBot (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => (1 + K) * δ * Real.exp (μ₁ * s)) atBot (𝓝 0) := by
      have h2 : Tendsto (fun s : ℝ => Real.exp (μ₁ * s)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos h.pos).2 tendsto_id)
      simpa using h2.const_mul ((1 + K) * δ)
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_le_atBot 0] with s hs
    exact (norm_gram_le _).trans (hV.normSq_le h hs)
  have hlc : Continuous (loss A y) := by
    unfold loss
    exact (continuous_finsetSum _ fun i _ =>
      (continuous_const.sub (contDiff_observe A i).continuous).pow 2).div_const 2
  have hlim : Tendsto f atBot (𝓝 (loss A y 0)) := (hlc.tendsto 0).comp hV0
  have hle : ∀ r, f r ≤ loss A y 0 := fun r => ge_of_tendsto hlim <| by
    filter_upwards [eventually_le_atBot r] with q hq
    exact hanti hq
  by_contra hcon
  have hcon' : loss A y 0 ≤ f s := not_lt.1 hcon
  have hconst : ∀ r ≤ s, f r = f s := fun r hr =>
    le_antisymm ((hle r).trans hcon') (hanti hr)
  set r := min s 0 - 1 with hr
  have hrs : r < s := by linarith [min_le_left s 0]
  have hr0 : r ≤ 0 := by linarith [min_le_right s 0]
  obtain ⟨c, hc, hsharp⟩ := hV.sharp h
  have h4 : ∀ q < s, rootField A y (V q) = 0 := fun q hq => by
    have h1 : HasDerivAt f 0 q := by
      refine (hasDerivAt_const q (f s)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hq] with p hp
      exact hconst p (le_of_lt hp)
    have h2 := h1.unique (hd q)
    have h3 : ‖rootField A y (V q)‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)
  have hconstV : ∀ q ≤ r, V q = V r := fun q hq => by
    have h5 := (convex_Icc q r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun p _ => (hV.ode p).hasDerivWithinAt) (fun p hp => by
        rw [h4 p (hp.2.trans_lt hrs), _root_.norm_zero]) (left_mem_Icc.2 hq) (right_mem_Icc.2 hq)
    rw [zero_mul] at h5
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h5)).symm
  have h6 : ‖V r‖ ^ 2 ≤ 0 := by
    have h7 : Tendsto (fun s : ℝ => c * Real.exp (2 * μ₁ * s)) atBot (𝓝 0) := by
      have h2 : Tendsto (fun s : ℝ => Real.exp (2 * μ₁ * s)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos
          (by linarith [h.pos])).2 tendsto_id)
      simpa using h2.const_mul c
    refine ge_of_tendsto h7 ?_
    filter_upwards [eventually_le_atBot r] with q hq
    rw [← hconstV q hq]
    exact hsharp q (hq.trans hr0)
  have h8 := hV.up_pos h hr0
  linarith [up_add_vp h.unit (V r), vp_nonneg e (V r)]

/-- A trajectory on the whole line that leaves the origin, written with vectors. -/
theorem Leaves.exists_vec {V : ℝ → Mat n} {K δ D : ℝ} (hV : Leaves A y e μ₁ V K δ)
    (h : TopEig A y e μ₁ μ₂) (hD : ∀ s ≤ 0, vp e (V s) ≤ D * Real.exp (μ₁ * s) * up e (V s)) :
    ∃ x : ℝ → Fin n → ℝ, (∀ s, V s * (V s)ᵀ = vecMulVec (x s) (x s)) ∧
      (∀ s, HasDerivAt x (force A y (vecMulVec (x s) (x s)) *ᵥ x s) s) ∧
      (∀ s ≤ 0, 0 < x s ⬝ᵥ e) ∧ Tendsto x atBot (𝓝 0) ∧
      Tendsto (fun s => (x s ⬝ᵥ e)⁻¹ • x s) atBot (𝓝 e) ∧
      ∀ s, loss A y (vecMulVec (x s) (x s)) < loss A y 0 := by
  obtain ⟨l₀, hl₀, hVl₀⟩ := hV.rank_one h
  have hxd : ∀ l s, HasDerivAt (fun s => V s *ᵥ l) (rootField A y (V s) *ᵥ l) s := fun l s =>
    hasDerivWithinAt_univ.1 (hasDeriv_mulVec (hV.ode s).hasDerivWithinAt l)
  have hxc : ∀ l, Continuous fun s => (V s *ᵥ l) ⬝ᵥ e := fun l =>
    (continuous_iff_continuousAt.2 fun s => (hxd l s).continuousAt).dotProduct continuous_const
  have hne : ∀ s ≤ 0, (V s *ᵥ l₀) ⬝ᵥ e ≠ 0 := fun s hs h0 => by
    have h1 := hV.up_pos h hs
    rw [hVl₀ s, up_vecMulVec h.unit hl₀, h0, zero_pow two_ne_zero] at h1
    exact lt_irrefl _ h1
  obtain ⟨l, hl, hVl, hpos⟩ : ∃ l : Fin n → ℝ, l ⬝ᵥ l = 1 ∧
      (∀ s, V s = vecMulVec (V s *ᵥ l) l) ∧ ∀ s ≤ 0, 0 < (V s *ᵥ l) ⬝ᵥ e := by
    rcases lt_or_gt_of_ne (hne 0 le_rfl) with h0 | h0
    · have h1 : ∀ s, (V s *ᵥ (-l₀)) ⬝ᵥ e = -((V s *ᵥ l₀) ⬝ᵥ e) := fun s => by
        rw [mulVec_neg, neg_dotProduct]
      refine ⟨-l₀, by rw [neg_dotProduct_neg, hl₀], fun s => ?_,
        pos_of_ne (hxc _) (fun s hs => ?_) ?_⟩
      · rw [mulVec_neg, neg_vecMulVec, vecMulVec_neg, neg_neg]
        exact hVl₀ s
      · rw [h1]
        exact neg_ne_zero.2 (hne s hs)
      · rw [h1]
        linarith
    · exact ⟨l₀, hl₀, hVl₀, pos_of_ne (hxc _) hne h0⟩
  have hgram : ∀ s, V s * (V s)ᵀ = vecMulVec (V s *ᵥ l) (V s *ᵥ l) := fun s => by
    conv_lhs => rw [hVl s]
    rw [transpose_vecMulVec, vecMulVec_mul_vecMulVec, hl, one_smul]
  have hnorm : ∀ s, (V s *ᵥ l) ⬝ᵥ (V s *ᵥ l) = ‖V s‖ ^ 2 := fun s => by
    conv_rhs => rw [hVl s]
    rw [normSq_vecMulVec hl]
  have hup : ∀ s, up e (V s) = ((V s *ᵥ l) ⬝ᵥ e) ^ 2 := fun s => by
    conv_lhs => rw [hVl s]
    rw [up_vecMulVec h.unit hl]
  refine ⟨fun s => V s *ᵥ l, hgram, fun s => ?_, hpos, ?_, ?_, fun s => ?_⟩
  · refine (hxd l s).congr_deriv ?_
    rw [← hgram, rootField, mulVec_mulVec]
  · refine tendsto_zero_of_dotProduct (c := (1 + K) * δ) h.pos fun s hs => ?_
    rw [hnorm]
    exact hV.normSq_le h hs
  · have h1 : Tendsto (fun s => ((V s *ᵥ l) ⬝ᵥ e)⁻¹ • (V s *ᵥ l) - e) atBot (𝓝 0) := by
      refine tendsto_zero_of_dotProduct (c := D) h.pos fun s hs => ?_
      have h2 := hD s hs
      have h3 := up_add_vp h.unit (V s)
      have h4 := hpos s hs
      rw [hup] at h2 h3
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_dotProduct, dotProduct_smul, h.unit, dotProduct_comm e, hnorm, ← h3, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      set p := (V s *ᵥ l) ⬝ᵥ e
      have h5 : p⁻¹ * (p⁻¹ * (p ^ 2 + vp e (V s))) - p⁻¹ * p - (p⁻¹ * p - 1) =
          vp e (V s) / p ^ 2 := by
        field_simp
        ring
      rw [h5, div_le_iff₀ (by positivity)]
      exact h2
    simpa using h1.add_const e
  · rw [← hgram]
    exact hV.loss_lt h s

end NuclearBiasDimension
