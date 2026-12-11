import NuclearBiasDimension.FirstPhaseEst

set_option autoImplicit false

/-!
# Stability of rank one solutions

If `x xᵀ` fits the measurements and `B x ≠ 0` for every nonzero `B` in the span of the `A_i`, then
the flow stays near `x xᵀ`. Dimension two is not used.
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

variable {n m : ℕ}

/-- Lyapunov stability of `Z` under flows from positive semidefinite matrices. -/
def StableAt (A : Fin m → Mat n) (y : Fin m → ℝ) (Z : Mat n) : Prop :=
  ∀ N ∈ 𝓝 Z, ∃ N' ∈ 𝓝 Z, ∀ X₀ ∈ N', X₀.PosSemidef → ∀ X, IsFlow A y X₀ X → ∀ t : ℝ, 0 ≤ t →
    X t ∈ N

/-- The flow is autonomous. -/
theorem IsFlow.shift {A : Fin m → Mat n} {y : Fin m → ℝ} {X₀ : Mat n} {X : ℝ → Mat n}
    (hX : IsFlow A y X₀ X) {T : ℝ} (hT : 0 ≤ T) : IsFlow A y (X T) fun t => X (T + t) := by
  refine ⟨by simp, fun t ht i j => ?_⟩
  have h1 := hX.2 (T + t) (by linarith) i j
  have h2 := HasDerivWithinAt.scomp t h1 (((hasDerivAt_id t).const_add T).hasDerivWithinAt
    (s := Ici 0)) (fun r hr => by
      have := mem_Ici.1 hr
      simp only [mem_Ici]
      linarith)
  simpa [Function.comp_def] using h2

/-- A continuous function that is small whenever it is not large stays small. -/
theorem trap {g : ℝ → ℝ} (hg : ContinuousOn g (Ici 0)) {κ ρ : ℝ} (hκ : κ < ρ)
    (h : ∀ T, 0 ≤ T → (∀ t ∈ Icc 0 T, g t ≤ ρ) → g T ≤ κ) (h0 : g 0 ≤ κ) :
    ∀ t, 0 ≤ t → g t ≤ κ := by
  have hlt : ∀ t, 0 ≤ t → g t < ρ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨T, hT0, hT⟩ := hcon
    have hc : IsCompact (Icc 0 T ∩ g ⁻¹' Ici ρ) :=
      isCompact_Icc.of_isClosed_subset ((hg.mono fun s hs => hs.1).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici) inter_subset_left
    obtain ⟨t, ⟨ht, htρ⟩, hleast⟩ := hc.exists_isLeast ⟨T, ⟨hT0, le_rfl⟩, hT⟩
    have hbelow : ∀ s ∈ Ico 0 t, g s < ρ := fun s hs => by
      by_contra hcon
      exact absurd (hleast ⟨⟨hs.1, hs.2.le.trans ht.2⟩, not_lt.1 hcon⟩) (not_le.2 hs.2)
    obtain ⟨s, hs, hsρ⟩ := intermediate_value_Icc ht.1 (hg.mono fun s hs => hs.1)
      (show ρ ∈ Icc (g 0) (g t) from ⟨h0.trans hκ.le, htρ⟩)
    have hst : t ≤ s := hleast ⟨⟨hs.1, hs.2.trans ht.2⟩, hsρ.ge⟩
    have heq : g t = ρ := by rwa [← le_antisymm hs.2 hst]
    have h1 := h t ht.1 fun s hs => by
      rcases hs.2.lt_or_eq with h2 | h2
      · exact (hbelow s ⟨hs.1, h2⟩).le
      · rw [h2, heq]
    linarith
  exact fun t ht => h t ht fun s hs => (hlt s hs.1).le

theorem two_mul_loss (A : Fin m → Mat n) (y : Fin m → ℝ) (X : Mat n) :
    ∑ i, (y i - observe A X i) ^ 2 = 2 * loss A y X := by
  rw [loss]
  ring

theorem loss_nonneg (A : Fin m → Mat n) (y : Fin m → ℝ) (X : Mat n) : 0 ≤ loss A y X :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_two

theorem observe_sub (A : Fin m → Mat n) (X Z : Mat n) (i : Fin m) :
    observe A (X - Z) i = observe A X i - observe A Z i := by
  simp [observe, mul_sub]

section Rank

open scoped Matrix.Norms.Frobenius

variable {A : Fin m → Mat n} {y : Fin m → ℝ} {x : Fin n → ℝ}

/-- The residuals are controlled by the force applied to `x`. -/
theorem residual_le (hx : observe A (vecMulVec x x) = y)
    (hB : ∀ r : Fin m → ℝ, (∑ i, r i • A i) *ᵥ x = 0 → ∑ i, r i • A i = 0) :
    ∃ c, 0 < c ∧ ∀ X : Mat n, 2 * loss A y X ≤
      c * ((force A y X *ᵥ x) ⬝ᵥ (force A y X *ᵥ x)) := by
  let T : Mat n →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun S => observe A S
      map_add' := fun S S' => by funext i; simp [observe, mul_add]
      map_smul' := fun c S => by funext i; simp [observe] }
  let P : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun r => (∑ i, r i • A i) *ᵥ x
      map_add' := fun r r' => by simp [add_smul, Finset.sum_add_distrib, add_mulVec]
      map_smul' := fun c r => by simp [mul_smul, ← Finset.smul_sum, smul_mulVec] }
  have hker : LinearMap.ker (P ∘ₗ T) ≤ LinearMap.ker T := fun S hS => by
    have h1 : ∑ i, observe A S i • A i = 0 := hB _ hS
    have h2 : ∑ i, observe A S i * observe A S i = 0 := by
      have h3 : ((∑ i, observe A S i • A i) * S).trace = 0 := by rw [h1, zero_mul, trace_zero]
      simpa [Finset.sum_mul, trace_sum, observe] using h3
    rw [LinearMap.mem_ker]
    funext i
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun j _ => mul_self_nonneg _).1 h2 i (Finset.mem_univ i))
  obtain ⟨g, hg⟩ : ∃ g : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ), g ∘ₗ (P ∘ₗ T) = T := by
    obtain ⟨g, hg⟩ := ((LinearMap.ker (P ∘ₗ T)).liftQ (P ∘ₗ T)
      le_rfl).exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
    refine ⟨(LinearMap.ker (P ∘ₗ T)).liftQ T hker ∘ₗ g, LinearMap.ext fun S => ?_⟩
    have h1 := LinearMap.congr_fun hg (Submodule.Quotient.mk S)
    simp only [LinearMap.comp_apply, Submodule.liftQ_apply, LinearMap.id_apply] at h1 ⊢
    rw [h1, Submodule.liftQ_apply]
  set G := LinearMap.toContinuousLinearMap g
  refine ⟨m * ‖G‖ ^ 2 + 1, by positivity, fun X => ?_⟩
  have hr : ∀ i, y i - observe A X i = T (vecMulVec x x - X) i := fun i => by
    rw [← hx]
    exact (observe_sub A _ _ i).symm
  have hM : force A y X *ᵥ x = P (T (vecMulVec x x - X)) := by
    simp only [force, hr]
    rfl
  have hgT : T (vecMulVec x x - X) = G (force A y X *ᵥ x) := by
    rw [hM]
    exact (LinearMap.congr_fun hg _).symm
  set z := force A y X *ᵥ x
  have hz : ‖z‖ ^ 2 ≤ z ⬝ᵥ z := by
    have h1 : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h2 : ‖z‖ ≤ √(z ⬝ᵥ z) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      refine Real.abs_le_sqrt ?_
      rw [pow_two]
      exact Finset.single_le_sum (f := fun j => z j * z j) (fun j _ => mul_self_nonneg _)
        (Finset.mem_univ i)
    calc ‖z‖ ^ 2 ≤ √(z ⬝ᵥ z) ^ 2 := by gcongr
      _ = z ⬝ᵥ z := Real.sq_sqrt h1
  have hz0 : 0 ≤ z ⬝ᵥ z := (sq_nonneg _).trans hz
  have h1 : ∀ i, (y i - observe A X i) ^ 2 ≤ ‖G‖ ^ 2 * (z ⬝ᵥ z) := fun i => by
    rw [hr, hgT, ← sq_abs, ← Real.norm_eq_abs]
    calc ‖G z i‖ ^ 2 ≤ (‖G‖ * ‖z‖) ^ 2 := by
          gcongr
          exact (norm_le_pi_norm (G z) i).trans (G.le_opNorm z)
      _ ≤ ‖G‖ ^ 2 * (z ⬝ᵥ z) := by rw [mul_pow]; gcongr
  rw [← two_mul_loss]
  calc ∑ i, (y i - observe A X i) ^ 2 ≤ ∑ _i : Fin m, ‖G‖ ^ 2 * (z ⬝ᵥ z) :=
        Finset.sum_le_sum fun i _ => h1 i
    _ = m * (‖G‖ ^ 2 * (z ⬝ᵥ z)) := by simp
    _ ≤ (m * ‖G‖ ^ 2 + 1) * (z ⬝ᵥ z) := by nlinarith

/-- The force is at most a constant times the square root of the loss. -/
theorem force_norm_le (A : Fin m → Mat n) (y : Fin m → ℝ) (X : Mat n) :
    ‖force A y X‖ ≤ (∑ i, ‖A i‖) * √(2 * loss A y X) := by
  rw [force, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [norm_smul, mul_comm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ?_) (norm_nonneg _)
  rw [← two_mul_loss]
  exact Finset.single_le_sum (f := fun i => (y i - observe A X i) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem sqrt_loss_le (hx : observe A (vecMulVec x x) = y) (X : Mat n) :
    √(2 * loss A y X) ≤ (∑ i, ‖A i‖) * ‖X - vecMulVec x x‖ := by
  have h0 : 0 ≤ ∑ i, ‖A i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∀ i, |y i - observe A X i| ≤ ‖A i‖ * ‖X - vecMulVec x x‖ := fun i => by
    rw [← hx, ← observe_sub, norm_sub_rev]
    exact abs_trace_mul_le _ _
  rw [← two_mul_loss, Finset.sum_mul]
  calc ∑ i, (y i - observe A X i) ^ 2 = ∑ i, |y i - observe A X i| ^ 2 := by simp only [sq_abs]
    _ ≤ (∑ i, |y i - observe A X i|) ^ 2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    _ ≤ (∑ i, ‖A i‖ * ‖X - vecMulVec x x‖) ^ 2 := by
        gcongr with i
        exact h1 i

/-- **Stability of rank one solutions.** -/
theorem stable_rank_one (hA : ∀ i, (A i).IsSymm) (hx : observe A (vecMulVec x x) = y)
    (hB : ∀ r : Fin m → ℝ, (∑ i, r i • A i) *ᵥ x = 0 → ∑ i, r i • A i = 0) :
    StableAt A y (vecMulVec x x) := by
  obtain ⟨c, hc, hres⟩ := residual_le hx hB
  set Z : Mat n := vecMulVec x x with hZ
  set a := ∑ i, ‖A i‖ with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set ρ := 1 / (2 * c * (a ^ 2 + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  set b := 2 * a * (‖Z‖ + ρ) with hb
  have hb0 : 0 ≤ b := by positivity
  intro N hN
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  set q := 1 + b * c * a with hq
  have hq0 : 0 < q := by positivity
  set η := min ρ ε / (2 * q) with hη
  have hη0 : 0 < η := by positivity
  have hηq : η * q < min ρ ε := by
    have h1 : η * q = min ρ ε / 2 := by
      rw [hη]
      field_simp
    rw [h1]
    exact half_lt_self (lt_min hρ0 hε)
  refine ⟨Metric.ball Z η, Metric.ball_mem_nhds Z hη0, fun X₀ hX₀ hpsd X hX => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hX₀
  obtain ⟨U₀, rfl⟩ := exists_root hpsd
  obtain ⟨U, hU, hXU⟩ := flow_root hA hX
  have hcont : ContinuousOn (fun t => ‖U t * (U t)ᵀ - Z‖) (Ici 0) :=
    (((continuous_id.mul transposeL.continuous).comp_continuousOn hU.continuousOn).sub
      continuousOn_const).norm
  have hmain : ∀ t, 0 ≤ t → ‖U t * (U t)ᵀ - Z‖ ≤ η * q := by
    refine trap hcont (hηq.trans_le (min_le_left _ _)) (fun T hT hsmall => ?_) ?_
    · -- decay of the loss
      have hMU : ∀ t ∈ Icc 0 T, loss A y (U t * (U t)ᵀ) ≤ c * ‖rootField A y (U t)‖ ^ 2 :=
        fun t ht => by
          set X := U t * (U t)ᵀ with hXdef
          set F := force A y X with hF
          have h1 : ‖rootField A y (U t)‖ ^ 2 = (F * X * F).trace := by
            rw [← trace_mul_transpose_self, rootField, transpose_mul, force_transpose hA]
            simp only [hXdef, hF, mul_assoc]
          have h2 : (F * Z * F).trace = (F *ᵥ x) ⬝ᵥ (F *ᵥ x) := by
            rw [hZ, mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, ← mulVec_transpose, hF,
              force_transpose hA]
          have h3 : |(F * (X - Z) * F).trace| ≤ ‖F‖ * ρ * ‖F‖ := by
            refine (abs_trace_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
            exact mul_le_mul_of_nonneg_left (hsmall t ht) (norm_nonneg _)
          have h4 : (F * X * F).trace = (F * Z * F).trace + (F * (X - Z) * F).trace := by
            rw [mul_sub, sub_mul, trace_sub]
            ring
          have h5 := force_norm_le A y X
          rw [← ha, ← hF] at h5
          have h6 : ‖F‖ ^ 2 ≤ a ^ 2 * (2 * loss A y X) := by
            calc ‖F‖ ^ 2 ≤ (a * √(2 * loss A y X)) ^ 2 := by gcongr
              _ = a ^ 2 * (2 * loss A y X) := by
                rw [mul_pow, Real.sq_sqrt (by linarith [loss_nonneg A y X])]
          have h7 := hres X
          rw [← hF] at h7
          have h8 : c * (‖F‖ * ρ * ‖F‖) ≤ loss A y X := by
            have h9 : c * (‖F‖ * ρ * ‖F‖) = c * ρ * ‖F‖ ^ 2 := by ring
            have h10 : c * ρ * (a ^ 2 + 1) = 1 / 2 := by
              rw [hρ]
              field_simp
            have h11 : c * ρ * ‖F‖ ^ 2 ≤ c * ρ * (a ^ 2 * (2 * loss A y X)) := by gcongr
            have h12 : 0 ≤ c * ρ * loss A y X := by
              have := loss_nonneg A y X
              positivity
            rw [h9]
            nlinarith [loss_nonneg A y X]
          have h13 := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h3) hc.le
          rw [h1, h4, h2]
          nlinarith
      have hdecay : ∀ t ∈ Icc 0 T, √(2 * loss A y (U t * (U t)ᵀ)) ≤
          a * ‖U₀ * U₀ᵀ - Z‖ * Real.exp (-(t / c)) := fun t ht => by
        have h1 := exp_growth (f := fun t => -loss A y (U t * (U t)ᵀ)) (a := 0) (b := T)
          (g := fun t => -(2 / c) * t) (g' := fun _ => -(2 / c))
          (fun s hs => (hasDeriv_loss hA (hU.ode_Icc hs)).neg)
          (fun s => by simpa using (hasDerivAt_id s).const_mul (-(2 / c))) (fun s hs => by
            have h2 := hMU s hs
            have h3 : 2 / c * loss A y (U s * (U s)ᵀ) ≤
                2 / c * (c * ‖rootField A y (U s)‖ ^ 2) := by gcongr
            have h4 : 2 / c * (c * ‖rootField A y (U s)‖ ^ 2) =
                2 * ‖rootField A y (U s)‖ ^ 2 := by field_simp
            linarith) (s := 0) (t := t) ⟨le_rfl, hT⟩ ht ht.1
        rw [hU.1, neg_mul, neg_le_neg_iff] at h1
        have h2 : loss A y (U t * (U t)ᵀ) ≤
            loss A y (U₀ * U₀ᵀ) * Real.exp (-(t / c)) ^ 2 := by
          have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.exp (-(t / c))))
          rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add] at h3
          rw [← Real.exp_nat_mul]
          have h4 : -(2 / c) * 0 - -(2 / c) * t + ((2 : ℕ) : ℝ) * -(t / c) = 0 := by
            push_cast
            ring
          rwa [h4, Real.exp_zero, mul_one] at h3
        have h5 := sqrt_loss_le hx (U₀ * U₀ᵀ)
        rw [← ha] at h5
        calc √(2 * loss A y (U t * (U t)ᵀ))
            ≤ √((2 * loss A y (U₀ * U₀ᵀ)) * Real.exp (-(t / c)) ^ 2) := by
              refine Real.sqrt_le_sqrt ?_
              linarith
          _ = √(2 * loss A y (U₀ * U₀ᵀ)) * Real.exp (-(t / c)) := by
              rw [Real.sqrt_mul (by linarith [loss_nonneg A y (U₀ * U₀ᵀ)]),
                Real.sqrt_sq (Real.exp_pos _).le]
          _ ≤ a * ‖U₀ * U₀ᵀ - Z‖ * Real.exp (-(t / c)) :=
              mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      set κ := a * ‖U₀ * U₀ᵀ - Z‖ with hκ
      have hκ0 : 0 ≤ κ := by positivity
      have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun t => U t * (U t)ᵀ - U₀ * U₀ᵀ) (a := 0) (b := T)
        (f' := fun t => force A y (U t * (U t)ᵀ) * (U t * (U t)ᵀ) +
          (U t * (U t)ᵀ) * force A y (U t * (U t)ᵀ))
        (B := fun t => b * κ * c - b * κ * c * Real.exp (-(t / c)))
        (B' := fun t => b * κ * Real.exp (-(t / c)))
        (((continuous_id.mul transposeL.continuous).comp_continuousOn
          (hU.continuousOn.mono fun s hs => hs.1)).sub continuousOn_const)
        (fun t ht => ((root_hasDeriv_gram hA (hU.2 t ht.1)).mono
          (Ici_subset_Ici.2 ht.1)).sub_const _)
        (by simp [hU.1]) (fun t => ?_) (fun t ht => ?_) ⟨hT, le_rfl⟩
      · have h2 : ‖U T * (U T)ᵀ - Z‖ ≤ ‖U T * (U T)ᵀ - U₀ * U₀ᵀ‖ + ‖U₀ * U₀ᵀ - Z‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        have h3 : 0 ≤ b * κ * c * Real.exp (-(T / c)) := by positivity
        have h4 : ‖U T * (U T)ᵀ - Z‖ ≤ ‖U₀ * U₀ᵀ - Z‖ * q := by
          rw [hq]
          rw [hκ] at h1 h3
          linarith
        exact h4.trans (mul_le_mul_of_nonneg_right hX₀.le hq0.le)
      · have h2 : HasDerivAt (fun t => Real.exp (-(t / c))) (Real.exp (-(t / c)) * -(1 / c)) t :=
          ((hasDerivAt_id t).div_const c).neg.exp
        refine ((h2.const_mul (b * κ * c)).const_sub (b * κ * c)).congr_deriv ?_
        field_simp
      · have ht' : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
        have h2 := hdecay t ht'
        have h3 := force_norm_le A y (U t * (U t)ᵀ)
        rw [← ha] at h3
        have h4 : ‖force A y (U t * (U t)ᵀ)‖ ≤ a * (κ * Real.exp (-(t / c))) :=
          h3.trans (mul_le_mul_of_nonneg_left h2 ha0)
        have h5 : ‖U t * (U t)ᵀ‖ ≤ ‖Z‖ + ρ := by
          have h6 := norm_le_norm_add_norm_sub' (U t * (U t)ᵀ) Z
          linarith [hsmall t ht']
        have h6 : ‖force A y (U t * (U t)ᵀ)‖ * ‖U t * (U t)ᵀ‖ ≤
            a * (κ * Real.exp (-(t / c))) * (‖Z‖ + ρ) :=
          mul_le_mul h4 h5 (norm_nonneg _) (by positivity)
        refine (norm_add_le _ _).trans ?_
        have h7 := norm_mul_le (force A y (U t * (U t)ᵀ)) (U t * (U t)ᵀ)
        have h8 := norm_mul_le (U t * (U t)ᵀ) (force A y (U t * (U t)ᵀ))
        rw [hb]
        linarith
    · rw [hU.1]
      have h1 : 1 ≤ q := by
        rw [hq]
        have : 0 ≤ b * c * a := by positivity
        linarith
      nlinarith [hX₀.le]
  intro t ht
  rw [hXU t ht]
  refine hεN ?_
  rw [Metric.mem_ball, dist_eq_norm]
  exact (hmain t ht).trans_lt (hηq.trans_le (min_le_right _ _))

end Rank

end NuclearBiasDimension
