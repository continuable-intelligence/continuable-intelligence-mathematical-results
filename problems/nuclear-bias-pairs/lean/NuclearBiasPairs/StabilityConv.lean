import NuclearBiasPairs.StabilityBlockLim
import NuclearBiasPairs.TrivialCases

set_option autoImplicit false

/-!
# Convergence near rank one solutions

Under the hypotheses of `stable_rank_one` the flows from positive semidefinite matrices near `x xᵀ`
converge to solutions near `x xᵀ`.
-/

namespace NuclearBiasPairs

open Filter Topology Set Matrix

variable {n m : ℕ}

/-- A function whose derivative decays exponentially converges. -/
theorem tendsto_of_deriv_exp {z z' : ℝ → ℝ} {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (z' t) (Ici 0) t)
    (hz' : ∀ t, 0 ≤ t → |z' t| ≤ C * Real.exp (-(t / c))) : ∃ l, Tendsto z atTop (𝓝 l) := by
  have hexp : ∀ t, HasDerivAt (fun t => C * c * Real.exp (-(t / c)))
      (-(C * Real.exp (-(t / c)))) t := fun t => by
    have h2 : HasDerivAt (fun t => Real.exp (-(t / c))) (Real.exp (-(t / c)) * -(1 / c)) t :=
      ((hasDerivAt_id t).div_const c).neg.exp
    refine (h2.const_mul (C * c)).congr_deriv ?_
    field_simp
  have hanti : AntitoneOn (fun t => z t + C * c * Real.exp (-(t / c))) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => ((hz t ht).add (hexp t).hasDerivWithinAt).continuousWithinAt)
      (fun t ht => ((hz t (interior_subset ht)).add (hexp t).hasDerivWithinAt).mono
        interior_subset) fun t ht => ?_
    have h1 := (abs_le.1 (hz' t (interior_subset ht))).2
    linarith
  have hmono : AntitoneOn (fun t => -z t + C * c * Real.exp (-(t / c))) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht => ((hz t ht).neg.add (hexp t).hasDerivWithinAt).continuousWithinAt)
      (fun t ht => ((hz t (interior_subset ht)).neg.add (hexp t).hasDerivWithinAt).mono
        interior_subset) fun t ht => ?_
    have h1 := (abs_le.1 (hz' t (interior_subset ht))).1
    linarith
  have hE : ∀ t : ℝ, 0 ≤ C * c * Real.exp (-(t / c)) := fun t => by positivity
  obtain ⟨l, hl⟩ := tendsto_of_antitoneOn hanti (c := z 0 - C * c) fun t ht => by
    have h1 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only [zero_div, neg_zero, Real.exp_zero, mul_one] at h1
    linarith [hE t]
  have hlim : Tendsto (fun t : ℝ => C * c * Real.exp (-(t / c))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (-(t / c))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hc))
    simpa using h1.const_mul (C * c)
  refine ⟨l - 0, (hl.sub hlim).congr fun t => ?_⟩
  ring

/-- The point `Z` attracts: flows from positive semidefinite matrices near `Z` converge to solutions
near `Z`. -/
def AttractsAt (A : Fin m → Mat n) (y : Fin m → ℝ) (Z : Mat n) : Prop :=
  ∀ N ∈ 𝓝 Z, ∃ N' ∈ 𝓝 Z, ∀ X₀ ∈ N', X₀.PosSemidef → ∀ X, IsFlow A y X₀ X →
    ∃ L ∈ N, Tendsto X atTop (𝓝 L) ∧ observe A L = y

section Rank

open scoped Matrix.Norms.Frobenius

variable {A : Fin m → Mat n} {y : Fin m → ℝ} {x : Fin n → ℝ}

theorem abs_entry_le (B : Mat n) (i j : Fin n) : |B i j| ≤ ‖B‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg B)
  rw [← ip_self, ip_eq_sum, pow_two]
  calc B i j * B i j ≤ ∑ k, B i k * B i k :=
        Finset.single_le_sum (f := fun k => B i k * B i k) (fun _ _ => mul_self_nonneg _)
          (Finset.mem_univ j)
    _ ≤ ∑ l, ∑ k, B l k * B l k :=
        Finset.single_le_sum (f := fun l => ∑ k, B l k * B l k)
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

/-- Near `x xᵀ` the loss is controlled by the velocity. -/
theorem exists_loss_bound (hA : ∀ i, (A i).IsSymm) (hx : observe A (vecMulVec x x) = y)
    (hB : ∀ r : Fin m → ℝ, (∑ i, r i • A i) *ᵥ x = 0 → ∑ i, r i • A i = 0) :
    ∃ c ρ, 0 < c ∧ 0 < ρ ∧ ∀ U : Mat n, ‖U * Uᵀ - vecMulVec x x‖ ≤ ρ →
      loss A y (U * Uᵀ) ≤ c * ‖rootField A y U‖ ^ 2 := by
  obtain ⟨c, hc, hres⟩ := residual_le hx hB
  set Z : Mat n := vecMulVec x x with hZ
  set a := ∑ i, ‖A i‖ with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set ρ := 1 / (2 * c * (a ^ 2 + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨c, ρ, hc, hρ0, fun U hU => ?_⟩
  set X := U * Uᵀ with hXdef
  set F := force A y X with hF
  have h1 : ‖rootField A y U‖ ^ 2 = (F * X * F).trace := by
    rw [← trace_mul_transpose_self, rootField, transpose_mul, force_transpose hA]
    simp only [hXdef, hF, mul_assoc]
  have h2 : (F * Z * F).trace = (F *ᵥ x) ⬝ᵥ (F *ᵥ x) := by
    rw [hZ, mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, ← mulVec_transpose, hF,
      force_transpose hA]
  have h3 : |(F * (X - Z) * F).trace| ≤ ‖F‖ * ρ * ‖F‖ := by
    refine (abs_trace_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left hU (norm_nonneg _)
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

/-- **Convergence near rank one solutions.** -/
theorem attracts_rank_one (hA : ∀ i, (A i).IsSymm) (hx : observe A (vecMulVec x x) = y)
    (hB : ∀ r : Fin m → ℝ, (∑ i, r i • A i) *ᵥ x = 0 → ∑ i, r i • A i = 0) :
    AttractsAt A y (vecMulVec x x) := by
  obtain ⟨c, ρ, hc, hρ, hloss⟩ := exists_loss_bound hA hx hB
  set Z : Mat n := vecMulVec x x with hZ
  intro N hN
  obtain ⟨N₁, ⟨hN₁, hN₁c⟩, hN₁N⟩ := (closed_nhds_basis Z).mem_iff.1 hN
  have hball : Metric.closedBall Z ρ ∈ 𝓝 Z := Metric.closedBall_mem_nhds Z hρ
  obtain ⟨N', hN', hst⟩ := stable_rank_one hA hx hB (N₁ ∩ Metric.closedBall Z ρ)
    (inter_mem hN₁ hball)
  refine ⟨N', hN', fun X₀ hX₀ hpsd X hX => ?_⟩
  have hstay := hst X₀ hX₀ hpsd X hX
  obtain ⟨U₀, rfl⟩ := exists_root hpsd
  obtain ⟨U, hU, hXU⟩ := flow_root hA hX
  have hnear : ∀ t, 0 ≤ t → ‖U t * (U t)ᵀ - Z‖ ≤ ρ := fun t ht => by
    have h1 := (hstay t ht).2
    rwa [hXU t ht, Metric.mem_closedBall, dist_eq_norm] at h1
  set l₀ := loss A y (U₀ * U₀ᵀ) with hl₀
  have hl₀0 : 0 ≤ l₀ := loss_nonneg A y _
  have hdecay : ∀ t, 0 ≤ t → loss A y (U t * (U t)ᵀ) ≤ l₀ * Real.exp (-(t / c)) ^ 2 :=
    fun t ht => by
      have h1 := exp_growth (f := fun t => -loss A y (U t * (U t)ᵀ)) (a := 0) (b := t)
        (g := fun t => -(2 / c) * t) (g' := fun _ => -(2 / c))
        (fun s hs => (hasDeriv_loss hA (hU.ode_Icc hs)).neg)
        (fun s => by simpa using (hasDerivAt_id s).const_mul (-(2 / c))) (fun s hs => by
          have h2 := hloss (U s) (hnear s hs.1)
          have h3 : 2 / c * loss A y (U s * (U s)ᵀ) ≤
              2 / c * (c * ‖rootField A y (U s)‖ ^ 2) := by gcongr
          have h4 : 2 / c * (c * ‖rootField A y (U s)‖ ^ 2) =
              2 * ‖rootField A y (U s)‖ ^ 2 := by field_simp
          linarith) (s := 0) (t := t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      rw [hU.1, neg_mul, neg_le_neg_iff] at h1
      have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.exp (-(t / c))))
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add] at h3
      rw [← Real.exp_nat_mul]
      have h4 : -(2 / c) * 0 - -(2 / c) * t + ((2 : ℕ) : ℝ) * -(t / c) = 0 := by
        push_cast
        ring
      rwa [h4, Real.exp_zero, mul_one] at h3
  set a := ∑ i, ‖A i‖ with ha
  have ha0 : 0 ≤ a := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set C := 2 * (a * √(2 * l₀) * (‖Z‖ + ρ)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hent : ∀ i j, ∃ l, Tendsto (fun t => X t i j) atTop (𝓝 l) := fun i j => by
    refine tendsto_of_deriv_exp hC0 hc (fun t ht => hX.2 t ht i j) fun t ht => ?_
    refine (abs_entry_le _ i j).trans ?_
    rw [hXU t ht]
    have h1 : √(2 * loss A y (U t * (U t)ᵀ)) ≤ √(2 * l₀) * Real.exp (-(t / c)) := by
      rw [← Real.sqrt_sq (Real.exp_pos (-(t / c))).le, ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have := hdecay t ht
      linarith
    have h2 := force_norm_le A y (U t * (U t)ᵀ)
    rw [← ha] at h2
    have h3 : ‖force A y (U t * (U t)ᵀ)‖ ≤ a * (√(2 * l₀) * Real.exp (-(t / c))) :=
      h2.trans (mul_le_mul_of_nonneg_left h1 ha0)
    have h4 : ‖U t * (U t)ᵀ‖ ≤ ‖Z‖ + ρ := by
      have h6 := norm_le_norm_add_norm_sub' (U t * (U t)ᵀ) Z
      linarith [hnear t ht]
    have h5 : ‖force A y (U t * (U t)ᵀ)‖ * ‖U t * (U t)ᵀ‖ ≤
        a * (√(2 * l₀) * Real.exp (-(t / c))) * (‖Z‖ + ρ) :=
      mul_le_mul h3 h4 (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    have h6 := norm_mul_le (force A y (U t * (U t)ᵀ)) (U t * (U t)ᵀ)
    have h7 := norm_mul_le (U t * (U t)ᵀ) (force A y (U t * (U t)ᵀ))
    rw [hC]
    linarith
  choose L hL using hent
  have hXL : Tendsto X atTop (𝓝 (Matrix.of L)) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hL i j
  refine ⟨Matrix.of L, hN₁N (hN₁c.mem_of_tendsto hXL ?_), hXL, ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hstay t ht).1
  · have hlc : Continuous (loss A y) := by
      unfold loss
      exact (continuous_finsetSum _ fun i _ =>
        (continuous_const.sub (contDiff_observe A i).continuous).pow 2).div_const 2
    have h1 : Tendsto (fun t => loss A y (X t)) atTop (𝓝 (loss A y (Matrix.of L))) :=
      (hlc.tendsto _).comp hXL
    have h2 : Tendsto (fun t : ℝ => l₀ * Real.exp (-(t / c)) ^ 2) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t : ℝ => Real.exp (-(t / c))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hc))
      simpa using (h3.pow 2).const_mul l₀
    have h3 : loss A y (Matrix.of L) ≤ 0 := by
      refine le_of_tendsto_of_tendsto h1 h2 ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [hXU t ht]
      exact hdecay t ht
    have h4 : ∑ i, (y i - observe A (Matrix.of L) i) ^ 2 = 0 := by
      rw [two_mul_loss]
      linarith [loss_nonneg A y (Matrix.of L)]
    funext i
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h4 i (Finset.mem_univ i)
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h5]

end Rank

end NuclearBiasPairs
