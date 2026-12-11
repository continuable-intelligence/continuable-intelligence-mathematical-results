import SinkhornUniform.Osc

set_option autoImplicit false

/-!
# The local contraction factor of the half-step
-/

namespace SinkhornUniform

open Filter Topology

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}

theorem osc_le_norm [NeZero n] (f : Fin n → ℝ) : osc f ≤ 2 * ‖f‖ := by
  refine osc_le fun i j => ?_
  have h1 := (abs_le.1 (norm_le_pi_norm f i)).2
  have h2 := (abs_le.1 (norm_le_pi_norm f j)).1
  linarith

/-- The contraction of the half-step at a finite distance from the fixed point. -/
theorem osc_halfStep_le [NeZero n] {t : ℝ} (hP : Contr P t) (hpos : ∀ i j, 0 < P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (f : Fin n → ℝ) :
    osc (halfStep P f) ≤ t * (Real.exp (osc f) - 1) := by
  obtain ⟨a, ha⟩ := exists_eq_ciInf_of_finite (f := f)
  have hmin : ∀ k, f a ≤ f k := fun k => by
    rw [ha]
    exact ciInf_le (Set.finite_range f).bddBelow k
  -- the normalized exponential
  let g : Fin n → ℝ := fun k => Real.exp (f k - f a)
  have hg1 : ∀ k, 1 ≤ g k := fun k => Real.one_le_exp (sub_nonneg.2 (hmin k))
  have hgo : osc g ≤ Real.exp (osc f) - 1 := osc_le fun i j => by
    have h1 : g i ≤ Real.exp (osc f) := Real.exp_le_exp.2 (sub_le_osc f i a)
    linarith [hg1 j]
  have hh1 : ∀ i, 1 ≤ P.mulVec g i := fun i => by
    rw [← hrow i, Matrix.mulVec, dotProduct]
    exact Finset.sum_le_sum fun k _ => le_mul_of_one_le_right (hpos i k).le (hg1 k)
  have hval : ∀ i, halfStep P f i = -Real.log (P.mulVec g i) - f a := fun i => by
    have h1 : ∑ j, P i j * Real.exp (f j) = P.mulVec g i * Real.exp (f a) := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_assoc, ← Real.exp_add, sub_add_cancel]
    rw [halfStep, h1, Real.log_mul (by linarith [hh1 i]) (Real.exp_ne_zero _), Real.log_exp]
    ring
  refine osc_le fun i j => ?_
  rw [hval, hval]
  have hi : 0 < P.mulVec g i := by linarith [hh1 i]
  have hj : 0 < P.mulVec g j := by linarith [hh1 j]
  have hC := (hP.mulVec_sub_le hrow g j i).trans (mul_le_mul_of_nonneg_left hgo hP.nonneg)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hj hi)
  rw [Real.log_div hj.ne' hi.ne'] at hlog
  have hE : 0 ≤ t * (Real.exp (osc f) - 1) :=
    mul_nonneg hP.nonneg (by linarith [Real.one_le_exp (osc_nonneg f)])
  have h3 : P.mulVec g j / P.mulVec g i - 1 ≤ t * (Real.exp (osc f) - 1) := by
    rw [div_sub_one hi.ne', div_le_iff₀ hi]
    nlinarith [hh1 i]
  linarith

theorem localFactor_bdd : BddBelow {c | 0 ≤ c ∧ ∀ᶠ f in 𝓝 (0 : Fin n → ℝ),
    osc (halfStep P f) ≤ c * osc f} := ⟨0, fun _ hc => hc.1⟩

/-- A neighbourhood of the fixed point on which the factor is close to `t`. -/
theorem eventually_le [NeZero n] {t ε : ℝ} (hP : Contr P t) (hpos : ∀ i j, 0 < P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (hε : 0 < ε) :
    ∀ᶠ f in 𝓝 (0 : Fin n → ℝ), osc (halfStep P f) ≤ (t + ε) * osc f := by
  have ht := hP.nonneg
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ t * δ ≤ ε :=
    ⟨min 1 (ε / (t + 1)), lt_min one_pos (by positivity), min_le_left _ _, by
      calc t * min 1 (ε / (t + 1)) ≤ (t + 1) * (ε / (t + 1)) :=
            mul_le_mul (by linarith) (min_le_right _ _) (by positivity) (by linarith)
        _ = ε := by field_simp⟩
  filter_upwards [Metric.ball_mem_nhds (0 : Fin n → ℝ) (half_pos hδ0)] with f hf
  rw [mem_ball_zero_iff] at hf
  have h0 := osc_nonneg f
  have h1 : osc f ≤ δ := (osc_le_norm f).trans (by linarith)
  have h2 := osc_halfStep_le hP hpos hrow f
  have h3 : Real.exp (osc f) - 1 ≤ osc f + osc f ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := osc f) (by rw [abs_of_nonneg h0]; linarith)
    linarith [(abs_le.1 this).2]
  have h4 : t * osc f ≤ ε := (mul_le_mul_of_nonneg_left h1 ht).trans hδ
  nlinarith [mul_le_mul_of_nonneg_left h3 ht]

theorem localFactor_le [NeZero n] {t : ℝ} (hP : Contr P t) (hpos : ∀ i j, 0 < P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) : localFactor P ≤ t :=
  le_of_forall_pos_le_add fun ε hε => csInf_le localFactor_bdd
    ⟨by linarith [hP.nonneg], eventually_le hP hpos hrow hε⟩

/-- The half-step in the direction of a set of columns. -/
theorem le_localFactor [NeZero n] {t : ℝ} (hP : Contr P t) (hpos : ∀ i j, 0 < P i j)
    (hrow : ∀ i, ∑ j, P i j = 1) (i j : Fin n) (S : Finset (Fin n))
    (hij : t ≤ ∑ k ∈ S, (P i k - P j k)) : t ≤ localFactor P := by
  classical
  refine le_csInf ⟨t + 1, by linarith [hP.nonneg], eventually_le hP hpos hrow one_pos⟩ ?_
  rintro c ⟨hc0, hc⟩
  obtain ⟨α, hα⟩ : ∃ α, α = ∑ k ∈ S, P i k := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ∑ k ∈ S, P j k := ⟨_, rfl⟩
  rw [Finset.sum_sub_distrib, ← hα, ← hβ] at hij
  have hα0 : 0 ≤ α := by rw [hα]; exact Finset.sum_nonneg fun k _ => (hpos i k).le
  have hβ0 : 0 ≤ β := by rw [hβ]; exact Finset.sum_nonneg fun k _ => (hpos j k).le
  -- the direction
  let e : Fin n → ℝ := fun k => if k ∈ S then 1 else 0
  have hcont : Tendsto (fun x : ℝ => fun k => x * e k) (𝓝 0) (𝓝 (0 : Fin n → ℝ)) := by
    have : Continuous fun x : ℝ => fun k => x * e k := by fun_prop
    simpa using this.tendsto' 0 0 (by ext; simp)
  have hev := (hcont.eventually hc).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hosc : ∀ x : ℝ, 0 ≤ x → osc (fun k => x * e k) ≤ x := fun x hx => osc_le fun k l => by
    simp only [e]
    split_ifs <;> linarith
  have hval : ∀ (x : ℝ) (r : Fin n), halfStep P (fun k => x * e k) r =
      -Real.log (1 + (∑ k ∈ S, P r k) * (Real.exp x - 1)) := fun x r => by
    rw [halfStep]
    congr 2
    have h1 : ∀ k, P r k * Real.exp (x * e k) =
        P r k + if k ∈ S then P r k * (Real.exp x - 1) else 0 := fun k => by
      simp only [e]
      split_ifs
      · rw [mul_one]; ring
      · simp
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_add_distrib, hrow, Finset.sum_mul,
      ← Finset.sum_filter]
    congr 2
    ext k
    simp
  have hlim : ∀ᶠ x in 𝓝[>] (0 : ℝ), t ≤ c + (α ^ 2 + 1) * (Real.exp x - 1) := by
    filter_upwards [hev, self_mem_nhdsWithin] with x hx hx0
    have hx0' : 0 < x := hx0
    obtain ⟨y, hy⟩ : ∃ y, y = Real.exp x - 1 := ⟨_, rfl⟩
    have hy0 : x ≤ y := by rw [hy]; linarith [Real.add_one_le_exp x]
    have hyp : 0 < y := by linarith
    have h1 := (sub_le_osc _ j i).trans (hx.trans (mul_le_mul_of_nonneg_left (hosc x hx0'.le) hc0))
    rw [hval, hval, ← hα, ← hβ, ← hy] at h1
    have p1 : 0 < 1 + α * y := by positivity
    have p2 : 0 < 1 + β * y := by positivity
    have l1 := Real.one_sub_inv_le_log_of_pos p1
    have l2 := Real.log_le_sub_one_of_pos p2
    have l3 : α * y - α ^ 2 * y ^ 2 ≤ 1 - (1 + α * y)⁻¹ := by
      have : 1 - (1 + α * y)⁻¹ = α * y / (1 + α * y) := by field_simp; ring
      rw [this, le_div_iff₀ p1]
      have : 0 ≤ α ^ 3 * y ^ 3 := by positivity
      linarith
    have l4 : (t - α ^ 2 * y) * y ≤ c * y := by nlinarith
    have l5 := le_of_mul_le_mul_right l4 hyp
    rw [← hy]
    linarith
  have hT : Tendsto (fun x : ℝ => c + (α ^ 2 + 1) * (Real.exp x - 1)) (𝓝[>] 0) (𝓝 c) := by
    have h1 : Continuous fun x : ℝ => c + (α ^ 2 + 1) * (Real.exp x - 1) := by fun_prop
    exact (h1.tendsto' 0 c (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hT hlim

end SinkhornUniform
