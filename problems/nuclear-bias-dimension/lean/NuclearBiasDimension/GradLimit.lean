import NuclearBiasDimension.FlowMat

set_option autoImplicit false

/-!
# Rank one trajectories: the loss and limit points

`x' = M(x xᵀ) x` on the line. The loss decreases at the rate `2 |M x|²`; a bounded trajectory whose
critical limit points have zero loss reaches zero loss.
-/

namespace NuclearBiasDimension

open Filter Topology Set Matrix

variable {n m : ℕ} {A : Fin m → Mat n} {y : Fin m → ℝ}

/-- The loss of `x xᵀ`. -/
noncomputable def vloss (A : Fin m → Mat n) (y : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  loss A y (vecMulVec x x)

/-- The velocity `M(x xᵀ) x`. -/
noncomputable def vfield (A : Fin m → Mat n) (y : Fin m → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  force A y (vecMulVec x x) *ᵥ x

theorem observe_vecMulVec (A : Fin m → Mat n) (x : Fin n → ℝ) (i : Fin m) :
    observe A (vecMulVec x x) i = x ⬝ᵥ (A i *ᵥ x) := by
  rw [observe, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

theorem vfield_eq (A : Fin m → Mat n) (y : Fin m → ℝ) (x : Fin n → ℝ) :
    vfield A y x = ∑ i, (y i - x ⬝ᵥ (A i *ᵥ x)) • (A i *ᵥ x) := by
  rw [vfield, force, sum_mulVec]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mulVec, observe_vecMulVec]

theorem vloss_eq (A : Fin m → Mat n) (y : Fin m → ℝ) (x : Fin n → ℝ) :
    vloss A y x = (∑ i, (y i - x ⬝ᵥ (A i *ᵥ x)) ^ 2) / 2 := by
  rw [vloss, loss]
  simp only [observe_vecMulVec]

theorem vloss_nonneg (A : Fin m → Mat n) (y : Fin m → ℝ) (x : Fin n → ℝ) : 0 ≤ vloss A y x := by
  rw [vloss_eq]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) two_pos.le

theorem vloss_eq_zero_iff {x : Fin n → ℝ} :
    vloss A y x = 0 ↔ observe A (vecMulVec x x) = y := by
  rw [vloss, loss, div_eq_zero_iff, or_iff_left two_ne_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
  constructor
  · intro h
    ext i
    have := pow_eq_zero_iff two_ne_zero |>.1 (h i (Finset.mem_univ i))
    linarith
  · intro h i _
    rw [h, sub_self]; norm_num

theorem continuous_vloss (A : Fin m → Mat n) (y : Fin m → ℝ) : Continuous (vloss A y) := by
  rw [funext (vloss_eq A y)]
  fun_prop

theorem continuous_vfield (A : Fin m → Mat n) (y : Fin m → ℝ) : Continuous (vfield A y) := by
  rw [funext (vfield_eq A y)]
  fun_prop

/-- A trajectory of the rank one flow. -/
def IsVec (A : Fin m → Mat n) (y : Fin m → ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ s, HasDerivAt x (vfield A y (x s)) s

theorem IsVec.continuous {x : ℝ → Fin n → ℝ} (hx : IsVec A y x) : Continuous x :=
  continuous_iff_continuousAt.2 fun s => (hx s).continuousAt

theorem hasDerivAt_dot {x z : ℝ → Fin n → ℝ} {x' z' : Fin n → ℝ} {s : ℝ}
    (hx : HasDerivAt x x' s) (hz : HasDerivAt z z' s) :
    HasDerivAt (fun r => x r ⬝ᵥ z r) (x' ⬝ᵥ z s + x s ⬝ᵥ z') s := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hasDerivAt_pi.1 hx) i).mul ((hasDerivAt_pi.1 hz) i)
  refine h.congr_deriv ?_
  simp only [dotProduct, ← Finset.sum_add_distrib]

theorem hasDerivAt_mulVec {x : ℝ → Fin n → ℝ} {x' : Fin n → ℝ} {s : ℝ} (B : Mat n)
    (hx : HasDerivAt x x' s) : HasDerivAt (fun r => B *ᵥ x r) (B *ᵥ x') s :=
  hasDerivAt_pi.2 fun i => by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hasDerivAt_pi.1 hx) j).const_mul (B i j)
    exact h

/-- The derivative of the loss along a trajectory. -/
theorem IsVec.dloss (hA : ∀ i, (A i).IsSymm) {x : ℝ → Fin n → ℝ} (hx : IsVec A y x) (s : ℝ) :
    HasDerivAt (fun r => vloss A y (x r)) (-(2 * (vfield A y (x s) ⬝ᵥ vfield A y (x s)))) s := by
  have hq : ∀ i, HasDerivAt (fun r => x r ⬝ᵥ (A i *ᵥ x r))
      (2 * (vfield A y (x s) ⬝ᵥ (A i *ᵥ x s))) s := fun i => by
    refine (hasDerivAt_dot (hx s) (hasDerivAt_mulVec (A i) (hx s))).congr_deriv ?_
    have : x s ⬝ᵥ (A i *ᵥ vfield A y (x s)) = vfield A y (x s) ⬝ᵥ (A i *ᵥ x s) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, (hA i).eq, dotProduct_comm]
    rw [this]; ring
  have h := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hq i).const_sub (y i)).pow 2).div_const 2
  have e : (fun r => vloss A y (x r)) = fun r => (∑ i, (y i - x r ⬝ᵥ (A i *ᵥ x r)) ^ 2) / 2 :=
    funext fun r => vloss_eq A y (x r)
  rw [e]
  refine h.congr_deriv ?_
  conv_rhs => rw [vfield_eq]
  rw [dotProduct_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_smul, ← vfield_eq, smul_eq_mul]
  push_cast
  ring

theorem dot_self_nonneg (z : Fin n → ℝ) : 0 ≤ z ⬝ᵥ z :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem IsVec.antitone (hA : ∀ i, (A i).IsSymm) {x : ℝ → Fin n → ℝ} (hx : IsVec A y x) :
    Antitone fun r => vloss A y (x r) :=
  antitone_of_hasDerivAt_nonpos (hx.dloss hA) fun s => by
    have := dot_self_nonneg (vfield A y (x s))
    simp only [Pi.zero_apply]
    linarith

/-- Velocities become arbitrarily small at arbitrarily late times. -/
theorem IsVec.exists_small (hA : ∀ i, (A i).IsSymm) {x : ℝ → Fin n → ℝ} (hx : IsVec A y x)
    {η : ℝ} (hη : 0 < η) (a : ℝ) : ∃ s ≥ a, vfield A y (x s) ⬝ᵥ vfield A y (x s) < η := by
  by_contra hcon
  push Not at hcon
  have hanti : AntitoneOn (fun r => vloss A y (x r) + 2 * η * r) (Ici a) := by
    have hd : ∀ s, HasDerivAt (fun r => vloss A y (x r) + 2 * η * r)
        (-(2 * (vfield A y (x s) ⬝ᵥ vfield A y (x s))) + 2 * η) s := fun s =>
      ((hx.dloss hA s).add ((hasDerivAt_id s).const_mul (2 * η))).congr_deriv (by simp)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
      (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt)
      fun s hs => ?_
    have := hcon s (mem_Ici.1 (interior_subset hs))
    linarith
  set b := a + (vloss A y (x a) + 1) / (2 * η) with hb
  have h0 := vloss_nonneg A y (x a)
  have hab : a ≤ b := by
    have : 0 ≤ (vloss A y (x a) + 1) / (2 * η) := by positivity
    linarith
  have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hab) hab
  have h2 : 2 * η * b = 2 * η * a + (vloss A y (x a) + 1) := by rw [hb]; field_simp
  have h3 := vloss_nonneg A y (x b)
  simp only at h1
  linarith

/-- A bounded trajectory in a closed set in which the critical points below the loss of the origin
have zero loss reaches zero loss. -/
theorem IsVec.loss_tendsto (hA : ∀ i, (A i).IsSymm) {x : ℝ → Fin n → ℝ} (hx : IsVec A y x)
    {C : Set (Fin n → ℝ)} (hC : IsClosed C) (hxC : ∀ s, x s ∈ C) {R : ℝ}
    (hb : ∀ s, 0 ≤ s → ‖x s‖ ≤ R) (hlt : vloss A y (x 0) < loss A y 0)
    (hcrit : ∀ z ∈ C, vfield A y z = 0 → vloss A y z < loss A y 0 → vloss A y z = 0) :
    Tendsto (fun s => vloss A y (x s)) atTop (𝓝 0) := by
  have hanti := hx.antitone hA
  have hlim := tendsto_atTop_ciInf hanti
    ⟨0, by rintro _ ⟨s, rfl⟩; exact vloss_nonneg A y (x s)⟩
  set ℓ := ⨅ s, vloss A y (x s) with hℓ
  choose s hs1 hs2 using fun k : ℕ =>
    hx.exists_small hA (η := 1 / ((k : ℝ) + 1)) (by positivity) (k : ℝ)
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℝ) R) := isCompact_closedBall 0 R
  obtain ⟨z, -, φ, hφ, hz⟩ := hK.tendsto_subseq fun k => by
    rw [mem_closedBall_zero_iff]
    exact hb (s k) (le_trans (by positivity) (hs1 k))
  have hsφ : Tendsto (fun k => s (φ k)) atTop atTop :=
    (tendsto_atTop_mono hs1 tendsto_natCast_atTop_atTop).comp hφ.tendsto_atTop
  have hzC : z ∈ C := hC.mem_of_tendsto hz (Eventually.of_forall fun k => hxC _)
  have hzl : vloss A y z = ℓ :=
    tendsto_nhds_unique (((continuous_vloss A y).tendsto z).comp hz) (hlim.comp hsφ)
  have hzc : vfield A y z = 0 := by
    have h1 : Tendsto (fun k => vfield A y (x (s (φ k))) ⬝ᵥ vfield A y (x (s (φ k)))) atTop
        (𝓝 (vfield A y z ⬝ᵥ vfield A y z)) := by
      have hc : Continuous fun z => vfield A y z ⬝ᵥ vfield A y z :=
        (continuous_vfield A y).dotProduct (continuous_vfield A y)
      exact (hc.tendsto z).comp hz
    have h2 : Tendsto (fun k => vfield A y (x (s (φ k))) ⬝ᵥ vfield A y (x (s (φ k)))) atTop
        (𝓝 0) :=
      squeeze_zero (fun k => dot_self_nonneg _) (fun k => (hs2 (φ k)).le)
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop)
    exact dotProduct_self_eq_zero.1 (tendsto_nhds_unique h1 h2)
  have hzlt : vloss A y z < loss A y 0 := by
    rw [hzl]
    exact (hanti.le_of_tendsto hlim 0).trans_lt hlt
  rw [← hzl, hcrit z hzC hzc hzlt] at hlim
  exact hlim

/-- If the loss tends to zero and zero loss determines `x xᵀ`, the trajectory converges. -/
theorem IsVec.gram_tendsto {x : ℝ → Fin n → ℝ} {C : Set (Fin n → ℝ)} (hC : IsClosed C)
    (hxC : ∀ s, x s ∈ C) {R : ℝ} (hb : ∀ s, 0 ≤ s → ‖x s‖ ≤ R)
    (hl : Tendsto (fun s => vloss A y (x s)) atTop (𝓝 0)) {X₀ : Mat n}
    (huniq : ∀ z ∈ C, vloss A y z = 0 → vecMulVec z z = X₀) :
    Tendsto (fun s => vecMulVec (x s) (x s)) atTop (𝓝 X₀) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℝ) R) := isCompact_closedBall 0 R
  have hev : ∀ᶠ k in atTop, x (s k) ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
    filter_upwards [hs.eventually_ge_atTop 0] with k hk
    rw [mem_closedBall_zero_iff]
    exact hb _ hk
  obtain ⟨z, -, φ, hφ, hz⟩ := hK.tendsto_subseq' hev.frequently
  refine ⟨φ, ?_⟩
  have hzC : z ∈ C := hC.mem_of_tendsto hz (Eventually.of_forall fun k => hxC _)
  have hzl : vloss A y z = 0 :=
    tendsto_nhds_unique (((continuous_vloss A y).tendsto z).comp hz)
      (hl.comp (hs.comp hφ.tendsto_atTop))
  have hcont : Continuous fun z : Fin n → ℝ => vecMulVec z z :=
    continuous_id.matrix_vecMulVec continuous_id
  rw [← huniq z hzC hzl]
  exact (hcont.tendsto z).comp hz

end NuclearBiasDimension
