import NuclearBiasDimension.FirstPhaseMain
import NuclearBiasDimension.StabilityE11
import NuclearBiasDimension.GradLimit

set_option autoImplicit false

/-!
# The conjecture fails in dimension three

The flows of the example from `α • 1` converge for small `α`, and their limits tend to `E`, which
fits the measurements and does not have the least trace.
-/

namespace NuclearBiasDimension.Example3

open Filter Topology Set Matrix

/-! ## The top eigenvector of the force at zero -/

/-- The top eigenvalue `(1 + √10) / 2`. -/
noncomputable def mu : ℝ := (1 + √10) / 2

theorem mu_sq : mu ^ 2 = mu + 9 / 4 := by
  have h : √10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  rw [mu]
  linear_combination h / 4

theorem mu_ge : 1 / 2 ≤ mu := by
  have h : 0 ≤ √10 := Real.sqrt_nonneg _
  rw [mu]
  linarith

/-- The length of `(mu, 3/2)`. -/
noncomputable def len : ℝ := √(mu ^ 2 + 9 / 4)

theorem len_pos : 0 < len := Real.sqrt_pos.2 (by positivity)

theorem len_sq : len ^ 2 = mu ^ 2 + 9 / 4 := Real.sq_sqrt (by positivity)

/-- The top eigenvector. -/
noncomputable def top : Fin 3 → ℝ := ![mu / len, 3 / 2 / len, 0]

theorem force_zero_eq : force A y 0 = !![1, 3 / 2, 0; 3 / 2, 0, 0; 0, 0, 0] := by
  rw [force_eq rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem topEig : TopEig A y top mu 0 where
  symm := A_isSymm
  unit := by
    have h1 := len_pos.ne'
    have h2 : top ⬝ᵥ top = mu / len * (mu / len) + 3 / 2 / len * (3 / 2 / len) := by
      simp [top, dotProduct, Fin.sum_univ_three]
    rw [h2]
    field_simp
    linear_combination -4 * len_sq
  eig := by
    have h1 := len_pos.ne'
    have h2 := mu_sq
    rw [force_zero_eq]
    ext i
    fin_cases i
    · simp only [top, mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      simp
      field_simp
      linear_combination -4 * h2
    · simp only [top, mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
      simp
      ring
    · simp [top, mulVec, dotProduct, Fin.sum_univ_three]
  gap := fun w hw => by
    have h1 := len_pos.ne'
    have h2 : w ⬝ᵥ top = w 0 * (mu / len) + w 1 * (3 / 2 / len) := by
      simp [top, dotProduct, Fin.sum_univ_three]
    rw [h2] at hw
    have h3 : w 0 * mu + w 1 * (3 / 2) = 0 := by
      have h4 : (w 0 * mu + w 1 * (3 / 2)) / len = 0 := by
        rw [← hw]
        ring
      exact (div_eq_zero_iff.1 h4).resolve_right h1
    have h5 : w ⬝ᵥ (force A y 0 *ᵥ w) = w 0 ^ 2 + 3 * (w 0 * w 1) := by
      rw [force_zero_eq]
      simp [mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [h5, zero_mul]
    have h6 : w 0 ^ 2 + 3 * (w 0 * w 1) = -(w 0 ^ 2 * (2 * mu - 1)) := by
      linear_combination 2 * w 0 * h3
    rw [h6]
    have h7 := mul_nonneg (sq_nonneg (w 0)) (show 0 ≤ 2 * mu - 1 by linarith [mu_ge])
    linarith
  lt := by linarith [mu_ge]
  pos := by linarith [mu_ge]

/-! ## Rank one trajectories in the block matrices -/

/-- The vectors whose square is block diagonal. -/
def VBlock : Set (Fin 3 → ℝ) := {z | z 0 * z 2 = 0 ∧ z 1 * z 2 = 0}

theorem isClosed_vblock : IsClosed VBlock :=
  (isClosed_eq ((continuous_apply 0).mul (continuous_apply 2)) continuous_const).inter
    (isClosed_eq ((continuous_apply 1).mul (continuous_apply 2)) continuous_const)

theorem mem_vblock {z : Fin 3 → ℝ} (h : vecMulVec z z ∈ Block) : z ∈ VBlock :=
  ⟨h.1, h.2.1⟩

theorem vblock_cases {z : Fin 3 → ℝ} (h : z ∈ VBlock) :
    z = ![z 0, z 1, 0] ∨ z = ![0, 0, z 2] := by
  by_cases h2 : z 2 = 0
  · left
    ext i
    fin_cases i
    · rfl
    · rfl
    · exact h2
  · right
    ext i
    fin_cases i
    · exact (mul_eq_zero.1 h.1).resolve_right h2
    · exact (mul_eq_zero.1 h.2).resolve_right h2
    · rfl

theorem vloss_plane (a b : ℝ) :
    vloss A y ![a, b, 0] = (r1 b ^ 2 + r2 a b ^ 2 + r3 a b ^ 2) / 2 := by
  simp only [vloss, loss, observe_apply, Fin.sum_univ_three, vecMulVec_apply]
  simp [y, r1, r2, r3]
  ring

theorem vloss_line (c : ℝ) : vloss A y ![0, 0, c] = (c ^ 4 + 1) / 2 := by
  simp only [vloss, loss, observe_apply, Fin.sum_univ_three, vecMulVec_apply]
  simp [y]
  ring

theorem loss_zero : loss A y 0 = 1 / 2 := by
  simp only [loss, observe_apply, Fin.sum_univ_three]
  simp [y]

theorem vblock_plane {z : Fin 3 → ℝ} (h : z ∈ VBlock) (hl : vloss A y z < loss A y 0) :
    z = ![z 0, z 1, 0] := by
  rcases vblock_cases h with h1 | h1
  · exact h1
  · rw [h1, vloss_line, loss_zero] at hl
    have h2 : 0 ≤ z 2 ^ 4 := by positivity
    linarith

/-- Coercivity of the planar loss below its value at the origin. -/
theorem plane_bound {a b : ℝ} (h : r1 b ^ 2 + r2 a b ^ 2 + r3 a b ^ 2 < 1) :
    a ^ 2 ≤ 9 ∧ b ^ 2 ≤ 9 := by
  have h1 : b ^ 2 ≤ 1 := by
    have h2 : r1 b ^ 2 ≤ 1 := by linarith [sq_nonneg (r2 a b), sq_nonneg (r3 a b)]
    have h3 := (abs_le.1 (abs_le_of_sq_le_sq (by linarith) zero_le_one : |r1 b| ≤ 1)).1
    rw [r1] at h3
    linarith
  have h2 : -1 ≤ r2 a b := by
    have h3 : r2 a b ^ 2 ≤ 1 := by linarith [sq_nonneg (r1 b), sq_nonneg (r3 a b)]
    exact (abs_le.1 (abs_le_of_sq_le_sq (by linarith) zero_le_one : |r2 a b| ≤ 1)).1
  have h3 : r3 a b ≤ 1 := by
    have h4 : r3 a b ^ 2 ≤ 1 := by linarith [sq_nonneg (r1 b), sq_nonneg (r2 a b)]
    exact (abs_le.1 (abs_le_of_sq_le_sq (by linarith) zero_le_one : |r3 a b| ≤ 1)).2
  rw [r2] at h2
  rw [r3] at h3
  constructor
  · nlinarith [sq_nonneg b]
  · linarith

theorem traj_tendsto {x : ℝ → Fin 3 → ℝ} (hx : VecTraj A y top x)
    (hB : ∀ s, vecMulVec (x s) (x s) ∈ Block) :
    Tendsto (fun s => vecMulVec (x s) (x s)) atTop (𝓝 E) := by
  have hv : IsVec A y x := hx.ode
  have hxC : ∀ s, x s ∈ VBlock := fun s => mem_vblock (hB s)
  have hb : ∀ s, 0 ≤ s → ‖x s‖ ≤ 3 := fun s _ => by
    have hl : vloss A y (x s) < loss A y 0 := hx.loss_lt s
    have hp := vblock_plane (hxC s) hl
    rw [hp, vloss_plane, loss_zero] at hl
    obtain ⟨h1, h2⟩ := plane_bound (a := x s 0) (b := x s 1) (by linarith)
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact abs_le_of_sq_le_sq (by norm_num; exact h1) (by norm_num)
    · exact abs_le_of_sq_le_sq (by norm_num; exact h2) (by norm_num)
    · have h3 : x s 2 = 0 := by
        rw [hp]
        rfl
      change |x s 2| ≤ 3
      rw [h3, abs_zero]
      norm_num
  have hloss := hv.loss_tendsto A_isSymm isClosed_vblock hxC hb (hx.loss_lt 0)
    fun z hz hf hl => by
      have hp := vblock_plane hz hl
      rw [hp] at hf hl ⊢
      set a := z 0
      set b := z 1
      rw [vfield, force_apply] at hf
      have e0 : r2 a b * a + (3 * r2 a b + r3 a b) / 2 * b = 0 := by
        simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hf 0
      have e1 : (3 * r2 a b + r3 a b) / 2 * a + (r1 b - r3 a b) * b = 0 := by
        simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hf 1
      obtain ⟨hb0, ha⟩ := critical e0 e1
      rw [vloss_plane] at hl ⊢
      rw [hb0] at hl ⊢
      rcases ha with ha | ha
      · rw [ha, loss_zero] at hl
        simp only [r1, r2, r3] at hl
        norm_num at hl
      · simp only [r1, r2, r3]
        rw [ha]
        norm_num
  refine IsVec.gram_tendsto isClosed_vblock hxC hb hloss fun z hz hl => ?_
  have hp := vblock_plane hz (by rw [hl, loss_zero]; norm_num)
  rw [hp, vloss_plane] at hl
  set a := z 0
  set b := z 1
  have h1 : r1 b ^ 2 = 0 := by
    linarith [sq_nonneg (r1 b), sq_nonneg (r2 a b), sq_nonneg (r3 a b)]
  have h2 : r2 a b ^ 2 = 0 := by
    linarith [sq_nonneg (r1 b), sq_nonneg (r2 a b), sq_nonneg (r3 a b)]
  have hb0 : b = 0 := by
    have h3 := pow_eq_zero_iff two_ne_zero |>.1 h1
    rw [r1, neg_eq_zero] at h3
    exact pow_eq_zero_iff two_ne_zero |>.1 h3
  have ha : a * a = 1 := by
    have h3 := pow_eq_zero_iff two_ne_zero |>.1 h2
    rw [r2, hb0] at h3
    linarith
  rw [hp, hb0]
  ext i j
  rw [vecMulVec_apply]
  fin_cases i <;> fin_cases j <;> simp [E, ha]

/-- A feasible matrix of rank one that is not block diagonal, of trace `3/4`. -/
theorem half_feasible : observe A (vecMulVec (fun _ => (1 / 2 : ℝ)) fun _ => 1 / 2) = y ∧
    (vecMulVec (fun _ : Fin 3 => (1 / 2 : ℝ)) fun _ => 1 / 2).trace = 3 / 4 := by
  constructor
  · rw [observe_apply]
    ext i
    fin_cases i <;> norm_num [y, vecMulVec_apply]
  · norm_num [Matrix.trace, vecMulVec_apply]

/-! ## The counterexample -/

/-- The flows come near `E`. -/
theorem reaches {X : ℝ → ℝ → Mat 3}
    (hX : ∀ α : ℝ, 0 < α → IsFlow A y (α • (1 : Mat 3)) (X α)) {N : Set (Mat 3)} (hN : N ∈ 𝓝 E) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), ∃ t, 0 ≤ t ∧ X α t ∈ N := by
  refine first_phase_reaches topEig PosDef.one hX isClosed_block (fun α hα t ht => ?_)
    fun x hx hB => ((traj_tendsto hx hB).eventually (eventually_mem_nhds_iff.2 hN)).exists
  exact flow_block (by simp [Block]) (hX α hα) ht

/-- For small `α` the flow from `α • 1` converges to a feasible matrix near `E`. -/
theorem flows_converge {X : ℝ → ℝ → Mat 3}
    (hX : ∀ α : ℝ, 0 < α → IsFlow A y (α • (1 : Mat 3)) (X α)) {N : Set (Mat 3)} (hN : N ∈ 𝓝 E) :
    ∀ᶠ α in 𝓝[>] (0 : ℝ), ∃ L ∈ N, Tendsto (X α) atTop (𝓝 L) ∧ observe A L = y := by
  obtain ⟨N', hN', hatt⟩ := E_attracts N hN
  filter_upwards [reaches hX hN', self_mem_nhdsWithin] with α ⟨t, ht, htN⟩ hα
  have hα' : 0 < α := hα
  have hpd : (α • (1 : Mat 3)).PosSemidef := (PosDef.one.smul hα').posSemidef
  obtain ⟨L, hL, hT, hy⟩ := hatt _ htN ((hX α hα').posSemidef A_isSymm hpd ht)
    (flow_block (by simp [Block]) (hX α hα') ht) _ ((hX α hα').shift ht)
  refine ⟨L, hL, ?_, hy⟩
  have h1 : Tendsto (fun s => X α (t + (s - t))) atTop (𝓝 L) :=
    hT.comp (tendsto_atTop_add_const_right _ (-t) tendsto_id)
  simpa using h1

/-- **The conjecture fails in dimension three.** -/
theorem not_conjecture : ¬ NuclearConjecture 3 := by
  intro hconj
  have hpd : ∀ α : ℝ, 0 < α → (α • (1 : Mat 3)).PosSemidef := fun α hα =>
    (PosDef.one.smul hα).posSemidef
  have hex : ∀ α : ℝ, ∃ X, 0 < α → IsFlow A y (α • (1 : Mat 3)) X := fun α => by
    by_cases hα : 0 < α
    · obtain ⟨X, hX⟩ := flow_exists A_isSymm y (hpd α hα)
      exact ⟨X, fun _ => hX⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose X hX using hex
  have hlim : ∀ N ∈ 𝓝 E, ∀ᶠ α in 𝓝[>] (0 : ℝ), ∃ L ∈ N, Tendsto (X α) atTop (𝓝 L) :=
    fun N hN => (flows_converge hX hN).mono fun α ⟨L, hL, hT, _⟩ => ⟨L, hL, hT⟩
  have hex2 : ∀ α : ℝ, ∃ L, (∃ L, Tendsto (X α) atTop (𝓝 L)) → Tendsto (X α) atTop (𝓝 L) :=
    fun α => by
      by_cases h : ∃ L, Tendsto (X α) atTop (𝓝 L)
      · obtain ⟨L, hL⟩ := h
        exact ⟨L, fun _ => hL⟩
      · exact ⟨0, fun h1 => absurd h1 h⟩
  choose Xinf hXinf using hex2
  refine not_least (hconj 3 A y A_isSymm 1 PosDef.one X Xinf E hX ?_ ?_ observe_E).2
  · filter_upwards [hlim univ univ_mem] with α ⟨L, _, hL⟩
    exact hXinf α ⟨L, hL⟩
  · refine tendsto_def.2 fun N hN => ?_
    filter_upwards [hlim N hN] with α ⟨L, hL, hT⟩
    rw [mem_preimage, tendsto_nhds_unique (hXinf α ⟨L, hT⟩) hT]
    exact hL

end NuclearBiasDimension.Example3
