import Mathlib

set_option autoImplicit false

/-!
# The planar system, part one

`p' = p s + ε q t`, `q' = q t + ε p s`, where `(s, t) = G (P - p², Q - q²)` and `G` is positive
definite. The key lemma: a trajectory that comes from the origin inside the open quadrant has
`p' ≥ 0` whenever `p² ≤ P`, `t < 0` and `p < ε q`.
-/

namespace NuclearBiasDimension

open Filter Topology Set

/-! ## Two facts on functions of one variable -/

/-- The last zero before a point where a continuous function is positive. -/
theorem last_zero {u : ℝ → ℝ} (hu : Continuous u) {a b : ℝ} (hab : a ≤ b) (ha : u a ≤ 0)
    (hb : 0 < u b) : ∃ c, a ≤ c ∧ c < b ∧ u c = 0 ∧ ∀ x, c < x → x ≤ b → 0 < u x := by
  have hK : IsCompact (Icc a b ∩ {x | u x ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le hu continuous_const)
  obtain ⟨c, ⟨⟨h1, h2⟩, h3⟩, hc⟩ := hK.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hcb : c < b := lt_of_le_of_ne h2 fun h => by
    rw [h] at h3
    exact absurd hb (not_lt.2 h3)
  have hpos : ∀ x, c < x → x ≤ b → 0 < u x := fun x hx hxb => by
    by_contra hcon
    exact absurd (hc ⟨⟨h1.trans hx.le, hxb⟩, not_lt.1 hcon⟩) (not_le.2 hx)
  refine ⟨c, h1, hcb, le_antisymm h3 ?_, hpos⟩
  have h4 : Tendsto u (𝓝[>] c) (𝓝 (u c)) := (hu.tendsto c).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto h4 ?_
  filter_upwards [Ioc_mem_nhdsGT hcb] with x hx
  exact (hpos x hx.1 hx.2).le

/-- A function that vanishes at `c` and is nonnegative to the right has a nonnegative derivative. -/
theorem deriv_nonneg_right {h : ℝ → ℝ} {h' b c : ℝ} (hd : HasDerivAt h h' c) (h0 : h c = 0)
    (hcb : c < b) (hpos : ∀ x, c < x → x ≤ b → 0 ≤ h x) : 0 ≤ h' := by
  have h1 : Tendsto (slope h c) (𝓝[>] c) (𝓝 h') :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  refine ge_of_tendsto h1 ?_
  filter_upwards [Ioc_mem_nhdsGT hcb] with x hx
  rw [slope_def_field, h0, sub_zero]
  exact div_nonneg (hpos x hx.1 hx.2) (sub_nonneg.2 hx.1.le)

/-! ## The system -/

/-- A solution of the planar system on the whole line that comes from the origin. -/
structure PlanarFlow (ε P Q g11 g12 g22 : ℝ) (p q s t : ℝ → ℝ) : Prop where
  eps_pos : 0 < ε
  eps_lt : ε < 1
  P_pos : 0 < P
  Q_pos : 0 < Q
  g11_pos : 0 < g11
  g22_pos : 0 < g22
  det_pos : 0 < g11 * g22 - g12 ^ 2
  s_eq : ∀ x, s x = g11 * (P - p x ^ 2) + g12 * (Q - q x ^ 2)
  t_eq : ∀ x, t x = g12 * (P - p x ^ 2) + g22 * (Q - q x ^ 2)
  dp : ∀ x, HasDerivAt p (p x * s x + ε * q x * t x) x
  dq : ∀ x, HasDerivAt q (q x * t x + ε * p x * s x) x
  lp : Tendsto p atBot (𝓝 0)
  lq : Tendsto q atBot (𝓝 0)

namespace PlanarFlow

variable {ε P Q g11 g12 g22 : ℝ} {p q s t : ℝ → ℝ}

/-- The symmetry that exchanges the two coordinates. -/
theorem swap (h : PlanarFlow ε P Q g11 g12 g22 p q s t) :
    PlanarFlow ε Q P g22 g12 g11 q p t s where
  eps_pos := h.eps_pos
  eps_lt := h.eps_lt
  P_pos := h.Q_pos
  Q_pos := h.P_pos
  g11_pos := h.g22_pos
  g22_pos := h.g11_pos
  det_pos := by have := h.det_pos; linarith
  s_eq x := by rw [h.t_eq]; ring
  t_eq x := by rw [h.s_eq]; ring
  dp := h.dq
  dq := h.dp
  lp := h.lq
  lq := h.lp

section

variable (h : PlanarFlow ε P Q g11 g12 g22 p q s t)

include h

theorem cp : Continuous p := continuous_iff_continuousAt.2 fun x => (h.dp x).continuousAt

theorem cq : Continuous q := continuous_iff_continuousAt.2 fun x => (h.dq x).continuousAt

theorem cs : Continuous s := by
  have h1 := h.cp
  have h2 := h.cq
  rw [funext h.s_eq]; fun_prop

theorem ct : Continuous t := by
  have h1 := h.cp
  have h2 := h.cq
  rw [funext h.t_eq]; fun_prop

theorem ds (x : ℝ) : HasDerivAt s (g11 * (-(2 * p x * (p x * s x + ε * q x * t x))) +
    g12 * (-(2 * q x * (q x * t x + ε * p x * s x)))) x := by
  rw [funext h.s_eq]
  have h1 := (((h.dp x).pow 2).const_sub P).const_mul g11
  have h2 := (((h.dq x).pow 2).const_sub Q).const_mul g12
  refine (h1.add h2).congr_deriv ?_
  simp only [h.s_eq]
  push_cast
  ring

theorem dt (x : ℝ) : HasDerivAt t (g12 * (-(2 * p x * (p x * s x + ε * q x * t x))) +
    g22 * (-(2 * q x * (q x * t x + ε * p x * s x)))) x :=
  (h.swap.ds x).congr_deriv (by ring)

end

/-- The loss. -/
noncomputable def loss (P Q g11 g12 g22 : ℝ) (p q : ℝ → ℝ) (x : ℝ) : ℝ :=
  (g11 * (P - p x ^ 2) ^ 2 + 2 * g12 * (P - p x ^ 2) * (Q - q x ^ 2) +
    g22 * (Q - q x ^ 2) ^ 2) / 2

section

variable (h : PlanarFlow ε P Q g11 g12 g22 p q s t)

include h

/-- The linear relations between residuals and forces. -/
theorem rel1 (x : ℝ) : g22 * s x = (g11 * g22 - g12 ^ 2) * (P - p x ^ 2) + g12 * t x := by
  rw [h.s_eq, h.t_eq]; ring

theorem rel2 (x : ℝ) : g11 * t x = (g11 * g22 - g12 ^ 2) * (Q - q x ^ 2) + g12 * s x := by
  rw [h.s_eq, h.t_eq]; ring

theorem loss_eq (x : ℝ) : loss P Q g11 g12 g22 p q x =
    ((P - p x ^ 2) * s x + (Q - q x ^ 2) * t x) / 2 := by
  rw [loss, h.s_eq, h.t_eq]; ring

/-- The loss against the forces. -/
theorem loss_eq' (x : ℝ) : 2 * (g11 * g22 - g12 ^ 2) * loss P Q g11 g12 g22 p q x =
    g22 * s x ^ 2 - 2 * g12 * s x * t x + g11 * t x ^ 2 := by
  rw [loss, h.s_eq, h.t_eq]; ring

theorem loss_nonneg (x : ℝ) : 0 ≤ loss P Q g11 g12 g22 p q x := by
  have h1 : 2 * g11 * loss P Q g11 g12 g22 p q x =
      (g11 * (P - p x ^ 2) + g12 * (Q - q x ^ 2)) ^ 2 +
        (g11 * g22 - g12 ^ 2) * (Q - q x ^ 2) ^ 2 := by rw [loss]; ring
  have h2 := h.g11_pos
  have h3 := h.det_pos
  have h4 : 0 ≤ 2 * g11 * loss P Q g11 g12 g22 p q x := by rw [h1]; positivity
  exact nonneg_of_mul_nonneg_right h4 (by positivity)

theorem dloss (x : ℝ) : HasDerivAt (loss P Q g11 g12 g22 p q)
    (-(2 * ((p x * s x) ^ 2 + 2 * ε * (p x * s x) * (q x * t x) + (q x * t x) ^ 2))) x := by
  have hr1 := ((h.dp x).pow 2).const_sub P
  have hr2 := ((h.dq x).pow 2).const_sub Q
  have h1 := ((((hr1.pow 2).const_mul g11).add ((hr1.const_mul (2 * g12)).mul hr2)).add
    ((hr2.pow 2).const_mul g22)).div_const 2
  refine h1.congr_deriv ?_
  simp only [h.s_eq, h.t_eq, Pi.pow_apply]
  push_cast
  ring

theorem dloss_le (x : ℝ) :
    -(2 * ((p x * s x) ^ 2 + 2 * ε * (p x * s x) * (q x * t x) + (q x * t x) ^ 2)) ≤
      -(2 * (1 - ε) * ((p x * s x) ^ 2 + (q x * t x) ^ 2)) := by
  have := h.eps_pos
  nlinarith [mul_nonneg this.le (sq_nonneg (p x * s x + q x * t x))]

theorem loss_antitone : Antitone (loss P Q g11 g12 g22 p q) := by
  refine antitone_of_hasDerivAt_nonpos h.dloss fun x => (h.dloss_le x).trans ?_
  have := h.eps_lt
  have h1 : 0 ≤ 2 * (1 - ε) * ((p x * s x) ^ 2 + (q x * t x) ^ 2) := by
    have : 0 ≤ 1 - ε := by linarith
    positivity
  simp only [Pi.zero_apply]
  linarith

/-- The loss vanishes only together with both residuals. -/
theorem loss_pos {x : ℝ} (hx : P - p x ^ 2 ≠ 0 ∨ Q - q x ^ 2 ≠ 0) :
    0 < loss P Q g11 g12 g22 p q x := by
  have h1 : (g11 + g22) * (2 * loss P Q g11 g12 g22 p q x) =
      (g11 * g22 - g12 ^ 2) * ((P - p x ^ 2) ^ 2 + (Q - q x ^ 2) ^ 2) + s x ^ 2 + t x ^ 2 := by
    rw [loss, h.s_eq, h.t_eq]; ring
  have h2 := h.g11_pos
  have h3 := h.g22_pos
  have h4 := h.det_pos
  have h5 : 0 < (P - p x ^ 2) ^ 2 + (Q - q x ^ 2) ^ 2 := by
    rcases hx with hx | hx <;> positivity
  have h6 : 0 < (g11 + g22) * (2 * loss P Q g11 g12 g22 p q x) := by rw [h1]; positivity
  have h7 := (mul_pos_iff_of_pos_left (by positivity)).1 h6
  linarith

theorem loss_pos_of_t {x : ℝ} (hx : t x ≠ 0) : 0 < loss P Q g11 g12 g22 p q x := by
  refine h.loss_pos ?_
  by_contra hcon
  push Not at hcon
  exact hx (by rw [h.t_eq, hcon.1, hcon.2]; ring)

/-- No critical point of the forces where the loss is positive. -/
theorem not_both_zero {x : ℝ} (hx : 0 < loss P Q g11 g12 g22 p q x) (hs : s x = 0)
    (ht : t x = 0) : False := by
  rw [h.loss_eq, hs, ht] at hx
  simp at hx

end

end PlanarFlow

end NuclearBiasDimension
