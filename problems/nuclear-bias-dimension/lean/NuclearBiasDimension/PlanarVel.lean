import NuclearBiasDimension.PlanarFlow

set_option autoImplicit false

/-!
# The planar system, part two: the sign of `p'`
-/

namespace NuclearBiasDimension.PlanarFlow

open Filter Topology Set

variable {ε P Q g11 g12 g22 : ℝ} {p q s t : ℝ → ℝ}

/-- The velocity of `p`. -/
def vel (ε : ℝ) (p q s t : ℝ → ℝ) (x : ℝ) : ℝ := p x * s x + ε * q x * t x

section

variable (h : PlanarFlow ε P Q g11 g12 g22 p q s t)

include h

theorem cvel : Continuous (vel ε p q s t) := by
  have h1 := h.cp
  have h2 := h.cq
  have h3 := h.cs
  have h4 := h.ct
  unfold vel; fun_prop

theorem dvel (x : ℝ) : HasDerivAt (vel ε p q s t)
    (vel ε p q s t x * s x + p x * (g11 * (-(2 * p x * vel ε p q s t x)) +
        g12 * (-(2 * q x * (q x * t x + ε * p x * s x)))) +
      ε * ((q x * t x + ε * p x * s x) * t x + q x * (g12 * (-(2 * p x * vel ε p q s t x)) +
        g22 * (-(2 * q x * (q x * t x + ε * p x * s x)))))) x := by
  have h1 := ((h.dp x).mul (h.ds x)).add (((h.dq x).const_mul ε).mul (h.dt x))
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  · simp only [vel]; ring
  · simp [vel]

/-- Where the velocity of `p` vanishes and `t < 0`, its derivative is positive. -/
theorem dvel_pos {x : ℝ} (hp : 0 < p x) (hq : 0 < q x) (hv : vel ε p q s t x = 0) (ht : t x < 0)
    (hr : 0 ≤ P - p x ^ 2 ∨ 0 ≤ g12) {v' : ℝ} (hv' : HasDerivAt (vel ε p q s t) v' x) : 0 < v' := by
  have e0 := h.eps_pos
  have h1 := h.eps_lt
  have h2 := h.g22_pos
  have hd := h.det_pos
  have e := hv'.unique (h.dvel x)
  rw [hv] at e
  have hps : p x * s x = -(ε * q x * t x) := by unfold vel at hv; linarith
  have hq' : q x * t x + ε * p x * s x = (1 - ε ^ 2) * (q x * t x) := by
    have : ε * p x * s x = ε * (p x * s x) := by ring
    rw [this, hps]; ring
  have hg : 0 ≤ g12 * p x + ε * g22 * q x := by
    rcases hr with hr | hr
    · have e1 := h.rel1 x
      have e2 : -t x * (g12 * p x + ε * g22 * q x) =
          p x * ((g11 * g22 - g12 ^ 2) * (P - p x ^ 2)) := by
        have : g22 * (p x * s x) = p x * (g22 * s x) := by ring
        rw [hps, e1] at this
        linarith
      have e3 : 0 ≤ -t x * (g12 * p x + ε * g22 * q x) := by rw [e2]; positivity
      exact nonneg_of_mul_nonneg_right e3 (by linarith)
    · positivity
  have hb : -2 * q x * (g12 * p x + ε * g22 * q x) + ε * t x < 0 := by
    have : 0 ≤ 2 * q x * (g12 * p x + ε * g22 * q x) := by positivity
    have : ε * t x < 0 := mul_neg_of_pos_of_neg e0 ht
    linarith
  have e4 : v' = (1 - ε ^ 2) * (q x * t x) *
      (-2 * q x * (g12 * p x + ε * g22 * q x) + ε * t x) := by
    rw [e, hq']; ring
  rw [e4]
  have h5 : (1 - ε ^ 2) * (q x * t x) < 0 := by
    have : 0 < 1 - ε ^ 2 := by nlinarith
    have : q x * t x < 0 := mul_neg_of_pos_of_neg hq ht
    nlinarith
  exact mul_pos_of_neg_of_neg h5 hb

/-- `t` does not vanish where `p² ≤ P`, the loss is positive and the velocity is negative. -/
theorem t_ne_zero {x : ℝ} (hp : 0 < p x) (hr : 0 ≤ P - p x ^ 2) (hv : vel ε p q s t x < 0) :
    t x ≠ 0 := by
  intro ht
  have e1 := h.rel1 x
  rw [ht, mul_zero, add_zero] at e1
  have h1 : 0 ≤ g22 * s x := by rw [e1]; exact mul_nonneg h.det_pos.le hr
  have h2 : 0 ≤ s x := nonneg_of_mul_nonneg_right h1 h.g22_pos
  unfold vel at hv
  rw [ht, mul_zero, add_zero] at hv
  have := mul_nonneg hp.le h2
  linarith

/-- The situation that is excluded: the time `x₂` where `p² = P`, reached with `p' < 0`, `t < 0`,
after a time `x₀` with `p' = 0`. -/
theorem exists_crossing {x₁ : ℝ} (hpos : ∀ x ≤ x₁, 0 < p x ∧ 0 < q x)
    (hr : 0 ≤ P - p x₁ ^ 2) (ht : t x₁ < 0) (hv : vel ε p q s t x₁ < 0) :
    ∃ x₀ x₂, x₀ < x₂ ∧ x₂ ≤ x₁ ∧ vel ε p q s t x₀ = 0 ∧
      (∀ x, x₀ < x → x ≤ x₁ → vel ε p q s t x < 0) ∧
      (∀ x, x₀ ≤ x → x < x₂ → P - p x ^ 2 < 0) ∧ P - p x₂ ^ 2 = 0 ∧
      ∀ x, x₂ ≤ x → x ≤ x₁ → 0 ≤ P - p x ^ 2 ∧ t x < 0 := by
  have hcv := h.cvel
  -- the last zero of the velocity
  have hex : ∃ a ≤ x₁, 0 ≤ vel ε p q s t a := by
    by_contra hcon
    push Not at hcon
    have hanti : AntitoneOn p (Iic x₁) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic x₁) h.cp.continuousOn
        (fun x _ => (h.dp x).hasDerivWithinAt) fun x hx => ?_
      exact (hcon x (mem_Iic.1 (interior_subset hx))).le
    have h1 : ∀ᶠ x in atBot, p x₁ ≤ p x := by
      filter_upwards [eventually_le_atBot x₁] with x hx
      exact hanti hx (mem_Iic.2 le_rfl) hx
    have := ge_of_tendsto h.lp h1
    linarith [(hpos x₁ le_rfl).1]
  obtain ⟨a, ha, hva⟩ := hex
  obtain ⟨x₀, -, h01, hv0, hvneg⟩ := last_zero (u := fun x => -vel ε p q s t x) hcv.neg ha
    (by linarith) (by linarith)
  replace hv0 : vel ε p q s t x₀ = 0 := by linarith
  replace hvneg : ∀ x, x₀ < x → x ≤ x₁ → vel ε p q s t x < 0 := fun x hx hx1 => by
    have := hvneg x hx hx1
    linarith
  have hloss1 := h.loss_pos_of_t ht.ne
  have hloss : ∀ x ≤ x₁, 0 < loss P Q g11 g12 g22 p q x := fun x hx =>
    hloss1.trans_le (h.loss_antitone hx)
  have hanti : StrictAntiOn p (Icc x₀ x₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) h.cp.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(h.dp x).deriv]
    exact hvneg x hx.1 hx.2.le
  have hmono : ∀ x y, x₀ ≤ x → x ≤ y → y ≤ x₁ → P - p x ^ 2 ≤ P - p y ^ 2 := by
    intro x y hx hxy hy
    have h1 : p y ≤ p x := hanti.antitoneOn ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
    have h2 := (hpos y hy).1
    nlinarith
  -- `t` stays negative while `p² ≤ P`
  have htneg : ∀ z, x₀ < z → z ≤ x₁ → 0 ≤ P - p z ^ 2 → t z < 0 := by
    intro z hz hz1 hrz
    by_contra hcon
    push Not at hcon
    have hivt := intermediate_value_Icc' (f := t) hz1 h.ct.continuousOn
    obtain ⟨y, hy, hy0⟩ := hivt ⟨ht.le, hcon⟩
    have hy0' : x₀ < y := hz.trans_le hy.1
    exact h.t_ne_zero (hpos y hy.2).1 (hrz.trans (hmono z y hz.le hy.1 hy.2))
      (hvneg y hy0' hy.2) hy0
  have hr0 : P - p x₀ ^ 2 < 0 := by
    by_contra hcon
    push Not at hcon
    have ht0 : t x₀ < 0 := by
      have hle : t x₀ ≤ 0 := by
        have h1 : Tendsto t (𝓝[>] x₀) (𝓝 (t x₀)) := (h.ct.tendsto x₀).mono_left nhdsWithin_le_nhds
        refine le_of_tendsto h1 ?_
        filter_upwards [Ioc_mem_nhdsGT h01] with z hz
        exact (htneg z hz.1 hz.2 (hcon.trans (hmono x₀ z le_rfl hz.1.le hz.2))).le
      refine lt_of_le_of_ne hle fun h0 => ?_
      have hs0 : s x₀ = 0 := by
        have h1 := hv0
        unfold vel at h1
        rw [h0, mul_zero, add_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_left (hpos x₀ h01.le).1.ne'
      exact h.not_both_zero (hloss x₀ h01.le) hs0 h0
    have h1 := h.dvel_pos (hpos x₀ h01.le).1 (hpos x₀ h01.le).2 hv0 ht0 (Or.inl hcon) (h.dvel x₀)
    have h2 := deriv_nonneg_right (h.dvel x₀).neg (by rw [Pi.neg_apply, hv0, neg_zero]) h01
      fun x hx hx1 => by
        have := hvneg x hx hx1
        simp only [Pi.neg_apply]
        linarith
    linarith
  have hcr : Continuous fun x => P - p x ^ 2 := by have := h.cp; fun_prop
  obtain ⟨x₂, hx2, hx20⟩ := intermediate_value_Icc h01.le hcr.continuousOn ⟨hr0.le, hr⟩
  have h02 : x₀ < x₂ := lt_of_le_of_ne hx2.1 fun h0 => by
    rw [← h0] at hx20
    simp only at hx20
    linarith
  refine ⟨x₀, x₂, h02, hx2.2, hv0, hvneg, fun x hx hx' => ?_, hx20, fun x hx hx' => ?_⟩
  · have h1 : p x₂ < p x := hanti ⟨hx, hx'.le.trans hx2.2⟩ hx2 hx'
    have h2 := (hpos x₂ hx2.2).1
    simp only at hx20
    nlinarith
  · have h1 : 0 ≤ P - p x ^ 2 := by
      have := hmono x₂ x hx2.1 hx hx'
      simp only at hx20
      linarith
    exact ⟨h1, htneg x (h02.trans_le hx) hx' h1⟩

/-- The key lemma for `g12 ≥ 0`. -/
theorem vel_nonneg_of_nonneg (hg : 0 ≤ g12) {x₁ : ℝ} (hpos : ∀ x ≤ x₁, 0 < p x ∧ 0 < q x)
    (hr : 0 ≤ P - p x₁ ^ 2) (ht : t x₁ < 0) : 0 ≤ vel ε p q s t x₁ := by
  by_contra hv
  push Not at hv
  obtain ⟨x₀, x₂, h02, h21, hv0, hvneg, hrneg, hr2, hafter⟩ := h.exists_crossing hpos hr ht hv
  have h01 : x₀ < x₁ := h02.trans_le h21
  have e0 := h.eps_pos
  have g11p := h.g11_pos
  have g22p := h.g22_pos
  have hdet := h.det_pos
  have hloss1 := h.loss_pos_of_t ht.ne
  have hloss : ∀ x ≤ x₁, 0 < loss P Q g11 g12 g22 p q x := fun x hx =>
    hloss1.trans_le (h.loss_antitone hx)
  obtain ⟨p0, q0⟩ := hpos x₀ h01.le
  have ht0 : 0 < t x₀ := by
    rcases lt_trichotomy (t x₀) 0 with h0 | h0 | h0
    · have h1 := h.dvel_pos p0 q0 hv0 h0 (Or.inr hg) (h.dvel x₀)
      have h2 := deriv_nonneg_right (h.dvel x₀).neg (by rw [Pi.neg_apply, hv0, neg_zero]) h01
        fun x hx hx1 => by
          have := hvneg x hx hx1
          simp only [Pi.neg_apply]
          linarith
      linarith
    · have hs0 : s x₀ = 0 := by
        have h1 := hv0
        unfold vel at h1
        rw [h0, mul_zero, add_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_left p0.ne'
      exact (h.not_both_zero (hloss x₀ h01.le) hs0 h0).elim
    · exact h0
  have ht2 := (hafter x₂ le_rfl h21).2
  obtain ⟨y, hy0, hy2, hty, htneg⟩ := last_zero (u := fun x => -t x) h.ct.neg h02.le
    (by linarith) (by linarith)
  replace hty : t y = 0 := by linarith
  have hy0' : x₀ < y := lt_of_le_of_ne hy0 fun h0 => by rw [h0] at ht0; linarith
  have hry := hrneg y hy0 hy2
  have hr2y : 0 ≤ Q - q y ^ 2 := by
    have e1 := h.t_eq y
    rw [hty] at e1
    have : g22 * (Q - q y ^ 2) = g12 * -(P - p y ^ 2) := by linarith
    have h1 : 0 ≤ g22 * (Q - q y ^ 2) := by
      rw [this]; exact mul_nonneg hg (by linarith)
    exact nonneg_of_mul_nonneg_right h1 g22p
  have hr22 : Q - q x₂ ^ 2 < 0 := by
    have e1 := h.t_eq x₂
    rw [hr2, mul_zero, zero_add] at e1
    by_contra hcon
    push Not at hcon
    have := mul_nonneg g22p.le hcon
    linarith
  have hcq : Continuous fun x => -(Q - q x ^ 2) := by have := h.cq; fun_prop
  obtain ⟨z, hz1, hz2, hz0, hzpos⟩ := last_zero hcq hy2.le (by linarith) (by linarith)
  have hz0' : Q - q z ^ 2 = 0 := by linarith
  have hz01 : x₀ < z := hy0'.trans_le hz1
  obtain ⟨pz, qz⟩ := hpos z (hz2.le.trans h21)
  have hrz := hrneg z hz01.le hz2
  have hsz : s z < 0 := by
    rw [h.s_eq, hz0', mul_zero, add_zero]; exact mul_neg_of_pos_of_neg g11p hrz
  have htz : t z ≤ 0 := by
    rw [h.t_eq, hz0', mul_zero, add_zero]; exact mul_nonpos_of_nonneg_of_nonpos hg hrz.le
  have hd := deriv_nonneg_right (((h.dq z).pow 2).const_sub Q).neg
    (by simp only [Pi.neg_apply, Pi.pow_apply]; linarith) hz2
    (fun x hx hx2 => by
      have := hzpos x hx hx2
      simp only [Pi.neg_apply, Pi.pow_apply]
      linarith)
  push_cast at hd
  have h1 : q z * t z + ε * p z * s z < 0 := by
    have h3 : q z * t z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos qz.le htz
    have h4 : ε * p z * s z < 0 := mul_neg_of_pos_of_neg (by positivity) hsz
    linarith
  have h2 : q z * (q z * t z + ε * p z * s z) < 0 := mul_neg_of_pos_of_neg qz h1
  simp only [pow_one, neg_neg] at hd
  linarith

end

end NuclearBiasDimension.PlanarFlow
