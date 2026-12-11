import NuclearBiasDimension.PlanarVel

set_option autoImplicit false

/-!
# The planar system, part three: the sign of `p'` for `g12 < 0`
-/

namespace NuclearBiasDimension.PlanarFlow

open Filter Topology Set

variable {ε P Q g11 g12 g22 : ℝ} {p q s t : ℝ → ℝ}

section

variable (h : PlanarFlow ε P Q g11 g12 g22 p q s t)

include h

/-- Far in the past the residuals are positive. -/
theorem exists_past (x : ℝ) : ∃ a ≤ x, 0 < P - p a ^ 2 ∧ 0 < Q - q a ^ 2 := by
  have h1 : Tendsto (fun x => P - p x ^ 2) atBot (𝓝 (P - 0 ^ 2)) := (h.lp.pow 2).const_sub P
  have h2 : Tendsto (fun x => Q - q x ^ 2) atBot (𝓝 (Q - 0 ^ 2)) := (h.lq.pow 2).const_sub Q
  have e1 := h1.eventually_const_lt (by have := h.P_pos; simpa using this : (0 : ℝ) < P - 0 ^ 2)
  have e2 := h2.eventually_const_lt (by have := h.Q_pos; simpa using this : (0 : ℝ) < Q - 0 ^ 2)
  obtain ⟨a, ⟨ha1, ha2⟩, ha⟩ := ((e1.and e2).and (eventually_le_atBot x)).exists
  exact ⟨a, ha, ha1, ha2⟩

/-- The derivative of `s`, sorted by the forces. -/
theorem ds' (x : ℝ) : HasDerivAt s (s x * (-2 * g11 * p x ^ 2 - 2 * ε * g12 * p x * q x) -
    2 * (q x * t x) * (ε * g11 * p x + g12 * q x)) x :=
  (h.ds x).congr_deriv (by ring)

theorem dW (x : ℝ) : HasDerivAt (fun x => ε * g11 * p x + g12 * q x)
    (ε * g11 * (p x * s x + ε * q x * t x) + g12 * (q x * t x + ε * p x * s x)) x :=
  ((h.dp x).const_mul (ε * g11)).add ((h.dq x).const_mul g12)

/-- On the line `ε g11 p + g12 q = 0` the derivative of `ε g11 p + g12 q` is negative. -/
theorem dW_neg (hg : g12 < 0) {x : ℝ} (hp : 0 < p x) (hq : 0 < q x) (hphi : p x < ε * q x)
    (hW : ε * g11 * p x + g12 * q x = 0) (hr2 : Q - q x ^ 2 ≤ 0) (hs : s x ≤ 0)
    (hloss : 0 < loss P Q g11 g12 g22 p q x) :
    ε * g11 * (p x * s x + ε * q x * t x) + g12 * (q x * t x + ε * p x * s x) < 0 := by
  have e0 := h.eps_pos
  have e1 := h.eps_lt
  have g11p := h.g11_pos
  have hdet := h.det_pos
  have hW' : ε * g11 * p x = -g12 * q x := by linarith
  -- the quantity `E = p q' - q p'`
  set E := p x * s x * (ε * p x - q x) + t x * q x * (p x - ε * q x) with hE
  have hpq : 0 < q x - ε * p x := by nlinarith
  have e2 : p x * (ε * g11 * (p x * s x + ε * q x * t x) + g12 * (q x * t x + ε * p x * s x)) =
      g12 * E := by
    rw [hE]
    linear_combination (p x * s x + ε * q x * t x) * hW'
  have hEpos : 0 < E := by
    rcases le_or_gt (t x) 0 with ht | ht
    · have h1 : 0 ≤ p x * -s x * (q x - ε * p x) :=
        mul_nonneg (mul_nonneg hp.le (by linarith)) hpq.le
      have h2 : 0 ≤ -t x * q x * (ε * q x - p x) :=
        mul_nonneg (mul_nonneg (by linarith) hq.le) (by linarith)
      have h3 : E = p x * -s x * (q x - ε * p x) + -t x * q x * (ε * q x - p x) := by
        rw [hE]; ring
      rcases hs.eq_or_lt with hs0 | hs0
      · rcases ht.eq_or_lt with ht0 | ht0
        · exact (h.not_both_zero hloss hs0 ht0).elim
        · have : 0 < -t x * q x * (ε * q x - p x) :=
            mul_pos (mul_pos (by linarith) hq) (by linarith)
          linarith
      · have : 0 < p x * -s x * (q x - ε * p x) := mul_pos (mul_pos hp (by linarith)) hpq
        linarith
    · have h1 : g11 * t x ≤ g12 * s x := by
        have := h.rel2 x
        have := mul_nonneg hdet.le (by linarith : 0 ≤ -(Q - q x ^ 2))
        linarith
      have hs0 : s x < 0 := by
        rcases hs.eq_or_lt with hs0 | hs0
        · rw [hs0, mul_zero] at h1
          have := mul_pos g11p ht
          linarith
        · exact hs0
      have h2 : g11 * t x * (q x * (ε * q x - p x)) ≤ g12 * s x * (q x * (ε * q x - p x)) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hq.le (by linarith))
      have h3 : g12 * s x * (q x * (ε * q x - p x)) =
          -s x * (ε * g11 * p x) * (ε * q x - p x) := by rw [hW']; ring
      have h4 : g11 * E ≥ -s x * g11 * p x * q x * (1 - ε ^ 2) := by
        have : g11 * E = -s x * g11 * p x * (q x - ε * p x) -
            g11 * t x * (q x * (ε * q x - p x)) := by rw [hE]; ring
        rw [this]
        rw [h3] at h2
        linarith
      have h5 : 0 < -s x * g11 * p x * q x * (1 - ε ^ 2) := by
        have : 0 < 1 - ε ^ 2 := by nlinarith
        have : 0 < -s x := by linarith
        positivity
      exact (mul_pos_iff_of_pos_left g11p).1 (lt_of_lt_of_le h5 h4)
  have h6 : g12 * E < 0 := mul_neg_of_neg_of_pos hg hEpos
  rw [← e2] at h6
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hp.le hcon
  linarith

/-- The region `r₁, r₂, s < 0 < ε g11 p + g12 q` is never reached from the origin. -/
theorem not_region (hg : g12 < 0) {b : ℝ} (hpos : ∀ x ≤ b, 0 < p x ∧ 0 < q x)
    (hk : -g12 < ε ^ 2 * g11) (hloss : ∀ x ≤ b, 0 < loss P Q g11 g12 g22 p q x)
    (h1 : P - p b ^ 2 < 0) (h2 : Q - q b ^ 2 < 0) (h3 : s b < 0)
    (h4 : 0 < ε * g11 * p b + g12 * q b) : False := by
  have e0 := h.eps_pos
  have e1 := h.eps_lt
  have g11p := h.g11_pos
  have hdet := h.det_pos
  have cp := h.cp
  have cq := h.cq
  have cs := h.cs
  obtain ⟨a, hab, ha1, -⟩ := h.exists_past b
  set u : ℝ → ℝ := fun x =>
    min (min (-(P - p x ^ 2)) (-(Q - q x ^ 2))) (min (-s x) (ε * g11 * p x + g12 * q x)) with hu
  have hcu : Continuous u := by fun_prop
  obtain ⟨c, -, hcb, hc0, hcpos⟩ := last_zero hcu hab
    ((min_le_left _ _).trans ((min_le_left _ _).trans (by linarith)))
    (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) h4))
  have hpart : ∀ x, 0 ≤ u x → P - p x ^ 2 ≤ 0 ∧ Q - q x ^ 2 ≤ 0 ∧ s x ≤ 0 ∧
      0 ≤ ε * g11 * p x + g12 * q x := fun x hx => by
    simp only [hu, le_min_iff] at hx
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2], by linarith [hx.2.1], hx.2.2⟩
  obtain ⟨b1, b2, b3, b4⟩ := hpart c hc0.ge
  have hafter := fun x hx hxb => hpart x (hcpos x hx hxb).le
  obtain ⟨pc, qc⟩ := hpos c hcb.le
  have hlc := hloss c hcb.le
  -- the last condition is strict
  have hW : 0 < ε * g11 * p c + g12 * q c := by
    refine lt_of_le_of_ne b4 fun h0 => ?_
    have hphi : p c < ε * q c := by
      have e2 : ε * g11 * p c = -g12 * q c := by linarith
      have e3 : -g12 * q c < ε ^ 2 * g11 * q c := mul_lt_mul_of_pos_right hk qc
      have e4 : ε * g11 * p c < ε * g11 * (ε * q c) := by rw [e2]; linarith
      exact lt_of_mul_lt_mul_left e4 (by positivity)
    have h5 := h.dW_neg hg pc qc hphi h0.symm b2 b3 hlc
    have h6 := deriv_nonneg_right (h.dW c) h0.symm hcb fun x hx hxb => (hafter x hx hxb).2.2.2
    linarith
  have hr1 : P - p c ^ 2 < 0 := by
    refine lt_of_le_of_ne b1 fun h0 => ?_
    have e2 := h.s_eq c
    rw [h0, mul_zero, zero_add] at e2
    have h5 : 0 ≤ g12 * (Q - q c ^ 2) := mul_nonneg_of_nonpos_of_nonpos hg.le b2
    have h6 : g12 * (Q - q c ^ 2) = 0 := by linarith
    have h7 := (mul_eq_zero.1 h6).resolve_left hg.ne
    refine h.not_both_zero hlc (by linarith) ?_
    rw [h.t_eq, h0, h7]; ring
  have hr2 : Q - q c ^ 2 < 0 := by
    refine lt_of_le_of_ne b2 fun h0 => ?_
    have h5 := deriv_nonneg_right (((h.dq c).pow 2).const_sub Q).neg
      (by simp only [Pi.neg_apply, Pi.pow_apply]; linarith) hcb
      (fun x hx hxb => by
        have := (hafter x hx hxb).2.1
        simp only [Pi.neg_apply, Pi.pow_apply]
        linarith)
    push_cast at h5
    simp only [pow_one, neg_neg] at h5
    have e2 : q c * t c + ε * p c * s c = (P - p c ^ 2) * (ε * g11 * p c + g12 * q c) := by
      rw [h.t_eq, h.s_eq, h0]; ring
    rw [e2] at h5
    have h6 := mul_neg_of_neg_of_pos hr1 hW
    have h7 := mul_neg_of_pos_of_neg qc h6
    linarith
  have hs : s c < 0 := by
    refine lt_of_le_of_ne b3 fun h0 => ?_
    have e2 := h.rel2 c
    rw [h0, mul_zero, add_zero] at e2
    have h5 : (g11 * g22 - g12 ^ 2) * (Q - q c ^ 2) < 0 := mul_neg_of_pos_of_neg hdet hr2
    have ht : t c < 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_nonneg g11p.le hcon
      linarith
    have h6 := deriv_nonneg_right (h.ds' c).neg (by rw [Pi.neg_apply, h0, neg_zero]) hcb
      fun x hx hxb => by
        have := (hafter x hx hxb).2.2.1
        simp only [Pi.neg_apply]
        linarith
    rw [h0, zero_mul, zero_sub, neg_neg] at h6
    have h7 : q c * t c < 0 := mul_neg_of_pos_of_neg qc ht
    nlinarith
  have hupos : 0 < u c := lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) hW)
  linarith

/-- Going backward from the crossing one meets a point with `s = 0`. -/
theorem exists_switch (hg : g12 < 0) {x₁ : ℝ} (hpos : ∀ x ≤ x₁, 0 < p x ∧ 0 < q x)
    (hr : 0 ≤ P - p x₁ ^ 2) (ht : t x₁ < 0) (hphi : p x₁ < ε * q x₁)
    (hv : vel ε p q s t x₁ < 0) : ∃ c x₂, c < x₂ ∧ x₂ ≤ x₁ ∧ p c < ε * q c ∧ P - p c ^ 2 < 0 ∧
      Q - q c ^ 2 < 0 ∧ s c = 0 ∧ t c < 0 ∧
      ∀ x, c < x → x ≤ x₂ → 0 < s x ∧ t x < 0 := by
  obtain ⟨x₀, x₂, h02, h21, hv0, hvneg, hrneg, hr2, hafter⟩ := h.exists_crossing hpos hr ht hv
  have e0 := h.eps_pos
  have e1 := h.eps_lt
  have e2 : 0 < 1 - ε ^ 2 := by nlinarith
  have g11p := h.g11_pos
  have g22p := h.g22_pos
  have hdet := h.det_pos
  have cp := h.cp
  have cq := h.cq
  have cs := h.cs
  have ct := h.ct
  have hloss1 := h.loss_pos_of_t ht.ne
  have hloss : ∀ x ≤ x₁, 0 < loss P Q g11 g12 g22 p q x := fun x hx =>
    hloss1.trans_le (h.loss_antitone hx)
  -- `φ = ε q - p`
  have hdphi : ∀ x, HasDerivAt (fun x => ε * q x - p x) (-((1 - ε ^ 2) * (p x * s x))) x :=
    fun x => (((h.dq x).const_mul ε).sub (h.dp x)).congr_deriv (by ring)
  have hcphi : Continuous fun x => ε * q x - p x := by fun_prop
  have hphimono : ∀ a b, a ≤ b → b ≤ x₁ → (∀ x, a ≤ x → x ≤ b → 0 ≤ s x) →
      ε * q b - p b ≤ ε * q a - p a := by
    intro a b hab hb hs
    have hanti : AntitoneOn (fun x => ε * q x - p x) (Icc a b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hcphi.continuousOn
        (fun x _ => (hdphi x).hasDerivWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      have h1 := hs x hx.1.le hx.2.le
      have h2 := (hpos x (hx.2.le.trans hb)).1
      have : 0 ≤ (1 - ε ^ 2) * (p x * s x) := by positivity
      linarith
    exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hs21 : ∀ x, x₂ ≤ x → x ≤ x₁ → 0 < s x := by
    intro x hx hx1
    obtain ⟨h1, h2⟩ := hafter x hx hx1
    have e3 := h.rel1 x
    have h3 : 0 ≤ (g11 * g22 - g12 ^ 2) * (P - p x ^ 2) := mul_nonneg hdet.le h1
    have h4 : 0 < g12 * t x := mul_pos_of_neg_of_neg hg h2
    exact (mul_pos_iff_of_pos_left g22p).1 (by rw [e3]; linarith)
  have hphi2 : 0 < ε * q x₂ - p x₂ := by
    have := hphimono x₂ x₁ h21 le_rfl fun x hx hx1 => (hs21 x hx hx1).le
    linarith
  obtain ⟨p2, q2⟩ := hpos x₂ h21
  have ht2 := (hafter x₂ le_rfl h21).2
  have hs2 := hs21 x₂ le_rfl h21
  have hr22 : Q - q x₂ ^ 2 < 0 := by
    have e3 := h.t_eq x₂
    rw [hr2, mul_zero, zero_add] at e3
    by_contra hcon
    push Not at hcon
    have := mul_nonneg g22p.le hcon
    linarith
  have hv2 := hvneg x₂ h02 h21
  have hbr2 : 0 < g12 * p x₂ + ε * g22 * q x₂ := by
    have e3 : vel ε p q s t x₂ = (Q - q x₂ ^ 2) * (g12 * p x₂ + ε * g22 * q x₂) := by
      rw [vel, h.s_eq, h.t_eq, hr2]; ring
    rw [e3] at hv2
    by_contra hcon
    push Not at hcon
    have := mul_nonneg_of_nonpos_of_nonpos hr22.le hcon
    linarith
  -- backward from `x₂`
  set u : ℝ → ℝ := fun x => min (-(Q - q x ^ 2)) (min (s x) (-t x)) with hu
  have hcu : Continuous u := by fun_prop
  obtain ⟨a, ha2, -, haQ⟩ := h.exists_past x₂
  obtain ⟨c, -, hc2, hc0, hcpos⟩ := last_zero hcu ha2 ((min_le_left _ _).trans (by linarith))
    (lt_min (by linarith) (lt_min hs2 (by linarith)))
  have hpart : ∀ x, 0 ≤ u x → Q - q x ^ 2 ≤ 0 ∧ 0 ≤ s x ∧ t x ≤ 0 := fun x hx => by
    simp only [hu, le_min_iff] at hx
    exact ⟨by linarith [hx.1], hx.2.1, by linarith [hx.2.2]⟩
  have hpart' : ∀ x, c < x → x ≤ x₂ → Q - q x ^ 2 ≤ 0 ∧ 0 ≤ s x ∧ t x ≤ 0 := fun x hx hx2 =>
    hpart x (hcpos x hx hx2).le
  have hpartc := hpart c hc0.ge
  have hpart'' : ∀ x, c ≤ x → x ≤ x₂ → Q - q x ^ 2 ≤ 0 ∧ 0 ≤ s x ∧ t x ≤ 0 := fun x hx hx2 => by
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0]; exact hpartc
    · exact hpart' x h0 hx2
  -- `p² > P` on `[c, x₂)`
  have hr1 : ∀ x, c ≤ x → x < x₂ → P - p x ^ 2 < 0 := by
    intro x hx hx2
    by_contra hcon
    push Not at hcon
    set z := max x ((x₀ + x₂) / 2) with hz
    have hz2 : z < x₂ := max_lt hx2 (by linarith)
    have hz0 : x₀ ≤ z := le_trans (by linarith) (le_max_right _ _)
    have hcr : Continuous fun x => -(P - p x ^ 2) := by fun_prop
    obtain ⟨y, hy1, hy2, hy0, hypos⟩ := last_zero hcr (le_max_left x ((x₀ + x₂) / 2))
      (by linarith) (by have := hrneg z hz0 hz2; linarith)
    have hy0' : P - p y ^ 2 = 0 := by linarith
    have hyx2 : y < x₂ := hy2.trans hz2
    obtain ⟨py, qy⟩ := hpos y (hyx2.le.trans h21)
    obtain ⟨c1, c2, c3⟩ := hpart'' y (hx.trans hy1) hyx2.le
    have hd := deriv_nonneg_right (((h.dp y).pow 2).const_sub P).neg
      (by simp only [Pi.neg_apply, Pi.pow_apply]; linarith) hy2
      (fun w hw hwz => by
        have := hypos w hw hwz
        simp only [Pi.neg_apply, Pi.pow_apply]
        linarith)
    push_cast at hd
    simp only [pow_one, neg_neg] at hd
    have e3 : p y * s y + ε * q y * t y = (Q - q y ^ 2) * (g12 * p y + ε * g22 * q y) := by
      rw [h.s_eq, h.t_eq, hy0']; ring
    have hvy : 0 ≤ p y * s y + ε * q y * t y := by
      have : 0 ≤ 2 * p y * (p y * s y + ε * q y * t y) := hd
      exact nonneg_of_mul_nonneg_right this (by positivity)
    have hQy : Q - q y ^ 2 < 0 := by
      refine lt_of_le_of_ne c1 fun h0 => ?_
      have hl0 := hloss y (hyx2.le.trans h21)
      rw [loss, hy0', h0] at hl0
      simp at hl0
    rw [e3] at hvy
    have hbr : g12 * p y + ε * g22 * q y ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := mul_neg_of_neg_of_pos hQy hcon
      linarith
    have hpp : p y = p x₂ := by
      have : p y ^ 2 = p x₂ ^ 2 := by linarith
      exact (pow_left_inj₀ py.le p2.le two_ne_zero).1 this
    have hqq : q y < q x₂ := by
      rw [hpp] at hbr
      have : ε * g22 * q y < ε * g22 * q x₂ := by linarith
      exact lt_of_mul_lt_mul_left this (by positivity)
    have hl := h.loss_antitone hyx2.le
    have hl1 : loss P Q g11 g12 g22 p q y = g22 * (Q - q y ^ 2) ^ 2 / 2 := by
      rw [loss, hy0']; ring
    have hl2 : loss P Q g11 g12 g22 p q x₂ = g22 * (Q - q x₂ ^ 2) ^ 2 / 2 := by
      rw [loss, hr2]; ring
    rw [hl1, hl2] at hl
    have hq2 : q y ^ 2 < q x₂ ^ 2 := pow_lt_pow_left₀ hqq qy.le two_ne_zero
    have hmul : 0 < (q x₂ ^ 2 - q y ^ 2) * -((Q - q y ^ 2) + (Q - q x₂ ^ 2)) :=
      mul_pos (by linarith) (by linarith)
    have : (Q - q y ^ 2) ^ 2 < (Q - q x₂ ^ 2) ^ 2 := by linarith
    have := mul_lt_mul_of_pos_left this g22p
    linarith
  -- the point `c`
  have hc1 : c ≤ x₁ := hc2.le.trans h21
  obtain ⟨pc, qc⟩ := hpos c hc1
  obtain ⟨c1, c2, c3⟩ := hpartc
  have hr1c := hr1 c le_rfl hc2
  have hlc := hloss c hc1
  have hQc : Q - q c ^ 2 < 0 := by
    refine lt_of_le_of_ne c1 fun h0 => ?_
    have e3 := h.s_eq c
    rw [h0, mul_zero, add_zero] at e3
    have := mul_neg_of_pos_of_neg g11p hr1c
    linarith
  have htc : t c < 0 := by
    refine lt_of_le_of_ne c3 fun h0 => ?_
    have e3 := h.rel1 c
    rw [h0, mul_zero, add_zero] at e3
    have h1 := mul_neg_of_pos_of_neg hdet hr1c
    have h2 := mul_nonneg g22p.le c2
    linarith
  have hsc : s c = 0 := by
    by_contra hne
    have hs0 : 0 < s c := lt_of_le_of_ne c2 (Ne.symm hne)
    have : 0 < u c := lt_min (by linarith) (lt_min hs0 (by linarith))
    linarith
  have hphic : p c < ε * q c := by
    have := hphimono c x₂ hc2.le h21 fun x hx hx2 => (hpart'' x hx hx2).2.1
    linarith
  refine ⟨c, x₂, hc2, h21, hphic, hr1c, hQc, hsc, htc, fun x hx hx2 => ?_⟩
  have h1 := (lt_min_iff.1 (lt_min_iff.1 (hcpos x hx hx2)).2)
  exact ⟨h1.1, by linarith [h1.2]⟩

/-- The key lemma for `g12 < 0`. -/
theorem vel_nonneg_of_neg (hg : g12 < 0) {x₁ : ℝ} (hpos : ∀ x ≤ x₁, 0 < p x ∧ 0 < q x)
    (hr : 0 ≤ P - p x₁ ^ 2) (ht : t x₁ < 0) (hphi : p x₁ < ε * q x₁) :
    0 ≤ vel ε p q s t x₁ := by
  by_contra hv
  push Not at hv
  obtain ⟨c, x₂, hc2, h21, hphic, hr1c, hQc, hsc, htc, hcpos⟩ :=
    h.exists_switch hg hpos hr ht hphi hv
  have e0 := h.eps_pos
  have g11p := h.g11_pos
  have cp := h.cp
  have cq := h.cq
  have cs := h.cs
  have hloss1 := h.loss_pos_of_t ht.ne
  have hloss : ∀ x ≤ x₁, 0 < loss P Q g11 g12 g22 p q x := fun x hx =>
    hloss1.trans_le (h.loss_antitone hx)
  have hc1 : c ≤ x₁ := hc2.le.trans h21
  obtain ⟨pc, qc⟩ := hpos c hc1
  have hlc := hloss c hc1
  have hpart' : ∀ x, c < x → x ≤ x₂ → 0 ≤ s x ∧ t x ≤ 0 := fun x hx hx2 =>
    ⟨(hcpos x hx hx2).1.le, (hcpos x hx hx2).2.le⟩
  set W : ℝ → ℝ := fun x => ε * g11 * p x + g12 * q x with hWd
  have hcW : Continuous W := by fun_prop
  have hqt : q c * t c < 0 := mul_neg_of_pos_of_neg qc htc
  have hWc : 0 ≤ W c := by
    have h1 := deriv_nonneg_right (h.ds' c) hsc hc2 fun x hx hx2 => (hpart' x hx hx2).1
    rw [hsc, zero_mul, zero_sub] at h1
    by_contra hcon
    push Not at hcon
    have : 0 < q c * t c * W c := mul_pos_of_neg_of_neg hqt hcon
    have e3 : 2 * (q c * t c) * (ε * g11 * p c + g12 * q c) = 2 * (q c * t c * W c) := by
      rw [hWd]; ring
    rw [e3] at h1
    linarith
  have hk : -g12 < ε ^ 2 * g11 := by
    have h1 : -g12 * q c ≤ ε * g11 * p c := by
      have : 0 ≤ ε * g11 * p c + g12 * q c := hWc
      linarith
    have h2 : ε * g11 * p c < ε * g11 * (ε * q c) := mul_lt_mul_of_pos_left hphic (by positivity)
    have h3 : -g12 * q c < ε ^ 2 * g11 * q c := by linarith
    exact lt_of_mul_lt_mul_right h3 qc.le
  rcases hWc.eq_or_lt with hW0 | hW0
  · -- `W c = 0`: to the right of `c` the force `s` could not become positive
    have hdWc := h.dW_neg hg pc qc hphic hW0.symm hQc.le hsc.le hlc
    set K : ℝ := s c + 2 * ε * -g12 * p c * q c + 1 with hK
    have hev1 : ∀ᶠ x in 𝓝[>] c, W x < 0 := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 (h.dW c)).mono_left
        (nhdsWithin_mono c fun x (hx : c < x) => ne_of_gt hx)
      have h2 := h1.eventually_lt_const hdWc
      filter_upwards [h2, self_mem_nhdsWithin] with x hx hcx
      rw [slope_def_field] at hx
      have hx' : (W x - W c) / (x - c) < 0 := hx
      rw [← hW0, sub_zero] at hx'
      by_contra hcon
      push Not at hcon
      have := div_nonneg hcon (sub_nonneg.2 (le_of_lt hcx))
      linarith
    have hcK : Continuous fun x => 2 * ε * -g12 * p x * q x := by fun_prop
    have hev2 : ∀ᶠ x in 𝓝[>] c, 2 * ε * -g12 * p x * q x < K := by
      refine nhdsWithin_le_nhds ((hcK.tendsto c).eventually_lt_const ?_)
      rw [hK, hsc]; linarith
    obtain ⟨b, hb, hbs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      ((hev1.and hev2).and (Ioc_mem_nhdsGT hc2))
    have hb' : c < b := hb
    have hdE : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (-(K * x))) (-K * Real.exp (-(K * x))) x :=
      fun x => by
        have h1 : HasDerivAt (fun x : ℝ => -(K * x)) (-K) x :=
          (((hasDerivAt_id x).const_mul K).neg).congr_deriv (by simp)
        exact h1.exp.congr_deriv (by ring)
    have hE : AntitoneOn (fun x => s x * Real.exp (-(K * x))) (Icc c b) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (by fun_prop) (fun x _ => ((h.ds' x).mul (hdE x)).hasDerivWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      obtain ⟨⟨w1, w2⟩, w3⟩ := hbs ⟨hx.1, hx.2.le⟩
      obtain ⟨v2, v3⟩ := hpart' x hx.1 w3.2
      obtain ⟨px, qx⟩ := hpos x (w3.2.trans h21)
      have hexp := Real.exp_pos (-(K * x))
      have h1 : 0 ≤ q x * t x * W x :=
        mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos qx.le v3) w1.le
      have h2 : s x * (2 * ε * -g12 * p x * q x) ≤ s x * K := mul_le_mul_of_nonneg_left w2.le v2
      have h3 : 0 ≤ s x * (2 * g11 * p x ^ 2) := mul_nonneg v2 (by positivity)
      have h4 : s x * (-2 * g11 * p x ^ 2 - 2 * ε * g12 * p x * q x) -
          2 * (q x * t x) * (ε * g11 * p x + g12 * q x) - s x * K ≤ 0 := by
        have e3 : 2 * (q x * t x) * (ε * g11 * p x + g12 * q x) = 2 * (q x * t x * W x) := by
          rw [hWd]; ring
        rw [e3]
        linarith
      have h5 := mul_nonpos_of_nonpos_of_nonneg h4 hexp.le
      linarith
    have h1 := hE ⟨le_rfl, hb'.le⟩ ⟨hb'.le, le_rfl⟩ hb'.le
    simp only [hsc, zero_mul] at h1
    have h3 : 0 < s b := (hcpos b hb' (hbs ⟨hb', le_rfl⟩).2.2).1
    have := mul_pos h3 (Real.exp_pos (-(K * b)))
    linarith
  · -- `W c > 0`: just before `c` the trajectory is in the forbidden region
    have hds : 0 < s c * (-2 * g11 * p c ^ 2 - 2 * ε * g12 * p c * q c) -
        2 * (q c * t c) * (ε * g11 * p c + g12 * q c) := by
      rw [hsc, zero_mul, zero_sub]
      have : q c * t c * W c < 0 := mul_neg_of_neg_of_pos hqt hW0
      have e3 : 2 * (q c * t c) * (ε * g11 * p c + g12 * q c) = 2 * (q c * t c * W c) := by
        rw [hWd]; ring
      rw [e3]
      linarith
    have hev1 : ∀ᶠ x in 𝓝[<] c, s x < 0 := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 (h.ds' c)).mono_left
        (nhdsWithin_mono c fun x (hx : x < c) => ne_of_lt hx)
      have h2 := h1.eventually_const_lt hds
      filter_upwards [h2, self_mem_nhdsWithin] with x hx hcx
      rw [slope_def_field, hsc, sub_zero] at hx
      by_contra hcon
      push Not at hcon
      have := div_nonpos_of_nonneg_of_nonpos hcon (sub_nonpos.2 (le_of_lt hcx))
      linarith
    have cr1 : Continuous fun x => P - p x ^ 2 := by fun_prop
    have cr2 : Continuous fun x => Q - q x ^ 2 := by fun_prop
    have hev2 := nhdsWithin_le_nhds (s := Iio c) ((cr1.tendsto c).eventually_lt_const hr1c)
    have hev3 := nhdsWithin_le_nhds (s := Iio c) ((cr2.tendsto c).eventually_lt_const hQc)
    have hev4 := nhdsWithin_le_nhds (s := Iio c) ((hcW.tendsto c).eventually_const_lt hW0)
    obtain ⟨b, ⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩⟩ := ((((hev1.and hev2).and hev3).and hev4).and
      (self_mem_nhdsWithin : Iio c ∈ 𝓝[<] c)).exists
    have hb1 : b ≤ x₁ := (le_of_lt d5).trans hc1
    exact h.not_region hg (fun x hx => hpos x (hx.trans hb1)) hk
      (fun x hx => hloss x (hx.trans hb1)) d2 d3 d1 d4

/-- The key lemma. -/
theorem vel_nonneg {x₁ : ℝ} (hpos : ∀ x ≤ x₁, 0 < p x ∧ 0 < q x)
    (hr : 0 ≤ P - p x₁ ^ 2) (ht : t x₁ < 0) (hphi : p x₁ < ε * q x₁) :
    0 ≤ vel ε p q s t x₁ := by
  rcases le_or_gt 0 g12 with hg | hg
  · exact h.vel_nonneg_of_nonneg hg hpos hr ht
  · exact h.vel_nonneg_of_neg hg hpos hr ht hphi

end

end NuclearBiasDimension.PlanarFlow
