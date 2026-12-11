import NuclearBiasDimension.PlanarKey

set_option autoImplicit false

/-!
# The planar system, part four: the trajectory stays in the open quadrant and converges
-/

namespace NuclearBiasDimension.PlanarFlow

open Filter Topology Set

variable {ε P Q g11 g12 g22 : ℝ} {p q s t : ℝ → ℝ}

section

variable (h : PlanarFlow ε P Q g11 g12 g22 p q s t)

include h

/-- The loss at the origin. -/
theorem loss_lt {x₀ : ℝ} (hpos : ∀ x ≤ x₀, 0 < p x ∧ 0 < q x) (x : ℝ) :
    loss P Q g11 g12 g22 p q x < (g11 * P ^ 2 + 2 * g12 * P * Q + g22 * Q ^ 2) / 2 := by
  have e0 := h.eps_pos
  have e1 := h.eps_lt
  set L₀ := (g11 * P ^ 2 + 2 * g12 * P * Q + g22 * Q ^ 2) / 2 with hL
  have hlim : Tendsto (loss P Q g11 g12 g22 p q) atBot (𝓝 L₀) := by
    have h1 : Tendsto (fun x => P - p x ^ 2) atBot (𝓝 (P - 0 ^ 2)) := (h.lp.pow 2).const_sub P
    have h2 : Tendsto (fun x => Q - q x ^ 2) atBot (𝓝 (Q - 0 ^ 2)) := (h.lq.pow 2).const_sub Q
    have h3 := ((((h1.pow 2).const_mul g11).add ((h1.const_mul (2 * g12)).mul h2)).add
      ((h2.pow 2).const_mul g22)).div_const 2
    refine h3.congr' (Eventually.of_forall fun x => ?_) |>.trans (le_of_eq ?_)
    · simp only [loss]
    · rw [hL]; congr 1; ring
  have hle : ∀ x, loss P Q g11 g12 g22 p q x ≤ L₀ := fun x =>
    ge_of_tendsto hlim ((eventually_le_atBot x).mono fun y hy => h.loss_antitone hy)
  refine lt_of_le_of_ne (hle x) fun heq => ?_
  -- the loss is constant on the left of `x`
  set y := min x x₀ - 1 with hy
  have hyx : y < x := by have := min_le_left x x₀; linarith
  have hy0 : y ≤ x₀ := by have := min_le_right x x₀; linarith
  have hconst : ∀ z ≤ x, loss P Q g11 g12 g22 p q z = L₀ := fun z hz =>
    le_antisymm (hle z) (heq ▸ h.loss_antitone hz)
  have hd : HasDerivAt (loss P Q g11 g12 g22 p q) 0 y := by
    refine (hasDerivAt_const y L₀).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hyx] with z hz
    exact hconst z (le_of_lt hz)
  have e2 := hd.unique (h.dloss y)
  have e3 := h.dloss_le y
  rw [← e2] at e3
  have e4 : 0 < 2 * (1 - ε) := by linarith
  have e5 : (p y * s y) ^ 2 + (q y * t y) ^ 2 ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have := mul_pos e4 hcon
    linarith
  obtain ⟨py, qy⟩ := hpos y hy0
  have f1 : p y * s y = 0 := by
    have := sq_nonneg (q y * t y)
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have f2 : q y * t y = 0 := by
    have := sq_nonneg (p y * s y)
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have hs := (mul_eq_zero.1 f1).resolve_left py.ne'
  have ht := (mul_eq_zero.1 f2).resolve_left qy.ne'
  have hL0 : loss P Q g11 g12 g22 p q y = 0 := by rw [h.loss_eq, hs, ht]; simp
  rw [hconst y hyx.le] at hL0
  have g11p := h.g11_pos
  have hP := h.P_pos
  have hQ := h.Q_pos
  have hdet := h.det_pos
  have e6 : 2 * g11 * L₀ = (g11 * P + g12 * Q) ^ 2 + (g11 * g22 - g12 ^ 2) * Q ^ 2 := by
    rw [hL]; ring
  have e7 : 0 < (g11 * P + g12 * Q) ^ 2 + (g11 * g22 - g12 ^ 2) * Q ^ 2 := by positivity
  rw [← e6, hL0] at e7
  simp at e7

/-- After some time the trajectory stays away from the origin. -/
theorem exists_away {x₀ : ℝ} (hpos : ∀ x ≤ x₀, 0 < p x ∧ 0 < q x) :
    ∃ η : ℝ, 0 < η ∧ ∀ x, x₀ ≤ x → η ≤ p x ^ 2 + q x ^ 2 := by
  set L₀ := (g11 * P ^ 2 + 2 * g12 * P * Q + g22 * Q ^ 2) / 2 with hL
  set S := g11 * P + g12 * Q with hS
  set T := g12 * P + g22 * Q with hT
  set K := |S| + |T| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hlt := h.loss_lt hpos x₀
  refine ⟨(L₀ - loss P Q g11 g12 g22 p q x₀) / K, div_pos (by linarith) hK0, fun x hx => ?_⟩
  rw [div_le_iff₀ hK0]
  have h1 := h.loss_antitone hx
  have g11p := h.g11_pos
  have hdet := h.det_pos
  have e1 : 2 * g11 * (loss P Q g11 g12 g22 p q x - L₀ + S * p x ^ 2 + T * q x ^ 2) =
      (g11 * p x ^ 2 + g12 * q x ^ 2) ^ 2 + (g11 * g22 - g12 ^ 2) * (q x ^ 2) ^ 2 := by
    rw [loss, hL, hS, hT]; ring
  have e2 : 0 ≤ loss P Q g11 g12 g22 p q x - L₀ + S * p x ^ 2 + T * q x ^ 2 := by
    have : 0 ≤ 2 * g11 * (loss P Q g11 g12 g22 p q x - L₀ + S * p x ^ 2 + T * q x ^ 2) := by
      rw [e1]; positivity
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have e3 : S * p x ^ 2 ≤ |S| * p x ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self S) (sq_nonneg _)
  have e4 : T * q x ^ 2 ≤ |T| * q x ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self T) (sq_nonneg _)
  have e5 : 0 ≤ |S| * q x ^ 2 := by positivity
  have e6 : 0 ≤ |T| * p x ^ 2 := by positivity
  have e7 : (p x ^ 2 + q x ^ 2) * K = |S| * p x ^ 2 + |T| * q x ^ 2 + |S| * q x ^ 2 +
      |T| * p x ^ 2 + p x ^ 2 + q x ^ 2 := by rw [hK]; ring
  rw [e7]
  have := sq_nonneg (p x)
  have := sq_nonneg (q x)
  linarith

/-- Near the axis `p = 0` the coordinate `p` does not decrease. -/
theorem exists_barrier {x₀ : ℝ} (hpos : ∀ x ≤ x₀, 0 < p x ∧ 0 < q x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, x₀ ≤ x → (∀ y ≤ x, 0 < p y ∧ 0 < q y) → p x < δ →
      0 ≤ vel ε p q s t x := by
  obtain ⟨η, hη, haway⟩ := h.exists_away hpos
  have e0 := h.eps_pos
  have g22p := h.g22_pos
  have hdet := h.det_pos
  have hP := h.P_pos
  set b := √(η / 2) with hb
  have hb0 : 0 < b := Real.sqrt_pos.2 (by linarith)
  have hb2 : b ^ 2 = η / 2 := Real.sq_sqrt (by linarith)
  have hsP : 0 < √P := Real.sqrt_pos.2 hP
  set c := ε * g22 * b / (|g12| + 1) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨min (min (√P) b) (min (ε * b) c), by positivity, fun x hx hpx hlt => ?_⟩
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ : (p x < √P ∧ p x < b) ∧ p x < ε * b ∧ p x < c := by
    simpa [lt_min_iff] using hlt
  obtain ⟨px, qx⟩ := hpx x le_rfl
  have hr : 0 ≤ P - p x ^ 2 := by
    have h1 : p x ^ 2 ≤ √P ^ 2 := pow_le_pow_left₀ px.le d1.le 2
    rw [Real.sq_sqrt hP.le] at h1
    linarith
  have hq : b < q x := by
    by_contra hcon
    push Not at hcon
    have h1 : p x ^ 2 < b ^ 2 := pow_lt_pow_left₀ d2 px.le two_ne_zero
    have h2 : q x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ qx.le hcon 2
    have := haway x hx
    linarith
  rcases lt_or_ge (t x) 0 with ht | ht
  · exact h.vel_nonneg hpx hr ht (d3.trans (mul_lt_mul_of_pos_left hq e0))
  · have h1 := h.rel1 x
    have h2 : |g12| * p x ≤ ε * g22 * q x := by
      have h3 : (|g12| + 1) * p x ≤ ε * g22 * b := by
        rw [hc, lt_div_iff₀ (by positivity)] at d4
        linarith
      have h4 : ε * g22 * b ≤ ε * g22 * q x := mul_le_mul_of_nonneg_left hq.le (by positivity)
      linarith
    have h5 : 0 ≤ g22 * vel ε p q s t x := by
      have e2 : g22 * vel ε p q s t x = p x * ((g11 * g22 - g12 ^ 2) * (P - p x ^ 2)) +
          t x * (ε * g22 * q x + g12 * p x) := by
        have : g22 * vel ε p q s t x = p x * (g22 * s x) + ε * g22 * q x * t x := by
          unfold vel; ring
        rw [this, h1]; ring
      rw [e2]
      have h6 : 0 ≤ ε * g22 * q x + g12 * p x := by
        have : -|g12| * p x ≤ g12 * p x := mul_le_mul_of_nonneg_right (neg_abs_le g12) px.le
        linarith
      have h7 : 0 ≤ p x * ((g11 * g22 - g12 ^ 2) * (P - p x ^ 2)) :=
        mul_nonneg px.le (mul_nonneg hdet.le hr)
      have h8 := mul_nonneg ht h6
      linarith
    exact nonneg_of_mul_nonneg_right h5 g22p

/-- The trajectory stays in the open quadrant, uniformly away from the axes for large times. -/
theorem exists_lower {x₀ : ℝ} (hpos : ∀ x ≤ x₀, 0 < p x ∧ 0 < q x) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ x, x₀ ≤ x → μ < p x ∧ μ < q x := by
  obtain ⟨δ₁, hδ1, hb1⟩ := h.exists_barrier hpos
  obtain ⟨δ₂, hδ2, hb2⟩ := h.swap.exists_barrier fun x hx => (hpos x hx).symm
  have cp := h.cp
  have cq := h.cq
  obtain ⟨p0, q0⟩ := hpos x₀ le_rfl
  set M := min (min δ₁ δ₂) (min (p x₀) (q x₀)) with hM
  have hM0 : 0 < M := by positivity
  have hM1 : M ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hM2 : M ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hM3 : M ≤ p x₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hM4 : M ≤ q x₀ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨M / 2, by positivity, ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb, hbc⟩ := hcon
  have hmin : min (p b) (q b) ≤ M / 2 := by
    by_cases hp : M / 2 < p b
    · exact (min_le_right _ _).trans (hbc hp)
    · exact (min_le_left _ _).trans (not_lt.1 hp)
  -- the first time when the minimum is `≤ M / 2`
  have hK : IsCompact (Icc x₀ b ∩ {x | min (p x) (q x) ≤ M / 2}) :=
    isCompact_Icc.inter_right (isClosed_le (cp.min cq) continuous_const)
  obtain ⟨c, ⟨⟨c1, c2⟩, c3⟩, hc⟩ := hK.exists_isLeast ⟨b, ⟨hb, le_rfl⟩, hmin⟩
  have hbefore : ∀ x, x₀ ≤ x → x < c → M / 2 < p x ∧ M / 2 < q x := by
    intro x hx hxc
    by_contra hcon
    have h1 : min (p x) (q x) ≤ M / 2 := by
      by_contra h2
      push Not at h2
      exact hcon (lt_min_iff.1 h2)
    exact absurd (hc ⟨⟨hx, hxc.le.trans c2⟩, h1⟩) (not_le.2 hxc)
  have hx0c : x₀ < c := by
    refine lt_of_le_of_ne c1 fun h0 => ?_
    have h1 : M ≤ min (p x₀) (q x₀) := le_min hM3 hM4
    rw [← h0] at c3
    have h2 : min (p x₀) (q x₀) ≤ M / 2 := c3
    linarith
  have hcl : M / 2 ≤ p c ∧ M / 2 ≤ q c := by
    have h1 : ∀ᶠ x in 𝓝[<] c, M / 2 < p x ∧ M / 2 < q x := by
      filter_upwards [Ico_mem_nhdsLT hx0c] with x hx
      exact hbefore x hx.1 hx.2
    exact ⟨ge_of_tendsto ((cp.tendsto c).mono_left nhdsWithin_le_nhds)
      (h1.mono fun _ hx => hx.1.le),
      ge_of_tendsto ((cq.tendsto c).mono_left nhdsWithin_le_nhds) (h1.mono fun _ hx => hx.2.le)⟩
  have hposc : ∀ x ≤ c, 0 < p x ∧ 0 < q x := by
    intro x hx
    rcases le_or_gt x x₀ with h1 | h1
    · exact hpos x h1
    · rcases hx.eq_or_lt with h2 | h2
      · rw [h2]; exact ⟨by linarith [hcl.1], by linarith [hcl.2]⟩
      · have := hbefore x h1.le h2
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
  -- one coordinate crosses from `3M/4` to `M/2` although it cannot decrease
  have key : ∀ (f v : ℝ → ℝ) (δ : ℝ), Continuous f → (∀ x, HasDerivAt f (v x) x) → M ≤ δ →
      M ≤ f x₀ → (∀ x, x₀ ≤ x → x ≤ c → f x < δ → 0 ≤ v x) → M / 2 < f c := by
    intro f v δ hf hfv hδ h0 hbar
    by_contra hcon
    push Not at hcon
    obtain ⟨y, y1, y2, y3, y4⟩ := last_zero (u := fun x => 3 * M / 4 - f x) (by fun_prop) hx0c.le
      (by linarith) (by linarith)
    have hmono : MonotoneOn f (Icc y c) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hf.continuousOn
        (fun x _ => (hfv x).hasDerivWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      have := y4 x hx.1 hx.2.le
      exact hbar x (y1.trans hx.1.le) hx.2.le (by linarith)
    have := hmono ⟨le_rfl, y2.le⟩ ⟨y2.le, le_rfl⟩ y2.le
    linarith
  have hp := key p (vel ε p q s t) δ₁ cp h.dp hM1 hM3 fun x hx hxc hlt =>
    hb1 x hx (fun y hy => hposc y (hy.trans hxc)) hlt
  have hq := key q (vel ε q p t s) δ₂ cq h.dq hM2 hM4 fun x hx hxc hlt =>
    hb2 x hx (fun y hy => (hposc y (hy.trans hxc)).symm) hlt
  have h1 : min (p c) (q c) ≤ M / 2 := c3
  exact absurd (lt_min hp hq) (not_lt.2 h1)

/-- The planar theorem: a trajectory that comes from the origin inside the open quadrant stays
there and converges to the point `(√P, √Q)`. -/
theorem converges {x₀ : ℝ} (hpos : ∀ x ≤ x₀, 0 < p x ∧ 0 < q x) :
    (∀ x, 0 < p x ∧ 0 < q x) ∧ Tendsto p atTop (𝓝 √P) ∧ Tendsto q atTop (𝓝 √Q) := by
  obtain ⟨μ, hμ, hlow⟩ := h.exists_lower hpos
  have hall : ∀ x, 0 < p x ∧ 0 < q x := fun x => by
    rcases le_total x x₀ with h1 | h1
    · exact hpos x h1
    · exact ⟨hμ.trans (hlow x h1).1, hμ.trans (hlow x h1).2⟩
  have e1 := h.eps_lt
  have g11p := h.g11_pos
  have g22p := h.g22_pos
  have hdet := h.det_pos
  set F := loss P Q g11 g12 g22 p q with hF
  set k := 4 * (1 - ε) * μ ^ 2 * (g11 * g22 - g12 ^ 2) / (g11 + g22) with hk
  have hk0 : 0 < k := by
    have : 0 < 1 - ε := by linarith
    positivity
  -- the loss decays exponentially
  have hdec : ∀ x, x₀ ≤ x →
      -(2 * ((p x * s x) ^ 2 + 2 * ε * (p x * s x) * (q x * t x) + (q x * t x) ^ 2)) ≤
        -(k * F x) := by
    intro x hx
    refine (h.dloss_le x).trans ?_
    obtain ⟨l1, l2⟩ := hlow x hx
    have h1 : μ ^ 2 * (s x ^ 2 + t x ^ 2) ≤ (p x * s x) ^ 2 + (q x * t x) ^ 2 := by
      have a1 : μ ^ 2 * s x ^ 2 ≤ p x ^ 2 * s x ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ.le l1.le 2) (sq_nonneg _)
      have a2 : μ ^ 2 * t x ^ 2 ≤ q x ^ 2 * t x ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hμ.le l2.le 2) (sq_nonneg _)
      linarith
    have h2 : 2 * (g11 * g22 - g12 ^ 2) * F x ≤ (g11 + g22) * (s x ^ 2 + t x ^ 2) := by
      rw [hF, h.loss_eq']
      have a1 : g11 * ((g11 + g22) * (s x ^ 2 + t x ^ 2) -
          (g22 * s x ^ 2 - 2 * g12 * s x * t x + g11 * t x ^ 2)) =
          (g11 * s x + g12 * t x) ^ 2 + (g11 * g22 - g12 ^ 2) * t x ^ 2 := by ring
      have a2 : 0 ≤ g11 * ((g11 + g22) * (s x ^ 2 + t x ^ 2) -
          (g22 * s x ^ 2 - 2 * g12 * s x * t x + g11 * t x ^ 2)) := by rw [a1]; positivity
      have := nonneg_of_mul_nonneg_right a2 g11p
      linarith
    have h3 : k * F x = 2 * (1 - ε) * (μ ^ 2 * (2 * (g11 * g22 - g12 ^ 2) * F x /
      (g11 + g22))) := by
      rw [hk]; field_simp; ring
    have h4 : 2 * (g11 * g22 - g12 ^ 2) * F x / (g11 + g22) ≤ s x ^ 2 + t x ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h5 : k * F x ≤ 2 * (1 - ε) * ((p x * s x) ^ 2 + (q x * t x) ^ 2) := by
      rw [h3]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans h1) ?_
      linarith
    linarith
  have hdE : ∀ x : ℝ, HasDerivAt (fun x => Real.exp (k * x)) (k * Real.exp (k * x)) x :=
    fun x => by
      have h1 : HasDerivAt (fun x : ℝ => k * x) k x :=
        ((hasDerivAt_id x).const_mul k).congr_deriv (by simp)
      exact h1.exp.congr_deriv (by ring)
  have hanti : AntitoneOn (fun x => F x * Real.exp (k * x)) (Ici x₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x _ => ((h.dloss x).mul (hdE x)).continuousAt.continuousWithinAt)
      (fun x _ => ((h.dloss x).mul (hdE x)).hasDerivWithinAt)
      fun x hx => ?_
    have h1 := hdec x (interior_subset hx)
    have h2 := Real.exp_pos (k * x)
    have h3 := mul_le_mul_of_nonneg_right h1 h2.le
    linarith
  have hbound : ∀ x, x₀ ≤ x → F x ≤ F x₀ * Real.exp (k * x₀) * Real.exp (-(k * x)) := by
    intro x hx
    have h1 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 hx) hx
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(k * x))).le
    simp only at h2
    rwa [mul_assoc (F x), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
  have hFlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => k * x) atTop atTop := tendsto_id.const_mul_atTop hk0
    have h2 : Tendsto (fun x : ℝ => F x₀ * Real.exp (k * x₀) * Real.exp (-(k * x))) atTop
        (𝓝 (F x₀ * Real.exp (k * x₀) * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul _
    rw [mul_zero] at h2
    exact squeeze_zero' (Eventually.of_forall fun x => h.loss_nonneg x)
      ((eventually_ge_atTop x₀).mono hbound) h2
  -- the residuals
  have hres : ∀ x, (g11 * g22 - g12 ^ 2) * ((P - p x ^ 2) ^ 2 + (Q - q x ^ 2) ^ 2) ≤
      2 * (g11 + g22) * F x := by
    intro x
    have h1 : 2 * (g11 + g22) * F x =
        (g11 * g22 - g12 ^ 2) * ((P - p x ^ 2) ^ 2 + (Q - q x ^ 2) ^ 2) + s x ^ 2 + t x ^ 2 := by
      rw [hF, loss, h.s_eq, h.t_eq]; ring
    rw [h1]
    have := sq_nonneg (s x)
    have := sq_nonneg (t x)
    linarith
  have hsq : Tendsto (fun x => 2 * (g11 + g22) / (g11 * g22 - g12 ^ 2) * F x) atTop (𝓝 0) := by
    simpa using hFlim.const_mul (2 * (g11 + g22) / (g11 * g22 - g12 ^ 2))
  have hres' : ∀ x, (P - p x ^ 2) ^ 2 + (Q - q x ^ 2) ^ 2 ≤
      2 * (g11 + g22) / (g11 * g22 - g12 ^ 2) * F x := fun x => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdet]
    linarith [hres x]
  have hfin : ∀ (R : ℝ) (f : ℝ → ℝ), (∀ x, 0 < f x) →
      (∀ x, (R - f x ^ 2) ^ 2 ≤ 2 * (g11 + g22) / (g11 * g22 - g12 ^ 2) * F x) →
      Tendsto f atTop (𝓝 √R) := by
    intro R f hf hRf
    have h1 : Tendsto (fun x => (R - f x ^ 2) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun x => sq_nonneg _) hRf hsq
    have h2 : Tendsto (fun x => |R - f x ^ 2|) atTop (𝓝 0) := by
      have := h1.sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr fun x => Real.sqrt_sq_eq_abs _
    have h3 : Tendsto (fun x => f x ^ 2) atTop (𝓝 R) := by
      have := (tendsto_zero_iff_abs_tendsto_zero _).2 h2
      have h4 := this.const_sub R
      rw [sub_zero] at h4
      exact h4.congr fun x => by ring
    exact h3.sqrt.congr fun x => Real.sqrt_sq (hf x).le
  refine ⟨hall, hfin P p (fun x => (hall x).1) fun x => ?_,
    hfin Q q (fun x => (hall x).2) fun x => ?_⟩
  · have := hres' x
    have := sq_nonneg (Q - q x ^ 2)
    linarith
  · have := hres' x
    have := sq_nonneg (P - p x ^ 2)
    linarith

end

end NuclearBiasDimension.PlanarFlow
