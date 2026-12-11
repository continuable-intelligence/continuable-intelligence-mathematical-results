import NuclearBiasDimension.PlanarFlow

set_option autoImplicit false

/-!
# A bound for the planar system with a semidefinite kernel

`s' = b v`, `v' = b s + c v`, `c = k₁ (P - v²) + k₂ b`. The products `s v`, `v²` and `b`, `c` are
bounded; a function `g ≥ 0` decreases at the rate `2 ((b v)² + (b s + c v)²)`. Then `s` is bounded.
-/

namespace NuclearBiasDimension

open Filter Topology Set

theorem semi_bound {s v b c g : ℝ → ℝ} {k₁ k₂ P C : ℝ} (hk : 0 < k₁) (hP : 0 < P) (hC : 0 < C)
    (ds : ∀ x, HasDerivAt s (b x * v x) x) (dv : ∀ x, HasDerivAt v (b x * s x + c x * v x) x)
    (hc : ∀ x, c x = k₁ * (P - v x ^ 2) + k₂ * b x) (hR : ∀ x, |s x * v x| ≤ C)
    (hcC : ∀ x, |c x| ≤ C) (hg : ∀ x, 0 ≤ g x)
    (dg : ∀ x, HasDerivAt g (-(2 * ((b x * v x) ^ 2 + (b x * s x + c x * v x) ^ 2))) x)
    (hl : Tendsto s atBot (𝓝 0)) : ∃ S, ∀ x, 0 ≤ x → s x ^ 2 ≤ S := by
  -- constants
  set B := 2 + 2 * |k₂| with hB
  have hB0 : 0 < B := by positivity
  set κ := k₁ * P with hκ
  have hκ0 : 0 < κ := by positivity
  set S₀ := max (max C (2 * C ^ 2 / P)) (B * C ^ 2 * 2 / κ) with hS
  have hS1 : C ≤ S₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hS2 : 2 * C ^ 2 / P ≤ S₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hS3 : B * C ^ 2 * 2 / κ ≤ S₀ := le_max_right _ _
  have hS0 : 0 < S₀ := hC.trans_le hS1
  set K := B ^ 2 * C ^ 2 / (κ * S₀) with hK
  have hK0 : 0 < K := by positivity
  set Ψ : ℝ → ℝ := fun x => (s x ^ 2) ^ 2 / 2 - (s x * v x) ^ 2 + K * g x with hΨ
  have dΨ : ∀ x, HasDerivAt Ψ (-2 * b x * (s x * v x) * v x ^ 2 - 2 * c x * (s x * v x) ^ 2 -
      K * (2 * ((b x * v x) ^ 2 + (b x * s x + c x * v x) ^ 2))) x := by
    intro x
    have h1 := ((((ds x).pow 2).pow 2).div_const 2).sub (((ds x).mul (dv x)).pow 2)
    refine (h1.add ((dg x).const_mul K)).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply]
    push_cast
    ring
  -- decrease of `Ψ` where `s²` is large
  have hdec : ∀ x, S₀ ≤ s x ^ 2 → -2 * b x * (s x * v x) * v x ^ 2 - 2 * c x * (s x * v x) ^ 2 -
      K * (2 * ((b x * v x) ^ 2 + (b x * s x + c x * v x) ^ 2)) ≤ 0 := by
    intro x hx
    set σ := s x ^ 2 with hσ
    set R := s x * v x with hRd
    set p := v x ^ 2 with hp
    set w := b x * s x + c x * v x with hw
    have hσ0 : 0 < σ := hS0.trans_le hx
    have hσp : σ * p = R ^ 2 := by rw [hσ, hp, hRd]; ring
    have hp0 : 0 ≤ p := sq_nonneg _
    have hRC : R ^ 2 ≤ C ^ 2 := sq_le_sq' (neg_le_of_abs_le (hR x)) (le_of_abs_le (hR x))
    -- `p ≤ P / 2`
    have hpP : p ≤ P / 2 := by
      have h1 : S₀ * p ≤ C ^ 2 := by
        have := mul_le_mul_of_nonneg_right hx hp0
        linarith
      rw [div_le_iff₀ hP] at hS2
      have h2 : C ^ 2 * (2 * p) ≤ C ^ 2 * P := by
        have h3 : 2 * C ^ 2 * p ≤ S₀ * P * p := mul_le_mul_of_nonneg_right hS2 hp0
        have h4 : S₀ * P * p ≤ C ^ 2 * P := by
          have := mul_le_mul_of_nonneg_right h1 hP.le
          linarith
        linarith
      have := le_of_mul_le_mul_left h2 (by positivity)
      linarith
    -- the size of `b`
    have hb2 : b x ^ 2 * σ ≤ 2 * w ^ 2 + 2 * C ^ 2 * p := by
      have h1 : b x ^ 2 * σ = (w - c x * v x) ^ 2 := by rw [hw, hσ]; ring
      have h2 : (w - c x * v x) ^ 2 ≤ 2 * w ^ 2 + 2 * (c x * v x) ^ 2 := by
        nlinarith [sq_nonneg (w + c x * v x)]
      have h3 : (c x * v x) ^ 2 ≤ C ^ 2 * p := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right
          (sq_le_sq' (neg_le_of_abs_le (hcC x)) (le_of_abs_le (hcC x))) hp0
      linarith
    have hb3 : b x ^ 2 * R ^ 2 ≤ 2 * C ^ 2 / S₀ * w ^ 2 + κ ^ 2 / (2 * B ^ 2) * R ^ 2 := by
      have e1 : b x ^ 2 * R ^ 2 = b x ^ 2 * σ * p := by rw [← hσp]; ring
      have h1 : b x ^ 2 * σ * p ≤ (2 * w ^ 2 + 2 * C ^ 2 * p) * p :=
        mul_le_mul_of_nonneg_right hb2 hp0
      have hp1 : p ≤ C ^ 2 / S₀ := by
        rw [le_div_iff₀ hS0]
        have := mul_le_mul_of_nonneg_right hx hp0
        linarith
      have h2 : 2 * w ^ 2 * p ≤ 2 * C ^ 2 / S₀ * w ^ 2 := by
        have := mul_le_mul_of_nonneg_left hp1 (by positivity : 0 ≤ 2 * w ^ 2)
        calc 2 * w ^ 2 * p ≤ 2 * w ^ 2 * (C ^ 2 / S₀) := this
          _ = _ := by ring
      have h3 : 2 * C ^ 2 * p * p ≤ κ ^ 2 / (2 * B ^ 2) * R ^ 2 := by
        have h4 : p ≤ R ^ 2 / S₀ := by
          rw [le_div_iff₀ hS0]
          have := mul_le_mul_of_nonneg_right hx hp0
          linarith
        have h5 : p * p ≤ C ^ 2 / S₀ * (R ^ 2 / S₀) := mul_le_mul hp1 h4 hp0 (by positivity)
        have h6 : 2 * C ^ 2 * (C ^ 2 / S₀ * (R ^ 2 / S₀)) ≤ κ ^ 2 / (2 * B ^ 2) * R ^ 2 := by
          have h7 : 2 * C ^ 2 * (C ^ 2 / S₀ * (R ^ 2 / S₀)) =
              (B * C ^ 2 * 2 / S₀) ^ 2 / (2 * B ^ 2) * R ^ 2 := by field_simp
          rw [h7]
          have h8 : B * C ^ 2 * 2 / S₀ ≤ κ := by
            rw [div_le_iff₀ hκ0] at hS3
            rw [div_le_iff₀ hS0]
            linarith
          have h9 : (B * C ^ 2 * 2 / S₀) ^ 2 ≤ κ ^ 2 :=
            pow_le_pow_left₀ (by positivity) h8 2
          gcongr
        have h10 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * C ^ 2)
        calc 2 * C ^ 2 * p * p = 2 * C ^ 2 * (p * p) := by ring
          _ ≤ _ := h10
          _ ≤ _ := h6
      rw [e1]
      calc b x ^ 2 * σ * p ≤ (2 * w ^ 2 + 2 * C ^ 2 * p) * p := h1
        _ = 2 * w ^ 2 * p + 2 * C ^ 2 * p * p := by ring
        _ ≤ _ := add_le_add h2 h3
    -- the main estimate
    have hmain : -2 * b x * R * p - 2 * c x * R ^ 2 ≤ -κ * R ^ 2 + B * |b x| * R ^ 2 := by
      have h1 : -2 * b x * R * p ≤ 2 * |b x| * R ^ 2 := by
        have hRp : |R| * p ≤ R ^ 2 := by
          have h2 : σ * (|R| * p) ≤ σ * R ^ 2 := by
            have h3 : σ * (|R| * p) = |R| * R ^ 2 := by rw [← hσp]; ring
            rw [h3]
            exact mul_le_mul_of_nonneg_right (((hR x).trans hS1).trans hx) (sq_nonneg R)
          exact le_of_mul_le_mul_left h2 hσ0
        have h4 : -2 * b x * R * p ≤ 2 * |b x| * (|R| * p) := by
          have h5 : -(b x * R) ≤ |b x| * |R| := by rw [← abs_mul]; exact neg_le_abs _
          have := mul_le_mul_of_nonneg_right h5 hp0
          linarith
        have := mul_le_mul_of_nonneg_left hRp (by positivity : 0 ≤ 2 * |b x|)
        linarith
      have h2 : -2 * c x * R ^ 2 ≤ -κ * R ^ 2 + 2 * |k₂| * |b x| * R ^ 2 := by
        rw [hc x, ← hp]
        have h3 : κ ≤ 2 * (k₁ * (P - p)) := by rw [hκ]; nlinarith
        have h4 : -(k₂ * b x) ≤ |k₂| * |b x| := by rw [← abs_mul]; exact neg_le_abs _
        have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg R)
        have h6 := mul_le_mul_of_nonneg_right h4 (sq_nonneg R)
        linarith
      rw [hB]
      linarith
    have ham : B * |b x| * R ^ 2 ≤ κ / 2 * R ^ 2 + B ^ 2 / (2 * κ) * (b x ^ 2 * R ^ 2) := by
      have h1 : B * |b x| ≤ κ / 2 + B ^ 2 / (2 * κ) * b x ^ 2 := by
        have h2 : 0 ≤ (κ - B * |b x|) ^ 2 / (2 * κ) := by positivity
        have h3 : (κ - B * |b x|) ^ 2 / (2 * κ) = κ / 2 + B ^ 2 /
          (2 * κ) * b x ^ 2 - B * |b x| := by
          rw [← sq_abs (b x)]; field_simp; ring
        linarith
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg R)
      linarith
    have hfin : B ^ 2 / (2 * κ) * (b x ^ 2 * R ^ 2) ≤ K * w ^ 2 + κ / 4 * R ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hb3 (by positivity : 0 ≤ B ^ 2 / (2 * κ))
      refine h1.trans (le_of_eq ?_)
      rw [hK]; field_simp; ring
    have h1 : 0 ≤ K * (b x * v x) ^ 2 := by positivity
    have h2 : 0 ≤ K * w ^ 2 := by positivity
    have h3 : 0 ≤ κ * R ^ 2 := by positivity
    linarith
  -- excursions
  have cs : Continuous s := continuous_iff_continuousAt.2 fun x => (ds x).continuousAt
  have hganti : Antitone g := antitone_of_hasDerivAt_nonpos dg fun x => by
    have : 0 ≤ 2 * ((b x * v x) ^ 2 + (b x * s x + c x * v x) ^ 2) := by positivity
    simp only [Pi.zero_apply]; linarith
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ ≤ (0 : ℝ), ∀ x ≤ a₀, s x ^ 2 ≤ S₀ := by
    have h1 : Tendsto (fun x => s x ^ 2) atBot (𝓝 (0 ^ 2)) := hl.pow 2
    have h2 := h1.eventually_lt_const (by simpa using hS0 : (0 : ℝ) ^ 2 < S₀)
    obtain ⟨a, ha⟩ := eventually_atBot.1 h2
    exact ⟨min a 0, min_le_right _ _, fun x hx => (ha x (hx.trans (min_le_left _ _))).le⟩
  set D := S₀ ^ 2 / 2 + K * g a₀ with hD
  refine ⟨max S₀ (2 * (D + C ^ 2) + 1), fun x hx => ?_⟩
  by_contra hcon
  push Not at hcon
  rw [max_lt_iff] at hcon
  obtain ⟨y, hy1, hy2, hy0, hypos⟩ := last_zero (u := fun x => s x ^ 2 - S₀) (by fun_prop)
    (ha₀.1.trans hx) (by have := ha₀.2 a₀ le_rfl; linarith) (by linarith [hcon.1])
  have hanti : AntitoneOn Ψ (Icc y x) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun z _ => (dΨ z).continuousAt.continuousWithinAt) (fun z _ => (dΨ z).hasDerivWithinAt)
      fun z hz => ?_
    rw [interior_Icc] at hz
    exact hdec z (by have := hypos z hz.1 hz.2.le; linarith)
  have h1 := hanti ⟨le_rfl, hy2.le⟩ ⟨hy2.le, le_rfl⟩ hy2.le
  have h2 : Ψ y ≤ D := by
    have h3 : s y ^ 2 = S₀ := by linarith
    have h4 := mul_le_mul_of_nonneg_left (hganti hy1) hK0.le
    have h5 := sq_nonneg (s y * v y)
    simp only [hΨ, hD]
    rw [h3]
    linarith
  have h3 : (s x ^ 2) ^ 2 / 2 ≤ D + C ^ 2 := by
    have h4 : (s x * v x) ^ 2 ≤ C ^ 2 := sq_le_sq' (neg_le_of_abs_le (hR x)) (le_of_abs_le (hR x))
    have h5 : 0 ≤ K * g x := mul_nonneg hK0.le (hg x)
    have h6 : Ψ x = (s x ^ 2) ^ 2 / 2 - (s x * v x) ^ 2 + K * g x := rfl
    linarith
  have h7 := hcon.2
  nlinarith [sq_nonneg (s x ^ 2 - 1)]

end NuclearBiasDimension
