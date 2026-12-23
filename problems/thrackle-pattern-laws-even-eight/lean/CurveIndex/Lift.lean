import Mathlib

/-!
# Continuous logarithms of loops in `ℂ \ {0}` and their degree

A loop is a map `f : ℝ → ℂ`, continuous on `[0, 1]`, nowhere zero there, with `f 0 = f 1`.
A continuous logarithm of `f` (`IsLogLift f Γ`) is a map `Γ`, continuous on `[0, 1]`, with
`exp (Γ t) = f t` there; it exists by the path lifting property of the covering map
`exp : ℂ → ℂ \ {0}` (`Complex.isCoveringMap_exp`, `IsCoveringMap.liftPath`), and two of them
differ by a constant (`IsCoveringMap.constOn_of_comp`). The degree `loopDeg f : ℤ` is the
integer `n` with `Γ 1 - Γ 0 = 2πi n`, the same for every continuous logarithm.

The main lemma of the file, `loopDeg_eq_neg_one`, counts one crossing of the negative real axis:
a loop that stays in the slit plane `ℂ \ (-∞, 0]` except at one interior time `t₀`, where it is
negative and passes from the lower half plane to the upper one, has degree `-1`.
-/

namespace CurveIndex

open Set Complex Filter Topology
open scoped Real

noncomputable section

/-- The cross product `a × b = Re a · Im b - Im a · Re b` of two vectors of `ℂ = ℝ²`: the
determinant of the real `2 × 2` matrix with columns `a` and `b`. -/
def cross (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

theorem cross_eq_im (a b : ℂ) : cross a b = (starRingEnd ℂ a * b).im := by
  simp [cross, mul_im]
  ring

theorem cross_anti (a b : ℂ) : cross a b = -cross b a := by
  simp only [cross]; ring

theorem cross_self (a : ℂ) : cross a a = 0 := by
  simp only [cross]; ring

theorem cross_add (a b c : ℂ) : cross a (b + c) = cross a b + cross a c := by
  simp only [cross, add_re, add_im]; ring

theorem cross_sub (a b c : ℂ) : cross a (b - c) = cross a b - cross a c := by
  simp only [cross, sub_re, sub_im]; ring

theorem cross_ofReal_mul (a b : ℂ) (r : ℝ) : cross a ((r : ℂ) * b) = r * cross a b := by
  simp only [cross, re_ofReal_mul, im_ofReal_mul]; ring

theorem ofReal_mul_cross (a b : ℂ) (r : ℝ) : cross ((r : ℂ) * a) b = r * cross a b := by
  simp only [cross, re_ofReal_mul, im_ofReal_mul]; ring

theorem abs_cross_le (a b : ℂ) : |cross a b| ≤ ‖a‖ * ‖b‖ := by
  rw [cross_eq_im]
  calc |(starRingEnd ℂ a * b).im| ≤ ‖starRingEnd ℂ a * b‖ := abs_im_le_norm _
    _ = ‖a‖ * ‖b‖ := by rw [norm_mul, norm_conj]

/-- `Γ` is a continuous logarithm of `f` on `[0, 1]`. -/
def IsLogLift (f Γ : ℝ → ℂ) : Prop :=
  ContinuousOn Γ (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (Γ t) = f t

/-- A continuous map on a preconnected set whose exponential is `1` is constant. -/
theorem eq_of_exp_eq_one {α : Type*} [TopologicalSpace α] {s : Set α} (hs : IsPreconnected s)
    {F : α → ℂ} (hF : ContinuousOn F s) (h1 : ∀ x ∈ s, exp (F x) = 1) {a b : α} (ha : a ∈ s)
    (hb : b ∈ s) : F a = F b :=
  Complex.isCoveringMap_exp.constOn_of_comp hs hF
    (fun x hx y hy => Subtype.ext (by simp [h1 x hx, h1 y hy])) ha hb

/-- Existence of a continuous logarithm (path lifting through `exp`). -/
theorem exists_isLogLift {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) : ∃ Γ, IsLogLift f Γ := by
  let γ : C(unitInterval, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨f t, h0 t t.2⟩,
      (hf.comp_continuous continuous_subtype_val fun t => t.2).subtype_mk _⟩
  have hf0 : f 0 ≠ 0 := h0 0 (left_mem_Icc.2 zero_le_one)
  have hγ0 : γ 0 = (⟨exp (log (f 0)), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (by simp [γ, exp_log hf0])
  let L := Complex.isCoveringMap_exp.liftPath γ (log (f 0)) hγ0
  refine ⟨fun t => L (projIcc 0 1 zero_le_one t),
    (L.continuous.comp continuous_projIcc).continuousOn, fun t ht => ?_⟩
  have := congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftPath_lifts γ (log (f 0)) hγ0)
      (projIcc 0 1 zero_le_one t))
  simpa [γ, L, projIcc_of_mem _ ht] using this

/-- Two continuous logarithms of one map have the same increment over `[0, 1]`. -/
theorem IsLogLift.sub_eq {f Γ₁ Γ₂ : ℝ → ℂ} (h₁ : IsLogLift f Γ₁) (h₂ : IsLogLift f Γ₂) :
    Γ₁ 1 - Γ₁ 0 = Γ₂ 1 - Γ₂ 0 := by
  have key : Γ₁ 1 - Γ₂ 1 = Γ₁ 0 - Γ₂ 0 :=
    eq_of_exp_eq_one isPreconnected_Icc (h₁.1.sub h₂.1)
      (fun t ht => by
        change exp (Γ₁ t - Γ₂ t) = 1
        rw [exp_sub, h₁.2 t ht, ← h₂.2 t ht, div_self (exp_ne_zero _)])
      (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  linear_combination key

/-- A continuous logarithm of a quotient. -/
theorem IsLogLift.sub {f g Γ Δ : ℝ → ℂ} (hΓ : IsLogLift f Γ) (hΔ : IsLogLift g Δ) :
    IsLogLift (fun t => f t / g t) (fun t => Γ t - Δ t) :=
  ⟨hΓ.1.sub hΔ.1, fun t ht => by simp only [exp_sub, hΓ.2 t ht, hΔ.2 t ht]⟩

/-- The degree of a loop: the integer `n` with `Γ 1 - Γ 0 = 2πi n` for a continuous logarithm
`Γ` (`0` when there is none). -/
def loopDeg (f : ℝ → ℂ) : ℤ :=
  open scoped Classical in
  if h : ∃ n : ℤ, ∃ Γ : ℝ → ℂ, IsLogLift f Γ ∧ Γ 1 - Γ 0 = 2 * π * I * n then h.choose else 0

/-- Characterization of the degree by any continuous logarithm. -/
theorem loopDeg_eq {f Γ : ℝ → ℂ} {n : ℤ} (hΓ : IsLogLift f Γ)
    (hn : Γ 1 - Γ 0 = 2 * π * I * n) : loopDeg f = n := by
  have h : ∃ n : ℤ, ∃ Γ : ℝ → ℂ, IsLogLift f Γ ∧ Γ 1 - Γ 0 = 2 * π * I * n := ⟨n, Γ, hΓ, hn⟩
  classical
  rw [loopDeg, dif_pos h]
  obtain ⟨Γ', hΓ', hm⟩ := h.choose_spec
  have := hΓ'.sub_eq hΓ
  rw [hm, hn] at this
  exact_mod_cast mul_left_cancel₀ two_pi_I_ne_zero this

/-- Every loop has a continuous logarithm, and its increment is `2πi` times the degree. -/
theorem exists_isLogLift_loopDeg {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) (hcl : f 0 = f 1) :
    ∃ Γ, IsLogLift f Γ ∧ Γ 1 - Γ 0 = 2 * π * I * loopDeg f := by
  obtain ⟨Γ, hΓ⟩ := exists_isLogLift hf h0
  have he : exp (Γ 1 - Γ 0) = 1 := by
    rw [exp_sub, hΓ.2 1 (right_mem_Icc.2 zero_le_one), hΓ.2 0 (left_mem_Icc.2 zero_le_one), hcl,
      div_self (h0 1 (right_mem_Icc.2 zero_le_one))]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 he
  have hn' : Γ 1 - Γ 0 = 2 * π * I * n := by rw [hn]; ring
  exact ⟨Γ, hΓ, by rw [loopDeg_eq hΓ hn']; exact hn'⟩

/-- Degree of a quotient of loops. -/
theorem loopDeg_div {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hf0 : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) (hfcl : f 0 = f 1) (hg : ContinuousOn g (Icc 0 1))
    (hg0 : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0) (hgcl : g 0 = g 1) :
    loopDeg (fun t => f t / g t) = loopDeg f - loopDeg g := by
  obtain ⟨Γ, hΓ, hΓn⟩ := exists_isLogLift_loopDeg hf hf0 hfcl
  obtain ⟨Δ, hΔ, hΔn⟩ := exists_isLogLift_loopDeg hg hg0 hgcl
  refine loopDeg_eq (hΓ.sub hΔ) ?_
  have : Γ 1 - Δ 1 - (Γ 0 - Δ 0) = (Γ 1 - Γ 0) - (Δ 1 - Δ 0) := by ring
  rw [this, hΓn, hΔn]
  push_cast
  ring

/-- A loop in the slit plane has degree `0` (the principal logarithm is a continuous
logarithm). -/
theorem loopDeg_eq_zero_of_slitPlane {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ slitPlane) (hcl : f 0 = f 1) : loopDeg f = 0 :=
  loopDeg_eq (Γ := fun t => log (f t))
    ⟨hf.clog hs, fun t ht => exp_log (slitPlane_ne_zero (hs t ht))⟩ (by simp [hcl])

theorem log_eq_log_neg_sub {z : ℂ} (hz : z.im < 0) : log z = log (-z) - π * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_add_pi_of_im_neg hz]

theorem log_eq_log_neg_add {z : ℂ} (hz : 0 < z.im) : log z = log (-z) + π * I := by
  apply Complex.ext
  · simp [log_re]
  · simp [log_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]

/-- **One crossing of the negative real axis.** A loop `g` that lies in the slit plane at every
time of `[0, 1]` other than an interior time `t₀`, is negative at `t₀`, and passes there from the
lower half plane (just before `t₀`) to the upper half plane (just after `t₀`), has degree `-1`. -/
theorem loopDeg_eq_neg_one {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1)) (hcl : g 0 = g 1)
    {t₀ δ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hneg : (g t₀).re < 0)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ t₀ → g t ∈ slitPlane) (hδ : 0 < δ)
    (hbefore : ∀ t ∈ Ioo (t₀ - δ) t₀, (g t).im < 0)
    (hafter : ∀ t ∈ Ioo t₀ (t₀ + δ), 0 < (g t).im) : loopDeg g = -1 := by
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := by
    intro t ht
    by_cases h : t = t₀
    · rw [h]; intro hz; rw [hz, zero_re] at hneg; exact lt_irrefl _ hneg
    · exact slitPlane_ne_zero (hs t ht h)
  obtain ⟨Γ, hΓ, hΓn⟩ := exists_isLogLift_loopDeg hg h0 hcl
  -- a neighbourhood of `t₀` on which `g` stays in the left half plane
  have hgc : ContinuousAt g t₀ := hg.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
  have hev : ∀ᶠ t in 𝓝 t₀, (g t).re < 0 :=
    (continuous_re.continuousAt.comp hgc).eventually_lt continuousAt_const hneg
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff.1 hev
  set η := min (min δ ε) (min t₀ (1 - t₀)) with hη
  have hη0 : 0 < η := lt_min (lt_min hδ hε) (lt_min ht₀.1 (by linarith [ht₀.2]))
  have hηδ : η ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hηε : η ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
  have hηt : η ≤ t₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hηt' : η ≤ 1 - t₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, t₁ = t₀ - η / 2 := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ℝ, t₂ = t₀ + η / 2 := ⟨_, rfl⟩
  have hS₂ : Ioo (t₀ - η) (t₀ + η) ⊆ Icc 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hS₂neg : ∀ t ∈ Ioo (t₀ - η) (t₀ + η), -g t ∈ slitPlane := by
    intro t ht
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have : (g t).re < 0 := hεg (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    simpa using this
  have ht₁S₂ : t₁ ∈ Ioo (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  have ht₂S₂ : t₂ ∈ Ioo (t₀ - η) (t₀ + η) := ⟨by linarith, by linarith⟩
  -- the three pieces
  have hS₁ : Ico (0 : ℝ) t₀ ⊆ Icc 0 1 := fun t ht => ⟨ht.1, by linarith [ht.2, ht₀.2]⟩
  have hS₃ : Ioc t₀ (1 : ℝ) ⊆ Icc 0 1 := fun t ht => ⟨by linarith [ht.1, ht₀.1], ht.2⟩
  have hsl₁ : ∀ t ∈ Ico (0 : ℝ) t₀, g t ∈ slitPlane := fun t ht => hs t (hS₁ ht) (ne_of_lt ht.2)
  have hsl₃ : ∀ t ∈ Ioc t₀ (1 : ℝ), g t ∈ slitPlane :=
    fun t ht => hs t (hS₃ ht) (ne_of_gt ht.1)
  have e1 : Γ t₁ - log (g t₁) = Γ 0 - log (g 0) :=
    eq_of_exp_eq_one isPreconnected_Ico ((hΓ.1.mono hS₁).sub ((hg.mono hS₁).clog hsl₁))
      (fun t ht => by
        simp only [Pi.sub_apply]
        rw [exp_sub, hΓ.2 t (hS₁ ht), exp_log (slitPlane_ne_zero (hsl₁ t ht)),
          div_self (slitPlane_ne_zero (hsl₁ t ht))])
      ⟨by linarith, by linarith⟩ ⟨le_rfl, ht₀.1⟩
  have e3 : Γ t₂ - log (g t₂) = Γ 1 - log (g 1) :=
    eq_of_exp_eq_one isPreconnected_Ioc ((hΓ.1.mono hS₃).sub ((hg.mono hS₃).clog hsl₃))
      (fun t ht => by
        simp only [Pi.sub_apply]
        rw [exp_sub, hΓ.2 t (hS₃ ht), exp_log (slitPlane_ne_zero (hsl₃ t ht)),
          div_self (slitPlane_ne_zero (hsl₃ t ht))])
      ⟨by linarith, by linarith⟩ ⟨ht₀.2, le_rfl⟩
  have e2 : Γ t₁ - (log (-g t₁) + π * I) = Γ t₂ - (log (-g t₂) + π * I) :=
    eq_of_exp_eq_one isPreconnected_Ioo
      ((hΓ.1.mono hS₂).sub (((hg.mono hS₂).neg.clog hS₂neg).add continuousOn_const))
      (fun t ht => by
        have hne : g t ≠ 0 := h0 t (hS₂ ht)
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        rw [exp_sub, exp_add, hΓ.2 t (hS₂ ht), exp_log (slitPlane_ne_zero (hS₂neg t ht)),
          exp_pi_mul_I, show -g t * -1 = g t by ring, div_self hne])
      ht₁S₂ ht₂S₂
  have l1 : log (g t₁) = log (-g t₁) - π * I :=
    log_eq_log_neg_sub (hbefore t₁ ⟨by linarith, by linarith⟩)
  have l2 : log (g t₂) = log (-g t₂) + π * I :=
    log_eq_log_neg_add (hafter t₂ ⟨by linarith, by linarith⟩)
  rw [hcl] at e1
  refine loopDeg_eq hΓ ?_
  push_cast
  linear_combination e1 - e2 - e3 + l1 - l2

end

end CurveIndex
