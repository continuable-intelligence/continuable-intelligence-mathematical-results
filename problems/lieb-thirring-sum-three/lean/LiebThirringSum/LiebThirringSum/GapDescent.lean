import Mathlib
import LiebThirringSum.AdjointInverse
import LiebThirringSum.LevelOrthogonality

set_option autoImplicit false

/-!
# The decaying class on the line and the gap step of the descent

The class of the descent step of the commutation method: `f` with `|f x| ≤ M e^{-c |x|}` for
some `c > 0` (`IsExpBounded`), and pairs `(u, u')` with `u'` continuous and both exponentially
bounded (`IsDecaying`). The class contains the bound states, is closed under sums and under
products with bounded functions, and is closed under the inverse
`z = ψ₀⁻¹ ∫_{(x, ∞)} ψ₀ u` of `A* = -d/dx + G` on `ψ₀`-orthogonal data when `G = -κ` on
`x ≤ -R` and `G = κ` on `x ≥ R`.

* `IsExpBounded`, `IsDecaying`;
* `IsExpBounded.mul_bounded`, `.mul`, `.const_mul`, `.neg`, `.add`, `.sub`, `.congr`,
  `.bounded`, `.integrable`;
* `isExpBounded_of_tails`, `bounded_of_tails`: a continuous function with the bound on
  `|x| ≥ R` has it on the line;
* `groundProfile_tail_right`, `groundProfile_tail_left`, `isExpBounded_groundProfile`;
* `isExpBounded_of_tail_eqs`: a solution with the decaying tails and its derivative;
* `abs_adjointInverse_le_right`, `abs_adjointInverse_le_left`, `isDecaying_adjointInverse`.
-/

open MeasureTheory Set Filter

namespace LiebThirringSum

/-- `|f x| ≤ M e^{-c |x|}` on the line for some `M` and some `c > 0`. -/
def IsExpBounded (f : ℝ → ℝ) : Prop :=
  ∃ M c : ℝ, 0 < c ∧ ∀ x, |f x| ≤ M * Real.exp (-(c * |x|))

/-- The decaying class: `u' = du` on the line, `du` continuous, `u` and `du` exponentially
bounded. -/
def IsDecaying (u du : ℝ → ℝ) : Prop :=
  (∀ x, HasDerivAt u (du x) x) ∧ Continuous du ∧ IsExpBounded u ∧ IsExpBounded du

theorem IsExpBounded.congr {f g : ℝ → ℝ} (hf : IsExpBounded f) (h : ∀ x, f x = g x) :
    IsExpBounded g := by
  obtain ⟨M, c, hc, hb⟩ := hf
  exact ⟨M, c, hc, fun x => h x ▸ hb x⟩

theorem exp_bound_nonneg {f : ℝ → ℝ} {M c : ℝ}
    (hb : ∀ x, |f x| ≤ M * Real.exp (-(c * |x|))) : 0 ≤ M := by
  have h0 := (abs_nonneg (f 0)).trans (hb 0)
  simpa using h0

theorem IsExpBounded.bounded {f : ℝ → ℝ} (hf : IsExpBounded f) : ∃ B, ∀ x, |f x| ≤ B := by
  obtain ⟨M, c, hc, hb⟩ := hf
  refine ⟨M, fun x => (hb x).trans (mul_le_of_le_one_right (exp_bound_nonneg hb) ?_)⟩
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le (abs_nonneg x)))

theorem IsExpBounded.mul_bounded {f g : ℝ → ℝ} (hf : IsExpBounded f)
    (hg : ∃ B, ∀ x, |g x| ≤ B) : IsExpBounded fun x => g x * f x := by
  obtain ⟨M, c, hc, hb⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨B * M, c, hc, fun x => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul (hB x) (hb x) (abs_nonneg _) ((abs_nonneg _).trans (hB x))

theorem IsExpBounded.mul {f g : ℝ → ℝ} (hf : IsExpBounded f) (hg : IsExpBounded g) :
    IsExpBounded fun x => f x * g x :=
  hg.mul_bounded hf.bounded

theorem IsExpBounded.const_mul {f : ℝ → ℝ} (hf : IsExpBounded f) (a : ℝ) :
    IsExpBounded fun x => a * f x :=
  hf.mul_bounded (g := fun _ => a) ⟨|a|, fun _ => le_rfl⟩

theorem IsExpBounded.neg {f : ℝ → ℝ} (hf : IsExpBounded f) : IsExpBounded fun x => -f x := by
  obtain ⟨M, c, hc, hb⟩ := hf
  exact ⟨M, c, hc, fun x => by rw [abs_neg]; exact hb x⟩

theorem IsExpBounded.add {f g : ℝ → ℝ} (hf : IsExpBounded f) (hg : IsExpBounded g) :
    IsExpBounded fun x => f x + g x := by
  obtain ⟨M, c, hc, hb⟩ := hf
  obtain ⟨N, d, hd, hb'⟩ := hg
  have hM := exp_bound_nonneg hb
  have hN := exp_bound_nonneg hb'
  refine ⟨M + N, min c d, lt_min hc hd, fun x => ?_⟩
  have e1 : Real.exp (-(c * |x|)) ≤ Real.exp (-(min c d * |x|)) := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left c d) (abs_nonneg x)))
  have e2 : Real.exp (-(d * |x|)) ≤ Real.exp (-(min c d * |x|)) := Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right c d) (abs_nonneg x)))
  calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ M * Real.exp (-(c * |x|)) + N * Real.exp (-(d * |x|)) := add_le_add (hb x) (hb' x)
    _ ≤ (M + N) * Real.exp (-(min c d * |x|)) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left e1 hM) (mul_le_mul_of_nonneg_left e2 hN)

theorem IsExpBounded.sub {f g : ℝ → ℝ} (hf : IsExpBounded f) (hg : IsExpBounded g) :
    IsExpBounded fun x => f x - g x :=
  (hf.add hg.neg).congr fun x => by ring

theorem integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable fun x : ℝ => Real.exp (-(c * |x|)) := by
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(c * |x|))) (Iic 0) :=
    (integrableOn_exp_mul_Iic hc 0).congr_fun (fun x hx => by
      have hx' : x ≤ 0 := hx
      simp only [abs_of_nonpos hx', mul_neg, neg_neg]) measurableSet_Iic
  have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(c * |x|))) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun (fun x hx => by
      have hx' : (0 : ℝ) < x := hx
      simp only [abs_of_pos hx', neg_mul]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

theorem IsExpBounded.integrable {f : ℝ → ℝ} (hf : IsExpBounded f) (hfc : Continuous f) :
    Integrable f := by
  obtain ⟨M, c, hc, hb⟩ := hf
  exact ((integrable_exp_neg_mul_abs hc).const_mul M).mono' hfc.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb x)

/-- A continuous function with `|f x| ≤ A e^{-c |x|}` on `|x| ≥ R` is exponentially bounded. -/
theorem isExpBounded_of_tails {f : ℝ → ℝ} {R A c : ℝ} (hf : Continuous f) (hc : 0 < c)
    (ht : ∀ x, R ≤ |x| → |f x| ≤ A * Real.exp (-(c * |x|))) : IsExpBounded f := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max A 0 + max B 0 * Real.exp (c * R), c, hc, fun x => ?_⟩
  have hE : 0 < Real.exp (-(c * |x|)) := Real.exp_pos _
  have hB0 : 0 ≤ max B 0 * Real.exp (c * R) := mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
  by_cases hx : R ≤ |x|
  · calc |f x| ≤ A * Real.exp (-(c * |x|)) := ht x hx
      _ ≤ (max A 0 + max B 0 * Real.exp (c * R)) * Real.exp (-(c * |x|)) :=
        mul_le_mul_of_nonneg_right (by linarith [le_max_left A 0]) hE.le
  · rw [not_le] at hx
    have hxI : x ∈ Icc (-R) R := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have h1 : |f x| ≤ max B 0 := by
      have h := hB x hxI
      rw [Real.norm_eq_abs] at h
      exact h.trans (le_max_left _ _)
    have h2 : 1 ≤ Real.exp (c * R) * Real.exp (-(c * |x|)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc |f x| ≤ max B 0 := h1
      _ ≤ max B 0 * (Real.exp (c * R) * Real.exp (-(c * |x|))) :=
        le_mul_of_one_le_right (le_max_right _ _) h2
      _ ≤ (max A 0 + max B 0 * Real.exp (c * R)) * Real.exp (-(c * |x|)) := by
        rw [add_mul, ← mul_assoc]
        linarith [mul_nonneg (le_max_right A 0) hE.le]

/-- A continuous function bounded on `|x| ≥ R` is bounded on the line. -/
theorem bounded_of_tails {f : ℝ → ℝ} {R A : ℝ} (hf : Continuous f)
    (ht : ∀ x, R ≤ |x| → |f x| ≤ A) : ∃ B, ∀ x, |f x| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max A B, fun x => ?_⟩
  by_cases hx : R ≤ |x|
  · exact (ht x hx).trans (le_max_left _ _)
  · rw [not_le] at hx
    have hxI : x ∈ Icc (-R) R := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
    have h := hB x hxI
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_right _ _)

/-- On the right tail, where `G = κ`: `ψ₀(t) = ψ₀(x) e^{-κ (t - x)}` for `R ≤ x ≤ t`. -/
theorem groundProfile_tail_right {G : ℝ → ℝ} {κ R : ℝ} (hG : Continuous G)
    (hr : ∀ x, R ≤ x → G x = κ) {x t : ℝ} (hx : R ≤ x) (hxt : x ≤ t) :
    groundProfile G t = groundProfile G x * Real.exp (-(κ * (t - x))) := by
  have hc : ∫ s in x..t, G s = κ * (t - x) := by
    have e : ∫ s in x..t, G s = ∫ _ in x..t, κ := intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_le hxt] at hs
      exact hr s (hx.trans hs.1)
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [groundProfile, groundProfile, ← intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable 0 x) (hG.intervalIntegrable x t), hc, neg_add, Real.exp_add]

/-- On the left tail, where `G = -κ`: `ψ₀(t) = ψ₀(x) e^{-κ (x - t)}` for `t ≤ x ≤ -R`. -/
theorem groundProfile_tail_left {G : ℝ → ℝ} {κ R : ℝ} (hG : Continuous G)
    (hl : ∀ x, x ≤ -R → G x = -κ) {x t : ℝ} (hx : x ≤ -R) (htx : t ≤ x) :
    groundProfile G t = groundProfile G x * Real.exp (-(κ * (x - t))) := by
  have hc : ∫ s in x..t, G s = κ * (x - t) := by
    have e : ∫ s in x..t, G s = ∫ _ in x..t, -κ := intervalIntegral.integral_congr fun s hs => by
      rw [uIcc_of_ge htx] at hs
      exact hl s (hs.2.trans hx)
    rw [e, intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [groundProfile, groundProfile, ← intervalIntegral.integral_add_adjacent_intervals
    (hG.intervalIntegrable 0 x) (hG.intervalIntegrable x t), hc, neg_add, Real.exp_add]

theorem isExpBounded_groundProfile {G : ℝ → ℝ} {κ R : ℝ} (hG : Continuous G) (hκ : 0 < κ)
    (hR : 0 ≤ R) (hr : ∀ x, R ≤ x → G x = κ) (hl : ∀ x, x ≤ -R → G x = -κ) :
    IsExpBounded (groundProfile G) := by
  refine isExpBounded_of_tails (continuous_groundProfile hG) hκ (R := R)
    (A := (groundProfile G R + groundProfile G (-R)) * Real.exp (κ * R)) fun x hx => ?_
  have h1 := groundProfile_pos G R
  have h2 := groundProfile_pos G (-R)
  rw [abs_of_pos (groundProfile_pos G x)]
  rcases le_abs'.mp hx with h | h
  · rw [groundProfile_tail_left hG hl (le_refl (-R)) h, abs_of_nonpos (by linarith : x ≤ 0)]
    have hE : Real.exp (-(κ * (-R - x))) = Real.exp (κ * R) * Real.exp (-(κ * -x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hE]
    have h3 : 0 < Real.exp (κ * R) * Real.exp (-(κ * -x)) := by positivity
    nlinarith
  · rw [groundProfile_tail_right hG hr (le_refl R) h, abs_of_nonneg (by linarith : 0 ≤ x)]
    have hE : Real.exp (-(κ * (x - R))) = Real.exp (κ * R) * Real.exp (-(κ * x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hE]
    have h3 : 0 < Real.exp (κ * R) * Real.exp (-(κ * x)) := by positivity
    nlinarith

/-- A solution with the decaying tails `ψ' = μ ψ` on `x ≤ -R` and `ψ' = -μ ψ` on `x ≥ R`, and
its derivative, are exponentially bounded. -/
theorem isExpBounded_of_tail_eqs {ψ dψ : ℝ → ℝ} {μ R : ℝ} (hμ : 0 < μ) (hR : 0 ≤ R)
    (h1 : ∀ x, HasDerivAt ψ (dψ x) x) (hdc : Continuous dψ)
    (hl : ∀ x, x ≤ -R → dψ x = μ * ψ x) (hr : ∀ x, R ≤ x → dψ x = -(μ * ψ x)) :
    IsExpBounded ψ ∧ IsExpBounded dψ := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  have ht : ∀ x, R ≤ |x| →
      |ψ x| ≤ (|ψ R| + |ψ (-R)|) * Real.exp (μ * R) * Real.exp (-(μ * |x|)) := by
    intro x hx
    have hR1 : 0 ≤ |ψ R| := abs_nonneg _
    have hR2 : 0 ≤ |ψ (-R)| := abs_nonneg _
    have hpos : 0 < Real.exp (μ * R) * Real.exp (-(μ * |x|)) := by positivity
    rcases le_abs'.mp hx with h | h
    · have e := tail_left_eq h1 hl x h
      have ea : |ψ x| * Real.exp (μ * (-R - x)) = |ψ (-R)| := by
        rw [← e, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hE : Real.exp (μ * (-R - x)) * (Real.exp (μ * R) * Real.exp (-(μ * |x|))) = 1 := by
        rw [abs_of_nonpos (by linarith : x ≤ 0), ← Real.exp_add, ← Real.exp_add,
          show μ * (-R - x) + (μ * R + -(μ * -x)) = 0 by ring, Real.exp_zero]
      have hx' : |ψ x| = |ψ (-R)| * (Real.exp (μ * R) * Real.exp (-(μ * |x|))) := by
        rw [← ea]
        linear_combination (-|ψ x|) * hE
      rw [hx']
      nlinarith
    · have e := tail_right_eq h1 hr x h
      have ea : |ψ x| * Real.exp (μ * (x - R)) = |ψ R| := by
        rw [← e, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hE : Real.exp (μ * (x - R)) * (Real.exp (μ * R) * Real.exp (-(μ * |x|))) = 1 := by
        rw [abs_of_nonneg (by linarith : 0 ≤ x), ← Real.exp_add, ← Real.exp_add,
          show μ * (x - R) + (μ * R + -(μ * x)) = 0 by ring, Real.exp_zero]
      have hx' : |ψ x| = |ψ R| * (Real.exp (μ * R) * Real.exp (-(μ * |x|))) := by
        rw [← ea]
        linear_combination (-|ψ x|) * hE
      rw [hx']
      nlinarith
  refine ⟨isExpBounded_of_tails hψc hμ ht, isExpBounded_of_tails hdc hμ (R := R)
    (A := μ * ((|ψ R| + |ψ (-R)|) * Real.exp (μ * R))) fun x hx => ?_⟩
  have hdx : |dψ x| = μ * |ψ x| := by
    rcases le_abs'.mp hx with h | h
    · rw [hl x h, abs_mul, abs_of_pos hμ]
    · rw [hr x h, abs_neg, abs_mul, abs_of_pos hμ]
  rw [hdx, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ht x hx) hμ.le

/-- On the right tail: `|z x| ≤ M / (κ + c) · e^{-c x}` for `x ≥ R`. -/
theorem abs_adjointInverse_le_right {G u : ℝ → ℝ} {κ R M c : ℝ} (hG : Continuous G)
    (hκ : 0 < κ) (hc : 0 < c) (hR : 0 ≤ R) (hr : ∀ x, R ≤ x → G x = κ)
    (hb : ∀ x, |u x| ≤ M * Real.exp (-(c * |x|))) (x : ℝ) (hx : R ≤ x) :
    |adjointInverse G u x| ≤ M / (κ + c) * Real.exp (-(c * x)) := by
  have hx0 : 0 ≤ x := hR.trans hx
  have hkc : -(κ + c) < 0 := by linarith
  have hcongr : EqOn (fun t => groundProfile G t * u t)
      (fun t => groundProfile G x * (Real.exp (-(κ * (t - x))) * u t)) (Ioi x) := fun t ht => by
    simp only
    rw [groundProfile_tail_right hG hr hx (le_of_lt ht)]
    ring
  have hz : adjointInverse G u x = ∫ t in Ioi x, Real.exp (-(κ * (t - x))) * u t := by
    rw [adjointInverse, setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      ← mul_assoc, inv_mul_cancel₀ (groundProfile_pos G x).ne', one_mul]
  have hgi : IntegrableOn (fun t => M * Real.exp (κ * x) * Real.exp (-(κ + c) * t)) (Ioi x) :=
    Integrable.const_mul (integrableOn_exp_mul_Ioi hkc x) _
  have hpt : ∀ t ∈ Ioi x, ‖Real.exp (-(κ * (t - x))) * u t‖ ≤
      M * Real.exp (κ * x) * Real.exp (-(κ + c) * t) := fun t ht => by
    have ht0 : 0 ≤ t := hx0.trans (le_of_lt ht)
    have hbt := hb t
    rw [abs_of_nonneg ht0] at hbt
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hE : Real.exp (-(κ * (t - x))) * Real.exp (-(c * t)) =
        Real.exp (κ * x) * Real.exp (-(κ + c) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-(κ * (t - x))) * |u t| ≤
          Real.exp (-(κ * (t - x))) * (M * Real.exp (-(c * t))) :=
          mul_le_mul_of_nonneg_left hbt (Real.exp_pos _).le
      _ = M * Real.exp (κ * x) * Real.exp (-(κ + c) * t) := by
          rw [mul_left_comm, hE, ← mul_assoc]
  have hle := norm_integral_le_of_norm_le hgi (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
  rw [integral_const_mul, integral_exp_mul_Ioi hkc] at hle
  rw [hz, ← Real.norm_eq_abs]
  refine hle.trans (le_of_eq ?_)
  have hE2 : Real.exp (κ * x) * Real.exp (-(κ + c) * x) = Real.exp (-(c * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [neg_div_neg_eq, ← hE2]
  ring

/-- On the left tail, for `∫ ψ₀ u = 0`: `|z x| ≤ M / (κ + c) · e^{c x}` for `x ≤ -R`. -/
theorem abs_adjointInverse_le_left {G u : ℝ → ℝ} {κ R M c : ℝ} (hG : Continuous G)
    (hκ : 0 < κ) (hc : 0 < c) (hR : 0 ≤ R) (hl : ∀ x, x ≤ -R → G x = -κ)
    (hb : ∀ x, |u x| ≤ M * Real.exp (-(c * |x|)))
    (hi : Integrable fun t => groundProfile G t * u t)
    (horth : ∫ t, groundProfile G t * u t = 0) (x : ℝ) (hx : x ≤ -R) :
    |adjointInverse G u x| ≤ M / (κ + c) * Real.exp (c * x) := by
  have hx0 : x ≤ 0 := by linarith
  have hkc : 0 < κ + c := by linarith
  have hsplit : ∫ t in Ioi x, groundProfile G t * u t =
      -∫ t in Iic x, groundProfile G t * u t := by
    have h := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
    rw [horth] at h
    linarith
  have hcongr : EqOn (fun t => groundProfile G t * u t)
      (fun t => groundProfile G x * (Real.exp (-(κ * (x - t))) * u t)) (Iic x) := fun t ht => by
    simp only
    rw [groundProfile_tail_left hG hl hx ht]
    ring
  have hz : adjointInverse G u x = -∫ t in Iic x, Real.exp (-(κ * (x - t))) * u t := by
    rw [adjointInverse, hsplit, setIntegral_congr_fun measurableSet_Iic hcongr,
      integral_const_mul, mul_neg, ← mul_assoc, inv_mul_cancel₀ (groundProfile_pos G x).ne',
      one_mul]
  have hgi : IntegrableOn (fun t => M * Real.exp (-(κ * x)) * Real.exp ((κ + c) * t)) (Iic x) :=
    Integrable.const_mul (integrableOn_exp_mul_Iic hkc x) _
  have hpt : ∀ t ∈ Iic x, ‖Real.exp (-(κ * (x - t))) * u t‖ ≤
      M * Real.exp (-(κ * x)) * Real.exp ((κ + c) * t) := fun t ht => by
    have ht0 : t ≤ 0 := (show t ≤ x from ht).trans hx0
    have hbt := hb t
    rw [abs_of_nonpos ht0] at hbt
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hE : Real.exp (-(κ * (x - t))) * Real.exp (-(c * -t)) =
        Real.exp (-(κ * x)) * Real.exp ((κ + c) * t) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-(κ * (x - t))) * |u t| ≤
          Real.exp (-(κ * (x - t))) * (M * Real.exp (-(c * -t))) :=
          mul_le_mul_of_nonneg_left hbt (Real.exp_pos _).le
      _ = M * Real.exp (-(κ * x)) * Real.exp ((κ + c) * t) := by
          rw [mul_left_comm, hE, ← mul_assoc]
  have hle := norm_integral_le_of_norm_le hgi (ae_restrict_of_forall_mem measurableSet_Iic hpt)
  rw [integral_const_mul, integral_exp_mul_Iic hkc] at hle
  rw [hz, abs_neg, ← Real.norm_eq_abs]
  refine hle.trans (le_of_eq ?_)
  have hE2 : Real.exp (-(κ * x)) * Real.exp ((κ + c) * x) = Real.exp (c * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← hE2]
  ring

/-- The inverse of `A*` keeps the decaying class: for `u` continuous, exponentially bounded and
`ψ₀`-orthogonal, `(z, G z - u)` is decaying. -/
theorem isDecaying_adjointInverse {G u : ℝ → ℝ} {κ R : ℝ} (hG : Continuous G) (hκ : 0 < κ)
    (hR : 0 ≤ R) (hr : ∀ x, R ≤ x → G x = κ) (hl : ∀ x, x ≤ -R → G x = -κ)
    (hu : Continuous u) (hb : IsExpBounded u) (horth : ∫ t, groundProfile G t * u t = 0) :
    IsDecaying (adjointInverse G u) fun x => G x * adjointInverse G u x - u x := by
  have hi : Integrable fun t => groundProfile G t * u t :=
    ((isExpBounded_groundProfile hG hκ hR hr hl).mul hb).integrable
      ((continuous_groundProfile hG).mul hu)
  have hd := hasDerivAt_adjointInverse hG hu hi
  have hzc : Continuous (adjointInverse G u) :=
    continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  obtain ⟨M, c, hc, hbu⟩ := hb
  have hzb : IsExpBounded (adjointInverse G u) := by
    refine isExpBounded_of_tails hzc hc (R := R) (A := M / (κ + c)) fun x hx => ?_
    rcases le_abs'.mp hx with h | h
    · rw [abs_of_nonpos (by linarith : x ≤ 0), show -(c * -x) = c * x by ring]
      exact abs_adjointInverse_le_left hG hκ hc hR hl hbu hi horth x h
    · rw [abs_of_nonneg (by linarith : 0 ≤ x)]
      exact abs_adjointInverse_le_right hG hκ hc hR hr hbu x h
  obtain ⟨K, hK⟩ := bounded_of_tails hG (R := R) (A := κ) fun x hx => by
    rcases le_abs'.mp hx with h | h
    · rw [hl x h, abs_neg, abs_of_pos hκ]
    · rw [hr x h, abs_of_pos hκ]
  exact ⟨hd, (hG.mul hzc).sub hu, hzb, (hzb.mul_bounded ⟨K, hK⟩).sub ⟨M, c, hc, hbu⟩⟩


/-!
## The gap step of the descent

`G` solves `G' = V - κ² + G²` on the line, `G = -κ` on `x ≤ -R` and `G = κ` on `x ≥ R`;
`A = d/dx + G`, `A* = -d/dx + G`, `ψ₀ = exp (-∫₀ˣ G)`, and the partner potential is
`Ṽ = V - 2 (V - κ² + G²)`. On the decaying class (`IsDecaying`) with the form
`Q_W (u) = ∫ (u'² - W u²)`:

* `integral_sq_factor_eq_form`: `‖A u‖² = Q_V (u) + κ² ‖u‖²`;
* `integral_sq_adjoint_factor_eq_form`: `‖A* z‖² = Q_Ṽ (z) + κ² ‖z‖²`;
* `integral_mul_factor_eq`: `∫ z A u = ‖u‖²` for `A* z = u`;
* `integral_adjoint_state_mul`: `∫ (A* φ) u = (κ² - ν²) ∫ φ z` for a level `ν` of `Ṽ`;
* `ne_of_isBoundState_partner`: `κ` is not a level of `Ṽ`;
* `neg_sq_mul_le_form`, `form_gap_of_le`: `Q_V (u) ≥ -κ² ‖u‖²`;
* `form_gap_descent`: if `Q_Ṽ ≥ -m² ‖·‖²` on the decaying functions orthogonal to a set `S` of
  levels of `Ṽ`, and `0 ≤ m ≤ κ`, then `Q_V ≥ -m² ‖·‖²` on the decaying functions orthogonal to
  `ψ₀` and to `A* φ` for `φ ∈ S`.
-/

theorem IsExpBounded.sq {f : ℝ → ℝ} (hf : IsExpBounded f) : IsExpBounded fun x => f x ^ 2 :=
  (hf.mul hf).congr fun x => (pow_two (f x)).symm

theorem IsDecaying.continuous {u du : ℝ → ℝ} (h : IsDecaying u du) : Continuous u :=
  continuous_iff_continuousAt.2 fun x => (h.1 x).continuousAt

/-- The integral of the derivative of a decaying function vanishes. -/
theorem IsDecaying.integral_deriv {u du : ℝ → ℝ} (h : IsDecaying u du) : ∫ x, du x = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable h.1 (h.2.2.2.integrable h.2.1)
    (h.2.2.1.integrable h.continuous)

theorem IsDecaying.add {u du v dv : ℝ → ℝ} (hu : IsDecaying u du) (hv : IsDecaying v dv) :
    IsDecaying (fun x => u x + v x) fun x => du x + dv x :=
  ⟨fun x => (hu.1 x).add (hv.1 x), hu.2.1.add hv.2.1, hu.2.2.1.add hv.2.2.1,
    hu.2.2.2.add hv.2.2.2⟩

theorem IsDecaying.neg {u du : ℝ → ℝ} (hu : IsDecaying u du) :
    IsDecaying (fun x => -u x) fun x => -du x :=
  ⟨fun x => (hu.1 x).neg, hu.2.1.neg, hu.2.2.1.neg, hu.2.2.2.neg⟩

/-- The product with a bounded function whose derivative is continuous and bounded. -/
theorem IsDecaying.mul_left {u du g dg : ℝ → ℝ} (hu : IsDecaying u du)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : Continuous dg) (hgb : ∃ B, ∀ x, |g x| ≤ B)
    (hdgb : ∃ B, ∀ x, |dg x| ≤ B) :
    IsDecaying (fun x => g x * u x) fun x => dg x * u x + g x * du x :=
  ⟨fun x => (hg x).mul (hu.1 x), (hdg.mul hu.continuous).add
    ((continuous_iff_continuousAt.2 fun x => (hg x).continuousAt).mul hu.2.1),
    hu.2.2.1.mul_bounded hgb, (hu.2.2.1.mul_bounded hdgb).add (hu.2.2.2.mul_bounded hgb)⟩

theorem IsDecaying.mul {u du v dv : ℝ → ℝ} (hu : IsDecaying u du) (hv : IsDecaying v dv) :
    IsDecaying (fun x => u x * v x) fun x => du x * v x + u x * dv x :=
  hv.mul_left hu.1 hu.2.1 hu.2.2.1.bounded hu.2.2.2.bounded

/-- `f = g + c h'` with `h` decaying: `∫ f = ∫ g`. -/
theorem integral_eq_of_eq_add_deriv {f g h dh : ℝ → ℝ} (hg : Integrable g)
    (hh : IsDecaying h dh) (c : ℝ) (hf : ∀ x, f x = g x + c * dh x) :
    ∫ x, f x = ∫ x, g x := by
  have hdi : Integrable dh := hh.2.2.2.integrable hh.2.1
  rw [show f = fun x => g x + c * dh x from funext hf, integral_add hg (hdi.const_mul c),
    integral_const_mul, hh.integral_deriv, mul_zero, add_zero]

theorem bounded_of_support {f : ℝ → ℝ} {R : ℝ} (hf : Continuous f)
    (h : ∀ x, R ≤ |x| → f x = 0) : ∃ B, ∀ x, |f x| ≤ B :=
  bounded_of_tails hf (A := 0) fun x hx => by rw [h x hx, abs_zero]

/-- `G`, `V`, `G' = V - κ² + G²` and `Ṽ` are bounded. -/
theorem riccati_bounds {V G : ℝ → ℝ} {κ R : ℝ} (hVc : Continuous V)
    (hVR : ∀ x, R ≤ |x| → V x = 0) (hG : ∀ x, HasDerivAt G (V x - κ ^ 2 + G x ^ 2) x)
    (hGt : ∀ x, R ≤ |x| → G x ^ 2 = κ ^ 2) :
    Continuous G ∧ (∃ B, ∀ x, |V x| ≤ B) ∧ (∃ B, ∀ x, |G x| ≤ B) ∧
      (∃ B, ∀ x, |V x - κ ^ 2 + G x ^ 2| ≤ B) ∧
      ∃ B, ∀ x, |V x - 2 * (V x - κ ^ 2 + G x ^ 2)| ≤ B := by
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
  refine ⟨hGc, bounded_of_support hVc hVR,
    bounded_of_tails hGc (A := |κ|) fun x hx => sq_le_sq.mp (hGt x hx).le,
    bounded_of_support (R := R) (by fun_prop) fun x hx => ?_,
    bounded_of_support (R := R) (by fun_prop) fun x hx => ?_⟩
  · rw [hVR x hx, hGt x hx]
    ring
  · rw [hVR x hx, hGt x hx]
    ring

section Factor

variable {V G : ℝ → ℝ} {κ R : ℝ}

/-- `‖u' + G u‖² = Q_V (u) + κ² ‖u‖²`. -/
theorem integral_sq_factor_eq_form (hVc : Continuous V) (hVR : ∀ x, R ≤ |x| → V x = 0)
    (hG : ∀ x, HasDerivAt G (V x - κ ^ 2 + G x ^ 2) x)
    (hGt : ∀ x, R ≤ |x| → G x ^ 2 = κ ^ 2) {u du : ℝ → ℝ} (hu : IsDecaying u du) :
    ∫ x, (du x + G x * u x) ^ 2 = (∫ x, (du x ^ 2 - V x * u x ^ 2)) + κ ^ 2 * ∫ x, u x ^ 2 := by
  obtain ⟨hGc, hVb, hGb, hdb, -⟩ := riccati_bounds hVc hVR hG hGt
  have huc := hu.continuous
  have hduc := hu.2.1
  have hp := (hu.mul hu).mul_left (dg := fun x => V x - κ ^ 2 + G x ^ 2) hG (by fun_prop) hGb hdb
  have hi1 : Integrable fun x => du x ^ 2 - V x * u x ^ 2 :=
    (hu.2.2.2.sq.sub (hu.2.2.1.sq.mul_bounded hVb)).integrable (by fun_prop)
  have hi2 : Integrable fun x => u x ^ 2 := hu.2.2.1.sq.integrable (by fun_prop)
  rw [integral_eq_of_eq_add_deriv (f := fun x => (du x + G x * u x) ^ 2)
    (g := fun x => (du x ^ 2 - V x * u x ^ 2) + κ ^ 2 * u x ^ 2) (hi1.add (hi2.const_mul _)) hp 1
    fun x => by ring, integral_add hi1 (hi2.const_mul _), integral_const_mul]

/-- `‖-z' + G z‖² = Q_Ṽ (z) + κ² ‖z‖²`. -/
theorem integral_sq_adjoint_factor_eq_form (hVc : Continuous V)
    (hVR : ∀ x, R ≤ |x| → V x = 0) (hG : ∀ x, HasDerivAt G (V x - κ ^ 2 + G x ^ 2) x)
    (hGt : ∀ x, R ≤ |x| → G x ^ 2 = κ ^ 2) {z dz : ℝ → ℝ} (hz : IsDecaying z dz) :
    ∫ x, (-dz x + G x * z x) ^ 2 =
      (∫ x, (dz x ^ 2 - (V x - 2 * (V x - κ ^ 2 + G x ^ 2)) * z x ^ 2)) + κ ^ 2 * ∫ x, z x ^ 2 := by
  obtain ⟨hGc, -, hGb, hdb, hWb⟩ := riccati_bounds hVc hVR hG hGt
  have hzc := hz.continuous
  have hdzc := hz.2.1
  have hp := (hz.mul hz).mul_left (dg := fun x => V x - κ ^ 2 + G x ^ 2) hG (by fun_prop) hGb hdb
  have hi1 : Integrable fun x => dz x ^ 2 - (V x - 2 * (V x - κ ^ 2 + G x ^ 2)) * z x ^ 2 :=
    (hz.2.2.2.sq.sub (hz.2.2.1.sq.mul_bounded hWb)).integrable (by fun_prop)
  have hi2 : Integrable fun x => z x ^ 2 := hz.2.2.1.sq.integrable (by fun_prop)
  rw [integral_eq_of_eq_add_deriv (f := fun x => (-dz x + G x * z x) ^ 2)
    (g := fun x => (dz x ^ 2 - (V x - 2 * (V x - κ ^ 2 + G x ^ 2)) * z x ^ 2) + κ ^ 2 * z x ^ 2)
    (hi1.add (hi2.const_mul _)) hp (-1) fun x => by ring, integral_add hi1 (hi2.const_mul _),
    integral_const_mul]

/-- For `z' = G z - u`, that is `A* z = u`: `∫ z (u' + G u) = ‖u‖²`. -/
theorem integral_mul_factor_eq {u du z : ℝ → ℝ} (hu : IsDecaying u du)
    (hz : IsDecaying z fun x => G x * z x - u x) :
    ∫ x, z x * (du x + G x * u x) = ∫ x, u x ^ 2 := by
  have huc := hu.continuous
  exact integral_eq_of_eq_add_deriv (hu.2.2.1.sq.integrable (by fun_prop)) (hz.mul hu) 1
    fun x => by ring

/-- For a level `ν` of `Ṽ` with state `φ` and `z' = G z - u`:
`∫ (-φ' + G φ) u = (κ² - ν²) ∫ φ z`. -/
theorem integral_adjoint_state_mul (hVc : Continuous V) (hVR : ∀ x, R ≤ |x| → V x = 0)
    (hG : ∀ x, HasDerivAt G (V x - κ ^ 2 + G x ^ 2) x)
    (hGt : ∀ x, R ≤ |x| → G x ^ 2 = κ ^ 2) (hR : 0 ≤ R) {φ : ℝ → ℝ} {ν : ℝ}
    (hφ : IsBoundState (fun x => V x - 2 * (V x - κ ^ 2 + G x ^ 2)) R ν φ) {z u : ℝ → ℝ}
    (hz : IsDecaying z fun x => G x * z x - u x) :
    ∫ x, (-deriv φ x + G x * φ x) * u x = (κ ^ 2 - ν ^ 2) * ∫ x, φ x * z x := by
  obtain ⟨hν, -, dφ, h1, h2, hl, hr⟩ := hφ
  obtain ⟨hGc, hVb, hGb, hdb, -⟩ := riccati_bounds hVc hVR hG hGt
  have hdc : Continuous dφ := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  obtain ⟨hb1, hb2⟩ := isExpBounded_of_tail_eqs hν hR h1 hdc hl hr
  have hνb : ∃ B, ∀ x, |ν ^ 2 - (V x - 2 * (V x - κ ^ 2 + G x ^ 2))| ≤ B :=
    bounded_of_tails (by fun_prop) (A := ν ^ 2) fun x hx => by
      rw [hVR x hx, hGt x hx, show ν ^ 2 - (0 - 2 * (0 - κ ^ 2 + κ ^ 2)) = ν ^ 2 by ring,
        abs_of_nonneg (sq_nonneg ν)]
  have hp1 : IsDecaying φ dφ := ⟨h1, hdc, hb1, hb2⟩
  have hp2 : IsDecaying dφ fun x => (ν ^ 2 - (V x - 2 * (V x - κ ^ 2 + G x ^ 2))) * φ x :=
    ⟨h2, by fun_prop, hb2, hb1.mul_bounded hνb⟩
  have hw := hp2.neg.add (hp1.mul_left (dg := fun x => V x - κ ^ 2 + G x ^ 2) hG
    (by fun_prop) hGb hdb)
  have hzc := hz.continuous
  have hi : Integrable fun x => (κ ^ 2 - ν ^ 2) * (φ x * z x) :=
    ((hb1.mul hz.2.2.1).integrable (by fun_prop)).const_mul _
  have e := integral_eq_of_eq_add_deriv (f := fun x => (-dφ x + G x * φ x) * u x) hi
    (hw.mul hz) (-1) fun x => by ring
  have hd : ∀ x, deriv φ x = dφ x := fun x => (h1 x).deriv
  simp only [hd]
  rw [e, integral_const_mul]

/-- `κ` is not a level of the partner potential: `A* φ = 0` would make `φ ψ₀` constant. -/
theorem ne_of_isBoundState_partner (hκ : 0 < κ) (hR : 0 ≤ R) (hVc : Continuous V)
    (hVR : ∀ x, R ≤ |x| → V x = 0) (hG : ∀ x, HasDerivAt G (V x - κ ^ 2 + G x ^ 2) x)
    (hr : ∀ x, R ≤ x → G x = κ) (hl : ∀ x, x ≤ -R → G x = -κ) {φ : ℝ → ℝ} {ν : ℝ}
    (hφ : IsBoundState (fun x => V x - 2 * (V x - κ ^ 2 + G x ^ 2)) R ν φ) : ν ≠ κ := by
  intro hνκ
  subst hνκ
  have hGt : ∀ x, R ≤ |x| → G x ^ 2 = ν ^ 2 := fun x hx => by
    rcases le_abs'.mp hx with h | h
    · rw [hl x h]
      ring
    · rw [hr x h]
  have hφ' := hφ
  obtain ⟨hν, ⟨x0, hx0⟩, dφ, h1, h2, hl', hr'⟩ := hφ'
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hG x).continuousAt
  have hdc : Continuous dφ := continuous_iff_continuousAt.2 fun x => (h2 x).continuousAt
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt
  obtain ⟨hb1, hb2⟩ := isExpBounded_of_tail_eqs hν hR h1 hdc hl' hr'
  have hz : IsDecaying φ fun x => G x * φ x - (-dφ x + G x * φ x) :=
    ⟨fun x => (h1 x).congr_deriv (by ring), by fun_prop, hb1,
      hb2.congr fun x => by ring⟩
  have e := integral_adjoint_state_mul hVc hVR hG hGt hR hφ hz
  rw [sub_self, zero_mul] at e
  have hd : ∀ x, deriv φ x = dφ x := fun x => (h1 x).deriv
  simp only [hd] at e
  have hwc : Continuous fun x => (-dφ x + G x * φ x) * (-dφ x + G x * φ x) := by fun_prop
  obtain ⟨B, hB⟩ := riccati_bounds hVc hVR hG hGt |>.2.2.1
  have hwb : IsExpBounded fun x => -dφ x + G x * φ x := hb2.neg.add (hb1.mul_bounded ⟨B, hB⟩)
  have hae := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg _)
    ((hwb.mul hwb).integrable hwc)).mp e
  have hw0 := (hwc.ae_eq_iff_eq volume continuous_const).mp hae
  have hw : ∀ x, dφ x = G x * φ x := fun x => by
    have h : (-dφ x + G x * φ x) * (-dφ x + G x * φ x) = 0 := congrFun hw0 x
    have h' := mul_self_eq_zero.mp h
    linarith
  have hR0 : φ R = 0 := by
    have h := hr' R le_rfl
    rw [hw R, hr R le_rfl] at h
    nlinarith
  have hc : ∀ x, HasDerivAt (fun y => φ y * groundProfile G y) 0 x := fun x =>
    ((h1 x).mul (hasDerivAt_groundProfile hGc x)).congr_deriv (by rw [hw x]; ring)
  have hconst := is_const_of_deriv_eq_zero (fun x => (hc x).differentiableAt)
    fun x => (hc x).deriv
  have h0 := hconst x0 R
  simp only [hR0, zero_mul] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact hx0 h
  · exact (groundProfile_pos G x0).ne' h

/-- `Q_V (u) ≥ -κ² ‖u‖²` on the decaying class. -/
theorem neg_sq_mul_le_form (hVc : Continuous V) (hVR : ∀ x, R ≤ |x| → V x = 0)
    (hG : ∀ x, HasDerivAt G (V x - κ ^ 2 + G x ^ 2) x)
    (hGt : ∀ x, R ≤ |x| → G x ^ 2 = κ ^ 2) {u du : ℝ → ℝ} (hu : IsDecaying u du) :
    -(κ ^ 2 * ∫ x, u x ^ 2) ≤ ∫ x, (du x ^ 2 - V x * u x ^ 2) := by
  have e := integral_sq_factor_eq_form hVc hVR hG hGt hu
  have h : 0 ≤ ∫ x, (du x + G x * u x) ^ 2 := integral_nonneg fun x => sq_nonneg _
  linarith

/-- For `κ ≤ m`: `Q_V (u) ≥ -m² ‖u‖²` on the decaying class. -/
theorem form_gap_of_le (hκ : 0 < κ) (hVc : Continuous V) (hVR : ∀ x, R ≤ |x| → V x = 0)
    (hG : ∀ x, HasDerivAt G (V x - κ ^ 2 + G x ^ 2) x)
    (hGt : ∀ x, R ≤ |x| → G x ^ 2 = κ ^ 2) {m : ℝ} (hm : κ ≤ m) {u du : ℝ → ℝ}
    (hu : IsDecaying u du) :
    -(m ^ 2 * ∫ x, u x ^ 2) ≤ ∫ x, (du x ^ 2 - V x * u x ^ 2) := by
  have h := neg_sq_mul_le_form hVc hVR hG hGt hu
  have hX : 0 ≤ ∫ x, u x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hm2 : κ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hκ.le hm 2
  nlinarith

/-- The gap step of the descent: a gap `-m²` of `Ṽ` on the decaying functions orthogonal to
a set `S` of its levels gives the gap `-m²` of `V` on the decaying functions orthogonal to
`ψ₀` and to `A* φ`, `φ ∈ S`, for `0 ≤ m ≤ κ`. -/
theorem form_gap_descent (hκ : 0 < κ) (hR : 0 ≤ R) (hVc : Continuous V)
    (hVR : ∀ x, R ≤ |x| → V x = 0) (hG : ∀ x, HasDerivAt G (V x - κ ^ 2 + G x ^ 2) x)
    (hr : ∀ x, R ≤ x → G x = κ) (hl : ∀ x, x ≤ -R → G x = -κ) {m : ℝ} (hm : 0 ≤ m)
    (hmκ : m ≤ κ) (S : Set (ℝ → ℝ))
    (hS : ∀ φ ∈ S, ∃ ν, IsBoundState (fun x => V x - 2 * (V x - κ ^ 2 + G x ^ 2)) R ν φ)
    (hgap : ∀ z dz, IsDecaying z dz → (∀ φ ∈ S, ∫ x, φ x * z x = 0) →
      -(m ^ 2 * ∫ x, z x ^ 2) ≤ ∫ x, (dz x ^ 2 - (V x - 2 * (V x - κ ^ 2 + G x ^ 2)) * z x ^ 2))
    {u du : ℝ → ℝ} (hu : IsDecaying u du) (h0 : ∫ x, groundProfile G x * u x = 0)
    (horth : ∀ φ ∈ S, ∫ x, (-deriv φ x + G x * φ x) * u x = 0) :
    -(m ^ 2 * ∫ x, u x ^ 2) ≤ ∫ x, (du x ^ 2 - V x * u x ^ 2) := by
  have hGt : ∀ x, R ≤ |x| → G x ^ 2 = κ ^ 2 := fun x hx => by
    rcases le_abs'.mp hx with h | h
    · rw [hl x h]
      ring
    · rw [hr x h]
  obtain ⟨hGc, -, hGb, -, -⟩ := riccati_bounds hVc hVR hG hGt
  have hz := isDecaying_adjointInverse hGc hκ hR hr hl hu.continuous hu.2.2.1 h0
  have hzS : ∀ φ ∈ S, ∫ x, φ x * adjointInverse G u x = 0 := fun φ hφS => by
    obtain ⟨ν, hφ⟩ := hS φ hφS
    have hνκ := ne_of_isBoundState_partner hκ hR hVc hVR hG hr hl hφ
    have e := integral_adjoint_state_mul hVc hVR hG hGt hR hφ hz
    rw [horth φ hφS] at e
    have hne : κ ^ 2 - ν ^ 2 ≠ 0 := fun h => by
      apply hνκ
      have h' : (ν - κ) * (ν + κ) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h' with h1 | h1
      · linarith
      · linarith [hφ.1]
    exact (mul_eq_zero.mp e.symm).resolve_left hne
  have hIH := hgap _ _ hz hzS
  have e1 := integral_sq_factor_eq_form hVc hVR hG hGt hu
  have e2 := integral_sq_adjoint_factor_eq_form hVc hVR hG hGt hz
  have e2' : ∫ x, (-(G x * adjointInverse G u x - u x) + G x * adjointInverse G u x) ^ 2 =
      ∫ x, u x ^ 2 := integral_congr_ae (Eventually.of_forall fun x => by
        simp only
        ring)
  have e3 := integral_mul_factor_eq hu hz
  have huc := hu.continuous
  have hduc := hu.2.1
  have hzc := hz.continuous
  have ha : IsExpBounded fun x => du x + G x * u x := hu.2.2.2.add (hu.2.2.1.mul_bounded hGb)
  have hz2 : Integrable fun x => adjointInverse G u x ^ 2 :=
    hz.2.2.1.sq.integrable (by fun_prop)
  have hza : Integrable fun x => adjointInverse G u x * (du x + G x * u x) :=
    (hz.2.2.1.mul ha).integrable (by fun_prop)
  have ha2 : Integrable fun x => (du x + G x * u x) ^ 2 := ha.sq.integrable (by fun_prop)
  set s := κ ^ 2 - m ^ 2 with hs_def
  have hs : 0 ≤ s := by
    have := pow_le_pow_left₀ hm hmκ 2
    linarith
  have hexp : ∫ x, (s * adjointInverse G u x - (du x + G x * u x)) ^ 2 =
      s ^ 2 * (∫ x, adjointInverse G u x ^ 2) -
        2 * s * (∫ x, adjointInverse G u x * (du x + G x * u x)) +
        ∫ x, (du x + G x * u x) ^ 2 := by
    have e : (fun x => (s * adjointInverse G u x - (du x + G x * u x)) ^ 2) = fun x =>
        (s ^ 2 * adjointInverse G u x ^ 2 -
          2 * s * (adjointInverse G u x * (du x + G x * u x))) + (du x + G x * u x) ^ 2 :=
      funext fun x => by ring
    have hi3 : Integrable fun x => s ^ 2 * adjointInverse G u x ^ 2 -
        2 * s * (adjointInverse G u x * (du x + G x * u x)) :=
      (hz2.const_mul _).sub (hza.const_mul _)
    rw [e, integral_add hi3 ha2,
      integral_sub (hz2.const_mul _) (hza.const_mul _), integral_const_mul, integral_const_mul]
  have hsq : 0 ≤ ∫ x, (s * adjointInverse G u x - (du x + G x * u x)) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hsN : s * ∫ x, adjointInverse G u x ^ 2 ≤ ∫ x, u x ^ 2 := by
    rw [hs_def]
    linarith
  have h4 := mul_le_mul_of_nonneg_left hsN hs
  nlinarith

end Factor

end LiebThirringSum
