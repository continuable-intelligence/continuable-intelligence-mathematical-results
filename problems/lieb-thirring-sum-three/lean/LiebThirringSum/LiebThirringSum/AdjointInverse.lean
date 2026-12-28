import Mathlib

set_option autoImplicit false

/-!
# The inverse of the adjoint factor

For a continuous `G` on the line let `ψ₀ = exp (-∫₀ˣ G)`, so that `ψ₀' = -G ψ₀`, and let
`A* z = -z' + G z`. For `w` with `ψ₀ w` integrable on the line,
`z (x) = ψ₀(x)⁻¹ ∫_{(x, ∞)} ψ₀ w` solves `z' = G z - w`, that is `A* z = w`.

* `groundProfile`: `ψ₀ = exp (-∫₀ˣ G)`;
* `adjointInverse`: `z = ψ₀⁻¹ ∫_{(x, ∞)} ψ₀ w`;
* `hasDerivAt_groundProfile`: `ψ₀' = -G ψ₀`;
* `hasDerivAt_integral_Ioi_of_continuous`: `d/dx ∫_{(x, ∞)} g = -g x` for continuous integrable
  `g`;
* `hasDerivAt_adjointInverse`: `z' = G z - w`;
* `adjointInverse_eq_zero_of_support`: for `w` continuous, vanishing on `|x| ≥ L`, with
  `∫ ψ₀ w = 0`, `z` vanishes on `|x| ≥ L`;
* `adjointInverse_of_support`: both statements together.
-/

open MeasureTheory Set

namespace LiebThirringSum

/-- The ground profile `ψ₀ = exp (-∫₀ˣ G)`. -/
noncomputable def groundProfile (G : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (-∫ s in (0 : ℝ)..x, G s)

/-- The inverse of `A* = -d/dx + G`: `z = ψ₀⁻¹ ∫_{(x, ∞)} ψ₀ w`. -/
noncomputable def adjointInverse (G w : ℝ → ℝ) (x : ℝ) : ℝ :=
  (groundProfile G x)⁻¹ * ∫ t in Ioi x, groundProfile G t * w t

theorem groundProfile_pos (G : ℝ → ℝ) (x : ℝ) : 0 < groundProfile G x :=
  Real.exp_pos _

/-- `ψ₀' = -G ψ₀`. -/
theorem hasDerivAt_groundProfile {G : ℝ → ℝ} (hG : Continuous G) (x : ℝ) :
    HasDerivAt (groundProfile G) (-G x * groundProfile G x) x := by
  have hP : HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, G s) (G x) x :=
    (hG.integral_hasStrictDerivAt 0 x).hasDerivAt
  exact hP.neg.exp.congr_deriv (by simp only [groundProfile, Pi.neg_apply]; ring)

theorem continuous_groundProfile {G : ℝ → ℝ} (hG : Continuous G) :
    Continuous (groundProfile G) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_groundProfile hG x).continuousAt

/-- The tail integral of a continuous integrable function: `d/dx ∫_{(x, ∞)} g = -g x`. -/
theorem hasDerivAt_integral_Ioi_of_continuous {g : ℝ → ℝ} (hg : Continuous g)
    (hi : Integrable g) (x : ℝ) : HasDerivAt (fun y => ∫ t in Ioi y, g t) (-g x) x := by
  have e : (fun y => ∫ t in Ioi y, g t) =
      fun y => (∫ t in Ioi (0 : ℝ), g t) - ∫ t in (0 : ℝ)..y, g t := by
    funext y
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' (a := 0) (b := y) hi.integrableOn
      hi.integrableOn]
    ring
  rw [e]
  exact ((hasDerivAt_const x _).sub (hg.integral_hasStrictDerivAt 0 x).hasDerivAt).congr_deriv
    (by ring)

/-- `z = ψ₀⁻¹ ∫_{(x, ∞)} ψ₀ w` solves `z' = G z - w`, that is `-z' + G z = w`. -/
theorem hasDerivAt_adjointInverse {G w : ℝ → ℝ} (hG : Continuous G) (hw : Continuous w)
    (hi : Integrable fun t => groundProfile G t * w t) (x : ℝ) :
    HasDerivAt (adjointInverse G w) (G x * adjointInverse G w x - w x) x := by
  have hP : HasDerivAt (fun y => ∫ s in (0 : ℝ)..y, G s) (G x) x :=
    (hG.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hgc : Continuous fun t => groundProfile G t * w t := (continuous_groundProfile hG).mul hw
  have hI : HasDerivAt (fun y => ∫ t in Ioi y, groundProfile G t * w t)
      (-(groundProfile G x * w x)) x := hasDerivAt_integral_Ioi_of_continuous hgc hi x
  have ey : ∀ y, adjointInverse G w y = Real.exp (∫ s in (0 : ℝ)..y, G s) *
      ∫ t in Ioi y, groundProfile G t * w t := fun y => by
    rw [adjointInverse, groundProfile, Real.exp_neg, inv_inv]
  have h1 : Real.exp (∫ s in (0 : ℝ)..x, G s) * groundProfile G x = 1 := by
    rw [groundProfile, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hD : HasDerivAt (fun y => Real.exp (∫ s in (0 : ℝ)..y, G s) *
      ∫ t in Ioi y, groundProfile G t * w t) (G x * adjointInverse G w x - w x) x := by
    refine (hP.exp.mul hI).congr_deriv ?_
    rw [ey x]
    linear_combination (-(w x)) * h1
  exact hD.congr_of_eventuallyEq (Filter.Eventually.of_forall ey)

/-- For `w` continuous, vanishing on `|x| ≥ L`, with `∫ ψ₀ w = 0`, the inverse `z` vanishes on
`|x| ≥ L`. -/
theorem adjointInverse_eq_zero_of_support {G u : ℝ → ℝ} {L : ℝ} (hG : Continuous G)
    (hu : Continuous u) (hsupp : ∀ x, L ≤ |x| → u x = 0)
    (horth : ∫ x, groundProfile G x * u x = 0) (x : ℝ) (hx : L ≤ |x|) :
    adjointInverse G u x = 0 := by
  have hgc : Continuous fun t => groundProfile G t * u t := (continuous_groundProfile hG).mul hu
  have hg0 : ∀ t, L ≤ |t| → groundProfile G t * u t = 0 := fun t ht => by
    rw [hsupp t ht, mul_zero]
  have hcs : HasCompactSupport fun t => groundProfile G t * u t := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) fun t ht => hg0 t ?_
    rcases not_and_or.mp ht with h | h
    · linarith [neg_le_abs t, not_le.mp h]
    · linarith [le_abs_self t, not_le.mp h]
  have hi : Integrable fun t => groundProfile G t * u t := hgc.integrable_of_hasCompactSupport hcs
  have hI : ∫ t in Ioi x, groundProfile G t * u t = 0 := by
    rcases le_abs'.mp hx with h | h
    · have hl : ∫ t in Iic x, groundProfile G t * u t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg0 t (by
          have htx : t ≤ x := ht
          linarith [neg_le_abs t])
      have hsum := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
      rw [hl, zero_add, horth] at hsum
      exact hsum
    · exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => hg0 t (by
        have htx : x < t := ht
        linarith [le_abs_self t])
  rw [adjointInverse, hI, mul_zero]

/-- The inverse of the adjoint factor on compactly supported `ψ₀`-orthogonal data: for `u`
continuous, vanishing on `|x| ≥ L`, with `∫ ψ₀ u = 0`, `z = ψ₀⁻¹ ∫_{(x, ∞)} ψ₀ u` vanishes on
`|x| ≥ L` and `z' = G z - u` on the line. -/
theorem adjointInverse_of_support {G u : ℝ → ℝ} {L : ℝ} (hG : Continuous G)
    (hu : Continuous u) (hsupp : ∀ x, L ≤ |x| → u x = 0)
    (horth : ∫ x, groundProfile G x * u x = 0) :
    (∀ x, L ≤ |x| → adjointInverse G u x = 0) ∧
      ∀ x, HasDerivAt (adjointInverse G u) (G x * adjointInverse G u x - u x) x := by
  have hgc : Continuous fun t => groundProfile G t * u t := (continuous_groundProfile hG).mul hu
  have hcs : HasCompactSupport fun t => groundProfile G t * u t := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) fun t ht => ?_
    have hLt : L ≤ |t| := by
      rcases not_and_or.mp ht with h | h
      · linarith [neg_le_abs t, not_le.mp h]
      · linarith [le_abs_self t, not_le.mp h]
    rw [hsupp t hLt, mul_zero]
  exact ⟨adjointInverse_eq_zero_of_support hG hu hsupp horth,
    hasDerivAt_adjointInverse hG hu (hgc.integrable_of_hasCompactSupport hcs)⟩

end LiebThirringSum
