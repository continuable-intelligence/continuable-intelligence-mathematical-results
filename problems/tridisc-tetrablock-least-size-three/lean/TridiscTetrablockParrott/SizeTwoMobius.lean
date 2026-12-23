import Mathlib

/-!
# Size at most two: the operator Möbius map, square-root free

For `a` with `1 - a⋆a`, `1 - aa⋆` invertible and `w = 1 - a⋆z` invertible, the operator
`g = (z - a) w⁻¹` satisfies `1 - z⋆z = w⋆ ((1 - a⋆a)⁻¹ - g⋆ (1 - aa⋆)⁻¹ g) w`.
On a Hilbert space this turns `‖z‖ ≤ 1` into a bound on the matrix coefficients of `g`, in
both directions.
-/

set_option autoImplicit false

open scoped ComplexConjugate InnerProductSpace

namespace TridiscTetrablockParrott.SizeTwo

section Ring

variable {R : Type*} [Ring R] [StarRing R]

/-- The push-through identity `(1 - aa⋆)⁻¹ a = a (1 - a⋆a)⁻¹`. -/
theorem push_right {a di ds : R} (hdi : (1 - star a * a) * di = 1)
    (hds' : ds * (1 - a * star a) = 1) : ds * a = a * di := by
  calc ds * a = ds * a * ((1 - star a * a) * di) := by rw [hdi, mul_one]
    _ = (ds * (1 - a * star a)) * a * di := by noncomm_ring
    _ = a * di := by rw [hds', one_mul]

/-- The push-through identity `a⋆ (1 - aa⋆)⁻¹ = (1 - a⋆a)⁻¹ a⋆`. -/
theorem push_left {a di ds : R} (hdi' : di * (1 - star a * a) = 1)
    (hds : (1 - a * star a) * ds = 1) : star a * ds = di * star a := by
  calc star a * ds = (di * (1 - star a * a)) * star a * ds := by rw [hdi', one_mul]
    _ = di * star a * ((1 - a * star a) * ds) := by noncomm_ring
    _ = di * star a := by rw [hds, mul_one]

/-- **The Möbius identity.** -/
theorem mob_identity {a z di ds w wi : R}
    (hdi : (1 - star a * a) * di = 1) (hdi' : di * (1 - star a * a) = 1)
    (hds : (1 - a * star a) * ds = 1) (hds' : ds * (1 - a * star a) = 1)
    (hw : w = 1 - star a * z) (hwi' : wi * w = 1) :
    1 - star z * z = star w * (di - star ((z - a) * wi) * ds * ((z - a) * wi)) * w := by
  have h1 := push_right hdi hds'
  have h2 := push_left hdi' hds
  have e1 : star a * ds * a = di - 1 := by
    rw [mul_assoc, h1, ← mul_assoc]
    calc star a * a * di = di - (1 - star a * a) * di := by noncomm_ring
      _ = di - 1 := by rw [hdi]
  have e2 : a * di * star a = ds - 1 := by
    rw [← h1]
    calc ds * a * star a = ds - ds * (1 - a * star a) := by noncomm_ring
      _ = ds - 1 := by rw [hds']
  have hsw : star w * star wi = 1 := by rw [← star_mul, hwi', star_one]
  have hsplit : star w * (di - star ((z - a) * wi) * ds * ((z - a) * wi)) * w =
      star w * di * w - (star w * star wi) * ((star z - star a) * ds * (z - a)) * (wi * w) := by
    rw [star_mul, star_sub]; noncomm_ring
  have hstar : star w = 1 - star z * a := by
    rw [hw, star_sub, star_one, star_mul, star_star]
  rw [hsplit, hsw, hwi', one_mul, mul_one, hstar, hw]
  symm
  calc (1 - star z * a) * di * (1 - star a * z) - (star z - star a) * ds * (z - a)
      = (1 - star z * z) + (di - star a * ds * a - 1) + (star a * ds - di * star a) * z +
          star z * (ds * a - a * di) + star z * (a * di * star a - ds + 1) * z := by noncomm_ring
    _ = 1 - star z * z := by rw [e1, h2, h1, e2]; noncomm_ring

end Ring

section Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Cauchy-Schwarz for the form `⟪x, P y⟫` of a positive self-adjoint `P` with right inverse `Q`:
`‖⟪x, v⟫‖² ≤ re ⟪x, Q x⟫ · re ⟪v, P v⟫`. -/
theorem norm_inner_sq_le_of_pos {P Q : E →L[ℂ] E} (hP : star P = P)
    (hpos : ∀ x, 0 ≤ RCLike.re ⟪x, P x⟫_ℂ) (hPQ : P * Q = 1) (x v : E) :
    ‖⟪x, v⟫_ℂ‖ ^ 2 ≤ RCLike.re ⟪x, Q x⟫_ℂ * RCLike.re ⟪v, P v⟫_ℂ := by
  have hsym : ∀ x y : E, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ := by
    intro x y
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, hP]
  let c : PreInnerProductSpace.Core ℂ E :=
    { inner := fun x y => ⟪x, P y⟫_ℂ
      conj_inner_symm := fun x y => by
        change conj ⟪y, P x⟫_ℂ = ⟪x, P y⟫_ℂ
        rw [inner_conj_symm, hsym]
      re_inner_nonneg := fun x => hpos x
      add_left := fun x y z => inner_add_left _ _ _
      smul_left := fun x y r => inner_smul_left _ _ _ }
  have hcs := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ E _ _ _ c (Q x) v
  have hPQx : P (Q x) = x := by
    change (P * Q) x = x
    rw [hPQ]; rfl
  have k1 : (c.inner (Q x) v) = ⟪x, v⟫_ℂ := by
    change ⟪Q x, P v⟫_ℂ = ⟪x, v⟫_ℂ
    rw [← hsym, hPQx]
  have k2 : (c.inner v (Q x)) = ⟪v, x⟫_ℂ := by
    change ⟪v, P (Q x)⟫_ℂ = ⟪v, x⟫_ℂ
    rw [hPQx]
  have k3 : RCLike.re (c.inner (Q x) (Q x)) = RCLike.re ⟪x, Q x⟫_ℂ := by
    change RCLike.re ⟪Q x, P (Q x)⟫_ℂ = RCLike.re ⟪x, Q x⟫_ℂ
    rw [hPQx, ← inner_conj_symm, RCLike.conj_re]
  change ‖c.inner (Q x) v‖ * ‖c.inner v (Q x)‖ ≤
    RCLike.re (c.inner (Q x) (Q x)) * RCLike.re (c.inner v v) at hcs
  have k4 : RCLike.re (c.inner v v) = RCLike.re ⟪v, P v⟫_ℂ := rfl
  rw [k1, k2, k3, k4, norm_inner_symm v x] at hcs
  rw [sq]; exact hcs

theorem inner_star_apply (A : E →L[ℂ] E) (x y : E) : ⟪x, (star A) y⟫_ℂ = ⟪A x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- For a contraction `b`, the form of `1 - b⋆b` is nonnegative. -/
theorem re_inner_one_sub_nonneg {b : E →L[ℂ] E} (hb : ‖b‖ ≤ 1) (x : E) :
    0 ≤ RCLike.re ⟪x, (1 - star b * b) x⟫_ℂ := by
  rw [sub_apply, inner_sub_right, map_sub]
  change 0 ≤ RCLike.re ⟪x, x⟫_ℂ - RCLike.re ⟪x, star b (b x)⟫_ℂ
  rw [inner_star_apply, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
  have h1 : ‖b x‖ ≤ ‖x‖ := (b.le_opNorm x).trans (by nlinarith [norm_nonneg x])
  nlinarith [norm_nonneg (b x)]

section Mobius

variable {a z di ds w wi : E →L[ℂ] E}
  (hdi : (1 - star a * a) * di = 1) (hdi' : di * (1 - star a * a) = 1)
  (hds : (1 - a * star a) * ds = 1) (hds' : ds * (1 - a * star a) = 1)
  (hw : w = 1 - star a * z) (hwi : w * wi = 1) (hwi' : wi * w = 1)
include hdi hdi' hds hds' hw hwi hwi'

omit hwi in
/-- The quadratic form of `1 - z⋆z` through the Möbius transform `g = (z - a) w⁻¹`. -/
theorem re_inner_mob (ξ : E) :
    RCLike.re ⟪ξ, ξ⟫_ℂ - RCLike.re ⟪z ξ, z ξ⟫_ℂ =
      RCLike.re ⟪w ξ, di (w ξ)⟫_ℂ -
        RCLike.re ⟪((z - a) * wi) (w ξ), ds (((z - a) * wi) (w ξ))⟫_ℂ := by
  have hid := mob_identity hdi hdi' hds hds' hw hwi'
  have h1 : ⟪ξ, (1 - star z * z) ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ - ⟪z ξ, z ξ⟫_ℂ := by
    rw [sub_apply, inner_sub_right]
    change ⟪ξ, ξ⟫_ℂ - ⟪ξ, star z (z ξ)⟫_ℂ = _
    rw [inner_star_apply]
  have h2 : ⟪ξ, (star w * (di - star ((z - a) * wi) * ds * ((z - a) * wi)) * w) ξ⟫_ℂ =
      ⟪w ξ, di (w ξ)⟫_ℂ - ⟪((z - a) * wi) (w ξ), ds (((z - a) * wi) (w ξ))⟫_ℂ := by
    change ⟪ξ, star w ((di - star ((z - a) * wi) * ds * ((z - a) * wi)) (w ξ))⟫_ℂ = _
    rw [inner_star_apply, sub_apply, inner_sub_right]
    change _ - ⟪w ξ, star ((z - a) * wi) (ds (((z - a) * wi) (w ξ)))⟫_ℂ = _
    rw [inner_star_apply]
  rw [← map_sub, ← map_sub, ← h1, ← h2, hid]

/-- **Möbius, forward.** If `‖z‖ ≤ 1` then the form of `(1 - a⋆a)⁻¹ - g⋆ (1 - aa⋆)⁻¹ g` is
nonnegative. -/
theorem mob_forward (hz : ‖z‖ ≤ 1) (η : E) :
    RCLike.re ⟪((z - a) * wi) η, ds (((z - a) * wi) η)⟫_ℂ ≤ RCLike.re ⟪η, di η⟫_ℂ := by
  have hη : w (wi η) = η := by
    change (w * wi) η = η
    rw [hwi]; rfl
  have key := re_inner_mob hdi hdi' hds hds' hw hwi' (wi η)
  rw [hη, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at key
  have h1 : ‖z (wi η)‖ ≤ ‖wi η‖ := (z.le_opNorm _).trans (by nlinarith [norm_nonneg (wi η)])
  nlinarith [norm_nonneg (z (wi η))]

/-- **Möbius, forward, on matrix coefficients.** If `‖z‖ ≤ 1` and `‖a‖ ≤ 1`, then
`‖⟪g η, v⟫‖² ≤ re ⟪η, (1 - a⋆a)⁻¹ η⟫ · re ⟪v, (1 - aa⋆) v⟫`. -/
theorem mob_coeff (ha : ‖a‖ ≤ 1) (hz : ‖z‖ ≤ 1) (η v : E) :
    ‖⟪((z - a) * wi) η, v⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪η, di η⟫_ℂ * RCLike.re ⟪v, (1 - a * star a) v⟫_ℂ := by
  have hP : star (1 - a * star a) = 1 - a * star a := by
    rw [star_sub, star_one, star_mul, star_star]
  have hpos : ∀ x, 0 ≤ RCLike.re ⟪x, (1 - a * star a) x⟫_ℂ := by
    intro x
    have := re_inner_one_sub_nonneg (b := star a) (by rwa [norm_star]) x
    rwa [star_star] at this
  have hcs := norm_inner_sq_le_of_pos hP hpos hds (((z - a) * wi) η) v
  have hf := mob_forward hdi hdi' hds hds' hw hwi hwi' hz η
  exact hcs.trans (mul_le_mul_of_nonneg_right hf (hpos v))

omit hwi in
/-- **Möbius, backward.** If `‖a‖ ≤ 1` and the matrix coefficients of `g = (z - a) w⁻¹` satisfy
`‖⟪g η, v⟫‖² ≤ re ⟪η, (1 - a⋆a)⁻¹ η⟫ · re ⟪v, (1 - aa⋆) v⟫`, then `‖z‖ ≤ 1`. -/
theorem mob_backward (ha : ‖a‖ ≤ 1)
    (hb : ∀ η v : E, ‖⟪((z - a) * wi) η, v⟫_ℂ‖ ^ 2 ≤
      RCLike.re ⟪η, di η⟫_ℂ * RCLike.re ⟪v, (1 - a * star a) v⟫_ℂ) : ‖z‖ ≤ 1 := by
  have hpos : ∀ x, 0 ≤ RCLike.re ⟪x, (1 - a * star a) x⟫_ℂ := by
    intro x
    have := re_inner_one_sub_nonneg (b := star a) (by rwa [norm_star]) x
    rwa [star_star] at this
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  set η := w ξ
  set y := ((z - a) * wi) η
  have key := re_inner_mob hdi hdi' hds hds' hw hwi' ξ
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at key
  -- `D = re ⟪η, (1 - a⋆a)⁻¹ η⟫ ≥ 0`
  have hD : 0 ≤ RCLike.re ⟪η, di η⟫_ℂ := by
    have h := re_inner_one_sub_nonneg ha (di η)
    have hη : (1 - star a * a) (di η) = η := by
      change ((1 - star a * a) * di) η = η
      rw [hdi]; rfl
    rw [hη, ← inner_conj_symm, RCLike.conj_re] at h
    exact h
  -- `c = ⟪y, (1 - aa⋆)⁻¹ y⟫`, with `re c = re ⟪v, (1 - aa⋆) v⟫` at `v = (1 - aa⋆)⁻¹ y`
  have hv : (1 - a * star a) (ds y) = y := by
    change ((1 - a * star a) * ds) y = y
    rw [hds]; rfl
  have hc := hb η (ds y)
  rw [hv] at hc
  have hre : RCLike.re ⟪ds y, y⟫_ℂ = RCLike.re ⟪y, ds y⟫_ℂ := by
    rw [← inner_conj_symm, RCLike.conj_re]
  rw [hre] at hc
  have hc0 : 0 ≤ RCLike.re ⟪y, ds y⟫_ℂ := by
    have := hpos (ds y)
    rw [hv, ← inner_conj_symm, RCLike.conj_re] at this
    exact this
  have hle : RCLike.re ⟪y, ds y⟫_ℂ ≤ ‖⟪y, ds y⟫_ℂ‖ := RCLike.re_le_norm _
  have hcD : RCLike.re ⟪y, ds y⟫_ℂ ≤ RCLike.re ⟪η, di η⟫_ℂ := by
    nlinarith
  have hsq : ‖z ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (z ξ), norm_nonneg ξ]

end Mobius

end Hilbert

end TridiscTetrablockParrott.SizeTwo
