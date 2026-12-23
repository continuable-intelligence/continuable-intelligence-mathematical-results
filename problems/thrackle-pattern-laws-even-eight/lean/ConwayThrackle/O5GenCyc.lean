import CurveIndex.CornerOrder

set_option autoImplicit false

/-!
# Cyclic order of angles and the clockwise corner angle

* `o5g_cyc A B C`: the counterclockwise cyclic order of three reals read as angles, `(A < B < C) ∨
  (B < C < A) ∨ (C < A < B)`; `o5g_cyc_rot`, `o5g_cyc_asymm`, `o5g_cyc_trans`, `o5g_cyc_total` are
  the laws of a cyclic order.
* `o5g_cang_mem`, `o5g_cang_eq`: the clockwise angle `cang y q z` of `CurveIndex/CornerOrder.lean`
  (the angle that `corner_order_const` compares) lies in `(-2π, 0)` and equals `arg (z - y) - arg (q
  - y) - 2π [arg (q - y) < arg (z - y)]`.
* `o5g_cyc_iff_cang` (bridge CYC-CANG): for three distinct points `q, z, z'` on one circle about
  `y`, `o5g_cyc (arg (q - y)) (arg (z - y)) (arg (z' - y)) ↔ cang y q z < cang y q z'`.
-/

namespace ConwayThrackle.Draw.O5Gen

open Set Complex
open scoped Real

/-- **Counterclockwise cyclic order** of three reals read as angles. -/
def o5g_cyc (A B C : ℝ) : Prop :=
  (A < B ∧ B < C) ∨ (B < C ∧ C < A) ∨ (C < A ∧ A < B)

theorem o5g_cyc_rot {A B C : ℝ} (h : o5g_cyc A B C) : o5g_cyc B C A := by
  unfold o5g_cyc at *
  tauto

theorem o5g_cyc_asymm {A B C : ℝ} (h : o5g_cyc A B C) : ¬ o5g_cyc C B A := by
  unfold o5g_cyc at *
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rintro (⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩) <;> linarith

theorem o5g_cyc_trans {A B C D : ℝ} (h1 : o5g_cyc A B C) (h2 : o5g_cyc A C D) :
    o5g_cyc A B D := by
  unfold o5g_cyc at *
  rcases h1 with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
    rcases h2 with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
    first
    | linarith
    | (left; constructor <;> linarith)
    | (right; left; constructor <;> linarith)
    | (right; right; constructor <;> linarith)

theorem o5g_cyc_total {A B C : ℝ} (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) :
    o5g_cyc A B C ∨ o5g_cyc C B A := by
  unfold o5g_cyc
  rcases lt_or_gt_of_ne hAB with h1 | h1 <;> rcases lt_or_gt_of_ne hBC with h2 | h2 <;>
    rcases lt_or_gt_of_ne hAC with h3 | h3 <;>
    first
    | (exfalso; linarith)
    | (left; left; constructor <;> linarith)
    | (left; right; left; constructor <;> linarith)
    | (left; right; right; constructor <;> linarith)
    | (right; left; constructor <;> linarith)
    | (right; right; left; constructor <;> linarith)
    | (right; right; right; constructor <;> linarith)

/-- Two points of one circle about `y` with the same argument are equal. -/
theorem o5g_eq_of_arg {y z z' : ℂ} (hn : ‖z - y‖ = ‖z' - y‖) (ha : arg (z - y) = arg (z' - y)) :
    z = z' := by
  have := ext_norm_arg hn ha
  linear_combination this

/-- **The clockwise angle lies in `(-2π, 0)`** for a point of the circle other than `q`. -/
theorem o5g_cang_mem {y q z : ℂ} (hq : q - y ≠ 0) (hn : ‖z - y‖ = ‖q - y‖) (hzq : z ≠ q) :
    CurveIndex.cang y q z ∈ Ioo (-(2 * π)) 0 := by
  set w := (z - y) / (q - y) with hw
  have hwn : ‖w‖ = 1 := by rw [hw, norm_div, hn, div_self (norm_ne_zero_iff.2 hq)]
  have hlo := neg_pi_lt_arg (-w)
  have hhi := arg_le_pi (-w)
  have hne : arg (-w) ≠ π := by
    intro h
    obtain ⟨h1, h2⟩ := arg_eq_pi_iff.1 h
    have hre : 0 < w.re := by simpa using h1
    have him : w.im = 0 := by simpa using h2
    have hsq : w.re * w.re = 1 := by
      have h := Complex.sq_norm w
      rw [hwn, normSq_apply, him] at h
      linarith
    have hre1 : w.re = 1 := by nlinarith
    have hw1 : w = 1 := Complex.ext (by simpa using hre1) (by simpa using him)
    rw [hw, div_eq_one_iff_eq hq] at hw1
    exact hzq (by linear_combination hw1)
  unfold CurveIndex.cang
  rw [← hw]
  constructor
  · linarith
  · have := lt_of_le_of_ne hhi hne
    linarith

/-- **The clockwise angle through arguments.** -/
theorem o5g_cang_eq {y q z : ℂ} (hq : q - y ≠ 0) (hn : ‖z - y‖ = ‖q - y‖) (hzq : z ≠ q) :
    CurveIndex.cang y q z =
      arg (z - y) - arg (q - y) - (if arg (q - y) < arg (z - y) then 2 * π else 0) := by
  have hz : z - y ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    exact hq (norm_eq_zero.1 hn.symm)
  have hAQ : arg (z - y) ≠ arg (q - y) := fun h => hzq (o5g_eq_of_arg hn h)
  have h1 : ((CurveIndex.cang y q z : ℝ) : Real.Angle) = ((arg (z - y) - arg (q - y) : ℝ) :
      Real.Angle) := by
    unfold CurveIndex.cang
    rw [Real.Angle.coe_sub, arg_neg_coe_angle (div_ne_zero hz hq), arg_div_coe_angle hz hq,
      Real.Angle.coe_sub]
    abel
  set R := arg (z - y) - arg (q - y) - (if arg (q - y) < arg (z - y) then 2 * π else 0)
    with hR
  have h2 : ((R : ℝ) : Real.Angle) = ((arg (z - y) - arg (q - y) : ℝ) : Real.Angle) := by
    rw [hR]
    split_ifs
    · rw [Real.Angle.coe_sub (arg (z - y) - arg (q - y)), Real.Angle.coe_two_pi, sub_zero]
    · rw [sub_zero]
  have hRm : R ∈ Ioo (-(2 * π)) 0 := by
    have := neg_pi_lt_arg (z - y)
    have := arg_le_pi (z - y)
    have := neg_pi_lt_arg (q - y)
    have := arg_le_pi (q - y)
    rw [hR]
    split_ifs with h
    · constructor <;> linarith
    · have h' : arg (z - y) < arg (q - y) := lt_of_le_of_ne (not_lt.1 h) hAQ
      constructor <;> linarith
  have hcm := o5g_cang_mem hq hn hzq
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (h1.trans h2.symm)
  have hk1 : (k : ℝ) < 1 := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith [Real.pi_pos, hcm.1, hcm.2, hRm.1, hRm.2]
  have hk2 : (-1 : ℝ) < k := by
    by_contra hc
    have hc' := not_lt.1 hc
    nlinarith [Real.pi_pos, hcm.1, hcm.2, hRm.1, hRm.2]
  have hk0 : k = 0 := by
    have a : k < 1 := by exact_mod_cast hk1
    have b : -1 < k := by exact_mod_cast hk2
    omega
  rw [hk0, Int.cast_zero, mul_zero] at hk
  linarith

/-- **Bridge CYC-CANG.** On one circle about `y`, the counterclockwise cyclic order of the
arguments of `q, z, z'` is the order of the clockwise angles of `z, z'` from `q`. -/
theorem o5g_cyc_iff_cang {y q z z' : ℂ} (hq : q - y ≠ 0) (hn : ‖z - y‖ = ‖q - y‖)
    (hn' : ‖z' - y‖ = ‖q - y‖) (hzq : z ≠ q) (hz'q : z' ≠ q) (hzz' : z ≠ z') :
    o5g_cyc (arg (q - y)) (arg (z - y)) (arg (z' - y)) ↔
      CurveIndex.cang y q z < CurveIndex.cang y q z' := by
  rw [o5g_cang_eq hq hn hzq, o5g_cang_eq hq hn' hz'q]
  have hAQ : arg (z - y) ≠ arg (q - y) := fun h => hzq (o5g_eq_of_arg hn h)
  have hBQ : arg (z' - y) ≠ arg (q - y) := fun h => hz'q (o5g_eq_of_arg hn' h)
  have hAB : arg (z - y) ≠ arg (z' - y) := fun h => hzz' (o5g_eq_of_arg (hn.trans hn'.symm) h)
  have := neg_pi_lt_arg (z - y)
  have := arg_le_pi (z - y)
  have := neg_pi_lt_arg (z' - y)
  have := arg_le_pi (z' - y)
  have := neg_pi_lt_arg (q - y)
  have := arg_le_pi (q - y)
  unfold o5g_cyc
  split_ifs with hA hB hB <;>
    rcases lt_or_gt_of_ne hAQ with h1 | h1 <;> rcases lt_or_gt_of_ne hBQ with h2 | h2 <;>
    rcases lt_or_gt_of_ne hAB with h3 | h3 <;>
    constructor <;> intro h <;>
    first
    | linarith
    | (rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith)
    | (left; constructor <;> linarith)
    | (right; left; constructor <;> linarith)
    | (right; right; constructor <;> linarith)

end ConwayThrackle.Draw.O5Gen
