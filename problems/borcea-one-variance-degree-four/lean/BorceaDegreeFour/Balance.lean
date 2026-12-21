import BorceaDegreeFour.Lagrange

set_option autoImplicit false

/-!
# Balance at a critical point (the near-coincidence joint)

`inv_norm_le_of_critical`: at a critical point `w` of a quartic that is not a zero,
`∑_k 1/(w - z_k) = 0`, so `1/‖w - x‖ ≤ 1/‖w - a‖ + 1/‖w - y‖ + 1/‖w - z‖`.

`close_pair_of_near`: if `4‖w - x‖ ≤ ‖w - a‖` (a critical point much nearer to the zero `x`
than to `a`), then a second zero lies within `(8/3)‖w - x‖` of `w`. So a near coincidence of a
critical point with a zero `v ≠ a` at scale `s ≤ δ/4` (`δ = dist(a, W)`) comes with a pair of
zeros at distance at most `(11/3) s`, i.e. near the stratum `(1,1,2)`.
-/

namespace BorceaDegreeFour

open Polynomial

/-- Balance at a critical point: if `w` is a critical point of a quartic with zeros
`a, x, y, z` and not a zero, then `1/‖w - x‖ ≤ 1/‖w - a‖ + 1/‖w - y‖ + 1/‖w - z‖`
(`∑_k 1/(w - z_k) = F'(w)/F(w) = 0`). -/
theorem inv_norm_le_of_critical (F : ℂ[X]) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) (w : ℂ) (hw' : (derivative F).eval w = 0)
    (hw : F.eval w ≠ 0) :
    1 / ‖w - x‖ ≤ 1 / ‖w - a‖ + 1 / ‖w - y‖ + 1 / ‖w - z‖ := by
  have hsum : (F.roots.map fun z => 1 / (w - z)).sum = 0 := by
    have h := (IsAlgClosed.splits F).eval_derivative_eq_eval_mul_sum hw
    rw [hw'] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hw
  rw [hr] at hsum
  simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton] at hsum
  have hx : 1 / (w - x) = -(1 / (w - a) + 1 / (w - y) + 1 / (w - z)) := by
    linear_combination hsum
  have hn : ‖1 / (w - x)‖ ≤ ‖1 / (w - a)‖ + ‖1 / (w - y)‖ + ‖1 / (w - z)‖ := by
    rw [hx, norm_neg]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _) |>.trans (by
      rw [add_assoc])
  simpa [norm_div] using hn

/-- A critical point near a zero forces a second zero near it: if `4‖w - x‖ ≤ ‖w - a‖`, then
`3‖w - y‖ ≤ 8‖w - x‖` or `3‖w - z‖ ≤ 8‖w - x‖`. -/
theorem close_pair_of_near (F : ℂ[X]) (a x y z : ℂ) (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z})
    (w : ℂ) (hw' : (derivative F).eval w = 0) (hw : F.eval w ≠ 0)
    (hnear : 4 * ‖w - x‖ ≤ ‖w - a‖) :
    3 * ‖w - y‖ ≤ 8 * ‖w - x‖ ∨ 3 * ‖w - z‖ ≤ 8 * ‖w - x‖ := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hr
  have hne : ∀ u ∈ F.roots, w - u ≠ 0 := by
    intro u hu h
    rw [sub_eq_zero] at h
    exact hw (by rw [h]; exact (mem_roots hF0).mp hu)
  have hs : 0 < ‖w - x‖ := norm_pos_iff.mpr (hne x (by rw [hr]; simp))
  have hy : 0 < ‖w - y‖ := norm_pos_iff.mpr (hne y (by rw [hr]; simp))
  have hz : 0 < ‖w - z‖ := norm_pos_iff.mpr (hne z (by rw [hr]; simp))
  have ha : 0 < ‖w - a‖ := by linarith
  have hb := inv_norm_le_of_critical F a x y z hr w hw' hw
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have i1 : 1 / ‖w - a‖ ≤ 1 / (4 * ‖w - x‖) :=
    one_div_le_one_div_of_le (by positivity) hnear
  have i2 : 1 / ‖w - y‖ < 3 / (8 * ‖w - x‖) := by
    rw [div_lt_div_iff₀ hy (by positivity)]; linarith
  have i3 : 1 / ‖w - z‖ < 3 / (8 * ‖w - x‖) := by
    rw [div_lt_div_iff₀ hz (by positivity)]; linarith
  have e : 1 / (4 * ‖w - x‖) + 3 / (8 * ‖w - x‖) + 3 / (8 * ‖w - x‖) = 1 / ‖w - x‖ := by
    field_simp
    ring
  linarith

end BorceaDegreeFour
