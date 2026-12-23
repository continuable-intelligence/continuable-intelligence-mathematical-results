import BorceaDegreeFour.RBound

set_option autoImplicit false

/-!
# The Cauchy-kernel dual certificate for `σ_1`

`le_pVariance_of_cauchy` (any degree): for finitely many critical points `w_p` of `F` that are not
zeros, and complex weights `β_p`, if `‖∑_p β_p/(z - w_p)‖ ≤ 1` at every zero `z`, then
`Re ∑_p β_p ≤ σ_1(F)`. Proof: `∑_z (z - c)/(z - w) = n` for every critical non-zero `w` and every
center `c` (`sum_ratio_eq`), so `n Re ∑_p β_p = Re ∑_z (z - c) ∑_p β_p/(z - w_p) ≤ ∑_z ‖z - c‖`.

It contains the nearest-zero bound (one point, `β = ρ`) and, in degree four with the three
critical points and equal weights, the `F''/F'` certificate (`∑_j 1/(z - w_j) = F''(z)/F'(z)`).
With pairwise distinct critical points the vectors `(1/(z - w_p))_z` span the dual space
`{u : ∑_z u_z = 0}`, so the family is the whole dual of the geometric-median problem.
-/

namespace BorceaDegreeFour

open Polynomial

lemma re_multiset_sum {α : Type*} (s : Multiset α) (f : α → ℂ) :
    ((s.map f).sum).re = (s.map fun a => (f a).re).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp [ih]

/-- For a critical point `w` that is not a zero, `∑_z (z - c)/(z - w) = n` for every `c`. -/
lemma sum_ratio_eq (F : ℂ[X]) (hF : 0 < F.natDegree) (w : ℂ)
    (hw' : (derivative F).eval w = 0) (hw : F.eval w ≠ 0) (c : ℂ) :
    (F.roots.map fun z => (z - c) / (z - w)).sum = (F.natDegree : ℂ) := by
  have hsum : (F.roots.map fun z => 1 / (w - z)).sum = 0 := by
    have h := (IsAlgClosed.splits F).eval_derivative_eq_eval_mul_sum hw
    rw [hw'] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hw
  have hne : ∀ z ∈ F.roots, w - z ≠ 0 := by
    intro z hz h
    have hF0 : F ≠ 0 := by rintro rfl; simp at hF
    rw [sub_eq_zero] at h
    exact hw (by rw [h]; exact (mem_roots hF0).mp hz)
  have hcard : Multiset.card F.roots = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hmap : (F.roots.map fun z => (z - c) / (z - w))
      = F.roots.map fun z => 1 - (w - c) * (1 / (w - z)) := by
    refine Multiset.map_congr rfl fun z hz => ?_
    have h1 := hne z hz
    have h2 : z - w ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp
    ring
  rw [hmap, Multiset.sum_map_sub, Multiset.sum_map_mul_left, hsum, Multiset.map_const',
    Multiset.sum_replicate, hcard]
  simp

/-- The Cauchy-kernel dual certificate: weights `β_p` on critical non-zero points `w_p` with
`‖∑_p β_p/(z - w_p)‖ ≤ 1` at every zero `z` give `Re ∑_p β_p ≤ σ_1(F)`. -/
theorem le_pVariance_of_cauchy (F : ℂ[X]) (hF : 0 < F.natDegree) (cert : Multiset (ℂ × ℂ))
    (hcrit : ∀ p ∈ cert, (derivative F).eval p.2 = 0 ∧ F.eval p.2 ≠ 0)
    (hbound : ∀ z ∈ F.roots, ‖(cert.map fun p => p.1 / (z - p.2)).sum‖ ≤ 1) :
    ((cert.map Prod.fst).sum).re ≤ pVariance 1 F := by
  apply le_pVariance_one
  intro c
  have hn : (0 : ℝ) < F.natDegree := by exact_mod_cast hF
  unfold meanDist
  rw [le_div_iff₀ hn]
  have h1 : (cert.map fun p => p.1 * (F.roots.map fun z => (z - c) / (z - p.2)).sum).sum
      = (cert.map Prod.fst).sum * (F.natDegree : ℂ) := by
    rw [Multiset.map_congr rfl fun p hp => by
      rw [sum_ratio_eq F hF p.2 (hcrit p hp).1 (hcrit p hp).2 c]]
    exact Multiset.sum_map_mul_right
  have h2 : (cert.map fun p => p.1 * (F.roots.map fun z => (z - c) / (z - p.2)).sum).sum
      = (F.roots.map fun z => (z - c) * (cert.map fun p => p.1 / (z - p.2)).sum).sum := by
    have e1 : (cert.map fun p => p.1 * (F.roots.map fun z => (z - c) / (z - p.2)).sum)
        = cert.map fun p => (F.roots.map fun z => p.1 * ((z - c) / (z - p.2))).sum :=
      Multiset.map_congr rfl fun p _ => Multiset.sum_map_mul_left.symm
    have e2 : (F.roots.map fun z => (z - c) * (cert.map fun p => p.1 / (z - p.2)).sum)
        = F.roots.map fun z => (cert.map fun p => p.1 * ((z - c) / (z - p.2))).sum := by
      refine Multiset.map_congr rfl fun z _ => ?_
      rw [← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun p _ => by ring)
    rw [e1, e2, Multiset.sum_map_sum_map]
  calc ((cert.map Prod.fst).sum).re * (F.natDegree : ℝ)
        = ((cert.map Prod.fst).sum * (F.natDegree : ℂ)).re := by simp
    _ = ((F.roots.map fun z => (z - c) * (cert.map fun p => p.1 / (z - p.2)).sum).sum).re := by
        rw [← h1, h2]
    _ = (F.roots.map fun z => ((z - c) * (cert.map fun p => p.1 / (z - p.2)).sum).re).sum :=
        re_multiset_sum _ _
    _ ≤ (F.roots.map fun z => ‖z - c‖).sum := by
        refine Multiset.sum_map_le_sum_map _ _ fun z hz => ?_
        calc ((z - c) * (cert.map fun p => p.1 / (z - p.2)).sum).re
              ≤ ‖(z - c) * (cert.map fun p => p.1 / (z - p.2)).sum‖ := Complex.re_le_norm _
          _ = ‖z - c‖ * ‖(cert.map fun p => p.1 / (z - p.2)).sum‖ := norm_mul _ _
          _ ≤ ‖z - c‖ * 1 := mul_le_mul_of_nonneg_left (hbound z hz) (norm_nonneg _)
          _ = ‖z - c‖ := mul_one _

end BorceaDegreeFour
