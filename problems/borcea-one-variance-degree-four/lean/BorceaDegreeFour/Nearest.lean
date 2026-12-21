import BorceaDegreeFour.General

set_option autoImplicit false

/-!
# Nearest-zero bound for `σ_1` and the reduction of `Statement` to the hard case

`le_pVariance_of_critical` (any degree): a critical point `w` of `F` that is not a zero gives
`σ_1(F) ≥ min_z ‖z - w‖`. With `ρ = min_z ‖z - w‖` the vectors `u_z = ρ (z - w)/‖z - w‖²`
satisfy `‖u_z‖ ≤ 1` and `∑_z u_z = ρ · conj(∑_z 1/(z - w)) = 0` (`F'(w)/F(w) = ∑ 1/(w - z)`), so for
every center `c`: `∑_z ‖z - c‖ ≥ Re ∑_z conj(u_z)(z - c) = Re ∑_z conj(u_z)(z - w) = n ρ`.

`exists_critical_of_nearest`: K4 holds at the zero `a` whenever `a` is a nearest zero of some
critical point; this covers both equality families `z (z - 1)^3` (`w = 1/4`) and
`(z - m)^4 - b` (`w = m`, all zeros equidistant).

`statement_of_hardCase`: `Statement` follows from `HardCase`, the case in which the four zeros are
pairwise distinct and every critical point is strictly nearer to another zero than to `a`.
-/

namespace BorceaDegreeFour

open Polynomial

/-- One zero's share of the dual certificate: for `ρ ≤ ‖z - w‖`,
`ρ · Re((z - c)/(z - w)) ≤ ‖z - c‖`. -/
lemma share_le (z w c : ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hz : ρ ≤ ‖z - w‖) :
    ρ * ((z - c) / (z - w)).re ≤ ‖z - c‖ := by
  by_cases hzw : z - w = 0
  · rw [hzw, div_zero, Complex.zero_re, mul_zero]; exact norm_nonneg _
  have hpos : 0 < ‖z - w‖ := norm_pos_iff.mpr hzw
  have h1 : ((z - c) / (z - w)).re ≤ ‖z - c‖ / ‖z - w‖ := by
    rw [← norm_div]; exact Complex.re_le_norm _
  calc ρ * ((z - c) / (z - w)).re ≤ ρ * (‖z - c‖ / ‖z - w‖) :=
        mul_le_mul_of_nonneg_left h1 hρ
    _ ≤ ‖z - w‖ * (‖z - c‖ / ‖z - w‖) :=
        mul_le_mul_of_nonneg_right hz (div_nonneg (norm_nonneg _) hpos.le)
    _ = ‖z - c‖ := by field_simp

lemma sum_share (s : Multiset ℂ) (w c : ℂ) (ρ : ℝ) :
    (s.map fun z => ρ * ((z - c) / (z - w)).re).sum
      = ρ * ((s.map fun z => (z - c) / (z - w)).sum).re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b s ih => simp [ih, mul_add]

/-- Nearest-zero bound: if `w` is a critical point of `F` and not a zero, then `σ_1(F)` is at
least the distance from `w` to the nearest zero. Dual certificate
`u_z = ρ (z - w)/‖z - w‖²`: `‖u_z‖ ≤ 1` and `∑ u_z = ρ · conj(∑ 1/(z - w)) = 0` because
`F'(w)/F(w) = ∑ 1/(w - z) = 0`. -/
theorem le_pVariance_of_critical (F : ℂ[X]) (hF : 0 < F.natDegree) (w : ℂ)
    (hw' : (derivative F).eval w = 0) (hw : F.eval w ≠ 0) (ρ : ℝ)
    (hρ : ∀ z ∈ F.roots, ρ ≤ ‖z - w‖) : ρ ≤ pVariance 1 F := by
  rcases lt_or_ge ρ 0 with hneg | hρ0
  · exact hneg.le.trans (pVariance_nonneg F)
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
  apply le_pVariance_one
  intro c
  have hmap : (F.roots.map fun z => (z - c) / (z - w))
      = F.roots.map fun z => 1 - (w - c) * (1 / (w - z)) := by
    refine Multiset.map_congr rfl fun z hz => ?_
    have h1 := hne z hz
    have h2 : z - w ≠ 0 := by intro h; apply h1; linear_combination -h
    field_simp
    ring
  have key : (F.roots.map fun z => (z - c) / (z - w)).sum = (F.natDegree : ℂ) := by
    rw [hmap, Multiset.sum_map_sub, Multiset.sum_map_mul_left, hsum, Multiset.map_const',
      Multiset.sum_replicate, hcard]
    simp
  have hn : (0 : ℝ) < F.natDegree := by exact_mod_cast hF
  unfold meanDist
  rw [le_div_iff₀ hn]
  calc ρ * (F.natDegree : ℝ) = ρ * ((F.roots.map fun z => (z - c) / (z - w)).sum).re := by
        rw [key]; simp
    _ = (F.roots.map fun z => ρ * ((z - c) / (z - w)).re).sum := (sum_share _ w c ρ).symm
    _ ≤ (F.roots.map fun z => ‖z - c‖).sum :=
        Multiset.sum_map_le_sum_map _ _ fun z hz => share_le z w c ρ hρ0 (hρ z hz)

/-- K4 at a nearest zero: if `a` is a nearest zero of a critical point `w`, then
`‖a - w‖ ≤ σ_1(F)`. -/
theorem exists_critical_of_nearest (F : ℂ[X]) (hF : 0 < F.natDegree) (a w : ℂ)
    (hw : w ∈ (derivative F).roots) (hnear : ∀ z ∈ F.roots, ‖a - w‖ ≤ ‖z - w‖) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F := by
  refine ⟨w, hw, ?_⟩
  have hd : derivative F ≠ 0 := derivative_ne_zero.mpr (by omega)
  have hw' : (derivative F).eval w = 0 := (mem_roots hd).mp hw
  by_cases hFw : F.eval w = 0
  · have hF0 : F ≠ 0 := by rintro rfl; simp at hF
    have h := hnear w ((mem_roots hF0).mpr hFw)
    rw [sub_self, norm_zero] at h
    exact h.trans (pVariance_nonneg F)
  · exact le_pVariance_of_critical F hF w hw' hFw _ hnear

/-- The hard case of K4: four pairwise distinct zeros, and every critical point strictly nearer to
another zero than to `a`. -/
def HardCase : Prop :=
  ∀ F : ℂ[X], F.natDegree = 4 → ∀ a x y z : ℂ, F.roots = a ::ₘ x ::ₘ y ::ₘ {z} →
    a ≠ x → a ≠ y → a ≠ z → x ≠ y → x ≠ z → y ≠ z →
    (∀ w ∈ (derivative F).roots, ∃ v ∈ F.roots, ‖v - w‖ < ‖a - w‖) →
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F

/-- Reduction: `Statement` follows from the hard case (dispatch `exists_critical_or_distinct`,
then `exists_critical_of_nearest`). -/
theorem statement_of_hardCase (h : HardCase) : Statement := by
  intro F hF a ha
  rcases exists_critical_or_distinct F hF a ha with h1 | ⟨x, y, z, hr, hax, hay, haz, hxy, hxz, hyz⟩
  · exact h1
  by_cases hall : ∀ w ∈ (derivative F).roots, ∃ v ∈ F.roots, ‖v - w‖ < ‖a - w‖
  · exact h F hF a x y z hr hax hay haz hxy hxz hyz hall
  · push Not at hall
    obtain ⟨w, hw, hnear⟩ := hall
    exact exists_critical_of_nearest F (by omega) a w hw hnear

end BorceaDegreeFour
