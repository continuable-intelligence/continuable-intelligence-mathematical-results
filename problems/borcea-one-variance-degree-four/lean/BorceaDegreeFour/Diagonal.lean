import BorceaDegreeFour.Matching

set_option autoImplicit false

/-!
# `σ_1` in closed form when two diagonals meet (Lemma 5(a) of the note)

If the segments `[a, c]` and `[b, d]` joining the zeros of a quartic in two pairs meet at a point
`O`, then `σ_1(F) = (|a - c| + |b - d|) / 4`: the matching `{a, c}, {b, d}` bounds `σ_1` below
(`matching_le_pVariance_one`) and the mean distance to `O` equals the same number (`O` lies on
both segments). This is the case of four zeros in convex position, with `a, c` and `b, d` the
diagonals; there `O` is the geometric median. With this closed form K4 at `a` reads, without an
infimum over centers, `∃ ζ ∈ roots F', 4 |a - ζ| ≤ |a - c| + |b - d|`
(`exists_critical_iff_diagonals`). At the regular 4-gon `(z - m)^4 - b₀` both diagonals have
length `2|b₀|^{1/4}`, so `σ_1 = |b₀|^{1/4}` (`pVariance_square`).
-/

namespace BorceaDegreeFour

open Polynomial

lemma norm_seg_left (a c : ℂ) (s : ℝ) (hs0 : 0 ≤ s) :
    ‖a - (a + (s : ℂ) * (c - a))‖ = s * ‖a - c‖ := by
  rw [show a - (a + (s : ℂ) * (c - a)) = (s : ℂ) * (a - c) by ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hs0]

lemma norm_seg_right (a c : ℂ) (s : ℝ) (hs1 : s ≤ 1) :
    ‖c - (a + (s : ℂ) * (c - a))‖ = (1 - s) * ‖a - c‖ := by
  rw [show c - (a + (s : ℂ) * (c - a)) = ((1 - s : ℝ) : ℂ) * (c - a) by push_cast; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_sub_rev c a]

/-- Lemma 5(a) of the note: if the diagonals `[a, c]` and `[b, d]` of the zero set meet, `σ_1` is
a quarter of the sum of their lengths. -/
theorem pVariance_eq_diagonals (F : ℂ[X]) (hF : F.natDegree = 4) (a b c d : ℂ)
    (hr : F.roots = a ::ₘ b ::ₘ c ::ₘ {d}) (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hO : a + (s : ℂ) * (c - a) = b + (t : ℂ) * (d - b)) :
    pVariance 1 F = (‖a - c‖ + ‖b - d‖) / 4 := by
  apply le_antisymm
  · refine le_trans (pVariance_one_le F (a + (s : ℂ) * (c - a))) (le_of_eq ?_)
    unfold meanDist
    rw [hr, hF]
    simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]
    rw [norm_seg_left a c s hs0, norm_seg_right a c s hs1, hO, norm_seg_left b d t ht0,
      norm_seg_right b d t ht1]
    push_cast
    ring
  · have h := matching_le_pVariance_one F {(a, c), (b, d)} (by
      rw [hr]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      exact le_of_eq (by simp only [Multiset.cons_add, Multiset.singleton_add]))
    rw [hF] at h
    simpa [Multiset.insert_eq_cons] using h

/-- K4 at `a` in the diagonal case is the inequality `4 |a - ζ| ≤ |a - c| + |b - d|` for some
critical point `ζ`; no infimum over centers remains. -/
theorem exists_critical_iff_diagonals (F : ℂ[X]) (hF : F.natDegree = 4) (a b c d : ℂ)
    (hr : F.roots = a ::ₘ b ::ₘ c ::ₘ {d}) (s t : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hO : a + (s : ℂ) * (c - a) = b + (t : ℂ) * (d - b)) :
    (∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F) ↔
      ∃ ζ ∈ (derivative F).roots, 4 * ‖a - ζ‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [pVariance_eq_diagonals F hF a b c d hr s t hs0 hs1 ht0 ht1 hO]
  constructor <;> rintro ⟨ζ, hζ, h⟩ <;> exact ⟨ζ, hζ, by linarith⟩

/-- The regular 4-gon `z^4 - 1` (zeros `1, i, -1, -i`): `σ_1 = 1` (satisfiability witness of the
hypotheses of `pVariance_eq_diagonals`, both diagonals through `0`). -/
theorem pVariance_square :
    pVariance 1 (({1, Complex.I, -1, -Complex.I} : Multiset ℂ).map fun u => X - C u).prod = 1 := by
  set F := (({1, Complex.I, -1, -Complex.I} : Multiset ℂ).map fun u => X - C u).prod
  have hr : F.roots = 1 ::ₘ Complex.I ::ₘ (-1) ::ₘ {-Complex.I} := by
    rw [roots_multiset_prod_X_sub_C]; rfl
  have hF : F.natDegree = 4 := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card]; rfl
  rw [pVariance_eq_diagonals F hF 1 Complex.I (-1) (-Complex.I) hr (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; ring)]
  have h1 : ‖(1 : ℂ) - -1‖ = 2 := by norm_num
  have h2 : ‖Complex.I - -Complex.I‖ = 2 := by
    rw [sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_I]; norm_num
  rw [h1, h2]; norm_num

end BorceaDegreeFour
