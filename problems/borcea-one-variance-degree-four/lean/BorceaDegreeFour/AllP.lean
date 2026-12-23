import BorceaDegreeFour.Pieces

set_option autoImplicit false

/-!
# Borcea's conjecture in degree four for every `p ≥ 1` (Corollary 1 of the note)

Khavinson, Pereira, Putinar, Saff and Shimorin (arXiv:1010.5167v2, Section 2) note that the
`p`-variance is nondecreasing in `p`, so that the conjecture at one value of `p` gives it at every
larger value. Here that step is proved for the infimum form `pVariance` of `Statement.lean`:

* `meanDist_le_rpow_mean`: for one centre `c` and `1 ≤ p`, the mean distance
  `(1/n) ∑_k |z_k - c|` is at most the power mean `((1/n) ∑_k |z_k - c|^p)^{1/p}` (the weighted
  power mean inequality of mathlib, `Real.arith_mean_le_rpow_mean`, with the weights
  `count z / n` on the distinct zeros);
* `pVariance_one_le_pVariance`: `σ_1(F) ≤ σ_p(F)` for every complex polynomial `F` and `1 ≤ p`
  (the infimum of the smaller family is at most the infimum of the larger one; the smaller family
  is bounded below by `0`);
* `main_all_p`: `Statement` with the radius `pVariance p F` in place of `pVariance 1 F`, for every
  real `p ≥ 1`, from `main`.
-/

namespace BorceaDegreeFour

open Polynomial

/-- Power mean inequality for the distances from the zeros of `F` to one centre `c`. -/
theorem meanDist_le_rpow_mean (F : ℂ[X]) (c : ℂ) {p : ℝ} (hp : 1 ≤ p) :
    meanDist F c ≤ ((F.roots.map fun z => ‖z - c‖ ^ p).sum / F.natDegree) ^ (1 / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have hcard : F.roots.card = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  rcases Nat.eq_zero_or_pos F.natDegree with h0 | hpos
  · have hne : (1 / p : ℝ) ≠ 0 := one_div_ne_zero hp0.ne'
    unfold meanDist
    rw [h0, Nat.cast_zero, div_zero, div_zero, Real.zero_rpow hne]
  · set n : ℝ := (F.natDegree : ℝ) with hn_def
    have hn : 0 < n := by rw [hn_def]; exact_mod_cast hpos
    set s := F.roots.toFinset
    set w : ℂ → ℝ := fun z => (F.roots.count z : ℝ) / n with hw_def
    have hw : ∀ z ∈ s, 0 ≤ w z := fun z _ => by rw [hw_def]; positivity
    have hw' : ∑ z ∈ s, w z = 1 := by
      rw [hw_def, ← Finset.sum_div, ← Nat.cast_sum, Multiset.toFinset_sum_count_eq, hcard,
        div_self hn.ne']
    have key := Real.arith_mean_le_rpow_mean s w (fun z => ‖z - c‖) hw hw'
      (fun z _ => norm_nonneg _) hp
    have e : ∀ f : ℂ → ℝ, ∑ z ∈ s, w z * f z = (F.roots.map f).sum / n := by
      intro f
      rw [Finset.sum_multiset_map_count, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hw_def, nsmul_eq_mul]
      ring
    rw [e (fun z => ‖z - c‖), e (fun z => ‖z - c‖ ^ p)] at key
    exact key

/-- `σ_1(F) ≤ σ_p(F)` for every `p ≥ 1`: the `p`-variance is nondecreasing from `p = 1`. -/
theorem pVariance_one_le_pVariance (F : ℂ[X]) {p : ℝ} (hp : 1 ≤ p) :
    pVariance 1 F ≤ pVariance p F := by
  rw [pVariance_one_eq]
  exact ciInf_mono (bddBelow_meanDist F) fun c => meanDist_le_rpow_mean F c hp

/-- Borcea's conjecture in degree four for every `p ≥ 1` (Conjecture 1 of KPPSS for quartics, in
the zero-by-zero form of `Statement`, with the radius `σ_p` in place of `σ_1`). -/
theorem main_all_p : ∀ p : ℝ, 1 ≤ p → ∀ F : ℂ[X], F.natDegree = 4 →
    ∀ a ∈ F.roots, ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance p F := by
  intro p hp F hF a ha
  obtain ⟨ζ, hζ, h⟩ := main F hF a ha
  exact ⟨ζ, hζ, h.trans (pVariance_one_le_pVariance F hp)⟩

end BorceaDegreeFour
