import BorceaDegreeFour.Sanity

set_option autoImplicit false

/-!
# Matching lower bounds for `σ_1` (Lemma 3(b) of the note)

For any center `c`, a family of disjoint pairs of zeros (a sub-multiset of the zeros) gives
`∑_pairs |z - w| ≤ ∑_pairs (|z - c| + |w - c|) ≤ ∑_zeros |ζ - c|`, so
`(∑_pairs |z - w|) / n ≤ σ_1(F)`. With one pair this gives `(x_n - x_1)/n ≤ σ_1` for the
extreme real zeros; with two pairs in degree four it bounds
`σ_1` below by every perfect matching of the four zeros.
-/

namespace BorceaDegreeFour

open Polynomial

lemma sum_map_le_of_le {s t : Multiset ℂ} (h : s ≤ t) (g : ℂ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (s.map g).sum ≤ (t.map g).sum := by
  obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp h
  rw [Multiset.map_add, Multiset.sum_add]
  exact le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx; exact hg y)

/-- Matching bound: disjoint pairs of zeros (as a sub-multiset of the zeros) bound `σ_1` below. -/
theorem matching_le_pVariance_one (F : ℂ[X]) (pairs : Multiset (ℂ × ℂ))
    (h : pairs.map Prod.fst + pairs.map Prod.snd ≤ F.roots) :
    (pairs.map fun p => ‖p.1 - p.2‖).sum / F.natDegree ≤ pVariance 1 F := by
  apply le_pVariance_one
  intro c
  unfold meanDist
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h1 := sum_map_le_of_le h (fun z => ‖z - c‖) (fun z => norm_nonneg _)
  rw [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Multiset.map_map,
    ← Multiset.sum_map_add] at h1
  refine le_trans (Multiset.sum_map_le_sum_map _ _ fun p _ => ?_) h1
  simp only [Function.comp_apply]
  calc ‖p.1 - p.2‖ ≤ ‖p.1 - c‖ + ‖c - p.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖p.1 - c‖ + ‖p.2 - c‖ := by rw [norm_sub_rev c p.2]

/-- One pair (Lemma 3(b) of the note): two zeros `z, w` (counted as a sub-multiset) give
`|z - w| / n ≤ σ_1(F)`. -/
theorem pair_le_pVariance_one (F : ℂ[X]) (z w : ℂ) (h : ({z, w} : Multiset ℂ) ≤ F.roots) :
    ‖z - w‖ / F.natDegree ≤ pVariance 1 F := by
  have := matching_le_pVariance_one F {(z, w)} (by simpa using h)
  simpa using this

end BorceaDegreeFour
