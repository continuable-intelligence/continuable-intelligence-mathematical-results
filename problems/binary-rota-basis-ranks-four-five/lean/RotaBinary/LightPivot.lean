import RotaBinary.PivotN

/-!
# The light pivot exists in odd dimension

* `rowCoord_sum`: the vector `∑ c, v c` has all coordinates `1` in the basis `v`.
* `rowCoord_self`: the vector `v c` is the coordinate vector `e c`.
* **`exists_light`** (odd `N ≥ 4`): in a frame of at least two bases of `𝔽₂ᴺ` some row `i` has a
  codimension-two flat holding a vector of another row. If the row `j0` has no vector on a
  codimension-two flat of the row `i0`, then (`sum_mem_of_free`) it contains
  `s = ∑ c, A i0 c`, and a second vector of it has heavy coordinates other than all-ones, that is
  `s + A i0 c` for some `c`; so `A i0 c` is the sum of two vectors of the row `j0` and lies on a
  codimension-two flat of the row `j0` (`N ≥ 4` leaves two other indices). The heavy stratum of the
  pivot law `pivotN` is therefore empty once the pivot row is chosen.

The law uses the property of `𝔽₂` that `𝔽₄` lacks through `sum_mem_of_free` and `heavyN` (every
nonzero scalar is `1`).

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- All coordinates of the sum of a basis are `1`. -/
theorem rowCoord_sum {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v) :
    rowCoord v hv (∑ c, v c) = fun _ => 1 := by
  have h : ∑ c, v c = ∑ c, rowBasis v hv c := by
    simp [rowBasis_apply]
  funext r
  simp [rowCoord, h, map_sum, Module.Basis.repr_self, Finsupp.single_apply]

/-- A vector of the basis has one coordinate `1`. -/
theorem rowCoord_self {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (c : Fin N) : rowCoord v hv (v c) = Pi.single c 1 := by
  have h : v c = rowBasis v hv c := (rowBasis_apply v hv c).symm
  funext r
  simp [rowCoord, h, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- Coordinates are additive. -/
theorem rowCoord_add {N : ℕ} (v : Fin N → Fin N → ZMod 2) (hv : LinearIndependent (ZMod 2) v)
    (x y : Fin N → ZMod 2) : rowCoord v hv (x + y) = rowCoord v hv x + rowCoord v hv y := by
  funext r
  simp [rowCoord, map_add]

/-- **The light pivot.** For odd `N ≥ 4` and two distinct rows, some row has a
codimension-two flat holding a vector of another row. -/
theorem exists_light {N m : ℕ} (hN : Odd N) (h4 : 4 ≤ N) (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i0 j0 : Fin m) (hij : j0 ≠ i0) :
    ∃ i j, j ≠ i ∧ ∃ k a b, a ≠ b ∧
      A j k ∈ Submodule.span (ZMod 2) (A i '' {c | c ≠ a ∧ c ≠ b}) := by
  by_cases hocc : ∃ k a b, a ≠ b ∧ A j0 k ∈ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b})
  · exact ⟨i0, j0, hij, hocc⟩
  have hfree : ∀ k a b, a ≠ b →
      A j0 k ∉ Submodule.span (ZMod 2) (A i0 '' {c | c ≠ a ∧ c ≠ b}) :=
    fun k a b hab hmem => hocc ⟨k, a, b, hab, hmem⟩
  obtain ⟨k, hk⟩ := sum_mem_of_free hN A hA i0 j0 hfree
  set f := rowCoord (A i0) (hA i0) with hf
  have hfk : f (A j0 k) = fun _ => 1 := by rw [hk, hf, rowCoord_sum]
  -- a second index of the row `j0`
  have hcard1 : 1 < (univ.erase k).card := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
    omega
  obtain ⟨k', hk'⟩ : ∃ k', k' ∈ univ.erase k := by
    obtain ⟨x, hx, -⟩ := one_lt_card.1 hcard1
    exact ⟨x, hx⟩
  have hkk' : k' ≠ k := ne_of_mem_erase hk'
  have hheavy : f (A j0 k') ∈ heavyN N := rowCoord_mem_heavyN A hA i0 j0 hfree k'
  have hne1 : f (A j0 k') ≠ fun _ => 1 := by
    intro h1
    apply hkk'
    apply (hA j0).injective
    apply rowCoord_injective (A i0) (hA i0)
    rw [← hf, h1, hfk]
  obtain ⟨c, hc⟩ : ∃ c, f (A j0 k') = (fun _ => (1 : ZMod 2)) - Pi.single c 1 := by
    rcases mem_insert.1 hheavy with h1 | h1
    · exact absurd h1 hne1
    · obtain ⟨c, -, hc⟩ := mem_image.1 h1
      exact ⟨c, hc.symm⟩
  have hsum : A i0 c = A j0 k + A j0 k' := by
    apply rowCoord_injective (A i0) (hA i0)
    rw [rowCoord_add, ← hf, hfk, hc, hf, rowCoord_self]
    funext r
    simp only [Pi.add_apply, Pi.sub_apply]
    have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [← add_sub_assoc, h2, zero_sub, ZMod.neg_eq_self_mod_two]
  -- two indices of the row `j0` other than `k`, `k'`
  have hcard2 : 1 < ((univ.erase k).erase k').card := by
    rw [card_erase_of_mem hk', card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hcard2
  have hak' : a ≠ k' := ne_of_mem_erase ha
  have hak : a ≠ k := ne_of_mem_erase (mem_of_mem_erase ha)
  have hbk' : b ≠ k' := ne_of_mem_erase hb
  have hbk : b ≠ k := ne_of_mem_erase (mem_of_mem_erase hb)
  refine ⟨j0, i0, hij.symm, c, a, b, hab, ?_⟩
  rw [hsum]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨k, ⟨hak.symm, hbk.symm⟩, rfl⟩)
    (Submodule.subset_span ⟨k', ⟨hak'.symm, hbk'.symm⟩, rfl⟩)

end RotaBinary
