import RotaBinary.PivotN

/-!
# The light pair in every dimension

The pivot law `pivotN` at a row `i0` gives either
a vector of another row on a codimension-two flat of `i0` (the light pair `(i0, j)`), or, in its
heavy disjunct, every two other rows share at least `N - 1` vectors. With two further rows
`j0 /= j1` and `N >= 3` the heavy disjunct gives a shared vector `A j1 k' = A j0 k`; any two
indices `a /= b` of the row `j0` other than `k` put it on the flat `F_ab (A j0)`, so `(j0, j1)`
is a light pair. No parity of `N` is used: the heavy branch of `pivotN` in even dimension (the
antipodal family) passes to the light locus as well.

* **`exists_light_pair_of_three_rows`** (the light pair law): three distinct rows give a light pair,
  every `N >= 3`.
* `exists_light_pair`: the frame of `R2' n` (`n >= 3` bases of `𝔽₂ⁿ⁺¹`) has a light pair.

## decide sites

None.
-/

set_option autoImplicit false

namespace RotaBinary

open Finset

/-- **The light pair law.** In a frame of bases of `𝔽₂ᴺ`, `N >= 3`, with three distinct rows, some
row `i` has a codimension-two flat holding a vector of another row `j`. -/
theorem exists_light_pair_of_three_rows {N m : ℕ} (hN : 3 ≤ N) (A : Fin m → Fin N → Fin N → ZMod 2)
    (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) (i0 j0 j1 : Fin m) (h0 : j0 ≠ i0)
    (h1 : j1 ≠ i0) (h01 : j0 ≠ j1) :
    ∃ i j, j ≠ i ∧ ∃ k a b, a ≠ b ∧
      A j k ∈ Submodule.span (ZMod 2) (A i '' {c | c ≠ a ∧ c ≠ b}) := by
  rcases pivotN A hA i0 with ⟨j, hj, hocc⟩ | hheavy
  · exact ⟨i0, j, hj, hocc⟩
  have hc := hheavy j0 j1 h0 h1
  have hpos : 0 < (univ.image (A j0) ∩ univ.image (A j1)).card := by omega
  obtain ⟨x, hx⟩ := card_pos.1 hpos
  obtain ⟨hx0, hx1⟩ := mem_inter.1 hx
  obtain ⟨k, -, rfl⟩ := mem_image.1 hx0
  obtain ⟨k', -, hk'⟩ := mem_image.1 hx1
  have hcard : 1 < (univ.erase k).card := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hcard
  refine ⟨j0, j1, h01.symm, k', a, b, hab, ?_⟩
  rw [hk']
  exact Submodule.subset_span ⟨k, ⟨(ne_of_mem_erase ha).symm, (ne_of_mem_erase hb).symm⟩, rfl⟩

/-- The frame of `R2' n`, `n >= 3` bases of `𝔽₂ⁿ⁺¹`, has a light pair (rows `0, 1, 2` in the
light pair law). -/
theorem exists_light_pair {n : ℕ} (hn : 3 ≤ n)
    (A : Fin n → Fin (n + 1) → Fin (n + 1) → ZMod 2) (hA : ∀ i, LinearIndependent (ZMod 2) (A i)) :
    ∃ i j, j ≠ i ∧ ∃ k a b, a ≠ b ∧
      A j k ∈ Submodule.span (ZMod 2) (A i '' {c | c ≠ a ∧ c ≠ b}) := by
  have h0 : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have h1 : (⟨2, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  have h01 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  exact exists_light_pair_of_three_rows (by omega) A hA _ _ _ h0 h1 h01

end RotaBinary
