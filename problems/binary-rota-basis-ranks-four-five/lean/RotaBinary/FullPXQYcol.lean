import RotaBinary.FullPCore

/-!
# The full-flat law with a short row, the risk of form (B): a Y-column with three vectors off `P`

In the form (B) one Y-column holds one vector `e` of `P` and three vectors `y, y', y''` off
`P`, two of them (`y, y'`) of distinct classes. The third is `y'' = z + a y + b y'` with
`z ∈ P` (its class is one of the three nonzero classes, spanned by those of `y, y'`).

* `fullPXq_ycol3`: when `e, z` are independent, the column `(e, y, y', y'')` is independent
  and its trace on `P` lies in `span {e, z}` (a change of basis reduces it to `fullP_ycol`
  for the column `(e, z, y, y')`).

## decide sites

None. `fin_cases` on one index of `Fin 4` (the entries of one column).
-/

set_option autoImplicit false

namespace RotaBinary

open Submodule Module

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- (FB-risk) **The Y-column of form (B) with three vectors off `P`.** -/
theorem fullPXq_ycol3 {P : Submodule (ZMod 2) V} {e z y y' y'' : V} (he : e ∈ P) (hz : z ∈ P)
    (hez : LinearIndependent (ZMod 2) ![e, z]) (hy : y ∉ P) (hy' : y' ∉ P) (hyy : y + y' ∉ P)
    {a b : ZMod 2} (hrel : y'' = z + a • y + b • y') :
    LinearIndependent (ZMod 2) ![e, y, y', y''] ∧
      ∀ w ∈ span (ZMod 2) (Set.range ![e, y, y', y'']), w ∈ P → w ∈ span (ZMod 2) {e, z} := by
  obtain ⟨hli, htr⟩ := fullP_ycol he hz hez hy hy' hyy
  have hold := Fintype.linearIndependent_iff.1 hli
  refine ⟨?_, fun w hw hwP => htr w ?_ hwP⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg' : g 0 • e + g 1 • y + g 2 • y' + g 3 • y'' = 0 := by
      simpa [Fin.sum_univ_four] using hg
    have key : g 0 • e + g 3 • z + (g 1 + g 3 * a) • y + (g 2 + g 3 * b) • y' = 0 := by
      have r : g 0 • e + g 3 • z + (g 1 + g 3 * a) • y + (g 2 + g 3 * b) • y' =
          g 0 • e + g 1 • y + g 2 • y' + g 3 • y'' := by
        rw [hrel]
        module
      rw [r]
      exact hg'
    have h := hold ![g 0, g 3, g 1 + g 3 * a, g 2 + g 3 * b] (by
      simpa [Fin.sum_univ_four] using key)
    have h0 : g 0 = 0 := h 0
    have h3 : g 3 = 0 := h 1
    have h1 : g 1 + g 3 * a = 0 := h 2
    have h2 : g 2 + g 3 * b = 0 := h 3
    rw [h3, zero_mul, add_zero] at h1 h2
    fin_cases i
    exacts [h0, h1, h2, h3]
  · refine span_le.2 (Set.range_subset_iff.2 fun i => ?_) hw
    have m : ∀ k : Fin 4, ![e, z, y, y'] k ∈ span (ZMod 2) (Set.range ![e, z, y, y']) :=
      fun k => subset_span ⟨k, rfl⟩
    fin_cases i
    · exact m 0
    · exact m 2
    · exact m 3
    · change y'' ∈ _
      rw [hrel]
      exact add_mem (add_mem (m 1) (smul_mem _ _ (m 2))) (smul_mem _ _ (m 3))

end RotaBinary
