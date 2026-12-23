import RotaBinary.FlatChoice

/-!
# The X-step of case P-exchange by classes, and the blindness of the Y-block on a line

Coordinates of the
pivot row: `P = span (e 0, e 1)`, the *class* of a vector `v` is its image `(v 2, v 3)` in `V / P`.

* `flatX_half`: the block `X`
  when the occupant `d` of the pivot edge (`d 1 = 1`, `d ∈ P`) sits in column `0` and column `1`
  holds two vectors `b1`, `w1` of one class:
  `X = (b1 0 + w1 0) * ω (class w0, class b1)`.
* `exists_common_class` (the pigeonhole `2 + 2 > 3` of the X-step): three vectors of one row and
  four of another, all off `P`, each family with two different classes, have a common class, and
  the second family has a vector of another class.
* `flatY_eq_zero_of_line`: if the four vectors placed in columns `2, 3` have their `P`-parts on
  one line `⟨e 0⟩` of `P`, every ordering gives `Y = 0`.
* `mixed_line_frame`: a fixed frame with a mixed plane at `P` (a vector of each other row in `P`,
  both rows bases, all three classes in each remaining triple) whose six other vectors have their
  `P`-parts on `⟨e 0⟩`: every choice of the mixed-plane family gives `Y = 0`. So a certificate of
  the Y-lemma of the shape "failure of a fixed list of choices implies `det B * det C = 0`" does
  not exist on the mixed-plane case; the frame has a shared plane (`mixed_line_frame_shared`), so a
  certificate must carry a factor of the hypothesis "no shared plane".
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- **X at a one-occupant pivot**. -/
theorem flatX_half (d w0 b1 w1 : Fin 4 → ZMod 2) (d1 : d 1 = 1) (d2 : d 2 = 0) (d3 : d 3 = 0)
    (h2 : w1 2 = b1 2) (h3 : w1 3 = b1 3) :
    minor2 1 3 d w0 * minor2 0 2 b1 w1 - minor2 1 2 d w0 * minor2 0 3 b1 w1 =
      (b1 0 + w1 0) * (w0 3 * b1 2 + w0 2 * b1 3) := by
  unfold minor2
  rw [h2, h3, d1, d2, d3]
  ring_nf
  reduce_mod_char

/-- The class of a vector of `𝔽₂⁴` in `V / P`, `P = span (e 0, e 1)`. -/
def cls (v : Fin 4 → ZMod 2) : ZMod 2 × ZMod 2 := (v 2, v 3)

/-- The three nonzero classes. -/
theorem card_erase_zero_cls : ((univ : Finset (ZMod 2 × ZMod 2)).erase 0).card = 3 := by
  rw [card_erase_of_mem (mem_univ _), card_univ]
  simp

/-- **The pigeonhole of the X-step** (`2 + 2 > 3`). -/
theorem exists_common_class {m : ℕ} (b : Fin 3 → Fin 4 → ZMod 2) (w : Fin m → Fin 4 → ZMod 2)
    (hb0 : ∀ i, cls (b i) ≠ 0) (hw0 : ∀ j, cls (w j) ≠ 0)
    (hb : ∃ i i', cls (b i) ≠ cls (b i')) (hw : ∃ j j', cls (w j) ≠ cls (w j')) :
    ∃ i j j', j ≠ j' ∧ cls (w j) = cls (b i) ∧ cls (w j') ≠ cls (b i) := by
  have hcommon : ∃ i j, cls (w j) = cls (b i) := by
    by_contra hno
    push Not at hno
    set S := univ.image fun i => cls (b i) with hS
    set T := univ.image fun j => cls (w j) with hT
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro c hcS hcT
      obtain ⟨i, -, rfl⟩ := mem_image.1 hcS
      obtain ⟨j, -, hj⟩ := mem_image.1 hcT
      exact hno i j hj
    have hsub : S ∪ T ⊆ (univ : Finset (ZMod 2 × ZMod 2)).erase 0 := by
      intro c hc
      rcases mem_union.1 hc with h | h
      · obtain ⟨i, -, rfl⟩ := mem_image.1 h
        exact mem_erase.2 ⟨hb0 i, mem_univ _⟩
      · obtain ⟨j, -, rfl⟩ := mem_image.1 h
        exact mem_erase.2 ⟨hw0 j, mem_univ _⟩
    have hS2 : 1 < S.card := by
      obtain ⟨i, i', hii⟩ := hb
      exact one_lt_card.2 ⟨_, mem_image_of_mem _ (mem_univ i), _, mem_image_of_mem _ (mem_univ i'),
        hii⟩
    have hT2 : 1 < T.card := by
      obtain ⟨j, j', hjj⟩ := hw
      exact one_lt_card.2 ⟨_, mem_image_of_mem _ (mem_univ j), _, mem_image_of_mem _ (mem_univ j'),
        hjj⟩
    have h := card_le_card hsub
    rw [card_union_of_disjoint hdisj, card_erase_zero_cls] at h
    omega
  obtain ⟨i, j, hij⟩ := hcommon
  obtain ⟨j1, j2, hj12⟩ := hw
  by_cases h1 : cls (w j1) = cls (b i)
  · refine ⟨i, j, j2, fun h => ?_, hij, fun h => hj12 (by rw [h1, h])⟩
    subst h
    exact hj12 (by rw [h1, hij])
  · refine ⟨i, j, j1, fun h => ?_, hij, h1⟩
    subst h
    exact h1 hij

/-- **Blindness on a line.** If the `P`-parts of the four vectors of columns `2, 3` lie on
`⟨e 0⟩` (coordinate `1` zero), the block `Y` vanishes for every ordering. -/
theorem flatY_eq_zero_of_line (x y x' y' : Fin 4 → ZMod 2) (hx : x 1 = 0) (hy : y 1 = 0)
    (hx' : x' 1 = 0) (hy' : y' 1 = 0) : flatY x y x' y' = 0 := by
  rw [flatY_eq_rule, hx, hy, hx', hy']
  ring

/-- Row `1` of the fixed frame: `e 1`, `e 0 + e 2`, `e 0 + e 3`, `e 0 + e 2 + e 3`. -/
def lineB : Fin 4 → Fin 4 → ZMod 2 := ![![0, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![1, 0, 1, 1]]

/-- Row `2` of the fixed frame: `e 0 + e 1`, `e 0 + e 2`, `e 0 + e 3`, `e 0 + e 2 + e 3`. -/
def lineC : Fin 4 → Fin 4 → ZMod 2 := ![![1, 1, 0, 0], ![1, 0, 1, 0], ![1, 0, 0, 1], ![1, 0, 1, 1]]

/-- **The mixed-plane family is blind at a fixed frame.** `lineB`, `lineC` are bases; their first
vectors lie in `P` (a mixed plane of the coordinate row); the other three vectors of each row
have the three classes; and every placement of the remaining vectors in columns `2, 3` gives
`Y = 0`. (`decide` only on the two fixed bases and the fixed class values.) -/
theorem mixed_line_frame :
    LinearIndependent (ZMod 2) lineB ∧ LinearIndependent (ZMod 2) lineC ∧
      cls (lineB 0) = 0 ∧ cls (lineC 0) = 0 ∧
      cls (lineB 1) = (1, 0) ∧ cls (lineB 2) = (0, 1) ∧ cls (lineB 3) = (1, 1) ∧
      cls (lineC 1) = (1, 0) ∧ cls (lineC 2) = (0, 1) ∧ cls (lineC 3) = (1, 1) ∧
      ∀ i j k l : Fin 4, i ≠ 0 → j ≠ 0 → k ≠ 0 → l ≠ 0 →
        flatY (lineB i) (lineC j) (lineB k) (lineC l) = 0 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, fun i j k l hi hj hk hl => flatY_eq_zero_of_line _ _ _ _ ?_ ?_ ?_ ?_⟩
  · rw [Fintype.linearIndependent_iff]
    decide
  · rw [Fintype.linearIndependent_iff]
    decide
  · revert i
    decide
  · revert j
    decide
  · revert k
    decide
  · revert l
    decide

/-- The fixed frame has a shared plane: two vectors of `lineC` on an edge of `lineB`. -/
theorem mixed_line_frame_shared :
    lineC 1 ∈ Submodule.span (ZMod 2) {lineB 1, lineB 2} ∧
      lineC 2 ∈ Submodule.span (ZMod 2) {lineB 1, lineB 2} := by
  refine ⟨Submodule.subset_span ?_, Submodule.subset_span ?_⟩
  · left
    decide
  · right
    rw [Set.mem_singleton_iff]
    decide

end RotaBinary
