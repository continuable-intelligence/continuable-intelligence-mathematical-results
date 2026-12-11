import KSMeasure.Colour

/-! # The thirty-one rays of Conway and Kochen among the thirty-seven rays

`ck31` is the list `v₁, …, v₃₁` of the thirty-one rays of Conway and Kochen as printed by
Trandafir and Cabello, arXiv:2501.11640v3, Appendix H, display (33), written out here from the
text. The theorems place every ray of the list, up to sign, at an explicit position `idx i` among
the thirty-seven rays `heavy ++ light`, at thirty-one different positions. The check is a
certificate over this fixed table of thirty-one entries. -/

set_option autoImplicit false

namespace KSMeasure

/-- The thirty-seven rays: the thirteen heavy rays followed by the twenty-four light rays. -/
def rays37 : List Z3 := heavy ++ light

theorem rays37_length : rays37.length = 37 := by decide

/-- The ray with number `j` among the thirty-seven. -/
def ray37 (j : Fin 37) : Z3 := rays37.get (j.cast rays37_length.symm)

/-- The thirty-one rays of Conway and Kochen: `ck31 i` is `v_{i+1}` of arXiv:2501.11640v3, (33). -/
def ck31 : Fin 31 → Z3 :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (-1, 1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1),
    (0, -1, 1), (-2, 1, 0), (1, 2, 0), (2, 0, 1), (-2, 0, 1), (1, 1, 1), (-1, 1, 1), (1, -1, 1),
    (1, 1, -1), (0, 2, 1), (0, -2, 1), (1, 0, 2), (1, 0, -2), (0, 1, 2), (0, 1, -2), (-2, 1, 1),
    (2, -1, 1), (1, 2, 1), (1, 2, -1), (1, 1, 2), (-1, 1, 2), (1, -1, 2), (1, 1, -2)]

/-- The position of the ray `ck31 i` among the thirty-seven rays. -/
def idx : Fin 31 → Fin 37 :=
  ![0, 1, 2, 7, 8, 5, 6, 3, 4, 24, 21, 19, 20, 9, 12, 11, 10, 15, 16, 17, 18, 13, 14, 36, 35,
    29, 30, 25, 28, 27, 26]

/-- **The thirty-seven rays contain the thirty-one rays of Conway and Kochen**: every vector of the
list is, up to sign, the ray with number `idx i`, and `canon` takes it to that ray. -/
theorem ck31_sub_rays : ∀ i : Fin 31,
    (ck31 i = ray37 (idx i) ∨ ck31 i = -ray37 (idx i)) ∧ canon (ck31 i) = ray37 (idx i) := by
  decide +kernel

/-- The thirty-one positions are different. -/
theorem idx_injective : Function.Injective idx :=
  List.nodup_ofFn.mp (by decide +kernel)

/-- The thirty-seven vectors are different. -/
theorem rays37_nodup : rays37.Nodup := by decide +kernel

/-- The thirty-seven vectors are the canonical representatives of their rays. -/
theorem canon_ray37 : ∀ j : Fin 37, canon (ray37 j) = ray37 j := by decide +kernel

/-- Different numbers give different rays. -/
theorem ray37_injective : Function.Injective ray37 :=
  (List.nodup_iff_injective_get.mp rays37_nodup).comp (Fin.cast_injective _)

/-- The thirty-one rays of Conway and Kochen are different rays: their canonical representatives
are different. -/
theorem ck31_canon_injective : Function.Injective fun i => canon (ck31 i) := by
  intro i i' h
  simp only [(ck31_sub_rays i).2, (ck31_sub_rays i').2] at h
  exact idx_injective (ray37_injective h)

/-- **The six rays left out.** A number among the thirty-seven is the position of a ray of
Conway and Kochen exactly when its ray is not one of the six light rays `(1, -2, 0)`,
`(2, 1, 0)`, `(1, -2, 1)`, `(1, -2, -1)`, `(2, 1, 1)`, `(2, 1, -1)`; in particular every
heavy ray is one of them. -/
theorem idx_range : ∀ j : Fin 37,
    (∃ i : Fin 31, idx i = j) ↔
      ray37 j ∉ ([(1, -2, 0), (2, 1, 0), (1, -2, 1), (1, -2, -1), (2, 1, 1), (2, 1, -1)] :
        List Z3) := by
  decide +kernel

end KSMeasure
