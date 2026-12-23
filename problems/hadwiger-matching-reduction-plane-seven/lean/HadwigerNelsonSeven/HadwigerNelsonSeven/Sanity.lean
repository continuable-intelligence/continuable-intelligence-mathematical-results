import HadwigerNelsonSeven.Statement

set_option autoImplicit false

/-!
# Sanity of the statement

* `statement_iff_chromaticNumber`: `Statement` says exactly that the chromatic number of the
  unit-distance graph of the plane is seven, in mathlib's `SimpleGraph.chromaticNumber`.
* The predicate `IsProperColouring`, refuted for six colours by the first conjunct, is satisfiable
  on the same plane with nine colours (`exists_properColouring_nine`: squares of side `1/2`
  coloured by their two indices modulo three), and fails for two colours
  (`not_exists_properColouring_two`: an equilateral unit triangle). So the negation in
  `Statement` is not vacuous, and the predicate depends on the number of colours.
-/

namespace HadwigerNelsonSeven

/-- The unit-distance graph of the plane: two points are adjacent when their distance is one. -/
def unitDistanceGraph : SimpleGraph Plane where
  Adj x y := dist x y = 1
  symm := ⟨fun x y (h : dist x y = 1) => (dist_comm y x).trans h⟩
  loopless := ⟨fun x (h : dist x x = 1) => by simp at h⟩

theorem adj_iff {x y : Plane} : unitDistanceGraph.Adj x y ↔ dist x y = 1 := Iff.rfl

theorem colorable_iff (n : ℕ) :
    unitDistanceGraph.Colorable n ↔ ∃ c : Plane → Fin n, IsProperColouring c := by
  constructor
  · rintro ⟨C⟩
    exact ⟨C, fun x y h => C.valid (adj_iff.mpr h)⟩
  · rintro ⟨c, hc⟩
    exact ⟨SimpleGraph.Coloring.mk c fun {x y} h => hc x y (adj_iff.mp h)⟩

/-- `Statement` is the equality `χ(ℝ²) = 7` for mathlib's chromatic number. -/
theorem statement_iff_chromaticNumber :
    Statement ↔ unitDistanceGraph.chromaticNumber = 7 := by
  have h := SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := unitDistanceGraph) (n := 6)
  rw [show ((6 : ℕ) : ℕ∞) + 1 = 7 by rfl] at h
  rw [h, colorable_iff, colorable_iff, Statement]
  exact and_comm

/-- The distance in the plane through coordinates. -/
theorem dist_sq (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

/-- Two reals whose floors agree modulo three are less than one or more than two apart. -/
theorem floor_mod_three {u v : ℝ} (h : ((⌊u⌋ : ℤ) : ZMod 3) = ((⌊v⌋ : ℤ) : ZMod 3)) :
    (u - v) ^ 2 < 1 ∨ 4 < (u - v) ^ 2 := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨m, hm⟩ := h
  have hu := Int.floor_le u
  have hu' := Int.lt_floor_add_one u
  have hv := Int.floor_le v
  have hv' := Int.lt_floor_add_one v
  have hm' : ((⌊v⌋ : ℤ) : ℝ) - ⌊u⌋ = 3 * m := by exact_mod_cast hm
  rcases lt_trichotomy m 0 with hneg | hzero | hpos
  · right
    have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith
  · left
    subst hzero
    simp at hm'
    nlinarith
  · right
    have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
    nlinarith

/-- The colour of a point: the indices of its square of side `1/2`, modulo three. -/
noncomputable def gridColour (p : Plane) : ZMod 3 × ZMod 3 :=
  (((⌊2 * p 0⌋ : ℤ) : ZMod 3), ((⌊2 * p 1⌋ : ℤ) : ZMod 3))

theorem gridColour_proper (x y : Plane) (h : dist x y = 1) : gridColour x ≠ gridColour y := by
  intro he
  simp only [gridColour, Prod.mk.injEq] at he
  have hd := dist_sq x y
  rw [h] at hd
  have h0 := floor_mod_three he.1
  have h1 := floor_mod_three he.2
  have e0 : (2 * x 0 - 2 * y 0) ^ 2 = 4 * (x 0 - y 0) ^ 2 := by ring
  have e1 : (2 * x 1 - 2 * y 1) ^ 2 = 4 * (x 1 - y 1) ^ 2 := by ring
  rw [e0] at h0
  rw [e1] at h1
  have p0 := sq_nonneg (x 0 - y 0)
  have p1 := sq_nonneg (x 1 - y 1)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> nlinarith

/-- A proper nine-colouring of the plane. -/
theorem exists_properColouring_nine : ∃ c : Plane → Fin 9, IsProperColouring c := by
  have hcard : Fintype.card (ZMod 3 × ZMod 3) = Fintype.card (Fin 9) := by simp
  let e := Fintype.equivOfCardEq hcard
  exact ⟨fun p => e (gridColour p), fun x y h he => gridColour_proper x y h (e.injective he)⟩

/-- The three vertices of an equilateral unit triangle. -/
noncomputable def triangle : Fin 3 → Plane :=
  ![!₂[0, 0], !₂[1, 0], !₂[1 / 2, Real.sqrt 3 / 2]]

theorem triangle_dist (i j : Fin 3) (hij : i ≠ j) : dist (triangle i) (triangle j) = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have key : dist (triangle i) (triangle j) ^ 2 = 1 := by
    rw [dist_sq]
    fin_cases i <;> fin_cases j <;> simp [triangle] at hij ⊢ <;> nlinarith
  have hn := dist_nonneg (x := triangle i) (y := triangle j)
  nlinarith [key]

/-- There is no proper two-colouring of the plane. -/
theorem not_exists_properColouring_two : ¬ ∃ c : Plane → Fin 2, IsProperColouring c := by
  rintro ⟨c, hc⟩
  have h01 := hc _ _ (triangle_dist 0 1 (by decide))
  have h02 := hc _ _ (triangle_dist 0 2 (by decide))
  have h12 := hc _ _ (triangle_dist 1 2 (by decide))
  revert h01 h02 h12
  generalize c (triangle 0) = a
  generalize c (triangle 1) = b
  generalize c (triangle 2) = d
  revert a b d
  decide

end HadwigerNelsonSeven
