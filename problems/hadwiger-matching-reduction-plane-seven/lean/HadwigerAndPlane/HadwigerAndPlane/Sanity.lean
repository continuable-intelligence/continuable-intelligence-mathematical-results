import HadwigerAndPlane.Statement

set_option autoImplicit false

/-!
# Checks of the definitions

Graph part:
* `top_hasCliqueMinor`, `bot_not_hasCliqueMinor_two`, `le_card_of_hasCliqueMinor`,
  `hasCliqueMinor_zero`, `HasCliqueMinor.mono`: `HasCliqueMinor` is neither empty nor trivial.
* `hadwiger_body_top_six`: the predicate refuted by the first conjunct of `Statement`, "no
  `K_t` minor implies `(t - 1)`-colourable" at `t ≥ 7`, holds at another instance: `t = 7` and the
  complete graph on six vertices (no `K₇` minor, six-colourable). So the negation is not vacuous.
* `hadwiger_two`: the same predicate at `t = 2`, for every graph (no `K₂` minor
  means no edge, so one colour suffices): Hadwiger's conjecture is elementary there.
* `top_seven_not_colorable_six`: the hypothesis of the predicate is not idle: the complete
  graph on seven vertices has a `K₇` minor and is not six-colourable.

Plane part:
* `plane_iff_chromaticNumber`: `PlaneChromaticSeven` is `χ = 7` for mathlib's chromatic
  number of the unit-distance graph.
* `exists_properColouring_nine`, `not_exists_properColouring_two`: `IsProperColouring` is
  satisfiable (nine colours) and depends on the number of colours (no two-colouring), so the
  negated conjunct of `PlaneChromaticSeven` is not vacuous.

`Statement` has no hypotheses (no witness needed). Every instance here is one fixed object;
no statement here is evidence for `Statement` or its negation.
-/

namespace HadwigerAndPlane

/-! ### Clique minors -/

/-- A single vertex induces a connected subgraph. -/
theorem induce_singleton_connected {V : Type} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected where
  preconnected u w := by
    rw [Subsingleton.elim u w]
  nonempty := ⟨⟨v, rfl⟩⟩

/-- The complete graph on `t` vertices has a `K_t` minor. -/
theorem top_hasCliqueMinor (t : ℕ) : HasCliqueMinor (⊤ : SimpleGraph (Fin t)) t :=
  ⟨fun i => {i}, fun i => induce_singleton_connected _ i,
    fun _ _ h => Set.disjoint_singleton.2 h,
    fun i j h => ⟨i, rfl, j, rfl, (SimpleGraph.top_adj i j).2 h⟩⟩

/-- The graph without edges on 19 vertices has no `K₂` minor. -/
theorem bot_not_hasCliqueMinor_two : ¬ HasCliqueMinor (⊥ : SimpleGraph (Fin 19)) 2 := by
  rintro ⟨B, -, -, h⟩
  obtain ⟨v, -, w, -, hvw⟩ := h 0 1 zero_ne_one
  exact hvw

/-- A `K_t` minor needs at least `t` vertices: the branch sets are nonempty and disjoint. -/
theorem le_card_of_hasCliqueMinor {V : Type} [Fintype V] {G : SimpleGraph V} {t : ℕ}
    (h : HasCliqueMinor G t) : t ≤ Fintype.card V := by
  obtain ⟨B, hc, hd, -⟩ := h
  have hne : ∀ i, ∃ v, v ∈ B i := fun i => by
    obtain ⟨⟨v, hv⟩⟩ := (hc i).nonempty
    exact ⟨v, hv⟩
  choose f hf using hne
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact Set.disjoint_left.1 (hd i j hne) (hf i) (hij ▸ hf j)
  simpa using Fintype.card_le_of_injective f hinj

/-- The empty family of branch sets is a `K₀` minor. -/
theorem hasCliqueMinor_zero {V : Type} (G : SimpleGraph V) : HasCliqueMinor G 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- A `K_t` minor contains a `K_s` minor for `s ≤ t`. -/
theorem HasCliqueMinor.mono {V : Type} {G : SimpleGraph V} {s t : ℕ} (h : HasCliqueMinor G t)
    (hst : s ≤ t) : HasCliqueMinor G s := by
  obtain ⟨B, hc, hd, ha⟩ := h
  refine ⟨fun i => B (Fin.castLE hst i), fun i => hc _, fun i j hij => hd _ _ ?_,
    fun i j hij => ha _ _ ?_⟩ <;>
    exact fun e => hij (Fin.castLE_injective hst e)

/-- The complete graph on seven vertices is not six-colourable. -/
theorem top_seven_not_colorable_six : ¬ (⊤ : SimpleGraph (Fin 7)).Colorable 6 := by
  rintro ⟨C⟩
  have hinj : Function.Injective C := fun a b h => by
    by_contra hab
    exact C.valid ((SimpleGraph.top_adj a b).2 hab) h
  have := Fintype.card_le_of_injective C hinj
  simp at this

/-- The hypothesis of the predicate is not idle at `t = 7`: `⊤` on seven vertices has a `K₇`
minor and is not six-colourable. -/
theorem top_seven : HasCliqueMinor (⊤ : SimpleGraph (Fin 7)) 7 ∧
    ¬ (⊤ : SimpleGraph (Fin 7)).Colorable (7 - 1) :=
  ⟨top_hasCliqueMinor 7, top_seven_not_colorable_six⟩

/-- The predicate refuted by `¬ HadwigerFromSeven` holds at `t = 7` and the complete graph on six
vertices: there is no `K₇` minor, and six colours suffice. -/
theorem hadwiger_body_top_six : ¬ HasCliqueMinor (⊤ : SimpleGraph (Fin 6)) 7 ∧
    (⊤ : SimpleGraph (Fin 6)).Colorable (7 - 1) := by
  refine ⟨fun h => ?_, ?_⟩
  · have := le_card_of_hasCliqueMinor h
    simp at this
  · simpa using (⊤ : SimpleGraph (Fin 6)).colorable_of_fintype

/-- Hadwiger's conjecture at `t = 2`: a graph with no `K₂` minor has no edge, so it is
one-colourable. -/
theorem hadwiger_two (V : Type) (G : SimpleGraph V) (h : ¬ HasCliqueMinor G 2) :
    G.Colorable (2 - 1) := by
  refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) fun {v w} hvw => ?_⟩
  exfalso
  refine h ⟨![{v}, {w}], fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact induce_singleton_connected G v
    · exact induce_singleton_connected G w
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Set.disjoint_singleton.2 (G.ne_of_adj hvw)
    · exact Set.disjoint_singleton.2 (G.ne_of_adj hvw).symm
    · exact absurd rfl hij
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨v, rfl, w, rfl, hvw⟩
    · exact ⟨w, rfl, v, rfl, hvw.symm⟩
    · exact absurd rfl hij

/-! ### The plane -/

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

/-- `PlaneChromaticSeven` is the equality `χ(ℝ²) = 7` for mathlib's chromatic number. -/
theorem plane_iff_chromaticNumber :
    PlaneChromaticSeven ↔ unitDistanceGraph.chromaticNumber = 7 := by
  have h := SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := unitDistanceGraph) (n := 6)
  rw [show ((6 : ℕ) : ℕ∞) + 1 = 7 by rfl] at h
  rw [h, colorable_iff, colorable_iff, PlaneChromaticSeven]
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
  -- pigeonhole: three vertices, two colours
  obtain ⟨i, j, hij, h⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 3 => c (triangle i)) (by simp)
  exact hc _ _ (triangle_dist i j hij) h

end HadwigerAndPlane
