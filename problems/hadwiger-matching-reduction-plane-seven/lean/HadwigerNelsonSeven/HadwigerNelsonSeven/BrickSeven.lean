import HadwigerNelsonSeven.Sanity

set_option autoImplicit false

/-!
# A proper seven-colouring of the plane by bricks

The upper bound `χ(ℝ²) ≤ 7` is classical: OpenAI, *The Euclidean plane is not five-colorable*
(23 September 2026), Sec. 1, describes the hexagonal construction of Hadwiger and Isbell:

> Take Voronoi hexagons of a triangular lattice, each with circumradius `r = 2/5`. [...]
> Multiplication by `2 − ω` gives a similar sublattice of index seven, since `|2 − ω|² = 7`.
> Color centers by its seven cosets, and give each point the color of its hexagon [...]

This file proves the same bound with bricks in place of hexagons; the bricks have the adjacency of
the hexagons, and the colouring is again by the cosets of an index-seven sublattice. Row `j` is the
strip `3j/5 ≤ y < 3(j + 1)/5`; in row `j` brick `i` is `4(i + 2j/5)/5 ≤ x < 4(i + 1 + 2j/5)/5`;
the brick `(i, j)` gets colour `i + 5j mod 7`. Two points of one brick differ by less than `4/5`
horizontally and `3/5` vertically, so they are less than `1` apart. Two distinct bricks of one
colour are separated by more than `1`: the case analysis on the row difference is in
`brickColour_proper`.
-/

namespace HadwigerNelsonSeven

/-- The row of a point: `⌊5y/3⌋`. -/
noncomputable def brickRow (p : Plane) : ℤ := ⌊5 * p 1 / 3⌋

/-- The brick of a point in its row: `⌊5x/4 − 2j/5⌋` for the row `j`. -/
noncomputable def brickCol (p : Plane) : ℤ := ⌊5 * p 0 / 4 - 2 * (brickRow p : ℝ) / 5⌋

/-- The colour of a point: `i + 5j mod 7` for its brick `(i, j)`. -/
noncomputable def brickColour (p : Plane) : ZMod 7 := ((brickCol p + 5 * brickRow p : ℤ) : ZMod 7)

/-- The integer part of the brick structure: two distinct bricks `(i, j)`, `(i + a, j + b)` of one
colour have `a + 5b ≡ 0 mod 7`; the cases are listed by the row difference `b`. -/
theorem brick_cases (a b m : ℤ) (h : a + 5 * b = 7 * m) :
    3 ≤ b ∨ b ≤ -3 ∨ (b = 0 ∧ a = 0) ∨ (b = 0 ∧ 7 ≤ a) ∨ (b = 0 ∧ a ≤ -7) ∨
      (b = 1 ∧ 2 ≤ a) ∨ (b = 1 ∧ a ≤ -5) ∨ (b = -1 ∧ 5 ≤ a) ∨ (b = -1 ∧ a ≤ -2) ∨
      (b = 2 ∧ 4 ≤ a) ∨ (b = 2 ∧ a ≤ -3) ∨ (b = -2 ∧ 3 ≤ a) ∨ (b = -2 ∧ a ≤ -4) := by
  have hb : 3 ≤ b ∨ b ≤ -3 ∨ b = 0 ∨ b = 1 ∨ b = -1 ∨ b = 2 ∨ b = -2 := by omega
  rcases hb with hb | hb | hb | hb | hb | hb | hb
  · exact Or.inl hb
  · exact Or.inr (Or.inl hb)
  · subst hb
    have : m ≤ -1 ∨ m = 0 ∨ 1 ≤ m := by omega
    omega
  · subst hb
    have : m ≤ 0 ∨ 1 ≤ m := by omega
    omega
  · subst hb
    have : m ≤ -1 ∨ 0 ≤ m := by omega
    omega
  · subst hb
    have : m ≤ 1 ∨ 2 ≤ m := by omega
    omega
  · subst hb
    have : m ≤ -2 ∨ -1 ≤ m := by omega
    omega

/-- A lower bound on a coordinate difference gives a lower bound on its square. -/
theorem sq_lt_sq_of_lt_sub {x y c : ℝ} (hc : 0 ≤ c) (h : c < x - y ∨ c < y - x) :
    c ^ 2 < (x - y) ^ 2 := by
  rcases h with h | h <;> nlinarith

/-- Two points at distance one get different brick colours. -/
theorem brickColour_proper (p q : Plane) (h : dist p q = 1) : brickColour p ≠ brickColour q := by
  intro hc
  simp only [brickColour] at hc
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hc
  obtain ⟨m, hm⟩ := hc
  push_cast at hm
  have hd := dist_sq p q
  rw [h] at hd
  set j := brickRow p with hjdef
  set j' := brickRow q with hj'def
  set i := brickCol p with hidef
  set i' := brickCol q with hi'def
  have hj1 : (j : ℝ) ≤ 5 * p 1 / 3 := Int.floor_le _
  have hj2 : 5 * p 1 / 3 < j + 1 := Int.lt_floor_add_one _
  have hj1' : (j' : ℝ) ≤ 5 * q 1 / 3 := Int.floor_le _
  have hj2' : 5 * q 1 / 3 < j' + 1 := Int.lt_floor_add_one _
  have hi1 : (i : ℝ) ≤ 5 * p 0 / 4 - 2 * (j : ℝ) / 5 := Int.floor_le _
  have hi2 : 5 * p 0 / 4 - 2 * (j : ℝ) / 5 < i + 1 := Int.lt_floor_add_one _
  have hi1' : (i' : ℝ) ≤ 5 * q 0 / 4 - 2 * (j' : ℝ) / 5 := Int.floor_le _
  have hi2' : 5 * q 0 / 4 - 2 * (j' : ℝ) / 5 < i' + 1 := Int.lt_floor_add_one _
  have hab : (i' - i) + 5 * (j' - j) = 7 * m := by linarith
  have hx := sq_nonneg (p 0 - q 0)
  have hy := sq_nonneg (p 1 - q 1)
  rcases brick_cases (i' - i) (j' - j) m hab with
    hb | hb | ⟨hb, ha⟩ | ⟨hb, ha⟩ | ⟨hb, ha⟩ | ⟨hb, ha⟩ | ⟨hb, ha⟩ | ⟨hb, ha⟩ | ⟨hb, ha⟩ |
      ⟨hb, ha⟩ | ⟨hb, ha⟩ | ⟨hb, ha⟩ | ⟨hb, ha⟩
  · have : (j : ℝ) + 3 ≤ j' := by exact_mod_cast (by linarith : j + 3 ≤ j')
    have := sq_lt_sq_of_lt_sub (x := p 1) (y := q 1) (c := 6 / 5) (by norm_num)
      (Or.inr (by linarith))
    linarith
  · have : (j' : ℝ) + 3 ≤ j := by exact_mod_cast (by linarith : j' + 3 ≤ j)
    have := sq_lt_sq_of_lt_sub (x := p 1) (y := q 1) (c := 6 / 5) (by norm_num)
      (Or.inl (by linarith))
    linarith
  · have e1 : (j' : ℝ) = j := by exact_mod_cast (by linarith : j' = j)
    have e2 : (i' : ℝ) = i := by exact_mod_cast (by linarith : i' = i)
    rw [e1] at hj1' hj2' hi1' hi2'
    rw [e2] at hi1' hi2'
    have u : (p 0 - q 0) ^ 2 < 16 / 25 := by
      have : |p 0 - q 0| < 4 / 5 := by rw [abs_lt]; constructor <;> linarith
      rw [← sq_abs]; nlinarith [abs_nonneg (p 0 - q 0)]
    have v : (p 1 - q 1) ^ 2 < 9 / 25 := by
      have : |p 1 - q 1| < 3 / 5 := by rw [abs_lt]; constructor <;> linarith
      rw [← sq_abs]; nlinarith [abs_nonneg (p 1 - q 1)]
    linarith
  · have e1 : (j' : ℝ) = j := by exact_mod_cast (by linarith : j' = j)
    have e2 : (i : ℝ) + 7 ≤ i' := by exact_mod_cast (by linarith : i + 7 ≤ i')
    rw [e1] at hi1' hi2'
    have := sq_lt_sq_of_lt_sub (x := p 0) (y := q 0) (c := 1) (by norm_num) (Or.inr (by linarith))
    linarith
  · have e1 : (j' : ℝ) = j := by exact_mod_cast (by linarith : j' = j)
    have e2 : (i' : ℝ) + 7 ≤ i := by exact_mod_cast (by linarith : i' + 7 ≤ i)
    rw [e1] at hi1' hi2'
    have := sq_lt_sq_of_lt_sub (x := p 0) (y := q 0) (c := 1) (by norm_num) (Or.inl (by linarith))
    linarith
  · have e1 : (j' : ℝ) = j + 1 := by exact_mod_cast (by linarith : j' = j + 1)
    have e2 : (i : ℝ) + 2 ≤ i' := by exact_mod_cast (by linarith : i + 2 ≤ i')
    rw [e1] at hi1' hi2'
    have := sq_lt_sq_of_lt_sub (x := p 0) (y := q 0) (c := 1) (by norm_num) (Or.inr (by linarith))
    linarith
  · have e1 : (j' : ℝ) = j + 1 := by exact_mod_cast (by linarith : j' = j + 1)
    have e2 : (i' : ℝ) + 5 ≤ i := by exact_mod_cast (by linarith : i' + 5 ≤ i)
    rw [e1] at hi1' hi2'
    have := sq_lt_sq_of_lt_sub (x := p 0) (y := q 0) (c := 1) (by norm_num) (Or.inl (by linarith))
    linarith
  · have e1 : (j' : ℝ) = j - 1 := by exact_mod_cast (by linarith : j' = j - 1)
    have e2 : (i : ℝ) + 5 ≤ i' := by exact_mod_cast (by linarith : i + 5 ≤ i')
    rw [e1] at hi1' hi2'
    have := sq_lt_sq_of_lt_sub (x := p 0) (y := q 0) (c := 1) (by norm_num) (Or.inr (by linarith))
    linarith
  · have e1 : (j' : ℝ) = j - 1 := by exact_mod_cast (by linarith : j' = j - 1)
    have e2 : (i' : ℝ) + 2 ≤ i := by exact_mod_cast (by linarith : i' + 2 ≤ i)
    rw [e1] at hi1' hi2'
    have := sq_lt_sq_of_lt_sub (x := p 0) (y := q 0) (c := 1) (by norm_num) (Or.inl (by linarith))
    linarith
  · have e1 : (j' : ℝ) = j + 2 := by exact_mod_cast (by linarith : j' = j + 2)
    have e2 : (i : ℝ) + 4 ≤ i' := by exact_mod_cast (by linarith : i + 4 ≤ i')
    rw [e1] at hi1' hi2' hj1' hj2'
    have u := sq_lt_sq_of_lt_sub (x := p 0) (y := q 0) (c := 24 / 25) (by norm_num)
      (Or.inr (by linarith))
    have v := sq_lt_sq_of_lt_sub (x := p 1) (y := q 1) (c := 3 / 5) (by norm_num)
      (Or.inr (by linarith))
    linarith
  · have e1 : (j' : ℝ) = j + 2 := by exact_mod_cast (by linarith : j' = j + 2)
    have e2 : (i' : ℝ) + 3 ≤ i := by exact_mod_cast (by linarith : i' + 3 ≤ i)
    rw [e1] at hi1' hi2' hj1' hj2'
    have u := sq_lt_sq_of_lt_sub (x := p 0) (y := q 0) (c := 24 / 25) (by norm_num)
      (Or.inl (by linarith))
    have v := sq_lt_sq_of_lt_sub (x := p 1) (y := q 1) (c := 3 / 5) (by norm_num)
      (Or.inr (by linarith))
    linarith
  · have e1 : (j' : ℝ) = j - 2 := by exact_mod_cast (by linarith : j' = j - 2)
    have e2 : (i : ℝ) + 3 ≤ i' := by exact_mod_cast (by linarith : i + 3 ≤ i')
    rw [e1] at hi1' hi2' hj1' hj2'
    have u := sq_lt_sq_of_lt_sub (x := p 0) (y := q 0) (c := 24 / 25) (by norm_num)
      (Or.inr (by linarith))
    have v := sq_lt_sq_of_lt_sub (x := p 1) (y := q 1) (c := 3 / 5) (by norm_num)
      (Or.inl (by linarith))
    linarith
  · have e1 : (j' : ℝ) = j - 2 := by exact_mod_cast (by linarith : j' = j - 2)
    have e2 : (i' : ℝ) + 4 ≤ i := by exact_mod_cast (by linarith : i' + 4 ≤ i)
    rw [e1] at hi1' hi2' hj1' hj2'
    have u := sq_lt_sq_of_lt_sub (x := p 0) (y := q 0) (c := 24 / 25) (by norm_num)
      (Or.inl (by linarith))
    have v := sq_lt_sq_of_lt_sub (x := p 1) (y := q 1) (c := 3 / 5) (by norm_num)
      (Or.inl (by linarith))
    linarith

/-- The second conjunct of `Statement`: the plane has a proper seven-colouring. -/
theorem exists_properColouring_seven : ∃ c : Plane → Fin 7, IsProperColouring c :=
  ⟨brickColour, fun p q h => brickColour_proper p q h⟩

end HadwigerNelsonSeven
