import HadwigerNelsonSeven.TernaryAnnulus

set_option autoImplicit false

/-!
# The local model: the relation set of the local palette step has a solution

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.2, derives the
relations (5.2) and Lemma 5.2 (2) at a centre `x`, Lemma 5.2 (3) for centres `z, x′ ∈ x + B`, and
Corollary 5.4 at `x` and at `x + e`, from the separation of two families of unit pairs only: pairs
with one end in the thin annulus `N_η` about `x`, and pairs with both ends near the unit circles
about the centres `x + e`, `e ∈ B`.

This file builds, for `x = 0`, `y₀ = (1, 0)`, `η = 1/1000` and the band arc `[-1°, 1°)`, one
colouring into six labels that separates both families while the band region carries arbitrary
labels of the triple `A = {0, 1, 2}`:
- `annulus_pattern_six`: the arc colouring `g` of `N_η` separates every unit pair of `N_η`.
- `overlap_pattern_six`: on `N_η ∩ T` (`T` the annulus `49/50 ≤ |· − y₀| ≤ 51/50`) the arc colour
  and the nine-sector colour of the three-label model about `y₀` are both the forced label `4`.
- `cross_pattern_six`: a point of `N_η` with forced label and a point of `T` at distance one never
  share a label.
- `m1prime_model`: the combined colouring separates `(N_η × ℝ²) ∪ (U⁺ × U⁺)` and restricts to the
  given labels of `A` on the band region.
All angular conditions are closed cosine windows (law of cosines plus monotonicity of the cosine on
`[0, π]`); the only case split is over the eleven arcs of the fixed list.
-/

namespace HadwigerNelsonSeven

open Real

theorem cos_pi_div_three_sub_eq (δ : ℝ) : cos (π / 3 - δ) = 1 / 2 * cos δ + √3 / 2 * sin δ := by
  rw [cos_sub, cos_pi_div_three, sin_pi_div_three]

theorem cos_pi_div_three_add_eq (δ : ℝ) : cos (π / 3 + δ) = 1 / 2 * cos δ - √3 / 2 * sin δ := by
  rw [cos_add, cos_pi_div_three, sin_pi_div_three]

theorem sqrt_three_gt : (1732 / 1000 : ℝ) < √3 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

theorem sqrt_three_lt : √3 < (17321 / 10000 : ℝ) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- On `[0, π]`, a cosine strictly between `cos (π/3 + δ)` and `cos (π/3 − δ)` pins the angle. -/
theorem mem_window_of_cos {E δ : ℝ} (hE0 : 0 ≤ E) (hEπ : E ≤ π) (hδ : 0 < δ) (hδ' : δ < π / 3)
    (h1 : cos (π / 3 + δ) < cos E) (h2 : cos E < cos (π / 3 - δ)) :
    π / 3 - δ < E ∧ E < π / 3 + δ := by
  constructor
  · by_contra h
    have := cos_le_cos_of_nonneg_of_le_pi hE0 (by linarith) (not_lt.mp h)
    linarith
  · by_contra h
    have := cos_le_cos_of_nonneg_of_le_pi (by linarith) hEπ (not_lt.mp h)
    linarith

/-- The same window for an angle difference `D` with `|D| < 2π`: `|D|` or `2π − |D|` lies in
`(π/3 − δ, π/3 + δ)`. -/
theorem abs_mem_window {D δ : ℝ} (hD : |D| < 2 * π) (hδ : 0 < δ) (hδ' : δ < π / 3)
    (h1 : cos (π / 3 + δ) < cos D) (h2 : cos D < cos (π / 3 - δ)) :
    (π / 3 - δ < |D| ∧ |D| < π / 3 + δ) ∨
      (π / 3 - δ < 2 * π - |D| ∧ 2 * π - |D| < π / 3 + δ) := by
  rw [← cos_abs D] at h1 h2
  rcases le_or_gt |D| π with hle | hgt
  · exact Or.inl (mem_window_of_cos (abs_nonneg D) hle hδ hδ' h1 h2)
  · right
    have e : cos |D| = cos (2 * π - |D|) := (cos_two_pi_sub _).symm
    rw [e] at h1 h2
    exact mem_window_of_cos (by linarith) (by linarith) hδ hδ' h1 h2

/-- Window of one degree: `cos 61° < 0.498` and `0.502 < cos 59°`. -/
theorem cos_window_one :
    cos (π / 3 + π / 180) < 249 / 500 ∧ 251 / 500 < cos (π / 3 - π / 180) := by
  have hp1 := pi_gt_d4
  have hp2 := pi_lt_d4
  have hs := sin_gt_sub_cube (x := π / 180) (by positivity)
  have hc := one_sub_sq_div_two_le_cos (x := π / 180)
  have hc1 := cos_le_one (π / 180)
  have h3 := sqrt_three_gt
  have hs0 : (1744 / 100000 : ℝ) < sin (π / 180) := by nlinarith
  rw [cos_pi_div_three_add_eq, cos_pi_div_three_sub_eq]
  constructor <;> nlinarith

/-- Window of ten degrees: `cos 70° < 0.42` and `0.58 < cos 50°`. -/
theorem cos_window_ten :
    cos (π / 3 + π / 18) < 21 / 50 ∧ 29 / 50 < cos (π / 3 - π / 18) := by
  have hp1 := pi_gt_d4
  have hp2 := pi_lt_d4
  have hs := sin_gt_sub_cube (x := π / 18) (by positivity)
  have hc := one_sub_sq_div_two_le_cos (x := π / 18)
  have hc1 := cos_le_one (π / 18)
  have h3 := sqrt_three_gt
  have hs0 : (17 / 100 : ℝ) < sin (π / 18) := by nlinarith
  rw [cos_pi_div_three_add_eq, cos_pi_div_three_sub_eq]
  constructor <;> nlinarith

/-- Window of two degrees: `cos 62° < 0.478` and `0.522 < cos 58°`. -/
theorem cos_window_two :
    cos (π / 3 + π / 90) < 239 / 500 ∧ 261 / 500 < cos (π / 3 - π / 90) := by
  have hp1 := pi_gt_d4
  have hp2 := pi_lt_d4
  have hs := sin_gt_sub_cube (x := π / 90) (by positivity)
  have hc := one_sub_sq_div_two_le_cos (x := π / 90)
  have hc1 := cos_le_one (π / 90)
  have h3 := sqrt_three_gt
  have hs0 : (3488 / 100000 : ℝ) < sin (π / 90) := by nlinarith
  rw [cos_pi_div_three_add_eq, cos_pi_div_three_sub_eq]
  constructor <;> nlinarith

/-- Outer bounds at two degrees: `0.469 ≤ cos 62°` and `cos 58° ≤ 0.531`. -/
theorem cos_window_two_outer :
    469 / 1000 ≤ cos (π / 3 + π / 90) ∧ cos (π / 3 - π / 90) ≤ 531 / 1000 := by
  have hp1 := pi_gt_d4
  have hp2 := pi_lt_d4
  have hs := sin_lt (x := π / 90) (by positivity)
  have hs' := sin_pos_of_pos_of_lt_pi (x := π / 90) (by positivity) (by linarith)
  have hc := one_sub_sq_div_two_le_cos (x := π / 90)
  have hc1 := cos_le_one (π / 90)
  have h3 := sqrt_three_lt
  have h3' := sqrt_three_gt
  have hs0 : sin (π / 90) < (3491 / 100000 : ℝ) := by nlinarith
  rw [cos_pi_div_three_add_eq, cos_pi_div_three_sub_eq]
  constructor <;> nlinarith

/-- The arc colouring of the local model at the angle `u` (in degrees, `u ∈ [-1, 359)`): the band
`[-1, 1)` gets `b`. -/
noncomputable def arcColour (b : Fin 6) (u : ℝ) : Fin 6 :=
  if u < 1 then b else if u < 58 then 0 else if u < 62 then 4 else if u < 101 then 1
  else if u < 140 then 2 else if u < 180 then 0 else if u < 220 then 1 else if u < 259 then 2
  else if u < 298 then 0 else if u < 302 then 4 else 1

/-- The eleven arcs of the list, with the colour on each. -/
theorem arcColour_cases (b : Fin 6) (u : ℝ) :
    (u < 1 ∧ arcColour b u = b) ∨ (1 ≤ u ∧ u < 58 ∧ arcColour b u = 0) ∨
    (58 ≤ u ∧ u < 62 ∧ arcColour b u = 4) ∨ (62 ≤ u ∧ u < 101 ∧ arcColour b u = 1) ∨
    (101 ≤ u ∧ u < 140 ∧ arcColour b u = 2) ∨ (140 ≤ u ∧ u < 180 ∧ arcColour b u = 0) ∨
    (180 ≤ u ∧ u < 220 ∧ arcColour b u = 1) ∨ (220 ≤ u ∧ u < 259 ∧ arcColour b u = 2) ∨
    (259 ≤ u ∧ u < 298 ∧ arcColour b u = 0) ∨ (298 ≤ u ∧ u < 302 ∧ arcColour b u = 4) ∨
    (302 ≤ u ∧ arcColour b u = 1) := by
  unfold arcColour
  rcases lt_or_ge u 1 with h1 | h1
  · exact Or.inl ⟨h1, if_pos h1⟩
  rw [if_neg (not_lt.mpr h1)]; right
  rcases lt_or_ge u 58 with h2 | h2
  · exact Or.inl ⟨h1, h2, if_pos h2⟩
  rw [if_neg (not_lt.mpr h2)]; right
  rcases lt_or_ge u 62 with h3 | h3
  · exact Or.inl ⟨h2, h3, if_pos h3⟩
  rw [if_neg (not_lt.mpr h3)]; right
  rcases lt_or_ge u 101 with h4 | h4
  · exact Or.inl ⟨h3, h4, if_pos h4⟩
  rw [if_neg (not_lt.mpr h4)]; right
  rcases lt_or_ge u 140 with h5 | h5
  · exact Or.inl ⟨h4, h5, if_pos h5⟩
  rw [if_neg (not_lt.mpr h5)]; right
  rcases lt_or_ge u 180 with h6 | h6
  · exact Or.inl ⟨h5, h6, if_pos h6⟩
  rw [if_neg (not_lt.mpr h6)]; right
  rcases lt_or_ge u 220 with h7 | h7
  · exact Or.inl ⟨h6, h7, if_pos h7⟩
  rw [if_neg (not_lt.mpr h7)]; right
  rcases lt_or_ge u 259 with h8 | h8
  · exact Or.inl ⟨h7, h8, if_pos h8⟩
  rw [if_neg (not_lt.mpr h8)]; right
  rcases lt_or_ge u 298 with h9 | h9
  · exact Or.inl ⟨h8, h9, if_pos h9⟩
  rw [if_neg (not_lt.mpr h9)]; right
  rcases lt_or_ge u 302 with h10 | h10
  · exact Or.inl ⟨h9, h10, if_pos h10⟩
  rw [if_neg (not_lt.mpr h10)]
  exact Or.inr ⟨h10, rfl⟩

/-- Combinatorial part: two angles of `[-1, 359)` whose difference lies in the unit-chord windows
`[59, 61]` or `[299, 301]` get different arc colours, for all band labels in `{0, 1, 2}`. The proof
splits over the eleven arcs of the fixed list (a structural case split, independent of any size
parameter). -/
theorem arcColour_ne (b b' : Fin 6) (hb : (b : ℕ) < 3) (hb' : (b' : ℕ) < 3) {u v : ℝ}
    (hu : -1 ≤ u) (hv' : v < 359)
    (hw : (59 ≤ v - u ∧ v - u ≤ 61) ∨ (299 ≤ v - u ∧ v - u ≤ 301)) :
    arcColour b u ≠ arcColour b' v := by
  have hb4 : b ≠ 4 := fun h => by rw [h] at hb; simp at hb
  have hb4' : b' ≠ 4 := fun h => by rw [h] at hb'; simp at hb'
  rcases arcColour_cases b u with ⟨a1, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ |
      ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, e⟩ <;>
  rcases arcColour_cases b' v with ⟨c1, f⟩ | ⟨c1, c2, f⟩ | ⟨c1, c2, f⟩ | ⟨c1, c2, f⟩ | ⟨c1, c2, f⟩ |
      ⟨c1, c2, f⟩ | ⟨c1, c2, f⟩ | ⟨c1, c2, f⟩ | ⟨c1, c2, f⟩ | ⟨c1, c2, f⟩ | ⟨c1, f⟩ <;>
  rw [e, f] <;>
  first
  | decide
  | exact hb4
  | exact hb4'
  | exact fun h => hb4' h.symm
  | (rcases hw with ⟨w1, w2⟩ | ⟨w1, w2⟩ <;> linarith)

/-- The angle of `w` about `y` (in `(-π, π]`). -/
noncomputable def argAbout (y w : Plane) : ℝ := Complex.arg (toComplex (w - y))

/-- The angle of `w` about `y` in degrees (in `(-180, 180]`). -/
noncomputable def degAbout (y w : Plane) : ℝ := argAbout y w * 180 / π

/-- The angle of `q` about the origin in degrees, normalised into `[-1, 359)`. -/
noncomputable def normAngle (q : Plane) : ℝ :=
  if degAbout 0 q < -1 then degAbout 0 q + 360 else degAbout 0 q

/-- The thin annulus `N_η = {q : 1 − η < |q| < 1 + η}` about the origin, `η = 1/1000`. -/
def NEta : Set Plane := {q | 999 / 1000 < dist q 0 ∧ dist q 0 < 1001 / 1000}

/-- The colouring `g` of `N_η` by the arc list; band points (`normAngle < 1`) get `a q ∈ A`. -/
noncomputable def gColour (a : Plane → Fin 3) (q : Plane) : Fin 6 :=
  arcColour (Fin.castAdd 3 (a q)) (normAngle q)

theorem degAbout_bounds (y w : Plane) : -180 < degAbout y w ∧ degAbout y w ≤ 180 := by
  have h1 : -π < argAbout y w := Complex.neg_pi_lt_arg _
  have h2 : argAbout y w ≤ π := Complex.arg_le_pi _
  have hp := pi_pos
  unfold degAbout
  constructor
  · rw [lt_div_iff₀ hp]; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

theorem normAngle_bounds (q : Plane) : -1 ≤ normAngle q ∧ normAngle q < 359 := by
  have h := degAbout_bounds 0 q
  unfold normAngle
  split_ifs with hc
  · constructor <;> linarith
  · constructor <;> linarith

/-- The degree difference is the radian difference scaled by `180/π`. -/
theorem degAbout_sub (y w z : Plane) :
    degAbout y w - degAbout y z = (argAbout y w - argAbout y z) * (180 / π) := by
  unfold degAbout; ring

/-- Unit chords of `N_η`: the cosine of the angle difference lies in `(0.498, 0.502)`. -/
theorem cos_chord_NEta {q q' : Plane} (hq : q ∈ NEta) (hq' : q' ∈ NEta) (h : dist q q' = 1) :
    249 / 500 < cos (argAbout 0 q - argAbout 0 q') ∧
      cos (argAbout 0 q - argAbout 0 q') < 251 / 500 := by
  obtain ⟨h1, h2⟩ := hq
  obtain ⟨h3, h4⟩ := hq'
  have hd := dist_sq_polar q q' 0
  rw [h] at hd
  change (1 : ℝ) ^ 2 = dist q 0 ^ 2 + dist q' 0 ^ 2 -
    2 * dist q 0 * dist q' 0 * cos (argAbout 0 q - argAbout 0 q') at hd
  set ρ := dist q 0
  set ρ' := dist q' 0
  set c := cos (argAbout 0 q - argAbout 0 q')
  have hP : 998001 / 1000000 < ρ * ρ' := by nlinarith
  have hP' : ρ * ρ' < 1002001 / 1000000 := by nlinarith
  have hsq : 2 * (ρ * ρ') ≤ ρ ^ 2 + ρ' ^ 2 := by nlinarith [sq_nonneg (ρ - ρ')]
  have hsq' : ρ ^ 2 + ρ' ^ 2 - 2 * (ρ * ρ') < 4 / 1000000 := by nlinarith
  constructor
  · by_contra hc
    have hc' : c ≤ 249 / 500 := not_lt.mp hc
    nlinarith [mul_le_mul_of_nonneg_left hc' (by positivity : (0 : ℝ) ≤ ρ * ρ')]
  · by_contra hc
    have hc' : 251 / 500 ≤ c := not_lt.mp hc
    nlinarith [mul_le_mul_of_nonneg_left hc' (by positivity : (0 : ℝ) ≤ ρ * ρ')]

/-- Geometric part: the normalised angles of a unit pair of `N_η` differ by an element of
`±[59, 61] ∪ ±[299, 301]`. -/
theorem normAngle_window {q q' : Plane} (hq : q ∈ NEta) (hq' : q' ∈ NEta) (h : dist q q' = 1) :
    (59 ≤ normAngle q' - normAngle q ∧ normAngle q' - normAngle q ≤ 61) ∨
    (299 ≤ normAngle q' - normAngle q ∧ normAngle q' - normAngle q ≤ 301) ∨
    (59 ≤ normAngle q - normAngle q' ∧ normAngle q - normAngle q' ≤ 61) ∨
    (299 ≤ normAngle q - normAngle q' ∧ normAngle q - normAngle q' ≤ 301) := by
  have hp := pi_pos
  obtain ⟨hc1, hc2⟩ := cos_chord_NEta hq hq' h
  obtain ⟨w1, w2⟩ := cos_window_one
  have hθ1 : -π < argAbout 0 q := Complex.neg_pi_lt_arg _
  have hθ2 : argAbout 0 q ≤ π := Complex.arg_le_pi _
  have hθ1' : -π < argAbout 0 q' := Complex.neg_pi_lt_arg _
  have hθ2' : argAbout 0 q' ≤ π := Complex.arg_le_pi _
  set D := argAbout 0 q - argAbout 0 q'
  have hD : |D| < 2 * π := by
    rw [abs_lt]; constructor <;> linarith
  have hwin := abs_mem_window (δ := π / 180) hD (by positivity) (by linarith) (by linarith)
    (by linarith)
  -- pass to degrees
  have hdd := degAbout_sub 0 q q'
  have hk : (0 : ℝ) < 180 / π := by positivity
  have habs : |degAbout 0 q - degAbout 0 q'| = |D| * (180 / π) := by
    rw [hdd, abs_mul, abs_of_pos hk]
  have e59 : (π / 3 - π / 180) * (180 / π) = 59 := by field_simp; ring
  have e61 : (π / 3 + π / 180) * (180 / π) = 61 := by field_simp; ring
  have e2 : (2 * π - |D|) * (180 / π) = 360 - |D| * (180 / π) := by field_simp; ring
  have hw' : (59 < |degAbout 0 q - degAbout 0 q'| ∧ |degAbout 0 q - degAbout 0 q'| < 61) ∨
      (299 < |degAbout 0 q - degAbout 0 q'| ∧ |degAbout 0 q - degAbout 0 q'| < 301) := by
    rw [habs]
    rcases hwin with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · left
      constructor
      · rw [← e59]; exact mul_lt_mul_of_pos_right a1 hk
      · rw [← e61]; exact mul_lt_mul_of_pos_right a2 hk
    · right
      have b1 := mul_lt_mul_of_pos_right a1 hk
      have b2 := mul_lt_mul_of_pos_right a2 hk
      rw [e59, e2] at b1
      rw [e61, e2] at b2
      constructor <;> linarith
  have hb := degAbout_bounds 0 q
  have hb' := degAbout_bounds 0 q'
  unfold normAngle
  rcases abs_cases (degAbout 0 q - degAbout 0 q') with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;>
  rw [hs] at hw' <;>
  split_ifs with i1 i2 i2 <;>
  rcases hw' with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  first
  | (left; constructor <;> linarith)
  | (right; left; constructor <;> linarith)
  | (right; right; left; constructor <;> linarith)
  | (right; right; right; constructor <;> linarith)

/-- The lemma `annulus_pattern_six`. For `η = 1/1000` and the arc list of the local model, any two
points `q, q′ ∈ N_η` at distance one get different colours under `g`, whatever labels of
`A = {0, 1, 2}` the band points carry (`a` is an arbitrary map into `A`). This is (5.7) at the
centre and the part `N_η × N_η` of (5.2) for the model. -/
theorem annulus_pattern_six (a : Plane → Fin 3) {q q' : Plane} (hq : q ∈ NEta)
    (hq' : q' ∈ NEta) (h : dist q q' = 1) : gColour a q ≠ gColour a q' := by
  have hb : ((Fin.castAdd 3 (a q) : Fin 6) : ℕ) < 3 := by simp
  have hb' : ((Fin.castAdd 3 (a q') : Fin 6) : ℕ) < 3 := by simp
  obtain ⟨u1, u2⟩ := normAngle_bounds q
  obtain ⟨v1, v2⟩ := normAngle_bounds q'
  unfold gColour
  rcases normAngle_window hq hq' h with hw | hw | hw | hw
  · exact arcColour_ne _ _ hb hb' u1 v2 (Or.inl hw)
  · exact arcColour_ne _ _ hb hb' u1 v2 (Or.inr hw)
  · exact (arcColour_ne _ _ hb' hb v1 u2 (Or.inl hw)).symm
  · exact (arcColour_ne _ _ hb' hb v1 u2 (Or.inr hw)).symm

/-! ### The overlap of `N_η` with the three-label annulus, and the cross pairs -/

/-- The point `y₀ = (1, 0)`, the centre `x + e₀` of the three-label annulus. -/
noncomputable def yZero : Plane := !₂[1, 0]

/-- The thin annulus `T = {49/50 ≤ |· − y₀| ≤ 51/50}`; it contains `U⁺` (`UPlus_subset_TAnn`) and
lies in the three-label annulus `9/10 ≤ |· − y₀| ≤ 11/10`. -/
def TAnn : Set Plane := {p | 49 / 50 ≤ dist p yZero ∧ dist p yZero ≤ 51 / 50}

/-- The nine-sector colouring of the three-label model about `y₀` in the labels `3, 4, 5`. -/
noncomputable def k2Label (p : Plane) : Fin 6 :=
  Fin.natAdd 3 (zmodThreeToFin (nineSectorColour yZero p))

theorem yZero_zero : yZero 0 = 1 := by simp [yZero]

theorem yZero_one : yZero 1 = 0 := by simp [yZero]

/-- Polar coordinates about `y`. -/
theorem coords_about (y q : Plane) :
    dist q y * cos (argAbout y q) = q 0 - y 0 ∧ dist q y * sin (argAbout y q) = q 1 - y 1 := by
  rw [← norm_toComplex_sub q y]
  unfold argAbout
  constructor
  · rw [Complex.norm_mul_cos_arg]; simp [toComplex]
  · rw [Complex.norm_mul_sin_arg]; simp [toComplex]

theorem dist_yZero_sq (q : Plane) : dist q yZero ^ 2 = dist q 0 ^ 2 - 2 * q 0 + 1 := by
  rw [dist_sq, dist_sq, yZero_zero, yZero_one]
  simp only [PiLp.zero_apply, sub_zero]
  ring

/-- The angles of `q` about `0` and about `y₀` have the same sign (the same imaginary part). -/
theorem argAbout_nonneg_iff (q : Plane) :
    0 ≤ argAbout 0 q ↔ 0 ≤ argAbout yZero q := by
  unfold argAbout
  rw [Complex.arg_nonneg_iff, Complex.arg_nonneg_iff]
  simp [toComplex, yZero_one]

/-- The arc colour is the forced label `4` on `F₊ ∪ F₋`. -/
theorem arcColour_forced (b : Fin 6) {u : ℝ}
    (h : (58 ≤ u ∧ u < 62) ∨ (298 ≤ u ∧ u < 302)) : arcColour b u = 4 := by
  rcases arcColour_cases b u with ⟨a1, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ |
      ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, e⟩ <;>
  first
  | exact e
  | (rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith)

/-- Bounds of the sector coordinate `(φ + π) · 9 / (2π)` from bounds of `φ` in units of `π`. -/
theorem sector_coord_bounds {φ a b : ℝ} (ha : a * π < φ) (hb : φ < b * π) :
    (a + 1) * 9 / 2 < (φ + π) * 9 / (2 * π) ∧ (φ + π) * 9 / (2 * π) < (b + 1) * 9 / 2 := by
  have hp := pi_pos
  constructor
  · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · rw [div_lt_iff₀ (by positivity)]; nlinarith

theorem sector_coord_pos (y p : Plane) :
    0 < (argAbout y p + π) * 9 / (2 * π) ∧ (argAbout y p + π) * 9 / (2 * π) ≤ 9 := by
  have hp := pi_pos
  have h1 : -π < argAbout y p := Complex.neg_pi_lt_arg _
  have h2 : argAbout y p ≤ π := Complex.arg_le_pi _
  constructor
  · exact div_pos (mul_pos (by linarith) (by norm_num)) (by positivity)
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem k2Label_of_sector {p : Plane} {k : ℤ}
    (hk : ⌊(argAbout yZero p + π) * 9 / (2 * π)⌋ = k) :
    k2Label p = Fin.natAdd 3 (zmodThreeToFin ((k : ℤ) : ZMod 3)) := by
  unfold k2Label nineSectorColour sectorIndex
  rw [← hk]
  rfl

/-- The lemma `overlap_pattern_six`: on `N_η ∩ T` the arc colour and the three-label colour are both
the forced label `4`. -/
theorem overlap_pattern_six (a : Plane → Fin 3) {q : Plane} (hq : q ∈ NEta) (hT : q ∈ TAnn) :
    gColour a q = 4 ∧ k2Label q = 4 := by
  obtain ⟨h1, h2⟩ := hq
  obtain ⟨h3, h4⟩ := hT
  have hp := pi_pos
  obtain ⟨hc0, hs0⟩ := coords_about 0 q
  obtain ⟨hcy, hsy⟩ := coords_about yZero q
  have hσ := dist_yZero_sq q
  rw [yZero_zero] at hcy
  simp only [PiLp.zero_apply, sub_zero] at hc0 hs0
  set ρ := dist q 0
  set σ := dist q yZero
  set θ := argAbout 0 q
  set χ := argAbout yZero q
  -- the direction of `q` about the origin
  have hρsq1 : (999 / 1000 : ℝ) ^ 2 < ρ ^ 2 := by nlinarith
  have hρsq2 : ρ ^ 2 < (1001 / 1000 : ℝ) ^ 2 := by nlinarith
  have hσsq1 : (49 / 50 : ℝ) ^ 2 ≤ σ ^ 2 := by nlinarith
  have hσsq2 : σ ^ 2 ≤ (51 / 50 : ℝ) ^ 2 := by nlinarith
  have hq0a : 4787 / 10000 < q 0 := by nlinarith
  have hq0b : q 0 < 5209 / 10000 := by nlinarith
  have hcos1 : 239 / 500 < cos θ := by
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) (by linarith : (0 : ℝ) ≤ ρ)]
  have hcos2 : cos θ < 261 / 500 := by
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) (by linarith : (0 : ℝ) ≤ ρ)]
  obtain ⟨w1, w2⟩ := cos_window_two
  have hθ1 : -π < θ := Complex.neg_pi_lt_arg _
  have hθ2 : θ ≤ π := Complex.arg_le_pi _
  have hwθ := mem_window_of_cos (δ := π / 90) (abs_nonneg θ) (abs_le.mpr ⟨by linarith, hθ2⟩)
    (by positivity) (by linarith) (by rw [cos_abs]; linarith) (by rw [cos_abs]; linarith)
  have hdeg : degAbout 0 q = θ * 180 / π := rfl
  -- the direction of `q` about `y₀`
  have hχ1 : -π < χ := Complex.neg_pi_lt_arg _
  have hχ2 : χ ≤ π := Complex.arg_le_pi _
  have hσ0 : 0 < σ := by linarith
  have hnc1 : 21 / 50 < -cos χ := by
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) hσ0.le]
  have hnc2 : -cos χ < 29 / 50 := by
    by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) hσ0.le]
  obtain ⟨t1, t2⟩ := cos_window_ten
  have habsχ : |χ| ≤ π := abs_le.mpr ⟨by linarith, hχ2⟩
  have hwχ := mem_window_of_cos (δ := π / 18) (E := π - |χ|) (by linarith)
    (by linarith [abs_nonneg χ]) (by positivity)
    (by linarith) (by rw [cos_pi_sub, cos_abs]; linarith) (by rw [cos_pi_sub, cos_abs]; linarith)
  have hsign := argAbout_nonneg_iff q
  rcases le_or_gt 0 θ with hθ | hθ
  · have hχ : 0 ≤ χ := hsign.mp hθ
    rw [abs_of_nonneg hθ] at hwθ
    rw [abs_of_nonneg hχ] at hwχ
    constructor
    · unfold gColour
      apply arcColour_forced
      left
      have hd1 : 58 < degAbout 0 q := by
        rw [hdeg, lt_div_iff₀ hp]; linarith
      have hd2 : degAbout 0 q < 62 := by
        rw [hdeg, div_lt_iff₀ hp]; linarith
      unfold normAngle
      rw [if_neg (by linarith)]
      exact ⟨hd1.le, hd2⟩
    · obtain ⟨s1, s2⟩ := sector_coord_bounds (φ := χ) (a := 11 / 18) (b := 13 / 18)
        (by linarith) (by linarith)
      have hk : ⌊(χ + π) * 9 / (2 * π)⌋ = 7 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [k2Label_of_sector hk]
      decide
  · have hχ : χ < 0 := by
      by_contra hc
      exact absurd (hsign.mpr (not_lt.mp hc)) (not_le.mpr hθ)
    rw [abs_of_neg hθ] at hwθ
    rw [abs_of_neg hχ] at hwχ
    constructor
    · unfold gColour
      apply arcColour_forced
      right
      have hd1 : -62 < degAbout 0 q := by
        rw [hdeg, lt_div_iff₀ hp]; linarith
      have hd2 : degAbout 0 q < -58 := by
        rw [hdeg, div_lt_iff₀ hp]; linarith
      unfold normAngle
      rw [if_pos (by linarith)]
      constructor <;> linarith
    · obtain ⟨s1, s2⟩ := sector_coord_bounds (φ := χ) (a := -13 / 18) (b := -11 / 18)
        (by linarith) (by linarith)
      have hk : ⌊(χ + π) * 9 / (2 * π)⌋ = 1 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      rw [k2Label_of_sector hk]
      decide

/-- On `F₊ ∪ F₋` the angle of `q` about the origin is `±[58°, 62°]`. -/
theorem forced_abs_arg {q : Plane}
    (hf : (58 ≤ normAngle q ∧ normAngle q < 62) ∨ (298 ≤ normAngle q ∧ normAngle q < 302)) :
    π / 3 - π / 90 ≤ |argAbout 0 q| ∧ |argAbout 0 q| ≤ π / 3 + π / 90 := by
  have hp := pi_pos
  have hb := degAbout_bounds 0 q
  have hθ : argAbout 0 q = degAbout 0 q * (π / 180) := by unfold degAbout; field_simp
  unfold normAngle at hf
  split_ifs at hf with hc
  · rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · linarith
    · have hneg : argAbout 0 q < 0 := by rw [hθ]; nlinarith
      rw [abs_of_neg hneg, hθ]
      constructor <;> nlinarith
  · rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpos : 0 ≤ argAbout 0 q := by rw [hθ]; nlinarith
      rw [abs_of_nonneg hpos, hθ]
      constructor <;> nlinarith
    · linarith

/-- On `F₊ ∪ F₋`, `0.469 ≤ cos θ ≤ 0.531`. -/
theorem cos_forced {θ : ℝ} (h1 : π / 3 - π / 90 ≤ |θ|) (h2 : |θ| ≤ π / 3 + π / 90) :
    469 / 1000 ≤ cos θ ∧ cos θ ≤ 531 / 1000 := by
  have hp := pi_pos
  obtain ⟨o1, o2⟩ := cos_window_two_outer
  rw [← cos_abs]
  constructor
  · exact o1.trans (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) h2)
  · exact (cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h1).trans o2

/-- The three-label colour is not the forced label `4` on the four angular windows about `y₀` that
the cross pairs reach: `(40°, 80°)`, `(-80°, -40°)`, `(160°, 180°]`, `(-180°, -160°)`. -/
theorem k2Label_ne_four_of_bounds {p : Plane}
    (h : (2 / 9 * π < argAbout yZero p ∧ argAbout yZero p < 4 / 9 * π) ∨
      (-4 / 9 * π < argAbout yZero p ∧ argAbout yZero p < -2 / 9 * π) ∨
      8 / 9 * π < argAbout yZero p ∨ argAbout yZero p < -8 / 9 * π) :
    k2Label p ≠ 4 := by
  obtain ⟨x0, x9⟩ := sector_coord_pos yZero p
  have hp := pi_pos
  have hφ1 : -π < argAbout yZero p := Complex.neg_pi_lt_arg _
  have hφ2 : argAbout yZero p ≤ π := Complex.arg_le_pi _
  set X := (argAbout yZero p + π) * 9 / (2 * π) with hX
  have hk1 := Int.floor_le X
  have hk2 := Int.lt_floor_add_one X
  have hval : ⌊X⌋ = 0 ∨ ⌊X⌋ = 2 ∨ ⌊X⌋ = 3 ∨ ⌊X⌋ = 5 ∨ ⌊X⌋ = 6 ∨ ⌊X⌋ = 8 ∨ ⌊X⌋ = 9 := by
    rcases h with ⟨a1, a2⟩ | ⟨a1, a2⟩ | a1 | a2
    · obtain ⟨s1, s2⟩ := sector_coord_bounds a1 a2
      have e1 : ((⌊X⌋ : ℤ) : ℝ) < 7 := by linarith
      have e2 : (4 : ℝ) < ((⌊X⌋ : ℤ) : ℝ) := by linarith
      have f1 : ⌊X⌋ < 7 := by exact_mod_cast e1
      have f2 : 4 < ⌊X⌋ := by exact_mod_cast e2
      omega
    · obtain ⟨s1, s2⟩ := sector_coord_bounds a1 a2
      have e1 : ((⌊X⌋ : ℤ) : ℝ) < 4 := by linarith
      have e2 : (1 : ℝ) < ((⌊X⌋ : ℤ) : ℝ) := by linarith
      have f1 : ⌊X⌋ < 4 := by exact_mod_cast e1
      have f2 : 1 < ⌊X⌋ := by exact_mod_cast e2
      omega
    · obtain ⟨s1, -⟩ := sector_coord_bounds (b := 2) a1 (by linarith)
      have e1 : ((⌊X⌋ : ℤ) : ℝ) < 10 := by linarith
      have e2 : (7 : ℝ) < ((⌊X⌋ : ℤ) : ℝ) := by linarith
      have f1 : ⌊X⌋ < 10 := by exact_mod_cast e1
      have f2 : 7 < ⌊X⌋ := by exact_mod_cast e2
      omega
    · obtain ⟨-, s2⟩ := sector_coord_bounds (a := -2) (by linarith) a2
      have e1 : ((⌊X⌋ : ℤ) : ℝ) < 1 := by linarith
      have e2 : (-1 : ℝ) < ((⌊X⌋ : ℤ) : ℝ) := by linarith
      have f1 : ⌊X⌋ < 1 := by exact_mod_cast e1
      have f2 : -1 < ⌊X⌋ := by exact_mod_cast e2
      omega
  rcases hval with e | e | e | e | e | e | e <;> rw [k2Label_of_sector e] <;> decide

theorem cross_q0_bounds {ρ c q0 : ℝ} (h1 : 999 / 1000 < ρ) (h2 : ρ < 1001 / 1000)
    (hc1 : 469 / 1000 ≤ c) (hc2 : c ≤ 531 / 1000) (h : ρ * c = q0) :
    4685 / 10000 < q0 ∧ q0 < 5316 / 10000 := by
  constructor <;> nlinarith

theorem cross_sigma_bounds {ρ q0 σ : ℝ} (hσ0 : 0 ≤ σ) (h1 : 999 / 1000 < ρ)
    (h2 : ρ < 1001 / 1000) (hq1 : 4685 / 10000 < q0) (hq2 : q0 < 5316 / 10000)
    (hσ : σ ^ 2 = ρ ^ 2 - 2 * q0 + 1) : 9668 / 10000 < σ ∧ σ < 1032 / 1000 := by
  constructor <;> nlinarith

theorem cross_negcos_bounds {σ c q0 : ℝ} (h1 : 9668 / 10000 < σ) (h2 : σ < 1032 / 1000)
    (hq1 : 4685 / 10000 < q0) (hq2 : q0 < 5316 / 10000) (h : σ * c = q0 - 1) :
    21 / 50 < -c ∧ -c < 29 / 50 := by
  constructor
  · by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) (by linarith : (0 : ℝ) ≤ σ)]
  · by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) (by linarith : (0 : ℝ) ≤ σ)]

theorem cross_law_window {σ τ c : ℝ} (h1 : 9668 / 10000 < σ) (h2 : σ < 1032 / 1000)
    (h3 : 49 / 50 ≤ τ) (h4 : τ ≤ 51 / 50) (hd : (1 : ℝ) ^ 2 = σ ^ 2 + τ ^ 2 - 2 * σ * τ * c) :
    21 / 50 < c ∧ c < 29 / 50 := by
  have hP1 : 9668 / 10000 * (49 / 50) ≤ σ * τ := mul_le_mul h1.le h3 (by norm_num) (by linarith)
  have hP2 : σ * τ ≤ 1032 / 1000 * (51 / 50) := mul_le_mul h2.le h4 (by linarith) (by norm_num)
  have hdiff : (σ - τ) ^ 2 < 29 / 10000 := by nlinarith
  have hP0 : (0 : ℝ) ≤ σ * τ := by nlinarith
  constructor
  · by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) hP0, sq_nonneg (σ - τ)]
  · by_contra hc
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.mp hc) hP0]

theorem cross_pattern_six {q p : Plane} (hq : q ∈ NEta)
    (hf : (58 ≤ normAngle q ∧ normAngle q < 62) ∨ (298 ≤ normAngle q ∧ normAngle q < 302))
    (hpT : p ∈ TAnn) (h : dist q p = 1) : k2Label p ≠ 4 := by
  obtain ⟨h1, h2⟩ := hq
  obtain ⟨h3, h4⟩ := hpT
  have hp := pi_pos
  obtain ⟨hθa, hθb⟩ := forced_abs_arg hf
  obtain ⟨hc1, hc2⟩ := cos_forced hθa hθb
  obtain ⟨hc0, -⟩ := coords_about 0 q
  obtain ⟨hcy, -⟩ := coords_about yZero q
  have hσ := dist_yZero_sq q
  have hd := dist_sq_polar q p yZero
  rw [h] at hd
  change (1 : ℝ) ^ 2 = dist q yZero ^ 2 + dist p yZero ^ 2 -
    2 * dist q yZero * dist p yZero * cos (argAbout yZero q - argAbout yZero p) at hd
  rw [yZero_zero] at hcy
  simp only [PiLp.zero_apply, sub_zero] at hc0
  have hsign := argAbout_nonneg_iff q
  have hθ1 : -π < argAbout 0 q := Complex.neg_pi_lt_arg _
  have hχ1 : -π < argAbout yZero q := Complex.neg_pi_lt_arg _
  have hχ2 : argAbout yZero q ≤ π := Complex.arg_le_pi _
  have hφ1 : -π < argAbout yZero p := Complex.neg_pi_lt_arg _
  have hφ2 : argAbout yZero p ≤ π := Complex.arg_le_pi _
  set ρ := dist q 0
  set σ := dist q yZero
  set τ := dist p yZero
  set θ := argAbout 0 q
  set χ := argAbout yZero q
  set φ := argAbout yZero p
  obtain ⟨hq0a, hq0b⟩ := cross_q0_bounds h1 h2 hc1 hc2 hc0
  obtain ⟨hσ1, hσ2⟩ := cross_sigma_bounds dist_nonneg h1 h2 hq0a hq0b hσ
  obtain ⟨hnc1, hnc2⟩ := cross_negcos_bounds hσ1 hσ2 hq0a hq0b hcy
  obtain ⟨t1, t2⟩ := cos_window_ten
  have habsχ : |χ| ≤ π := abs_le.mpr ⟨by linarith, hχ2⟩
  have hwχ := mem_window_of_cos (δ := π / 18) (E := π - |χ|) (by linarith)
    (by linarith [abs_nonneg χ]) (by positivity)
    (by linarith) (by rw [cos_pi_sub, cos_abs]; linarith) (by rw [cos_pi_sub, cos_abs]; linarith)
  obtain ⟨hcd1, hcd2⟩ := cross_law_window hσ1 hσ2 h3 h4 hd
  have hD : |χ - φ| < 2 * π := by rw [abs_lt]; constructor <;> linarith
  have hwD := abs_mem_window (δ := π / 18) hD (by positivity) (by linarith) (by linarith)
    (by linarith)
  apply k2Label_ne_four_of_bounds
  have hχcase : (11 / 18 * π < χ ∧ χ < 13 / 18 * π) ∨ (-13 / 18 * π < χ ∧ χ < -11 / 18 * π) := by
    rcases le_or_gt 0 θ with hθ | hθ
    · have hχ : 0 ≤ χ := hsign.mp hθ
      rw [abs_of_nonneg hχ] at hwχ
      left; constructor <;> linarith
    · have hχ : χ < 0 := by
        by_contra hc
        exact absurd (hsign.mpr (not_lt.mp hc)) (not_le.mpr hθ)
      rw [abs_of_neg hχ] at hwχ
      right; constructor <;> linarith
  rcases abs_cases (χ - φ) with ⟨hs, hs'⟩ | ⟨hs, hs'⟩ <;>
  rw [hs] at hwD <;>
  rcases hwD with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases hχcase with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  first
  | (left; constructor <;> linarith)
  | (right; left; constructor <;> linarith)
  | (right; right; left; linarith)
  | (right; right; right; linarith)

/-! ### The model: separation of `(N_η × ℝ²) ∪ (U⁺ × U⁺)`, arbitrary labels of `A` on the band -/

/-- The band region `Bd`: points of `N_η` with direction in `[-1°, 1°)`. -/
def bandRegion : Set Plane := {q | q ∈ NEta ∧ normAngle q < 1}

/-- `U⁺`: the `η`-neighbourhood of the union of the unit circles about the points of `Bd`. -/
def UPlus : Set Plane := {p | ∃ w ∈ bandRegion, ∃ s : Plane, dist s w = 1 ∧ dist p s < 1 / 1000}

open scoped Classical in
noncomputable def k2cColour (a : Plane → Fin 3) (p : Plane) : Fin 6 :=
  if p ∈ TAnn then k2Label p else if p ∈ NEta then gColour a p else 5

/-- The band region lies within `19/1000` of `y₀`. -/
theorem dist_yZero_of_band {w : Plane} (hw : w ∈ bandRegion) : dist w yZero < 19 / 1000 := by
  obtain ⟨⟨h1, h2⟩, hb⟩ := hw
  have hp1 := pi_gt_d4
  have hp2 := pi_lt_d4
  have hd := degAbout_bounds 0 w
  have hθ : argAbout 0 w = degAbout 0 w * (π / 180) := by unfold degAbout; field_simp
  unfold normAngle at hb
  split_ifs at hb with hc
  · linarith
  have hdeg : degAbout 0 w ^ 2 ≤ 1 := by nlinarith
  have hθsq : argAbout 0 w ^ 2 ≤ (π / 180) ^ 2 := by
    rw [hθ, mul_pow]; nlinarith [sq_nonneg (π / 180)]
  have hcos := one_sub_sq_div_two_le_cos (x := argAbout 0 w)
  obtain ⟨hc0, -⟩ := coords_about 0 w
  simp only [PiLp.zero_apply, sub_zero] at hc0
  have hσ := dist_yZero_sq w
  have hsq : dist w yZero ^ 2 < (19 / 1000) ^ 2 := by
    have e : dist w yZero ^ 2 =
        (dist w 0 - 1) ^ 2 + 2 * dist w 0 * (1 - cos (argAbout 0 w)) := by
      rw [hσ, ← hc0]; ring
    rw [e]
    have hpi : (π / 180) ^ 2 < 31 / 100000 := by nlinarith
    have h1c : 1 - cos (argAbout 0 w) ≤ 31 / 200000 := by linarith
    nlinarith
  nlinarith [dist_nonneg (x := w) (y := yZero)]

/-- `U⁺ ⊂ T`. -/
theorem UPlus_subset_TAnn {p : Plane} (hp : p ∈ UPlus) : p ∈ TAnn := by
  obtain ⟨w, hw, s, hs, hps⟩ := hp
  have hwy := dist_yZero_of_band hw
  have t1 := dist_triangle p s yZero
  have t2 := dist_triangle s w yZero
  have t3 := dist_triangle s p yZero
  have t4 := dist_triangle s yZero w
  rw [dist_comm s p] at t3
  rw [dist_comm yZero w] at t4
  constructor <;> linarith

/-- The band region does not meet `T`. -/
theorem band_not_TAnn {w : Plane} (hw : w ∈ bandRegion) : w ∉ TAnn := by
  intro hT
  have := dist_yZero_of_band hw
  linarith [hT.1]

/-- The arc colour is either the forced label `4` on `F₊ ∪ F₋`, or a label of `A`. -/
theorem arcColour_forced_or_lt (b : Fin 6) (hb : (b : ℕ) < 3) (u : ℝ) :
    (arcColour b u = 4 ∧ ((58 ≤ u ∧ u < 62) ∨ (298 ≤ u ∧ u < 302))) ∨
      ((arcColour b u : Fin 6) : ℕ) < 3 := by
  rcases arcColour_cases b u with ⟨a1, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ |
      ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, a2, e⟩ | ⟨a1, e⟩ <;>
  rw [e]
  · exact Or.inr hb
  all_goals first
    | exact Or.inr (by decide)
    | exact Or.inl ⟨rfl, Or.inl ⟨a1, a2⟩⟩
    | exact Or.inl ⟨rfl, Or.inr ⟨a1, a2⟩⟩

/-- Separates every unit pair of `T`. -/
theorem k2Label_ne {p q : Plane} (hp : p ∈ TAnn) (hq : q ∈ TAnn) (h : dist p q = 1) :
    k2Label p ≠ k2Label q := by
  obtain ⟨p1, p2⟩ := hp
  obtain ⟨q1, q2⟩ := hq
  intro he
  have h1 := congrArg Fin.val he
  simp only [k2Label, Fin.val_natAdd] at h1
  exact nineSectorColour_ne yZero p q (by linarith) (by linarith) (by linarith) (by linarith) h
    (Fin.ext (by omega) : zmodThreeToFin (nineSectorColour yZero p) =
      zmodThreeToFin (nineSectorColour yZero q))

theorem k2Label_ge (p : Plane) : 3 ≤ ((k2Label p : Fin 6) : ℕ) := by
  simp [k2Label]

/-- Separation of the pairs with one end in `N_η`. -/
theorem k2cColour_ne_of_NEta (a : Plane → Fin 3) {p q : Plane} (hp : p ∈ NEta)
    (h : dist p q = 1) : k2cColour a p ≠ k2cColour a q := by
  have hb : ((Fin.castAdd 3 (a p) : Fin 6) : ℕ) < 3 := by simp
  unfold k2cColour
  by_cases hpT : p ∈ TAnn
  · obtain ⟨g4, k4⟩ := overlap_pattern_six a hp hpT
    rw [if_pos hpT, k4]
    by_cases hqT : q ∈ TAnn
    · rw [if_pos hqT, ← k4]; exact k2Label_ne hpT hqT h
    · rw [if_neg hqT]
      by_cases hqN : q ∈ NEta
      · rw [if_pos hqN, ← g4]; exact (annulus_pattern_six a hp hqN h)
      · rw [if_neg hqN]; decide
  · rw [if_neg hpT, if_pos hp]
    rcases arcColour_forced_or_lt _ hb (normAngle p) with ⟨e, hf⟩ | hlt
    · have e' : gColour a p = 4 := e
      by_cases hqT : q ∈ TAnn
      · rw [if_pos hqT, e']; exact (cross_pattern_six hp hf hqT h).symm
      · rw [if_neg hqT]
        by_cases hqN : q ∈ NEta
        · rw [if_pos hqN]; exact annulus_pattern_six a hp hqN h
        · rw [if_neg hqN, e']; decide
    · have hlt' : ((gColour a p : Fin 6) : ℕ) < 3 := hlt
      by_cases hqT : q ∈ TAnn
      · rw [if_pos hqT]
        intro he
        have := k2Label_ge q
        rw [← he] at this
        omega
      · rw [if_neg hqT]
        by_cases hqN : q ∈ NEta
        · rw [if_pos hqN]; exact annulus_pattern_six a hp hqN h
        · rw [if_neg hqN]
          intro he
          rw [he] at hlt'
          simp at hlt'

/-- `m1prime_model`: the relation set of the local palette step has a solution. For every
arrangement `a` of labels of `A = {0, 1, 2}` on the band region there is a colouring
`c : ℝ² → Fin 6` that equals `a` on the band region, separates every unit pair with an end in `N_η`,
and separates every unit pair inside `U⁺`. -/
theorem m1prime_model (a : Plane → Fin 3) :
    ∃ c : Plane → Fin 6,
      (∀ w ∈ bandRegion, c w = Fin.castAdd 3 (a w)) ∧
      ∀ p q : Plane, dist p q = 1 → (p ∈ NEta ∨ q ∈ NEta ∨ (p ∈ UPlus ∧ q ∈ UPlus)) →
        c p ≠ c q := by
  refine ⟨k2cColour a, fun w hw => ?_, fun p q h hpq => ?_⟩
  · unfold k2cColour
    rw [if_neg (band_not_TAnn hw), if_pos hw.1]
    unfold gColour arcColour
    rw [if_pos hw.2]
  · rcases hpq with hp | hq | ⟨hp, hq⟩
    · exact k2cColour_ne_of_NEta a hp h
    · exact (k2cColour_ne_of_NEta a hq (by rw [dist_comm]; exact h)).symm
    · have hpT := UPlus_subset_TAnn hp
      have hqT := UPlus_subset_TAnn hq
      unfold k2cColour
      rw [if_pos hpT, if_pos hqT]
      exact k2Label_ne hpT hqT h

end HadwigerNelsonSeven
