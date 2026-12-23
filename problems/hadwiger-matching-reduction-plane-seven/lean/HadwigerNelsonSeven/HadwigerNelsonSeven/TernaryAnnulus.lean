import HadwigerNelsonSeven.Sanity

set_option autoImplicit false

/-!
# Three labels on a disk of centres: the selection system of Lemma 5.5 is satisfiable

OpenAI, *The Euclidean plane is not five-colorable* (23 September 2026), Sec. 5.4, proves the
palette bound `1 ≤ |P_x(e)| ≤ 2` (Proposition 5.6) for five labels. In the proof a triple `A`
contained in `P_x(e)` on a set `B` of positive measure gives, for almost every `e ∈ B`:

> the actual coloring on the circle `v ↦ x + e + v` uses only the complementary pair
> `{1, . . . , 5} \ A` almost everywhere.

so `x + e` is a binary centre, and Lemma 5.5 (Sec. 5.3) closes the argument:

> There is an absolute constant `δ∗ > 0` such that, for every fixed pair of labels, any two
> distinct centers binary for that pair are at distance at least `δ∗`.

Its proof uses the binary selections `s_x`, `s_y` on the two circles, the alternation (5.8)
`s_x(t + κ) = −s_x(t)` and the transport relations `P_y(e^{it}) ∩ P_x(e^{iα±(t)}) = ∅`, which come
from the unit distances `|y + e^{it} − (x + e^{iα±(t)})| = 1`.

With six labels the complement of a triple is a triple, and the same step produces centres whose
unit circles use only three labels. This file shows that the three-label version of the data used
in the proof of Lemma 5.5 is satisfiable on a whole disk of centres: one map `c` into three labels
(nine sectors of angle `2π/9` about a point `y₀`, coloured cyclically) separates every unit pair in
the annulus `9/10 ≤ |· − y₀| ≤ 11/10` (`annulus_threeColouring`), and hence every unit pair on the
unit circles of all centres within `1/10` of `y₀` (`ternary_selections_on_disk`). So a six-label
analogue of Lemma 5.5 for ternary centres cannot be derived from the unit-distance relations among
the circles of the centres; it needs input from outside that annulus. The sector colouring is the
local picture only and makes no claim about colourings of the whole plane.
-/

namespace HadwigerNelsonSeven

open Real

/-- The plane point `v` as a complex number. -/
def toComplex (v : Plane) : ℂ := ⟨v 0, v 1⟩

theorem norm_toComplex_sub (w y : Plane) : ‖toComplex (w - y)‖ = dist w y := by
  have h1 : ‖toComplex (w - y)‖ ^ 2 = dist w y ^ 2 := by
    rw [dist_sq, Complex.sq_norm, Complex.normSq_apply]
    simp [toComplex]
    ring
  have := norm_nonneg (toComplex (w - y))
  have := dist_nonneg (x := w) (y := y)
  nlinarith [sq_nonneg (‖toComplex (w - y)‖ - dist w y), sq_nonneg (‖toComplex (w - y)‖ + dist w y)]

/-- Law of cosines in polar coordinates about `y`. -/
theorem dist_sq_polar (w z y : Plane) :
    dist w z ^ 2 = dist w y ^ 2 + dist z y ^ 2 -
      2 * dist w y * dist z y *
        cos (Complex.arg (toComplex (w - y)) - Complex.arg (toComplex (z - y))) := by
  set a := toComplex (w - y)
  set b := toComplex (z - y)
  have ha0 : ‖a‖ * cos (Complex.arg a) = w 0 - y 0 := by
    rw [Complex.norm_mul_cos_arg]; simp [a, toComplex]
  have ha1 : ‖a‖ * sin (Complex.arg a) = w 1 - y 1 := by
    rw [Complex.norm_mul_sin_arg]; simp [a, toComplex]
  have hb0 : ‖b‖ * cos (Complex.arg b) = z 0 - y 0 := by
    rw [Complex.norm_mul_cos_arg]; simp [b, toComplex]
  have hb1 : ‖b‖ * sin (Complex.arg b) = z 1 - y 1 := by
    rw [Complex.norm_mul_sin_arg]; simp [b, toComplex]
  rw [← norm_toComplex_sub w y, ← norm_toComplex_sub z y, dist_sq, cos_sub]
  have e0 : w 0 - z 0 = (w 0 - y 0) - (z 0 - y 0) := by ring
  have e1 : w 1 - z 1 = (w 1 - y 1) - (z 1 - y 1) := by ring
  rw [e0, e1, ← ha0, ← ha1, ← hb0, ← hb1]
  have sa := sin_sq_add_cos_sq (Complex.arg a)
  have sb := sin_sq_add_cos_sq (Complex.arg b)
  change (‖a‖ * cos (Complex.arg a) - ‖b‖ * cos (Complex.arg b)) ^ 2 +
      (‖a‖ * sin (Complex.arg a) - ‖b‖ * sin (Complex.arg b)) ^ 2 =
    ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ‖a‖ * ‖b‖ *
      (cos (Complex.arg a) * cos (Complex.arg b) + sin (Complex.arg a) * sin (Complex.arg b))
  linear_combination ‖a‖ ^ 2 * sa + ‖b‖ ^ 2 * sb

/-- `cos d > 7/10` when `|d| < 2π/9`. -/
theorem cos_gt_of_abs_lt {d : ℝ} (hd : |d| < 2 * π / 9) : 7 / 10 < cos d := by
  have h := one_sub_sq_div_two_le_cos (x := d)
  have hp := pi_lt_d2
  have hpos := pi_pos
  have h2 : d ^ 2 < (2 * π / 9) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hd (abs_nonneg d) (by norm_num)
  nlinarith

/-- `cos d < 1/5` when `4π/9 < |d| < 14π/9`. -/
theorem cos_lt_of_abs_mem {d : ℝ} (h1 : 4 * π / 9 < |d|) (h2 : |d| < 14 * π / 9) :
    cos d < 1 / 5 := by
  have hp := pi_lt_d2
  have hpos := pi_pos
  have key : cos (4 * π / 9) < 1 / 5 := by
    have e : cos (4 * π / 9) = sin (π / 18) := by
      rw [← sin_pi_div_two_sub]; congr 1; ring
    rw [e]
    have := sin_le (show (0 : ℝ) ≤ π / 18 by positivity)
    linarith
  rw [← cos_abs]
  rcases le_or_gt |d| π with hle | hgt
  · exact lt_trans (cos_lt_cos_of_nonneg_of_le_pi (by positivity) hle h1) key
  · have e : cos |d| = cos (2 * π - |d|) := by rw [cos_two_pi_sub]
    rw [e]
    exact lt_trans (cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)) key

/-- The sector of `w` about `y`: the integer part of `9 (arg + π) / (2π)`, in `{0, ..., 9}`. -/
noncomputable def sectorIndex (y w : Plane) : ℤ :=
  ⌊(Complex.arg (toComplex (w - y)) + π) * 9 / (2 * π)⌋

/-- The nine-sector colouring about `y`: sectors of angle `2π/9`, coloured `0, 1, 2` cyclically. -/
noncomputable def nineSectorColour (y : Plane) (w : Plane) : ZMod 3 :=
  ((sectorIndex y w : ℤ) : ZMod 3)

/-- Two points of the annulus `9/10 ≤ |· − y| ≤ 11/10` at distance one get different colours. -/
theorem nineSectorColour_ne (y w z : Plane) (hw1 : 9 / 10 ≤ dist w y) (hw2 : dist w y ≤ 11 / 10)
    (hz1 : 9 / 10 ≤ dist z y) (hz2 : dist z y ≤ 11 / 10) (h : dist w z = 1) :
    nineSectorColour y w ≠ nineSectorColour y z := by
  intro hc
  simp only [nineSectorColour] at hc
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hc
  obtain ⟨m, hm⟩ := hc
  set θ := Complex.arg (toComplex (w - y))
  set θ' := Complex.arg (toComplex (z - y))
  have hpos := pi_pos
  have hθ1 : -π < θ := Complex.neg_pi_lt_arg _
  have hθ2 : θ ≤ π := Complex.arg_le_pi _
  have hθ1' : -π < θ' := Complex.neg_pi_lt_arg _
  have hθ2' : θ' ≤ π := Complex.arg_le_pi _
  set X := (θ + π) * 9 / (2 * π)
  set X' := (θ' + π) * 9 / (2 * π)
  have hk := Int.floor_le X
  have hk' := Int.lt_floor_add_one X
  have hl := Int.floor_le X'
  have hl' := Int.lt_floor_add_one X'
  have hX0 : 0 < X := div_pos (mul_pos (by linarith) (by norm_num)) (by positivity)
  have hX9 : X ≤ 9 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hX0' : 0 < X' := div_pos (mul_pos (by linarith) (by norm_num)) (by positivity)
  have hX9' : X' ≤ 9 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hfl : 0 ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX0.le
  have hfl' : 0 ≤ ⌊X'⌋ := Int.floor_nonneg.mpr hX0'.le
  have hfu : ⌊X⌋ ≤ 9 := Int.floor_le_iff.mpr (by push_cast; linarith)
  have hfu' : ⌊X'⌋ ≤ 9 := Int.floor_le_iff.mpr (by push_cast; linarith)
  change ⌊X'⌋ - ⌊X⌋ = 3 * m at hm
  -- the angle difference in units of `2π/9`
  have hd : θ - θ' = (X - X') * (2 * π / 9) := by
    simp only [X, X']; field_simp; ring
  have hm' : ((⌊X'⌋ : ℤ) : ℝ) - ⌊X⌋ = 3 * m := by exact_mod_cast hm
  have hmr : -3 ≤ m ∧ m ≤ 3 := by omega
  have hdist := dist_sq_polar w z y
  rw [h] at hdist
  set ρ := dist w y
  set ρ' := dist z y
  have hcos : 7 / 10 < cos (θ - θ') ∨ cos (θ - θ') < 1 / 5 := by
    rcases hmr with ⟨hm1, hm2⟩
    have hcases : m = 0 ∨ m = 3 ∨ m = -3 ∨ (1 ≤ m ∧ m ≤ 2) ∨ (-2 ≤ m ∧ m ≤ -1) := by omega
    rcases hcases with h0 | h3 | h3 | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left
      subst h0
      apply cos_gt_of_abs_lt
      rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 9)]
      have : |X - X'| < 1 := by rw [abs_lt]; push_cast at hm'; constructor <;> linarith
      nlinarith [abs_nonneg (X - X')]
    · left
      subst h3
      have e : cos (θ - θ') = cos (θ - θ' + 2 * π) := by rw [cos_add_two_pi]
      rw [e]
      apply cos_gt_of_abs_lt
      have e2 : θ - θ' + 2 * π = (X - X' + 9) * (2 * π / 9) := by rw [hd]; ring
      rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 9)]
      have : |X - X' + 9| < 1 := by
        rw [abs_lt]; push_cast at hm'; constructor <;> linarith
      nlinarith [abs_nonneg (X - X' + 9)]
    · left
      subst h3
      have e : cos (θ - θ') = cos (θ - θ' - 2 * π) := by rw [cos_sub_two_pi]
      rw [e]
      apply cos_gt_of_abs_lt
      have e2 : θ - θ' - 2 * π = (X - X' - 9) * (2 * π / 9) := by rw [hd]; ring
      rw [e2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 9)]
      have : |X - X' - 9| < 1 := by
        rw [abs_lt]; push_cast at hm'; constructor <;> linarith
      nlinarith [abs_nonneg (X - X' - 9)]
    · right
      have hmr1 : (1 : ℝ) ≤ m := by exact_mod_cast ha
      have hmr2 : (m : ℝ) ≤ 2 := by exact_mod_cast hb
      apply cos_lt_of_abs_mem
      · rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 9),
          abs_of_neg (by linarith)]
        nlinarith
      · rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 9),
          abs_of_neg (by linarith)]
        nlinarith
    · right
      have hmr1 : (-2 : ℝ) ≤ m := by exact_mod_cast ha
      have hmr2 : (m : ℝ) ≤ -1 := by exact_mod_cast hb
      apply cos_lt_of_abs_mem
      · rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 9),
          abs_of_pos (by linarith)]
        nlinarith
      · rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π / 9),
          abs_of_pos (by linarith)]
        nlinarith
  have hρ : 0 < ρ * ρ' := by positivity
  rcases hcos with hc | hc
  · nlinarith [sq_nonneg (ρ - ρ'), mul_le_mul hw2 hz2 (by linarith) (by norm_num)]
  · nlinarith [sq_nonneg (ρ - ρ'), mul_le_mul hw1 hz1 (by norm_num) (by linarith)]

/-- The annulus `9/10 ≤ |· − y₀| ≤ 11/10` has a three-colouring in which no two points at distance
one share a colour. -/
theorem annulus_threeColouring (y₀ : Plane) :
    ∃ c : Plane → ZMod 3, ∀ w z : Plane, 9 / 10 ≤ dist w y₀ → dist w y₀ ≤ 11 / 10 →
      9 / 10 ≤ dist z y₀ → dist z y₀ ≤ 11 / 10 → dist w z = 1 → c w ≠ c z :=
  ⟨nineSectorColour y₀, fun w z hw1 hw2 hz1 hz2 h => nineSectorColour_ne y₀ w z hw1 hw2 hz1 hz2 h⟩

/-- Selection form. For every point `y₀` there is one three-label map `c` such that, for all centres
`y, y'` within `1/10` of `y₀`, the selections `g_y(f) = c (y + f)` on the unit circles satisfy every
unit-distance exclusion: `c p ≠ c q` whenever `|p − y| = 1`, `|q − y'| = 1` and `|p − q| = 1`. With
`y = y'` this is the alternation `g_y(f) ≠ g_y(Rf)` (the analogue of (5.8)); with `y ≠ y'` it
contains the transport relations used in the proof of Lemma 5.5. -/
theorem ternary_selections_on_disk (y₀ : Plane) :
    ∃ c : Plane → ZMod 3, ∀ y y' p q : Plane, dist y y₀ ≤ 1 / 10 → dist y' y₀ ≤ 1 / 10 →
      dist p y = 1 → dist q y' = 1 → dist p q = 1 → c p ≠ c q := by
  obtain ⟨c, hc⟩ := annulus_threeColouring y₀
  refine ⟨c, fun y y' p q hy hy' hp hq hpq => hc p q ?_ ?_ ?_ ?_ hpq⟩
  · linarith [dist_triangle p y₀ y, dist_comm y y₀]
  · linarith [dist_triangle p y y₀]
  · linarith [dist_triangle q y₀ y', dist_comm y' y₀]
  · linarith [dist_triangle q y' y₀]

/-- The identification of `ZMod 3` with `Fin 3`. -/
def zmodThreeToFin (z : ZMod 3) : Fin 3 := z

/-- Local model of the six-label step of Proposition 5.6. Around a centre `y₀`, the small disk
`|· − y₀| < 1/10` carries the labels `0, 1, 2` in an arbitrary arrangement `a`, and the annulus
`9/10 ≤ |· − y₀| ≤ 11/10` carries the labels `3, 4, 5` by the nine-sector colouring. Every unit pair
inside the union of the disk and the annulus gets two different labels. -/
theorem six_label_local_model (y₀ : Plane) (a : Plane → Fin 3) :
    ∃ c : Plane → Fin 6,
      (∀ p, dist p y₀ < 1 / 10 → (c p : ℕ) = a p) ∧
      (∀ p, 9 / 10 ≤ dist p y₀ → 3 ≤ (c p : ℕ)) ∧
      ∀ p q : Plane, (dist p y₀ < 1 / 10 ∨ (9 / 10 ≤ dist p y₀ ∧ dist p y₀ ≤ 11 / 10)) →
        (dist q y₀ < 1 / 10 ∨ (9 / 10 ≤ dist q y₀ ∧ dist q y₀ ≤ 11 / 10)) →
        dist p q = 1 → c p ≠ c q := by
  classical
  let outer : Plane → Fin 6 := fun p => Fin.natAdd 3 (zmodThreeToFin (nineSectorColour y₀ p))
  let inner : Plane → Fin 6 := fun p => Fin.castAdd 3 (a p)
  refine ⟨fun p => if dist p y₀ < 1 / 10 then inner p else outer p, ?_, ?_, ?_⟩
  · intro p hp
    simp only [if_pos hp, inner, Fin.val_castAdd]
  · intro p hp
    have : ¬ dist p y₀ < 1 / 10 := by linarith
    simp only [if_neg this, outer, Fin.val_natAdd]
    omega
  · intro p q hp hq h
    have hpq := dist_triangle_right p q y₀
    rcases hp with hp | ⟨hp1, hp2⟩ <;> rcases hq with hq | ⟨hq1, hq2⟩
    · linarith
    · have hq' : ¬ dist q y₀ < 1 / 10 := by linarith
      simp only [if_pos hp, if_neg hq', inner, outer]
      intro he
      have h1 := congrArg Fin.val he
      rw [Fin.val_castAdd, Fin.val_natAdd] at h1
      have := (a p).isLt
      omega
    · have hp' : ¬ dist p y₀ < 1 / 10 := by linarith
      simp only [if_neg hp', if_pos hq, inner, outer]
      intro he
      have h1 := congrArg Fin.val he
      rw [Fin.val_castAdd, Fin.val_natAdd] at h1
      have := (a q).isLt
      omega
    · have hp' : ¬ dist p y₀ < 1 / 10 := by linarith
      have hq' : ¬ dist q y₀ < 1 / 10 := by linarith
      simp only [if_neg hp', if_neg hq', outer]
      intro he
      have h1 := congrArg Fin.val he
      rw [Fin.val_natAdd, Fin.val_natAdd] at h1
      exact nineSectorColour_ne y₀ p q hp1 hp2 hq1 hq2 h (Fin.ext (by omega) :
        zmodThreeToFin (nineSectorColour y₀ p) = zmodThreeToFin (nineSectorColour y₀ q))

end HadwigerNelsonSeven
