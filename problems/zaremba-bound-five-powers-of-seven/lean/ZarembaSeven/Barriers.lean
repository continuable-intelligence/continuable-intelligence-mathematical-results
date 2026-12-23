import ZarembaSeven.Words

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! Integrality barriers for carried fold systems.

A word of denominator `s R` (`R` a power of seven) has a forward numerator `a` coprime to `s`
(`q s' - a b = ±1`). Two consequences refute the two single-class shapes proposed as
satisfiability witnesses for a carried system:

* `pair_parity_barrier`: two words of denominator `2 R`, `R` odd, never have forward values that
  differ by one half;
* `three_offset_barrier`: three words of denominator `3 R`, `3 ∤ R`, never have forward values
  `c`, `c + 1/3`, `c + 2/3` (one of the three numerators would be divisible by three);
* `zmod_three_trap`: the arithmetic core of the death of every link of the cofactor-`3` and
  `(3, 6)` shapes: two distinct units modulo three, shifted by one unit, leave the units. -/

/-- The parity barrier: no pair of words of denominator `2 R` (`R` odd) with forward values
differing by one half. -/
theorem pair_parity_barrier (X Y : Mat) (R : ℤ) (hR : Odd R) (hX : det X = 1 ∨ det X = -1)
    (hY : det Y = 1 ∨ det Y = -1) (qX : X.q = 2 * R) (qY : Y.q = 2 * R) :
    2 * Y.a ≠ 2 * X.a + 2 * R := by
  have odd_a (Z : Mat) (hZ : det Z = 1 ∨ det Z = -1) (qZ : Z.q = 2 * R) : Odd Z.a := by
    have : Odd (Z.a * Z.b) := by
      simp only [det] at hZ
      rw [qZ] at hZ
      rcases hZ with h | h
      · exact ⟨R * Z.s - 1, by linear_combination -h⟩
      · exact ⟨R * Z.s, by linear_combination -h⟩
    exact (Int.odd_mul.1 this).1
  intro h
  have e : Y.a = X.a + R := by linarith
  have h1 : Even (X.a + R) := (odd_a X hX qX).add_odd hR
  rw [← e] at h1
  exact Int.not_even_iff_odd.mpr (odd_a Y hY qY) h1

/-- A word of denominator `3 R` has a forward numerator prime to three. -/
theorem three_not_dvd_a (X : Mat) (R : ℤ) (hX : det X = 1 ∨ det X = -1) (hq : X.q = 3 * R) :
    ¬ (3 : ℤ) ∣ X.a := by
  rintro ⟨c, hc⟩
  have h3 : (3 : ℤ) ∣ det X := by
    simp only [det]
    rw [hq, hc]
    exact ⟨R * X.s - c * X.b, by ring⟩
  rcases hX with h | h <;> rw [h] at h3 <;> norm_num at h3

/-- The three-offset barrier: no three words of denominator `3 R` (`3 ∤ R`) with forward values
`c`, `c + 1/3`, `c + 2/3`. -/
theorem three_offset_barrier (X₁ X₂ X₃ : Mat) (R : ℤ) (hR : ¬ (3 : ℤ) ∣ R)
    (h₁ : det X₁ = 1 ∨ det X₁ = -1) (h₂ : det X₂ = 1 ∨ det X₂ = -1)
    (h₃ : det X₃ = 1 ∨ det X₃ = -1) (q₁ : X₁.q = 3 * R) (q₂ : X₂.q = 3 * R)
    (q₃ : X₃.q = 3 * R) : ¬ (X₂.a = X₁.a + R ∧ X₃.a = X₁.a + 2 * R) := by
  rintro ⟨e₂, e₃⟩
  have n₁ := three_not_dvd_a X₁ R h₁ q₁
  have n₂ := three_not_dvd_a X₂ R h₂ q₂
  have n₃ := three_not_dvd_a X₃ R h₃ q₃
  rw [e₂] at n₂
  rw [e₃] at n₃
  clear e₂ e₃
  generalize X₁.a = a at n₁ n₂ n₃
  have m₁ : a % 3 ≠ 0 := fun h => n₁ (Int.dvd_of_emod_eq_zero h)
  have m₂ : (a + R) % 3 ≠ 0 := fun h => n₂ (Int.dvd_of_emod_eq_zero h)
  have m₃ : (a + 2 * R) % 3 ≠ 0 := fun h => n₃ (Int.dvd_of_emod_eq_zero h)
  have mR : R % 3 ≠ 0 := fun h => hR (Int.dvd_of_emod_eq_zero h)
  have ha : a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hr : R % 3 = 1 ∨ R % 3 = 2 := by omega
  rw [Int.add_emod] at m₂
  rw [Int.add_emod, Int.mul_emod] at m₃
  rcases ha with ha | ha <;> rcases hr with hr | hr <;> rw [ha, hr] at m₂ m₃
  all_goals omega

/-- The trap modulo three: two units `u`, `v` modulo three with `u - v` a unit, shifted by a
unit `e`, cannot both stay units. -/
theorem zmod_three_trap (u v e : ℤ) (hu : ¬ (3 : ℤ) ∣ u) (hv : ¬ (3 : ℤ) ∣ v)
    (huv : ¬ (3 : ℤ) ∣ u - v) (he : ¬ (3 : ℤ) ∣ e) : (3 : ℤ) ∣ u + e ∨ (3 : ℤ) ∣ v + e := by
  omega

end ZarembaSeven
