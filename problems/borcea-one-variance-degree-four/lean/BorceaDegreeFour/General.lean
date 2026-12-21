import BorceaDegreeFour.Double
import BorceaDegreeFour.Triple
import BorceaDegreeFour.WalshThree

set_option autoImplicit false

/-!
# The general stratum of K4: dispatch and the apolar reduction

`exists_critical_or_distinct`: for a quartic and a zero `a`, K4 holds at `a` (multiple zero,
patterns `(1,3)` and `(1,1,2)`) unless the four zeros are pairwise distinct.

`critical_of_apolar`: on any stratum, a triple `h₁, h₂, h₃` in the closed disk of radius `R`
about `a` at which the polar form of `F'` vanishes gives a critical point within `R` of `a`
(Walsh's coincidence theorem in degree three, `walsh_three`). With `a` moved to `0` and
`x, y, z` the other zeros, the polar form of `F'/l` (times three) is
`12 k₁k₂k₃ - 3 e₁ (k₁k₂ + k₁k₃ + k₂k₃) + 2 e₂ (k₁ + k₂ + k₃) - 3 e₃` (`apolarForm`).
-/

namespace BorceaDegreeFour

open Polynomial

/-- Three times the polar form of `d/dt [t (t - x)(t - y)(t - z)]` at `(k₁, k₂, k₃)`. -/
def apolarForm (x y z k₁ k₂ k₃ : ℂ) : ℂ :=
  12 * k₁ * k₂ * k₃ - 3 * (x + y + z) * (k₁ * k₂ + k₁ * k₃ + k₂ * k₃)
    + 2 * (x * y + x * z + y * z) * (k₁ + k₂ + k₃) - 3 * (x * y * z)

/-- Satisfiability witness for the hypotheses of `critical_of_apolar`: at the equality object
`z (z - 1)^3` (`a = 0`, `x = y = z = 1`) the triple `(1/4, 1/4, 1/4)` lies on the circle of radius
`σ_1 = 1/4` and is apolar to `F'`. -/
lemma apolarForm_equality : apolarForm 1 1 1 (1 / 4) (1 / 4) (1 / 4) = 0 := by
  unfold apolarForm; norm_num

/-- Apolar reduction: a triple in the closed disk of radius `R` about the zero `a` at which the
polar form of `F'` vanishes gives a critical point within `R` of `a`. -/
theorem critical_of_apolar (F : ℂ[X]) (hF : F.natDegree = 4) (a x y z : ℂ)
    (hr : F.roots = a ::ₘ x ::ₘ y ::ₘ {z}) (R : ℝ) (h₁ h₂ h₃ : ℂ)
    (hΦ : apolarForm (x - a) (y - a) (z - a) (h₁ - a) (h₂ - a) (h₃ - a) = 0)
    (h₁R : ‖h₁ - a‖ ≤ R) (h₂R : ‖h₂ - a‖ ≤ R) (h₃R : ‖h₃ - a‖ ≤ R) :
    ∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ R := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  have hcard : Multiset.card F.roots = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [hr] at hfac
  simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_singleton,
    Multiset.prod_singleton] at hfac
  set l := F.leadingCoeff
  set S₁ := a + x + y + z with hS₁
  set S₂ := a * x + a * y + a * z + x * y + x * z + y * z with hS₂
  set S₃ := a * x * y + a * x * z + a * y * z + x * y * z with hS₃
  set Q : ℂ[X] := C 4 * X ^ 3 + C (-(3 * S₁)) * X ^ 2 + C (2 * S₂) * X + C (-S₃) with hQ_def
  have hder : derivative F = C l * Q := by
    rw [← hfac, hQ_def, hS₁, hS₂, hS₃]
    simp only [derivative_mul, derivative_C, derivative_sub, derivative_X, sub_zero,
      zero_mul, zero_add, mul_one]
    simp only [map_add, map_mul, map_neg, C_ofNat]
    ring
  have hl : l ≠ 0 := leadingCoeff_ne_zero.mpr hF0
  have hd0 : derivative F ≠ 0 := derivative_ne_zero.mpr (by rw [hF]; norm_num)
  have hQ3 : Q.natDegree = 3 := natDegree_cubic (by norm_num)
  have hQl : Q.leadingCoeff = 4 := leadingCoeff_cubic (by norm_num)
  have hQcard : Multiset.card Q.roots = Q.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hQfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hQcard
  rw [hQ3] at hQcard
  obtain ⟨w₁, w₂, w₃, hroots⟩ := Multiset.card_eq_three.mp hQcard
  rw [hroots, hQl] at hQfac
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at hQfac
  have hev : ∀ t : ℂ, 4 * t ^ 3 + (-(3 * S₁)) * t ^ 2 + (2 * S₂) * t + (-S₃)
      = 4 * ((t - w₁) * ((t - w₂) * (t - w₃))) := by
    intro t
    have := congrArg (eval t) hQfac
    simp only [hQ_def, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub] at this
    exact this.symm
  have e0 := hev 0
  have e1 := hev 1
  have e2 := hev (-1)
  have hP₃ : w₁ * w₂ * w₃ = S₃ / 4 := by linear_combination (1 / 4 : ℂ) * e0
  have hP₁ : w₁ + w₂ + w₃ = 3 * S₁ / 4 := by
    linear_combination (1 / 8 : ℂ) * e1 + (1 / 8 : ℂ) * e2 + (-1 / 4 : ℂ) * e0
  have hP₂ : w₁ * w₂ + w₁ * w₃ + w₂ * w₃ = S₂ / 2 := by
    linear_combination (-1 / 8 : ℂ) * e1 + (1 / 8 : ℂ) * e2
  have hcrit : ∀ w : ℂ, w ∈ Q.roots → w ∈ (derivative F).roots := by
    intro w hw
    have hQ0 : Q ≠ 0 := by intro h; rw [h] at hQ3; simp at hQ3
    rw [mem_roots hd0, IsRoot, hder, eval_mul, (mem_roots hQ0).mp hw, mul_zero]
  have hw₁ : w₁ ∈ (derivative F).roots := hcrit w₁ (by rw [hroots]; simp)
  have hw₂ : w₂ ∈ (derivative F).roots := hcrit w₂ (by rw [hroots]; simp)
  have hw₃ : w₃ ∈ (derivative F).roots := hcrit w₃ (by rw [hroots]; simp)
  set k₁ := h₁ - a
  set k₂ := h₂ - a
  set k₃ := h₃ - a
  have hpol : polar3 (w₁ - a) (w₂ - a) (w₃ - a) k₁ k₂ k₃ = 0 := by
    have key : 4 * polar3 (w₁ - a) (w₂ - a) (w₃ - a) k₁ k₂ k₃
        = apolarForm (x - a) (y - a) (z - a) k₁ k₂ k₃ := by
      unfold polar3 apolarForm
      linear_combination
        (-4 * (k₁ * k₂ + k₁ * k₃ + k₂ * k₃) - 8 * a * (k₁ + k₂ + k₃) - 12 * a ^ 2) * hP₁
        + (4 * (k₁ + k₂ + k₃) + 12 * a) * hP₂ + (-12 : ℂ) * hP₃
    rw [hΦ] at key
    linear_combination key / 4
  rcases walsh_three (w₁ - a) (w₂ - a) (w₃ - a) k₁ k₂ k₃ R hpol h₁R h₂R h₃R with h | h | h
  · exact ⟨w₁, hw₁, by rw [norm_sub_rev]; exact h⟩
  · exact ⟨w₂, hw₂, by rw [norm_sub_rev]; exact h⟩
  · exact ⟨w₃, hw₃, by rw [norm_sub_rev]; exact h⟩

/-- Stratum dispatch: K4 holds at the zero `a` of a quartic unless the four zeros are pairwise
distinct (a multiple: `exists_critical_of_multiple`; `(1,3)`: `simple_triple`; `(1,1,2)`:
`simple_simple_double`). -/
theorem exists_critical_or_distinct (F : ℂ[X]) (hF : F.natDegree = 4) (a : ℂ)
    (ha : a ∈ F.roots) :
    (∃ ζ ∈ (derivative F).roots, ‖a - ζ‖ ≤ pVariance 1 F) ∨
      ∃ x y z : ℂ, F.roots = a ::ₘ x ::ₘ y ::ₘ {z} ∧
        a ≠ x ∧ a ≠ y ∧ a ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF
  by_cases hm : 1 < F.rootMultiplicity a
  · exact Or.inl (exists_critical_of_multiple F (by omega) a hm)
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem ha
  have hcard : Multiset.card F.roots = F.natDegree := IsAlgClosed.card_roots_eq_natDegree
  rw [hF, hs, Multiset.card_cons] at hcard
  have hs3 : Multiset.card s = 3 := by omega
  obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.mp hs3
  simp only [Multiset.insert_eq_cons] at hxyz
  rw [hxyz] at hs
  have hcount : Multiset.count a F.roots ≤ 1 := by rw [count_roots]; omega
  rw [hs] at hcount
  have hna : a ∉ x ::ₘ y ::ₘ ({z} : Multiset ℂ) := by
    intro hmem
    have := Multiset.count_pos.mpr hmem
    rw [Multiset.count_cons_self] at hcount
    omega
  simp only [Multiset.mem_cons, Multiset.mem_singleton, not_or] at hna
  obtain ⟨hax, hay, haz⟩ := hna
  by_cases hxy : x = y
  · by_cases hyz : y = z
    · subst hxy hyz
      left
      exact simple_triple F hF a x (by rw [hs]; rfl)
    · subst hxy
      left
      exact simple_simple_double F hF a z x (by
        rw [hs, ← Multiset.cons_zero z, Multiset.cons_swap x z, Multiset.cons_swap x z]; rfl)
  · by_cases hxz : x = z
    · subst hxz
      left
      exact simple_simple_double F hF a y x (by
        rw [hs, ← Multiset.cons_zero x, Multiset.cons_swap x y]; rfl)
    · by_cases hyz : y = z
      · subst hyz
        left
        exact simple_simple_double F hF a x y (by rw [hs]; rfl)
      · exact Or.inr ⟨x, y, z, hs, hax, hay, haz, hxy, hxz, hyz⟩

end BorceaDegreeFour
