import ZarembaSeven.ConnectorOneUnitHalf
import ZarembaSeven.HalfRowEmpty
import ZarembaSeven.FoldTranslate

set_option autoImplicit false

namespace ZarembaSeven

open Mat

/-! The rows of the connector one with `s_D = 1`, one level down.

In the four rows of `ConnectorOneRow` with `s_D = 1` the cofactors satisfy `s_B = s ∈ {2, 3}`,
and the reversed lists of `D` and `B` form a translate pair at the level `a`:
`den D^rev = 7 ^ a`, `den B^rev = s 7 ^ a` and `b (B^rev) = s b (D^rev) - ε 7 ^ a`
(`connector_one_reverse_translate`). By `fold_translate_iff` at the level `18` such a pair is a
fold of shaped lists of `7 ^ 37` at the level `18` with a connector from two to five
(`connector_one_unit_fold_thirty_seven`): in these rows a translate pair of `7 ^ 37` carries a
fold of `7 ^ 37`, the form that a translate pair of `7 ^ 37` gives to `7 ^ 75`. -/

/-- In the four rows of `ConnectorOneRow` with `s_D = 1` the reversed lists of `D` and `B` form a
translate pair at the level `a`: `s ∈ {2, 3}`, `den D^rev = 7 ^ a`, `den B^rev = s 7 ^ a` and
`b (B^rev) = s b (D^rev) - ε 7 ^ a`. -/
theorem connector_one_reverse_translate (a : ℕ) (ha : 4 ≤ a) {A B C D : List ℕ}
    (sA sB sC sD s y' : ℕ) (ε : ℤ) (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B)
    (hCl : oddOrb_shapedList C) (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ a) (hB : den B = sB * 7 ^ a) (hC : den C = sC * 7 ^ a)
    (hD : den D = sD * 7 ^ a) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ (2 * a + 1))
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ (2 * a + 1))
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ (2 * a + 1)) (hD1 : sD = 1) :
    (s = 2 ∨ s = 3) ∧ oddOrb_shapedList D.reverse ∧ oddOrb_shapedList B.reverse ∧
      den D.reverse = 7 ^ a ∧ den B.reverse = s * 7 ^ a ∧
      (mat B.reverse).b = s * (mat D.reverse).b + (-ε) * 7 ^ a := by
  obtain ⟨hrow, hI2⟩ := connector_one_rows a ha sA sB sC sD s y' ε hAl hBl hCl hDl hA hB hC hD
    hy'1 hy'5 hs2 hs4 hε hP hR hT
  subst hD1
  have hcase : sB = s ∧ (s = 2 ∨ s = 3) := by
    unfold ConnectorOneRow at hrow
    omega
  obtain ⟨hsB, hs⟩ := hcase
  have hden : ∀ w : List ℕ, den w.reverse = den w := by
    intro w
    have h1 := (mat_den w.reverse).1
    rw [mat_reverse] at h1
    simp only [tr] at h1
    rw [(mat_den w).1] at h1
    exact_mod_cast h1.symm
  refine ⟨hs, shaped_reverse hDl, shaped_reverse hBl, by rw [hden, hD, one_mul],
    by rw [hden, hB, hsB], ?_⟩
  rw [mat_reverse, mat_reverse]
  simp only [tr]
  have hsB' : (sB : ℤ) = s := by exact_mod_cast hsB
  rw [hsB'] at hI2
  have hs0 : (s : ℤ) ≠ 0 := by omega
  have key : (s : ℤ) * ((mat D).a * s - (mat B).a - ε * 7 ^ a) = 0 := by
    push_cast at hI2
    linear_combination hI2
  have h0 := (mul_eq_zero.1 key).resolve_left hs0
  linarith

/-- The case of the level `18`: in the four rows of `ConnectorOneRow` with `s_D = 1`,
a translate pair of folds of `7 ^ 37` and `s 7 ^ 37` whose pure member has the connector one
carries a fold of shaped lists of `7 ^ 37` at the level `18` with a connector from two to
five. -/
theorem connector_one_unit_fold_thirty_seven {A B C D : List ℕ} (sA sB sC sD s y' : ℕ) (ε : ℤ)
    (hAl : oddOrb_shapedList A) (hBl : oddOrb_shapedList B) (hCl : oddOrb_shapedList C)
    (hDl : oddOrb_shapedList D)
    (hA : den A = sA * 7 ^ 18) (hB : den B = sB * 7 ^ 18) (hC : den C = sC * 7 ^ 18)
    (hD : den D = sD * 7 ^ 18) (hy'1 : 1 ≤ y') (hy'5 : y' ≤ 5)
    (hs2 : 2 ≤ s) (hs4 : s ≤ 4) (hε : ε = 1 ∨ ε = -1)
    (hP : (junctionMat (mat A) 1 (-1) (mat B)).q = 7 ^ 37)
    (hR : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).q = s * 7 ^ 37)
    (hT : (junctionMat (mat C) (y' : ℤ) (-1) (mat D)).b =
      s * (junctionMat (mat A) 1 (-1) (mat B)).b + ε * 7 ^ 37) (hD1 : sD = 1) :
    ∃ (u v : List ℕ) (su sv x : ℕ), oddOrb_shapedList u ∧ oddOrb_shapedList v ∧
      den u = su * 7 ^ 18 ∧ den v = sv * 7 ^ 18 ∧ 2 ≤ x ∧ x ≤ 5 ∧
      (junctionMat (mat u) (x : ℤ) (-1) (mat v)).q = 7 ^ 37 := by
  have e2 : 2 * 18 + 1 = 37 := by norm_num
  obtain ⟨hs, hDr, hBr, hqD, hqB, hb⟩ := connector_one_reverse_translate 18 (by norm_num) sA sB
    sC sD s y' ε hAl hBl hCl hDl hA hB hC hD hy'1 hy'5 hs2 hs4 hε (by rw [e2]; exact hP)
    (by rw [e2]; exact hR) (by rw [e2]; exact hT) hD1
  have h := (fold_translate_iff 18).2 ⟨D.reverse, B.reverse, s, -ε, hDr, hBr, hqD, hqB,
    by omega, by omega, by rcases hε with rfl | rfl <;> norm_num, hb⟩
  rw [e2] at h
  exact h

end ZarembaSeven
