import ZarembaSeven.QuotientPairFree
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

set_option autoImplicit false

namespace ZarembaSeven

open scoped MatrixGroups

/-! Short words in `g, h` are not congruent to `± 1` modulo a power of `7`.

Each row of `g ^ (± 1)` and `h ^ (± 1)` has absolute sum at most `2467` (the first row of `g`),
and the bound on the row sums is submultiplicative (`rowBound_mul`), so the matrix of a word of
reduced length `ℓ` has row sums at most `2467 ^ ℓ` (`rowBound_lift`). A nontrivial word is not
`± 1` in `SL(2, ℤ)` (`quotientPair_free`, and a free group has no torsion). So if it is
congruent to `± 1` modulo `7 ^ n`, an entry of the difference is a nonzero multiple of `7 ^ n`,
and `7 ^ n ≤ 2467 ^ ℓ + 1` (`quotientPair_girth`): the images of `⟨g, h⟩` modulo `7 ^ n` carry no
relation of length below `log (7 ^ n - 1) / log 2467`. -/

section Girth

/-- Each row of `A` has absolute sum at most `K`. -/
def RowBound (A : Matrix (Fin 2) (Fin 2) ℤ) (K : ℤ) : Prop :=
  |A 0 0| + |A 0 1| ≤ K ∧ |A 1 0| + |A 1 1| ≤ K

theorem rowBound_mul {A B : Matrix (Fin 2) (Fin 2) ℤ} {K L : ℤ} (hA : RowBound A K)
    (hB : RowBound B L) : RowBound (A * B) (K * L) := by
  obtain ⟨hA0, hA1⟩ := hA
  obtain ⟨hB0, hB1⟩ := hB
  have hL : 0 ≤ L := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _)) hB0
  have key : ∀ a b : ℤ, |a| + |b| ≤ K →
      |a * B 0 0 + b * B 1 0| + |a * B 0 1 + b * B 1 1| ≤ K * L := by
    intro a b hab
    have e1 : |a * B 0 0 + b * B 1 0| ≤ |a| * |B 0 0| + |b| * |B 1 0| := by
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    have e2 : |a * B 0 1 + b * B 1 1| ≤ |a| * |B 0 1| + |b| * |B 1 1| := by
      rw [← abs_mul, ← abs_mul]
      exact abs_add_le _ _
    have f1 := mul_le_mul_of_nonneg_left hB0 (abs_nonneg a)
    have f2 := mul_le_mul_of_nonneg_left hB1 (abs_nonneg b)
    have f3 := mul_le_mul_of_nonneg_right hab hL
    nlinarith
  simp only [RowBound, Matrix.mul_apply, Fin.sum_univ_two]
  exact ⟨key _ _ hA0, key _ _ hA1⟩

theorem rowBound_one : RowBound 1 1 := by
  norm_num [RowBound, Matrix.one_apply]

theorem coe_slOfMat (M : Mat) (hM : Mat.det M = 1) :
    (slOfMat M hM : Matrix (Fin 2) (Fin 2) ℤ) = !![M.q, M.b; M.a, M.s] :=
  rfl

/-- The row sums of `g`, computed on this one matrix. -/
theorem rowBound_elliptic : RowBound (ellipticSL : Matrix (Fin 2) (Fin 2) ℤ) 2467 := by
  rw [ellipticSL, coe_slOfMat, ellipticQuotient_eq]
  norm_num [RowBound]

/-- The row sums of `g⁻¹`, computed on this one matrix. -/
theorem rowBound_elliptic_inv :
    RowBound ((ellipticSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 2467 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, ellipticSL, coe_slOfMat, ellipticQuotient_eq,
    Matrix.adjugate_fin_two_of]
  norm_num [RowBound]

/-- The row sums of `h`, computed on this one matrix. -/
theorem rowBound_parabolic : RowBound (parabolicSL : Matrix (Fin 2) (Fin 2) ℤ) 2467 := by
  rw [parabolicSL, coe_slOfMat, parabolicQuotient_eq]
  norm_num [RowBound]

/-- The row sums of `h⁻¹`, computed on this one matrix. -/
theorem rowBound_parabolic_inv :
    RowBound ((parabolicSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 2467 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, parabolicSL, coe_slOfMat, parabolicQuotient_eq,
    Matrix.adjugate_fin_two_of]
  norm_num [RowBound]

/-- The row sums of the four letters `g ^ (± 1)`, `h ^ (± 1)` are at most `2467`. -/
theorem rowBound_letter (x : Fin 2 × Bool) :
    RowBound ((cond x.2 (![ellipticSL, parabolicSL] x.1) (![ellipticSL, parabolicSL] x.1)⁻¹ :
      SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 2467 := by
  obtain ⟨i, b⟩ := x
  fin_cases i <;> cases b
  · exact rowBound_elliptic_inv
  · exact rowBound_elliptic
  · exact rowBound_parabolic_inv
  · exact rowBound_parabolic

theorem rowBound_words (l : List (Fin 2 × Bool)) :
    RowBound (((l.map fun x => cond x.2 (![ellipticSL, parabolicSL] x.1)
      (![ellipticSL, parabolicSL] x.1)⁻¹).prod : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      (2467 ^ l.length) := by
  induction l with
  | nil => simpa using rowBound_one
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, List.length_cons,
      pow_succ']
    exact rowBound_mul (rowBound_letter x) ih

/-- The matrix of a word of reduced length `ℓ` in `g, h` has row sums at most `2467 ^ ℓ`. -/
theorem rowBound_lift (w : FreeGroup (Fin 2)) :
    RowBound ((FreeGroup.lift ![ellipticSL, parabolicSL] w : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) (2467 ^ w.toWord.length) := by
  have h := rowBound_words w.toWord
  rwa [← FreeGroup.lift_mk, FreeGroup.mk_toWord] at h

theorem abs_entry_le {A : Matrix (Fin 2) (Fin 2) ℤ} {K : ℤ} (h : RowBound A K) (i j : Fin 2) :
    |A i j| ≤ K := by
  obtain ⟨h0, h1⟩ := h
  have hrow : |A i 0| + |A i 1| ≤ K := by
    fin_cases i
    · exact h0
    · exact h1
  fin_cases j
  · exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) hrow
  · exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) hrow

/-- A nontrivial word in `g, h` congruent to `± 1` modulo `7 ^ n` has reduced length `ℓ` with
`7 ^ n ≤ 2467 ^ ℓ + 1`. -/
theorem quotientPair_girth (w : FreeGroup (Fin 2)) (hw : w ≠ 1) (n : ℕ) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1)
    (hcong : ∀ i j, (7 : ℤ) ^ n ∣ ((FreeGroup.lift ![ellipticSL, parabolicSL] w : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) i j - ε * (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) :
    (7 : ℤ) ^ n ≤ 2467 ^ w.toWord.length + 1 := by
  by_contra hlt
  push Not at hlt
  have hB := rowBound_lift w
  have hε1 : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hzero : ∀ i j, ((FreeGroup.lift ![ellipticSL, parabolicSL] w : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) i j - ε * (1 : Matrix (Fin 2) (Fin 2) ℤ) i j = 0 := by
    intro i j
    obtain ⟨k, hk⟩ := hcong i j
    have hd : |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> norm_num
    have hbd := abs_entry_le hB i j
    have hεd : |ε * (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1 := by
      rw [abs_mul, hε1, one_mul]
      exact hd
    have hsub := (abs_sub _ _).trans (add_le_add hbd hεd)
    rw [hk, abs_mul] at hsub
    have h7 : (0 : ℤ) < 7 ^ n := by positivity
    rw [abs_of_pos h7] at hsub
    rcases eq_or_ne k 0 with hk0 | hk0
    · rw [hk, hk0, mul_zero]
    · have : 1 ≤ |k| := Int.one_le_abs hk0
      nlinarith
  rcases hε with rfl | rfl
  · have h1 : FreeGroup.lift ![ellipticSL, parabolicSL] w = 1 := by
      apply Subtype.ext
      ext i j
      have := hzero i j
      rw [Matrix.SpecialLinearGroup.coe_one]
      linarith
    exact hw (quotientPair_free (h1.trans (map_one _).symm))
  · have h1 : FreeGroup.lift ![ellipticSL, parabolicSL] (w ^ 2) = 1 := by
      have hm : ((FreeGroup.lift ![ellipticSL, parabolicSL] w : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
        ext i j
        have := hzero i j
        rw [Matrix.neg_apply]
        linarith
      apply Subtype.ext
      rw [map_pow, Matrix.SpecialLinearGroup.coe_pow, hm, Matrix.SpecialLinearGroup.coe_one]
      exact neg_one_sq
    have h2 : w ^ 2 = 1 ^ 2 := by
      rw [one_pow]
      exact quotientPair_free (h1.trans (map_one _).symm)
    exact hw (pow_left_injective two_ne_zero h2)

end Girth

end ZarembaSeven
