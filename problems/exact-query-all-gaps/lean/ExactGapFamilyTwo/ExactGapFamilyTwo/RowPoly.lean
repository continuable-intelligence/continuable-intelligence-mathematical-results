import ExactGapFamilyTwo.Contr

/-!
# The closed row is polynomial

For `m = 2k + 2` the closed row of `Contr.lean` is polynomial: `(1 + s²)` divides `s M(s) + W(s)`
(`W(i) = -L(i)`). With `Π(s) = (s² + 1) Q(s) + (-1)^k P`, where `Q_0 = 0` and
`Q_{k+1} = Q_k (s² - 4 (k + 1)²) + (-1)^k P_k`, one has

* `ρ₂ = κ D`, `D = (s² + m s) Q + (-1)^k P · 2 m² / (1 + m²)`, monic of degree `2k = m - 2`;
* `ρ₁ = κ ((s + m) Q + (-1)^k P ((1 - m²) / (1 + m²) · s + m))`, of degree at most `m - 2`.

Main result: `poly`; `poly_witness` is the satisfiability witness of its side condition.
-/

set_option autoImplicit false

namespace ExactGapFamilyTwo

namespace Contr

open Polynomial Finset

/-- `Q_k`: `Π_k = (X² + 1) Q_k + (-1)^k P_k`. -/
noncomputable def qP : ℕ → ℝ[X]
  | 0 => 0
  | k + 1 => qP k * (X ^ 2 - C (4 * ((k : ℝ) + 1) ^ 2)) + C ((-1) ^ k * pC k)

/-- `D = (X² + m X) Q + (-1)^k P · 2 m² / (1 + m²)`. -/
noncomputable def dP (k : ℕ) : ℝ[X] :=
  (X ^ 2 + C (mm k) * X) * qP k + C ((-1) ^ k * pC k * (2 * mm k ^ 2 / (1 + mm k ^ 2)))

/-- The polynomial `ρ₂ = κ D`. -/
noncomputable def rho2P (k : ℕ) : ℝ[X] := C (kap k) * dP k

/-- The polynomial `ρ₁ = κ ((X + m) Q + (-1)^k P ((1 - m²) / (1 + m²) X + m))`. -/
noncomputable def rho1P (k : ℕ) : ℝ[X] :=
  C (kap k) * ((X + C (mm k)) * qP k +
    C ((-1) ^ k * pC k * ((1 - mm k ^ 2) / (1 + mm k ^ 2))) * X + C ((-1) ^ k * pC k * mm k))

theorem piC_split_one (k : ℕ) (s : ℝ) :
    piC k s = (s ^ 2 + 1) * (qP k).eval s + (-1) ^ k * pC k := by
  induction k with
  | zero => simp [piC, pC, qP]
  | succ k ih =>
    rw [piC_succ, pC_succ, ih, qP]
    simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C]
    ring

theorem rho2_eval (k : ℕ) (s : ℝ) : rho2 k s = (rho2P k).eval s := by
  have hs : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
  have hm : (1 : ℝ) + mm k ^ 2 ≠ 0 := by positivity
  have hpi := piC_split_one k s
  simp only [rho2, rho2P, dP, mC, wC, eval_mul, eval_add, eval_pow, eval_X, eval_C]
  rw [hpi]
  field_simp
  ring

theorem rho1_eval (k : ℕ) (s : ℝ) : rho1 k s = (rho1P k).eval s := by
  have hm : (1 : ℝ) + mm k ^ 2 ≠ 0 := by positivity
  have hpi := piC_split_one k s
  rw [rho1, rho2_eval]
  simp only [rho2P, rho1P, dP, mC, eval_mul, eval_add, eval_pow, eval_X, eval_C]
  rw [hpi]
  field_simp
  ring

theorem natDegree_quad (c : ℝ) : (X ^ 2 - C c : ℝ[X]).natDegree = 2 :=
  natDegree_X_pow_sub_C

theorem qP_monic (k : ℕ) (hk : 1 ≤ k) : (qP k).Monic ∧ (qP k).natDegree = 2 * k - 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0
      have e : qP 1 = 1 := by simp [qP, pC]
      rw [e]
      exact ⟨monic_one, by simp⟩
    obtain ⟨hmo, hdeg⟩ := ih hpos
    have hq : (X ^ 2 - C (4 * ((k : ℝ) + 1) ^ 2) : ℝ[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
    have hmul : (qP k * (X ^ 2 - C (4 * ((k : ℝ) + 1) ^ 2))).Monic := hmo.mul hq
    have hdm : (qP k * (X ^ 2 - C (4 * ((k : ℝ) + 1) ^ 2))).natDegree = 2 * (k + 1) - 2 := by
      rw [hmo.natDegree_mul hq, hdeg, natDegree_quad]
      omega
    have hlt : (C ((-1) ^ k * pC k) : ℝ[X]).degree <
        (qP k * (X ^ 2 - C (4 * ((k : ℝ) + 1) ^ 2))).degree := by
      rw [degree_eq_natDegree hmul.ne_zero, hdm]
      exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (show 0 < 2 * (k + 1) - 2 by omega))
    refine ⟨?_, ?_⟩
    · rw [qP]
      exact hmul.add_of_left hlt
    · rw [qP, natDegree_add_eq_left_of_degree_lt hlt, hdm]

theorem dP_monic (k : ℕ) (hk : 1 ≤ k) : (dP k).Monic ∧ (dP k).natDegree = 2 * k := by
  obtain ⟨hmo, hdeg⟩ := qP_monic k hk
  have h2 : (X ^ 2 + C (mm k) * X : ℝ[X]).Monic := by
    have : (X ^ 2 + C (mm k) * X : ℝ[X]) = X * (X + C (mm k)) := by ring
    rw [this]
    exact monic_X.mul (monic_X_add_C _)
  have h2d : (X ^ 2 + C (mm k) * X : ℝ[X]).natDegree = 2 := by
    have : (X ^ 2 + C (mm k) * X : ℝ[X]) = X * (X + C (mm k)) := by ring
    rw [this, monic_X.natDegree_mul (monic_X_add_C _), natDegree_X, natDegree_X_add_C]
  have hmul : ((X ^ 2 + C (mm k) * X) * qP k).Monic := h2.mul hmo
  have hdm : ((X ^ 2 + C (mm k) * X) * qP k).natDegree = 2 * k := by
    rw [h2.natDegree_mul hmo, h2d, hdeg]
    omega
  have hlt : (C ((-1) ^ k * pC k * (2 * mm k ^ 2 / (1 + mm k ^ 2))) : ℝ[X]).degree <
      ((X ^ 2 + C (mm k) * X) * qP k).degree := by
    rw [degree_eq_natDegree hmul.ne_zero, hdm]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast (show 0 < 2 * k by omega))
  refine ⟨?_, ?_⟩
  · rw [dP]
    exact hmul.add_of_left hlt
  · rw [dP, natDegree_add_eq_left_of_degree_lt hlt, hdm]

theorem kap_ne_zero (k : ℕ) : kap k ≠ 0 := by
  have h0 := mC_top_pos k
  have hm := mm_pos k
  rw [kap]
  positivity

theorem natDegree_qP_le (k : ℕ) : (qP k).natDegree ≤ 2 * k := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    simp [qP]
  · rw [(qP_monic k hpos).2]
    omega

/-- **Polynomial row.** For `m = 2k + 2`, `k ≥ 1`: `ρ₂` is a polynomial of degree exactly `m - 2 = 2k`
and `ρ₁` a polynomial of degree at most `m - 2`. -/
theorem poly (k : ℕ) (hk : 1 ≤ k) :
    (∀ s, rho2 k s = (rho2P k).eval s) ∧ (rho2P k).natDegree = 2 * k ∧
      (∀ s, rho1 k s = (rho1P k).eval s) ∧ (rho1P k).natDegree ≤ 2 * k := by
  refine ⟨rho2_eval k, ?_, rho1_eval k, ?_⟩
  · rw [rho2P, natDegree_C_mul (kap_ne_zero k), (dP_monic k hk).2]
  · rw [rho1P]
    refine (natDegree_C_mul_le _ _).trans ?_
    have h1 : ((X + C (mm k)) * qP k).natDegree ≤ 2 * k := by
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_add_C, (qP_monic k hk).2]
      omega
    have h2 : (C ((-1) ^ k * pC k * ((1 - mm k ^ 2) / (1 + mm k ^ 2))) * X : ℝ[X]).natDegree ≤
        2 * k := (natDegree_C_mul_le _ _).trans (natDegree_X_le.trans (by omega))
    have h3 : (C ((-1) ^ k * pC k * mm k) : ℝ[X]).natDegree ≤ 2 * k := by
      rw [natDegree_C]
      omega
    exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le h1 h2) h3

/-- Satisfiability witness of the side condition of `poly` (a regression guard on one fixed
instance, not evidence): `k = 2`, `m = 6`. -/
theorem poly_witness : (rho2P 2).natDegree = 2 * 2 := (poly 2 (by norm_num)).2.1

end Contr

end ExactGapFamilyTwo
