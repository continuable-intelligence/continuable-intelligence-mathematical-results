import QubitMub.Main

/-!
# Corrections of the cells in every dimension

At `η = (1/2) (1 + √2 / (d + √2))` joint measurability of a pair of bases of `ℂ^d` is the
existence of a Hermitian family `N` with zero marginals which makes every cell
`A_i + B_j + √2 (A_i B_j + B_j A_i) + N_ij` positive semidefinite (`hasCorrection_iff`). The
condition does not mention `d`. Bases of `ℂ^1`, `ℂ^2` and `ℂ^3` have such a family.
-/

set_option autoImplicit false

open Matrix Complex ComplexConjugate QubitMub
open scoped ComplexOrder InnerProductSpace

namespace QubitMubBlocks

variable {d : ℕ}

/-- A Hermitian family with zero marginals which makes every cell positive. -/
def HasCorrection (a b : Bases d) : Prop :=
  ∃ N : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ, (∀ i j, (N i j).IsHermitian) ∧
    (∀ i, ∑ j, N i j = 0) ∧ (∀ j, ∑ i, N i j = 0) ∧
    ∀ i j x, 0 ≤ normSq (coord a x i) + normSq (coord b x j) +
      2 * √2 * (conj (coord a x i) * overlap a b i j * coord b x j).re +
      (star x ⬝ᵥ (N i j *ᵥ x)).re

/-- The converse of `jointlyMeasurable_of_correction`: `N_ij = (2d + 2√2) G_ij - cell_ij`. -/
theorem hasCorrection_of_jointlyMeasurable (hd : 0 < d) (a b : Bases d)
    (h : JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b))) : HasCorrection a b := by
  obtain ⟨G, hG, hA, hB⟩ := h
  set s : ℝ := 2 * d + 2 * √2 with hs
  have hs0 : 0 < s := by positivity
  have hG' : ∀ i j, (((s : ℝ) : ℂ) • G i j).PosSemidef := fun i j =>
    (hG i j).smul (by exact_mod_cast hs0.le)
  have hdep : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      ((s : ℝ) : ℂ) • ((qMUBValue d : ℂ) • M + (((1 - qMUBValue d) / d : ℝ) : ℂ) • 1) =
        ((d + 2 * √2 : ℝ) : ℂ) • M + 1 := by
    intro M
    have e1 : s * qMUBValue d = d + 2 * √2 := by
      rw [← scale_mul hd, hs]
      field_simp
    have e2 : s * ((1 - qMUBValue d) / d) = 1 := by
      rw [← scale_one hd, hs]
      field_simp
    rw [smul_add, smul_smul, smul_smul, ← ofReal_mul, ← ofReal_mul, e2, e1, ofReal_one, one_smul]
  refine ⟨fun i j => ((s : ℝ) : ℂ) • G i j - cell a b i j, fun i j => ?_, fun i => ?_,
    fun j => ?_, fun i j x => ?_⟩
  · exact (hG' i j).isHermitian.sub (isHermitian_cell a b i j)
  · rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hA, sum_cell_right, depolarise_measurement,
      hdep, sub_self]
  · rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hB, sum_cell_left, depolarise_measurement,
      hdep, sub_self]
  · have h1 := (Complex.nonneg_iff.1 ((hG' i j).dotProduct_mulVec_nonneg x)).1
    rw [← form_cell, ← add_re, ← dotProduct_add, ← add_mulVec, add_sub_cancel]
    simpa using h1

/-- `jointlyMeasurable_of_correction` in the language of `HasCorrection`. -/
theorem jointlyMeasurable_of_hasCorrection (hd : 0 < d) {a b : Bases d}
    (h : HasCorrection a b) :
    JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) := by
  obtain ⟨N, hN, hr, hc, hpos⟩ := h
  exact jointlyMeasurable_of_correction hd a b N hN hr hc hpos

theorem hasCorrection_iff (hd : 0 < d) (a b : Bases d) :
    HasCorrection a b ↔ JointlyMeasurable (depolarise (qMUBValue d) (measurement a))
      (depolarise (qMUBValue d) (measurement b)) :=
  ⟨jointlyMeasurable_of_hasCorrection hd, hasCorrection_of_jointlyMeasurable hd a b⟩

/-- `ℂ^0`: nothing to correct. -/
theorem hasCorrection_zero (a b : Bases 0) : HasCorrection a b :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0⟩

/-- `ℂ^1`: the two bases agree up to a phase and the cell is positive. -/
theorem hasCorrection_one (a b : Bases 1) : HasCorrection a b := by
  refine ⟨fun _ _ => 0, fun _ _ => isHermitian_zero, by simp, by simp, fun i j x => ?_⟩
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  have hc := coord_change a b x 0
  have hu := sum_normSq_overlap a b 0
  rw [Fin.sum_univ_one] at hc hu
  rw [hc, zero_mulVec, dotProduct_zero, zero_re, add_zero]
  set u := overlap a b 0 0
  set α := coord a x 0
  have e : conj α * u * (conj u * α) = ((normSq u * normSq α : ℝ) : ℂ) := by
    rw [ofReal_mul, ← mul_conj, ← mul_conj]
    ring
  rw [e, ofReal_re, normSq_mul, normSq_conj, hu]
  have : 0 ≤ normSq α := normSq_nonneg α
  positivity

/-- A cell of a plane: `|α|² + |β|² + 2√2 Re(conj α u β) + t (|α|² + |γ|²)` with
`β = conj u α + conj v γ`, `|u|² + |v|² = 1`, is nonnegative when `t` is at least minus each of
the two eigenvalues `(1 ∓ y) (1 ∓ √2 y)`, `y = |u|`, of the cell in the plane. -/
theorem plane_cell {u v α γ : ℂ} {y t : ℝ} (hy : normSq u = y ^ 2)
    (huv : normSq u + normSq v = 1)
    (h1 : 0 ≤ (1 - y) * (1 - √2 * y) + t) (h2 : 0 ≤ (1 + y) * (1 + √2 * y) + t) :
    0 ≤ normSq α + normSq (conj u * α + conj v * γ) +
      2 * √2 * (conj α * u * (conj u * α + conj v * γ)).re + t * (normSq α + normSq γ) := by
  have hr : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  set D₁ := 1 + (1 + 2 * √2) * normSq u + t
  set D₂ := normSq v + t
  set κ : ℂ := ((1 + √2 : ℝ) : ℂ) * (u * conj v)
  have hv : normSq v = 1 - y ^ 2 := by linarith
  have hκ : normSq κ = (1 + √2) ^ 2 * (y ^ 2 * (1 - y ^ 2)) := by
    rw [normSq_mul, normSq_ofReal, normSq_mul, normSq_conj, hy, hv]
    ring
  have hdet : D₁ * D₂ - normSq κ = ((1 + y) * (1 + √2 * y) + t) * ((1 - y) * (1 - √2 * y) + t) := by
    rw [hκ]
    simp only [D₁, D₂, hy, hv]
    ring
  have hsum : 0 ≤ D₁ + D₂ := by
    simp only [D₁, D₂, hy, hv]
    nlinarith
  have hprod : normSq κ ≤ D₁ * D₂ := by nlinarith [mul_nonneg h1 h2]
  have hk0 : 0 ≤ normSq κ := normSq_nonneg κ
  have hD₁ : 0 ≤ D₁ := by nlinarith
  have hD₂ : 0 ≤ D₂ := by nlinarith
  have h := form_nonneg hD₁ hD₂ hprod α γ
  refine h.trans_eq ?_
  simp only [D₁, D₂, κ, normSq_apply, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im,
    add_re, add_im]
  ring

/-- `ℂ^2`: the correction `τ (-1)^(p+q) 1` with `τ = (1 - y) (√2 y - 1)`, `y = |⟨a_0, b_0⟩|`. -/
theorem hasCorrection_two (a b : Bases 2) : HasCorrection a b := by
  set y := ‖overlap a b 0 0‖ with hydef
  set τ : ℝ := (1 - y) * (√2 * y - 1) with hτ
  have hr : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hy0 : 0 ≤ y := norm_nonneg _
  have r0 := sum_normSq_overlap a b 0
  have r1 := sum_normSq_overlap a b 1
  have c0 := sum_normSq_overlap' a b 0
  have c1 := sum_normSq_overlap' a b 1
  rw [Fin.sum_univ_two] at r0 r1 c0 c1
  have h00 : normSq (overlap a b 0 0) = y ^ 2 := by rw [hydef, normSq_eq_norm_sq]
  have h11 : normSq (overlap a b 1 1) = y ^ 2 := by linarith
  set z := √(1 - y ^ 2) with hzdef
  have hy1 : y ^ 2 ≤ 1 := by nlinarith [normSq_nonneg (overlap a b 0 1)]
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by linarith)
  have h01 : normSq (overlap a b 0 1) = z ^ 2 := by linarith
  have h10 : normSq (overlap a b 1 0) = z ^ 2 := by linarith
  have hyz : y + z ≤ √2 := by
    rw [Real.le_sqrt (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (y - z)]
  have hy1' : y ≤ 1 := by nlinarith
  -- the four inequalities of the plane
  have big1 : 0 ≤ (1 - y) * (1 - √2 * y) + τ := le_of_eq (by rw [hτ]; ring)
  have big2 : 0 ≤ (1 + y) * (1 + √2 * y) + τ := by rw [hτ]; nlinarith
  have small1 : 0 ≤ (1 - z) * (1 - √2 * z) + -τ := by
    have e : (1 - z) * (1 - √2 * z) + -τ = 2 + √2 * (y ^ 2 + z ^ 2) - (1 + √2) * (y + z) := by
      rw [hτ]; ring
    rw [e, hz2]
    nlinarith [mul_le_mul_of_nonneg_left hyz (by positivity : (0 : ℝ) ≤ 1 + √2)]
  have small2 : 0 ≤ (1 + z) * (1 + √2 * z) + -τ := by
    rw [hτ]
    nlinarith [mul_nonneg hy0 hr0, mul_nonneg hz0 hr0, mul_nonneg (mul_nonneg hz0 hz0) hr0]
  refine ⟨fun p q => (((if p = q then τ else -τ : ℝ)) : ℂ) • 1, fun p q => ?_, fun p => ?_,
    fun q => ?_, fun p q x => ?_⟩
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_def, conj_ofReal]
  · fin_cases p <;> simp [Fin.sum_univ_two]
  · fin_cases q <;> simp [Fin.sum_univ_two]
  · dsimp only
    have hN : (star x ⬝ᵥ (((((if p = q then τ else -τ : ℝ)) : ℂ) • 1) *ᵥ x)).re =
        (if p = q then τ else -τ) * (normSq (coord a x 0) + normSq (coord a x 1)) := by
      rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, re_ofReal_mul,
        ← sum_normSq_coord a x, Fin.sum_univ_two]
    rw [hN, coord_change a b x q, Fin.sum_univ_two]
    have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    have hq : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · rw [if_pos rfl]
      exact plane_cell (u := overlap a b 0 0) (v := overlap a b 1 0) h00
        (by rw [h00, h10, hz2]; ring) big1 big2
    · rw [if_neg (by decide)]
      exact plane_cell (u := overlap a b 0 1) (v := overlap a b 1 1) h01
        (by rw [h01, h11, hz2]; ring) small1 small2
    · rw [if_neg (by decide)]
      have k := plane_cell (u := overlap a b 1 0) (v := overlap a b 0 0) (α := coord a x 1)
        (γ := coord a x 0) h10 (by rw [h10, h00, hz2]; ring) small1 small2
      rw [add_comm (conj (overlap a b 0 0) * coord a x 0), add_comm (normSq (coord a x 0))]
      exact k
    · rw [if_pos rfl]
      have k := plane_cell (u := overlap a b 1 1) (v := overlap a b 0 1) (α := coord a x 1)
        (γ := coord a x 0) h11 (by rw [h11, h01, hz2]; ring) big1 big2
      rw [add_comm (conj (overlap a b 0 1) * coord a x 0), add_comm (normSq (coord a x 0))]
      exact k

/-- `ℂ^3`: the theorem of the case `d = 3`. -/
theorem hasCorrection_three (a b : Bases 3) : HasCorrection a b :=
  hasCorrection_of_jointlyMeasurable (by norm_num) a b (jointlyMeasurable_three a b)

/-- Every dimension at most three. -/
theorem hasCorrection_of_le_three {m : ℕ} (hm : m ≤ 3) (a b : Bases m) : HasCorrection a b := by
  interval_cases m
  · exact hasCorrection_zero a b
  · exact hasCorrection_one a b
  · exact hasCorrection_two a b
  · exact hasCorrection_three a b

end QubitMubBlocks
