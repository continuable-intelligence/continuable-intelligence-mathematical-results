import SwitchedLyapunovPieces.Statement

set_option autoImplicit false

/-!
# Quadratic forms

Elementary facts on positive semidefinite quadratic forms, all read off a factorization `P = Bᵀ B`.
-/

namespace SwitchedLyapunovPieces

open Matrix

variable {n : ℕ}

/-- The form of a Gram matrix is a sum of squares. -/
theorem quad_gram (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    quad (Bᵀ * B) x = ∑ r, (B *ᵥ x) r ^ 2 := by
  rw [quad, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dotProduct]
  exact Finset.sum_congr rfl fun r _ => (pow_two _).symm

open scoped MatrixOrder Matrix.Norms.L2Operator in
theorem exists_gram {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, P = Bᵀ * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hP.nonneg
  exact ⟨B, by rw [hB, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]⟩

theorem quad_nonneg {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (x : Fin n → ℝ) :
    0 ≤ quad P x := by
  obtain ⟨B, rfl⟩ := exists_gram hP
  rw [quad_gram]
  exact Finset.sum_nonneg fun r _ => sq_nonneg _

theorem quad_pos {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < quad P x := by
  have := hP.dotProduct_mulVec_pos hx
  rwa [star_trivial] at this

theorem quad_smul (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (x : Fin n → ℝ) :
    quad P (c • x) = c ^ 2 * quad P x := by
  rw [quad, quad, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem quad_neg (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : quad P (-x) = quad P x := by
  rw [quad, quad, mulVec_neg, neg_dotProduct_neg]

/-- The parallelogram law. -/
theorem quad_add_add_quad_sub (P : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    quad P (x + y) + quad P (x - y) = 2 * (quad P x + quad P y) := by
  simp only [quad, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add,
    dotProduct_sub]
  ring

/-- Cauchy's inequality with a parameter. -/
theorem quad_add_le {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) {θ : ℝ} (hθ : 0 < θ)
    (x y : Fin n → ℝ) : quad P (x + y) ≤ (1 + θ) * quad P x + (1 + 1 / θ) * quad P y := by
  obtain ⟨B, rfl⟩ := exists_gram hP
  simp only [quad_gram, mulVec_add, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun r _ => ?_
  set u := (B *ᵥ x) r
  set v := (B *ᵥ y) r
  have h : (1 + θ) * u ^ 2 + (1 + 1 / θ) * v ^ 2 - (u + v) ^ 2 = (θ * u - v) ^ 2 / θ := by
    field_simp
    ring
  have := div_nonneg (sq_nonneg (θ * u - v)) hθ.le
  linarith

/-- The form of a sum is at most the number of terms times the sum of the forms. -/
theorem quad_sum_le {ι : Type*} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (s : Finset ι) (x : ι → Fin n → ℝ) :
    quad P (∑ i ∈ s, x i) ≤ s.card * ∑ i ∈ s, quad P (x i) := by
  obtain ⟨B, rfl⟩ := exists_gram hP
  simp only [quad_gram]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  have h : (B *ᵥ ∑ i ∈ s, x i) r = ∑ i ∈ s, (B *ᵥ x i) r := by
    rw [mulVec_sum, Finset.sum_apply]
  rw [h]
  exact sq_sum_le_card_mul_sum_sq

/-- A positive semidefinite form is convex. -/
theorem quad_convex {ι : Type*} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (x : ι → Fin n → ℝ) :
    quad P (∑ i ∈ s, p i • x i) ≤ ∑ i ∈ s, p i * quad P (x i) := by
  obtain ⟨B, rfl⟩ := exists_gram hP
  simp only [quad_gram, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun r _ => ?_
  have h : (B *ᵥ ∑ i ∈ s, p i • x i) r = ∑ i ∈ s, p i • (B *ᵥ x i) r := by
    rw [mulVec_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, Pi.smul_apply]
  rw [h]
  have := (even_two.convexOn_pow (𝕜 := ℝ)).map_sum_le hp hp1 fun i _ => Set.mem_univ ((B *ᵥ x i) r)
  simpa using this

/-- Signs can be chosen so that the form of a signed sum is at least the sum of the forms. -/
theorem exists_signs {ι : Type*} (P : Matrix (Fin n) (Fin n) ℝ) (s : Finset ι)
    (x : ι → Fin n → ℝ) :
    ∃ v : ι → ℝ, (∀ i, v i = 1 ∨ v i = -1) ∧
      ∑ i ∈ s, quad P (x i) ≤ quad P (∑ i ∈ s, v i • x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp [quad]⟩
  | insert j s hj ih =>
    obtain ⟨v, hv, hle⟩ := ih
    have hsum : ∀ c : ℝ, ∑ i ∈ insert j s, Function.update v j c i • x i =
        ∑ i ∈ s, v i • x i + c • x j := fun c => by
      rw [Finset.sum_insert hj, Function.update_self, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne fun h => hj (by rw [← h]; exact hi)]
    have hsign : ∀ c : ℝ, (c = 1 ∨ c = -1) → ∀ i, Function.update v j c i = 1 ∨
        Function.update v j c i = -1 := fun c hc i => by
      by_cases h : i = j
      · rw [h, Function.update_self]
        exact hc
      · rw [Function.update_of_ne h]
        exact hv i
    have hpar := quad_add_add_quad_sub P (∑ i ∈ s, v i • x i) (x j)
    rw [Finset.sum_insert hj]
    by_cases h : quad P (∑ i ∈ s, v i • x i) + quad P (x j) ≤
        quad P (∑ i ∈ s, v i • x i + x j)
    · refine ⟨Function.update v j 1, hsign 1 (Or.inl rfl), ?_⟩
      rw [hsum, one_smul]
      linarith
    · refine ⟨Function.update v j (-1), hsign (-1) (Or.inr rfl), ?_⟩
      rw [hsum, neg_one_smul, ← sub_eq_add_neg]
      linarith

/-- The maximum of finitely many forms dominates each of them. -/
theorem quad_le_maxQuad {m : ℕ} (Q : Fin m → Matrix (Fin n) (Fin n) ℝ) (i : Fin m)
    (x : Fin n → ℝ) : quad (Q i) x ≤ maxQuad Q x :=
  le_ciSup (f := fun i => quad (Q i) x) (Set.finite_range _).bddAbove i

theorem maxQuad_le {m : ℕ} (hm : 1 ≤ m) {Q : Fin m → Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    {c : ℝ} (h : ∀ i, quad (Q i) x ≤ c) : maxQuad Q x ≤ c :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  ciSup_le h

end SwitchedLyapunovPieces
