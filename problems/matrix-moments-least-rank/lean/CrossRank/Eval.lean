import CrossRank.Axes

/-! # Evaluation of vector polynomials at points of the cross -/

set_option autoImplicit false

namespace CrossRank

open Matrix
open scoped ComplexOrder

variable {q k : ℕ}

/-- Evaluation of vector polynomials at a point `(t, r)` of the cross. -/
noncomputable def evalMat (k q : ℕ) (t r : ℝ) : Matrix (Fin q) (Mon k × Fin q) ℂ :=
  Matrix.of fun p s => if s.2 = p then (match s.1 with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl i) => (t : ℂ) ^ (i.1 + 1)
    | Sum.inr (Sum.inr i) => (r : ℂ) ^ (i.1 + 1)) else 0

/-- The scalar value of a monomial. -/
noncomputable def mval (t r : ℝ) : Mon k → ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl i) => (t : ℂ) ^ (i.1 + 1)
  | Sum.inr (Sum.inr i) => (r : ℂ) ^ (i.1 + 1)

theorem evalMat_apply (t r : ℝ) (p : Fin q) (s : Mon k × Fin q) :
    evalMat k q t r p s = if s.2 = p then mval t r s.1 else 0 := by
  obtain ⟨s, p'⟩ := s
  rcases s with _ | _ | _ <;> rfl

theorem evalMat_sandwich (t r : ℝ) (A : Matrix (Fin q) (Fin q) ℂ) (s s' : Mon k × Fin q) :
    ((evalMat k q t r)ᴴ * A * evalMat k q t r) s s' =
      mval t r s.1 * mval t r s'.1 * A s.2 s'.2 := by
  have hreal : (starRingEnd ℂ) (mval t r s.1) = mval t r s.1 := by
    obtain ⟨s, p⟩ := s
    rcases s with _ | _ | _ <;> simp [mval]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, evalMat_apply]
  rw [Finset.sum_eq_single s'.2]
  · rw [Finset.sum_eq_single s.2]
    · simp only [if_true, RCLike.star_def, hreal]
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem moment_decomposition {S₀ : Matrix (Fin q) (Fin q) ℂ} {a b : ℕ → Matrix (Fin q) (Fin q) ℂ}
    {n m : ℕ} {t : Fin n → ℝ} {A : Fin n → Matrix (Fin q) (Fin q) ℂ} {r : Fin m → ℝ}
    {B : Fin m → Matrix (Fin q) (Fin q) ℂ} (h0 : ∑ l, A l + ∑ l, B l = S₀)
    (hm : ∀ j, 1 ≤ j → j ≤ 2 * k →
      ∑ l, ((t l : ℂ) ^ j) • A l = a j ∧ ∑ l, ((r l : ℂ) ^ j) • B l = b j) :
    momentMatrix k S₀ a b =
      ∑ l, (evalMat k q (t l) 0)ᴴ * A l * evalMat k q (t l) 0 +
        ∑ l, (evalMat k q 0 (r l))ᴴ * B l * evalMat k q 0 (r l) := by
  ext s s'
  have ha : ∀ j, 1 ≤ j → j ≤ 2 * k → ∀ p p', a j p p' = ∑ l, (t l : ℂ) ^ j * A l p p' := by
    intro j h1 h2 p p'
    rw [← (hm j h1 h2).1, Matrix.sum_apply]
    rfl
  have hb : ∀ j, 1 ≤ j → j ≤ 2 * k → ∀ p p', b j p p' = ∑ l, (r l : ℂ) ^ j * B l p p' := by
    intro j h1 h2 p p'
    rw [← (hm j h1 h2).2, Matrix.sum_apply]
    rfl
  rw [Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
  simp only [evalMat_sandwich]
  obtain ⟨s, p⟩ := s
  obtain ⟨s', p'⟩ := s'
  rcases s with _ | i | i <;> rcases s' with _ | j | j
  · change S₀ p p' = _
    rw [← h0, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
    simp [mval]
  · change a (j.1 + 1) p p' = _
    rw [ha _ (by omega) (by omega)]
    simp [mval]
  · change b (j.1 + 1) p p' = _
    rw [hb _ (by omega) (by omega)]
    simp [mval]
  · change a (i.1 + 1) p p' = _
    rw [ha _ (by omega) (by omega)]
    simp [mval]
  · change a (i.1 + 1 + (j.1 + 1)) p p' = _
    rw [ha _ (by omega) (by omega)]
    simp [mval, pow_add]
  · change (0 : ℂ) = _
    simp [mval]
  · change b (i.1 + 1) p p' = _
    rw [hb _ (by omega) (by omega)]
    simp [mval]
  · change (0 : ℂ) = _
    simp [mval]
  · change b (i.1 + 1 + (j.1 + 1)) p p' = _
    rw [hb _ (by omega) (by omega)]
    simp [mval, pow_add]

/-- A sum of positive semidefinite matrices annihilates a vector only if every summand does. -/
theorem sum_mulVec_eq_zero {ι n : Type*} [Fintype n] (s : Finset ι) (M : ι → Matrix n n ℂ)
    (hM : ∀ l ∈ s, (M l).PosSemidef) (f : n → ℂ) (hf : star f ⬝ᵥ ((∑ l ∈ s, M l) *ᵥ f) = 0) :
    ∀ l ∈ s, M l *ᵥ f = 0 := by
  classical
  rw [Matrix.sum_mulVec, dotProduct_sum] at hf
  have hnn : ∀ l ∈ s, 0 ≤ star f ⬝ᵥ (M l *ᵥ f) := fun l hl => (hM l hl).dotProduct_mulVec_nonneg f
  intro l hl
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hf l hl
  exact ((hM l hl).dotProduct_mulVec_zero_iff f).1 h0

theorem sum_mon {M : Type*} [AddCommMonoid M] (g : Mon k × Fin q → M) :
    ∑ s, g s = ∑ p, g (Sum.inl (), p) + (∑ i : Fin k, ∑ p, g (Sum.inr (Sum.inl i), p) +
      ∑ i : Fin k, ∑ p, g (Sum.inr (Sum.inr i), p)) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

theorem eval_mulVec (t r : ℝ) (f : Mon k × Fin q → ℂ) (p : Fin q) :
    (evalMat k q t r *ᵥ f) p = f (Sum.inl (), p) +
      (∑ i : Fin k, (t : ℂ) ^ (i.1 + 1) * f (Sum.inr (Sum.inl i), p) +
        ∑ i : Fin k, (r : ℂ) ^ (i.1 + 1) * f (Sum.inr (Sum.inr i), p)) := by
  rw [Matrix.mulVec, dotProduct, sum_mon]
  simp [evalMat_apply, mval]

theorem eval_mulX (hk : 0 < k) (t : ℝ) (f : Mon k × Fin q → ℂ)
    (hf : ∀ (i : Fin k) (p : Fin q), i.1 + 1 = k → f (Sum.inr (Sum.inl i), p) = 0) :
    evalMat k q t 0 *ᵥ mulX f = (t : ℂ) • (evalMat k q t 0 *ᵥ f) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  funext p
  rw [Pi.smul_apply, eval_mulVec, eval_mulVec, Fin.sum_univ_succ, Fin.sum_univ_castSucc (n := k')
    (f := fun i => (t : ℂ) ^ (i.1 + 1) * f (Sum.inr (Sum.inl i), p))]
  have h1 : f (Sum.inr (Sum.inl (Fin.last k')), p) = 0 := hf _ _ (by simp)
  have h2 : ∀ i : Fin k', mulX f (Sum.inr (Sum.inl i.succ), p) =
      f (Sum.inr (Sum.inl i.castSucc), p) := by
    intro i
    rw [mulX, dif_pos (show 0 < i.succ.1 by simp)]
    rfl
  have h3 : mulX f (Sum.inr (Sum.inl (0 : Fin (k' + 1))), p) = f (Sum.inl (), p) := by
    rw [mulX, dif_neg (by simp)]
  have h4 : mulX f (Sum.inl (), p) = 0 := rfl
  have h5 : ∀ i : Fin (k' + 1), ((0 : ℝ) : ℂ) ^ (i.1 + 1) = 0 := fun i => by simp
  rw [h1, h3, h4]
  simp only [h2, h5, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    ring

theorem eval_mulX_zero (r : ℝ) (f : Mon k × Fin q → ℂ) : evalMat k q 0 r *ᵥ mulX f = 0 := by
  funext p
  rw [eval_mulVec]
  have h4 : mulX f (Sum.inl (), p) = 0 := rfl
  have h5 : ∀ i : Fin k, mulX f (Sum.inr (Sum.inr i), p) = 0 := fun _ => rfl
  have h6 : ∀ i : Fin k, ((0 : ℝ) : ℂ) ^ (i.1 + 1) = 0 := fun i => by simp
  simp only [h4, h5, h6, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

theorem eval_mulY (hk : 0 < k) (r : ℝ) (f : Mon k × Fin q → ℂ)
    (hf : ∀ (i : Fin k) (p : Fin q), i.1 + 1 = k → f (Sum.inr (Sum.inr i), p) = 0) :
    evalMat k q 0 r *ᵥ mulY f = (r : ℂ) • (evalMat k q 0 r *ᵥ f) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  funext p
  rw [Pi.smul_apply, eval_mulVec, eval_mulVec, Fin.sum_univ_succ
    (f := fun i => (r : ℂ) ^ (i.1 + 1) * mulY f (Sum.inr (Sum.inr i), p)),
    Fin.sum_univ_castSucc (n := k')
      (f := fun i => (r : ℂ) ^ (i.1 + 1) * f (Sum.inr (Sum.inr i), p))]
  have h1 : f (Sum.inr (Sum.inr (Fin.last k')), p) = 0 := hf _ _ (by simp)
  have h2 : ∀ i : Fin k', mulY f (Sum.inr (Sum.inr i.succ), p) =
      f (Sum.inr (Sum.inr i.castSucc), p) := by
    intro i
    rw [mulY, dif_pos (show 0 < i.succ.1 by simp)]
    rfl
  have h3 : mulY f (Sum.inr (Sum.inr (0 : Fin (k' + 1))), p) = f (Sum.inl (), p) := by
    rw [mulY, dif_neg (by simp)]
  have h4 : mulY f (Sum.inl (), p) = 0 := rfl
  have h5 : ∀ i : Fin (k' + 1), ((0 : ℝ) : ℂ) ^ (i.1 + 1) = 0 := fun i => by simp
  rw [h1, h3, h4]
  simp only [h2, h5, zero_mul, Finset.sum_const_zero, mul_zero, add_zero, zero_add, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    ring

theorem eval_mulY_zero (t : ℝ) (f : Mon k × Fin q → ℂ) : evalMat k q t 0 *ᵥ mulY f = 0 := by
  funext p
  rw [eval_mulVec]
  have h4 : mulY f (Sum.inl (), p) = 0 := rfl
  have h5 : ∀ i : Fin k, mulY f (Sum.inr (Sum.inl i), p) = 0 := fun _ => rfl
  have h6 : ∀ i : Fin k, ((0 : ℝ) : ℂ) ^ (i.1 + 1) = 0 := fun i => by simp
  simp only [h4, h5, h6, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rfl

/-! ### Factorisation -/

open scoped MatrixOrder in
theorem exists_factor {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ∃ N : Matrix n n ℂ, M = Nᴴ * N := by
  classical
  obtain ⟨N, hN⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  exact ⟨N, hN⟩

end CrossRank
