import CrossMoments.RankMain

/-! # Two scalar instances of degree two -/

set_option autoImplicit false

namespace CrossMoments

open Matrix
open scoped ComplexOrder

/-- The moments `0, 0, 1, 0, …` of one axis. -/
def secondOnly (j : ℕ) : Matrix (Fin 1) (Fin 1) ℂ := if j = 2 then 1 else 0

theorem secondOnly_one : secondOnly 1 = 0 := rfl

theorem secondOnly_two : secondOnly 2 = 1 := rfl

theorem sum_mon_one (g : Mon 1 × Fin 1 → ℂ) :
    ∑ s, g s = g (Sum.inl (), 0) + (g (Sum.inr (Sum.inl 0), 0) + g (Sum.inr (Sum.inr 0), 0)) := by
  rw [sum_mon]
  simp

/-! ### A positive definite instance whose least total rank exceeds the rank -/

theorem momentMatrix_two : momentMatrix 1 (2 : Matrix (Fin 1) (Fin 1) ℂ) secondOnly secondOnly =
    diagonal fun s => if s.1 = Sum.inl () then 2 else 1 := by
  ext ⟨s, p⟩ ⟨s', p'⟩
  obtain rfl := Subsingleton.elim p 0
  obtain rfl := Subsingleton.elim p' 0
  rcases s with ⟨⟩ | i | i <;> rcases s' with ⟨⟩ | j | j
  · rfl
  · obtain rfl := Subsingleton.elim j 0
    rfl
  · obtain rfl := Subsingleton.elim j 0
    rfl
  · obtain rfl := Subsingleton.elim i 0
    rfl
  · obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    change secondOnly 2 0 0 = _
    rw [secondOnly_two, diagonal_apply_eq]
    simp
  · simp [momentMatrix, moment]
  · obtain rfl := Subsingleton.elim i 0
    rfl
  · simp [momentMatrix, moment]
  · obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    change secondOnly 2 0 0 = _
    rw [secondOnly_two, diagonal_apply_eq]
    simp

theorem posDef_two :
    (momentMatrix 1 (2 : Matrix (Fin 1) (Fin 1) ℂ) secondOnly secondOnly).PosDef := by
  rw [momentMatrix_two, posDef_diagonal_iff]
  intro s
  split_ifs <;> norm_num

theorem shifted_secondOnly : shifted 1 secondOnly = 0 := by
  ext ⟨i, p⟩ ⟨j, p'⟩
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  change secondOnly 1 p p' = 0
  rw [secondOnly_one]
  rfl

/-- The moment matrix has rank three, and the least total rank is four. -/
theorem least_four :
    (momentMatrix 1 (2 : Matrix (Fin 1) (Fin 1) ℂ) secondOnly secondOnly).rank = 3 ∧
      IsLeast {N | HasTotalRank 1 (2 : Matrix (Fin 1) (Fin 1) ℂ) secondOnly secondOnly N} 4 := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.rank_of_isUnit _ posDef_two.isUnit]
    simp
  · have h := main_rank 1 1 2 secondOnly secondOnly posDef_two
    rw [shifted_secondOnly, Matrix.rank_zero] at h
    exact h

/-- The criterion has no hypotheses on the data. -/
theorem main_witness : ∃ (q _ : ℕ) (_ : Matrix (Fin q) (Fin q) ℂ)
    (_ _ : ℕ → Matrix (Fin q) (Fin q) ℂ), True :=
  ⟨1, 1, 2, secondOnly, secondOnly, trivial⟩

/-- A witness for the hypothesis of the rank theorem. -/
theorem rank_witness : ∃ (q k : ℕ) (S₀ : Matrix (Fin q) (Fin q) ℂ)
    (a b : ℕ → Matrix (Fin q) (Fin q) ℂ) (_ : (momentMatrix k S₀ a b).PosDef), True :=
  ⟨1, 1, 2, secondOnly, secondOnly, posDef_two, trivial⟩

/-! ### A positive semidefinite instance without a representation -/

/-- The moment matrix of the second instance. -/
noncomputable abbrev M₁ : Matrix (Mon 1 × Fin 1) (Mon 1 × Fin 1) ℂ :=
  momentMatrix 1 1 secondOnly fun _ => 1

/-- The kernel vector `1 - y`. -/
def oneSubY : Mon 1 × Fin 1 → ℂ
  | (Sum.inl _, _) => 1
  | (Sum.inr (Sum.inl _), _) => 0
  | (Sum.inr (Sum.inr _), _) => -1

theorem mulVec_M₁ (f : Mon 1 × Fin 1 → ℂ) (s : Mon 1 × Fin 1) : (M₁ *ᵥ f) s =
    match s.1 with
    | Sum.inl _ => f (Sum.inl (), 0) + f (Sum.inr (Sum.inr 0), 0)
    | Sum.inr (Sum.inl _) => f (Sum.inr (Sum.inl 0), 0)
    | Sum.inr (Sum.inr _) => f (Sum.inl (), 0) + f (Sum.inr (Sum.inr 0), 0) := by
  rw [Matrix.mulVec, dotProduct, sum_mon_one]
  obtain ⟨s, p⟩ := s
  obtain rfl := Subsingleton.elim p 0
  rcases s with ⟨⟩ | i | i
  · simp [M₁, momentMatrix, moment, secondOnly_one]
  · obtain rfl := Subsingleton.elim i 0
    simp [M₁, momentMatrix, moment, secondOnly_one, secondOnly_two]
  · obtain rfl := Subsingleton.elim i 0
    simp [M₁, momentMatrix, moment]

theorem posSemidef_M₁ : M₁.PosSemidef := by
  let N : Matrix (Fin 2) (Mon 1 × Fin 1) ℂ := Matrix.of fun i s => match s.1 with
    | Sum.inl _ => if i = 0 then 1 else 0
    | Sum.inr (Sum.inl _) => if i = 1 then 1 else 0
    | Sum.inr (Sum.inr _) => if i = 0 then 1 else 0
  have h : M₁ = Nᴴ * N := by
    ext ⟨s, p⟩ ⟨s', p'⟩
    obtain rfl := Subsingleton.elim p 0
    obtain rfl := Subsingleton.elim p' 0
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rcases s with ⟨⟩ | i | i <;> rcases s' with ⟨⟩ | j | j
    all_goals try obtain rfl := Subsingleton.elim i 0
    all_goals try obtain rfl := Subsingleton.elim j 0
    all_goals simp [M₁, momentMatrix, moment, N, secondOnly_one, secondOnly_two]
  rw [h]
  exact posSemidef_conjTranspose_mul_self N

theorem oneSubY_kernel : M₁ *ᵥ oneSubY = 0 := by
  funext s
  rw [mulVec_M₁]
  obtain ⟨s, p⟩ := s
  rcases s with ⟨⟩ | i | i <;> simp [oneSubY]

/-- The moment matrix is positive semidefinite, a vector polynomial in its kernel without terms of
the degree `k = 1` is zero, so that the usual recursiveness asks for nothing; the recursiveness
along the `x`-axis fails, and there is no representing measure on the axes. -/
theorem not_represented : M₁.PosSemidef ∧
    (∀ f : Mon 1 × Fin 1 → ℂ, M₁ *ᵥ f = 0 → (∀ i p, f (Sum.inr i, p) = 0) → f = 0) ∧
    ¬ RecursiveX 1 1 secondOnly (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
    ¬ IsRepresented 1 1 secondOnly fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have hX : ¬ RecursiveX 1 1 secondOnly (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    intro h
    have h1 := h oneSubY oneSubY_kernel fun _ _ _ => rfl
    have h2 := congrFun h1 (Sum.inr (Sum.inl 0), 0)
    rw [mulVec_M₁] at h2
    simp [mulX, oneSubY] at h2
  refine ⟨posSemidef_M₁, fun f hf h0 => ?_, hX, fun h => hX ((main 1 1 1 _ _).1 h).2.1⟩
  have h1 := congrFun hf (Sum.inl (), 0)
  rw [mulVec_M₁] at h1
  simp only [h0, add_zero, Pi.zero_apply] at h1
  funext ⟨s, p⟩
  obtain rfl := Subsingleton.elim p 0
  rcases s with ⟨⟩ | i
  · exact h1
  · exact h0 i 0

end CrossMoments
