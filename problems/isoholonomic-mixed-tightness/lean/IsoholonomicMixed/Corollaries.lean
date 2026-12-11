import IsoholonomicMixed.Main
import IsoholonomicMixed.Sanity

/-! # Consequences of the main theorem -/

namespace IsoholonomicMixed

open Matrix

section

variable {N l : ℕ} {m : Fin l → ℕ} {p : Fin l → ℝ}

/-- The known sufficient condition `N ≥ 2n`. -/
theorem attained_of_two_mul_rank (hp : ∀ j, 0 < p j) (hinj : Function.Injective p)
    {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E) {T : ℝ} (hT : 0 < T)
    (hN : 2 * ∑ j, m j ≤ N) (Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ)
    (hΓ : ∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ)) : Attained p T E Γ := by
  refine ((main.1 N l m p hp hinj E hE T hT).2.2).2 ?_ Γ hΓ
  have h : Finset.univ.sup m ≤ ∑ j, m j :=
    Finset.sup_le fun j hj => Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
  omega

/-- A simple spectrum needs one extra dimension. -/
theorem attained_of_simple {E : Fin l → Matrix (Fin N) (Fin 1) ℂ}
    (hE : IsFrames (m := fun _ => 1) E) (hp : ∀ j, 0 < p j) (hinj : Function.Injective p) {T : ℝ}
    (hT : 0 < T) (hN : l + 1 ≤ N) (Γ : Fin l → Matrix (Fin 1) (Fin 1) ℂ)
    (hΓ : ∀ j, Γ j ∈ unitary (Matrix (Fin 1) (Fin 1) ℂ)) :
    Attained (m := fun _ => 1) p T E Γ := by
  refine ((main.1 N l (fun _ => 1) p hp hinj E hE T hT).2.2).2 ?_ Γ hΓ
  have h : Finset.univ.sup (fun _ : Fin l => 1) ≤ 1 := Finset.sup_le fun _ _ => le_rfl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

/-- One eigenvalue of multiplicity `n`: the threshold is `2n`. -/
theorem threshold_one_block {n : ℕ} {p : Fin 1 → ℝ} (hp : ∀ j, 0 < p j)
    {E : Fin 1 → Matrix (Fin N) (Fin n) ℂ} (hE : IsFrames (m := fun _ => n) E) {T : ℝ}
    (hT : 0 < T) :
    (∀ Γ : Fin 1 → Matrix (Fin n) (Fin n) ℂ,
      (∀ j, Γ j ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) → Attained (m := fun _ => n) p T E Γ) ↔
      2 * n ≤ N := by
  rw [(main.1 N 1 (fun _ => n) p hp (Function.injective_of_subsingleton p) E hE T hT).2.2]
  simp [two_mul]

/-- At full rank some block-unitary is not attained, unless there is no block. -/
theorem not_attained_full_rank (hp : ∀ j, 0 < p j) (hinj : Function.Injective p)
    {E : ∀ j, Matrix (Fin N) (Fin (m j)) ℂ} (hE : IsFrames E) {T : ℝ} (hT : 0 < T)
    (hN : N = ∑ j, m j) (j : Fin l) (hj : 0 < m j) :
    ∃ Γ : ∀ j, Matrix (Fin (m j)) (Fin (m j)) ℂ,
      (∀ j, Γ j ∈ unitary (Matrix (Fin (m j)) (Fin (m j)) ℂ)) ∧ ¬Attained p T E Γ := by
  by_contra hno
  push Not at hno
  have h := ((main.1 N l m p hp hinj E hE T hT).2.2).1 hno
  have h' : m j ≤ Finset.univ.sup m := Finset.le_sup (Finset.mem_univ j)
  omega

end

end IsoholonomicMixed
