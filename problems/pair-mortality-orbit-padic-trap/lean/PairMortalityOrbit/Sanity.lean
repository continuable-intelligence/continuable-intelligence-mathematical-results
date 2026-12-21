import PairMortalityOrbit.Statement
import PairMortalityThree.Main

/-!
# Sanity of `Statement`

* `transfer_route_check`: the copied reduction of a pair with a singular generator to its plane
  family (`PairMortalityThree.main`; Cassaigne–Halava–Harju–Nicolas, Lemma 6, in rank two).
* `main_witness`: the satisfiability formula of `Statement`, one instance per conjunct.
* `trap_half`, `trap_neg_half`: two fixed instances of the trap, at `p = 2`, `ρ = 1/2` with a
  positive `H` and at `ρ = -1/2` with an `H` of mixed signs (regression guards, not evidence).
* `witness_two`: the witness `m = 1` at `ρ = 2`, `H = [[1, 1], [1, 2]]`, `det H = 1`.
* `mortal_H_zero`, `mortal_two`: the predicate negated in conjunct 2 holds at fixed instances,
  proved directly in `M₃(ℚ)` (`pairB 0 = 0`; `B² A B² = 0` at `ρ = 2`, `H = [[1, 1], [1, 2]]`),
  so the negation is not vacuous (regression guards, not evidence).
* Degenerate objects: `not_trap_int` (no trap for an integer base: `v_p(ρ) ≥ 0`), `not_trap_zero`
  (`ρ = 0`), `pairB_det` (the second generator is always singular, so conjunct 2 is never the
  multiplicativity of the determinant), `pairA_det`.
-/

set_option autoImplicit false

namespace PairMortalityOrbit

open Matrix PairMortalityThree

/-- Route check with credit: the copied reduction (CHHN, Lemma 6, rank two). -/
theorem transfer_route_check : PairMortalityThree.Statement := PairMortalityThree.main

theorem pairB_det (H : Matrix (Fin 2) (Fin 2) ℚ) : (pairB H).det = 0 := by
  simp only [pairB, det_fin_three, of_apply, cons_val', cons_val_zero, cons_val_one,
    cons_val_two, empty_val', cons_val_fin_one, head_cons, tail_cons, head_fin_const]
  ring

theorem pairA_det (ρ : ℚ) : (pairA ρ).det = ρ := by
  simp [pairA, det_fin_three]

theorem padicValRat_two_half : padicValRat 2 ((1 : ℚ) / 2) = -1 := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by norm_num)
  rw [one_div, padicValRat.inv, h2]

theorem trap_half : Trap 2 (1 / 2) !![2, 1; 1, 1] := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by norm_num)
  refine ⟨by rw [padicValRat_two_half]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [h2]

theorem trap_neg_half : Trap 2 (-1 / 2) !![2, 1; 1, -1] := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    simpa using padicValRat.self (p := 2) (by norm_num)
  refine ⟨by rw [neg_div, padicValRat.neg, padicValRat_two_half]; norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [padicValRat.neg, h2]

theorem witness_two :
    (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 ∧
      ∃ j : ℕ, 1 ≤ j ∧ (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) 0 0 ^ 2 +
        (1 - (2 : ℚ) ^ j) * (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) 0 1 *
          (!![1, 1; 1, 2] : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 :=
  ⟨by norm_num [det_fin_two], 1, le_rfl, by norm_num⟩

theorem not_trap_int (p : ℕ) [Fact p.Prime] (n : ℤ) (H : Matrix (Fin 2) (Fin 2) ℚ) :
    ¬ Trap p n H := by
  rintro ⟨h, -⟩
  rw [padicValRat.of_int] at h
  omega

theorem not_trap_zero (p : ℕ) (H : Matrix (Fin 2) (Fin 2) ℚ) : ¬ Trap p 0 H := by
  rintro ⟨h, -⟩
  simp at h

/-- `pairB 0 = 0`. -/
theorem pairB_zero : pairB 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pairB]

/-- The predicate negated in conjunct 2 is satisfiable (STATUTE, negative statements): at `H = 0`
the second generator is the zero matrix, a one-letter word. Fixed instance, regression guard. -/
theorem mortal_H_zero (ρ : ℚ) : Mortal ({pairA ρ, pairB 0} : Set (Matrix (Fin 3) (Fin 3) ℚ)) :=
  ⟨[⟨pairB 0, by simp⟩], by simp, by simp [pairB_zero]⟩

/-- `(pairB H)² = u vᵀ` with `u = (1, 1, -1)`, `v = (1, 1, 1)` at `H = [[1, 1], [1, 2]]`. -/
theorem pairB_two_sq :
    pairB !![1, 1; 1, 2] * pairB !![1, 1; 1, 2] = !![1, 1, 1; 1, 1, 1; -1, -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairB, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The predicate negated in conjunct 2 is satisfiable with `det H = 1` and `ρ = 2`, directly
in `M₃(ℚ)`: `B² A B² = u (vᵀ A u) vᵀ = 0` with `vᵀ A u = 1 + 1 - 2`, the word `M₀ M₁ M₀` of the
plane family. Fixed instance, regression guard (`witness_two` is its conjunct-3 form). -/
theorem mortal_two :
    Mortal ({pairA 2, pairB !![1, 1; 1, 2]} : Set (Matrix (Fin 3) (Fin 3) ℚ)) := by
  refine ⟨[⟨pairB !![1, 1; 1, 2], by simp⟩, ⟨pairB !![1, 1; 1, 2], by simp⟩,
    ⟨pairA 2, by simp⟩, ⟨pairB !![1, 1; 1, 2], by simp⟩, ⟨pairB !![1, 1; 1, 2], by simp⟩],
    by simp, ?_⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [pairB_two_sq, ← Matrix.mul_assoc, pairB_two_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairA, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- The satisfiability formula of `Statement`. -/
theorem main_witness :
    (∃ (_ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ), ∃ _ : H.det ≠ 0, True) ∧
      (∃ (p : ℕ) (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ), ∃ _ : p.Prime, ∃ _ : Trap p ρ H, True) ∧
      ∃ (ρ : ℚ) (H : Matrix (Fin 2) (Fin 2) ℚ),
        ∃ _ : (H 0 0 = 0 ∨ ∃ j : ℕ, 1 ≤ j ∧ H 0 0 ^ 2 + (1 - ρ ^ j) * H 0 1 * H 1 0 = 0), True :=
  ⟨⟨2, _, witness_two.1, trivial⟩, ⟨2, _, _, Nat.prime_two, trap_half, trivial⟩,
    ⟨2, _, Or.inr witness_two.2, trivial⟩⟩

end PairMortalityOrbit
