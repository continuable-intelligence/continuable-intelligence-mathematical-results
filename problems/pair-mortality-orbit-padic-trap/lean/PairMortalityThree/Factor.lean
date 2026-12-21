import Mathlib

/-!
# Factorization of a singular matrix and the order-three recurrence

* `exists_factor`: a singular `(n + 1) × (n + 1)` matrix over a field is `C * L` with `C` of size
  `(n + 1) × n` and `L` of size `n × (n + 1)`: with `yᵀ B = 0`, `y j ≠ 0`, the rows of `B` other
  than `j` form `L`, and `C` restores row `j` from the relation `∑ᵢ yᵢ Bᵢ = 0`.
* `cayley_hamilton_three`, `recurrence`: Cayley–Hamilton for 3 × 3 matrices and the order-three
  linear recurrence of `k ↦ L A^k C`.
-/

set_option autoImplicit false

namespace PairMortalityThree

open Matrix


theorem exists_factor {K : Type*} [Field K] {n : ℕ} (B : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (h : B.det = 0) :
    ∃ (C : Matrix (Fin (n + 1)) (Fin n) K) (L : Matrix (Fin n) (Fin (n + 1)) K), B = C * L := by
  obtain ⟨y, hy0, hy⟩ := (Matrix.exists_vecMul_eq_zero_iff).2 h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy0
  simp only [Pi.zero_apply] at hj
  refine ⟨Matrix.of fun i k => if i = j then -(y (j.succAbove k) / y j) else
      if i = j.succAbove k then 1 else 0, Matrix.of fun k l => B (j.succAbove k) l, ?_⟩
  ext i l
  simp only [Matrix.mul_apply, Matrix.of_apply]
  by_cases hi : i = j
  · subst hi
    have hcol := congrFun hy l
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply] at hcol
    rw [Fin.sum_univ_succAbove _ i] at hcol
    have hsum : ∑ k : Fin n, y (i.succAbove k) * B (i.succAbove k) l = -(y i * B i l) :=
      eq_neg_of_add_eq_zero_right hcol
    simp only [if_true]
    calc B i l = -(y i)⁻¹ * (-(y i * B i l)) := by field_simp
      _ = -(y i)⁻¹ * ∑ k : Fin n, y (i.succAbove k) * B (i.succAbove k) l := by rw [hsum]
      _ = ∑ k : Fin n, -(y (i.succAbove k) / y i) * B (i.succAbove k) l := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
  · obtain ⟨k0, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [Fin.succAbove_ne]

theorem cayley_hamilton_three {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K) :
    A ^ 3 = -(A.charpoly.coeff 2) • A ^ 2 - A.charpoly.coeff 1 • A - A.charpoly.coeff 0 • 1 := by
  have hCH := Matrix.aeval_self_charpoly A
  have hd : A.charpoly.natDegree = 3 := by simp
  rw [A.charpoly_monic.as_sum, hd] at hCH
  simp only [map_add, map_mul, Polynomial.aeval_X_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    map_one, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul] at hCH
  rw [eq_neg_of_add_eq_zero_left hCH]
  module

theorem recurrence {K : Type*} [Field K] (A : Matrix (Fin 3) (Fin 3) K)
    (C : Matrix (Fin 3) (Fin 2) K) (L : Matrix (Fin 2) (Fin 3) K) (k : ℕ) :
    L * A ^ (k + 3) * C =
      -(A.charpoly.coeff 2) • (L * A ^ (k + 2) * C) - A.charpoly.coeff 1 • (L * A ^ (k + 1) * C)
        - A.charpoly.coeff 0 • (L * A ^ k * C) := by
  rw [pow_add, cayley_hamilton_three, pow_add, pow_add, pow_one]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.mul_neg, Matrix.neg_mul, neg_smul, Matrix.mul_assoc]

end PairMortalityThree
