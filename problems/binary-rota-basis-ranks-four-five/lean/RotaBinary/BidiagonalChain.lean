import RotaBinary.ComplementPairRemainder
import RotaBinary.ChainArrangement
import RotaBinary.RankThree

/-!
# Cyclic bidiagonal rows beside one free row

Let `k + 1` rows of a frame of `k + 2` bases of `𝔽₂^(k+3)` be, after one invertible change of
coordinates `P` and in some orders, cyclic bidiagonal: slot `t` is `e_t + ε j t e_(t+1)` with
`t + 1` read cyclically, and let the last of them be the coordinate basis (`ε k = 0`). Then every
basis as the remaining row is placed with independent column normals
(`exists_columnNormal_of_cyclicBidiagonal`). Row `j` puts slot `c + j + 2` into column `c`: the
slots `c + j + 2` and `c + j + 3` avoid `c` and `c + 1`, except `c + k + 3 = c` where `ε k = 0`, so
the chain law (`exists_columnNormal_of_chain`) applies with `Φ = 1`; the column is upper
unitriangular on the pivots `c + j + 2` (`linearIndependent_cyclicBidiagonal_column`). At `ε = 0`
this is the law of rows equal to one basis but one row.

The frame `complementTransvectionFrame` of the remainder of `R2' 5` meets the
hypotheses of the chain law with `Φ = 1` and the complement row free
(`complementTransvectionFrame_chain`), so every basis in place of its complement row is placed
(`complementTransvectionFrame_placed_of_chain`).

## decide sites

One, on the one fixed frame and its one fixed placement: `complementTransvectionFrame_chain` (the 24
entries of rows `0, 2, 3, 4` against the coordinates `c` and `c + 1`). No table over frames,
placements or subspaces.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix Finset

/-- The value of a sum in `Fin N` without the remainder. -/
theorem val_add_eq_ite {N : ℕ} (a b : Fin N) :
    ((a + b : Fin N) : ℕ) = if (a : ℕ) + b < N then (a : ℕ) + b else (a : ℕ) + b - N := by
  rw [Fin.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The offset of the bidiagonal row `j`: `j + 2`. -/
def bidiagonalOffset {k : ℕ} (j : Fin (k + 1)) : Fin (k + 3) :=
  ⟨(j : ℕ) + 2, by have := j.isLt; omega⟩

theorem val_one_three (k : ℕ) : ((1 : Fin (k + 3)) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- **A cyclic bidiagonal column is independent**: the vectors `e_(c+j+2) + x j e_(c+j+3)`,
`j ≤ k`, are upper unitriangular on the pivots `c + j + 2`. -/
theorem linearIndependent_cyclicBidiagonal_column {k : ℕ} (x : Fin (k + 1) → ZMod 2)
    (c : Fin (k + 3)) :
    LinearIndependent (ZMod 2) fun j : Fin (k + 1) =>
      (Pi.single (c + bidiagonalOffset j) 1 +
        x j • Pi.single (c + bidiagonalOffset j + 1) 1 : Fin (k + 3) → ZMod 2) := by
  set u : Fin (k + 1) → Fin (k + 3) → ZMod 2 := fun j =>
    Pi.single (c + bidiagonalOffset j) 1 + x j • Pi.single (c + bidiagonalOffset j + 1) 1 with hu
  have h1 := val_one_three k
  have hc := c.isLt
  have hne : ∀ j j' : Fin (k + 1), j ≠ j' → c + bidiagonalOffset j' ≠ c + bidiagonalOffset j := by
    intro j j' hjj h
    have h' := congrArg Fin.val h
    simp only [val_add_eq_ite, bidiagonalOffset] at h'
    have := j.isLt
    have := j'.isLt
    have hv : (j : ℕ) ≠ j' := fun e => hjj (Fin.ext e)
    split_ifs at h' <;> omega
  have hlow : ∀ j j' : Fin (k + 1), (j' : ℕ) < j →
      c + bidiagonalOffset j' ≠ c + bidiagonalOffset j + 1 := by
    intro j j' hlt h
    have h' := congrArg Fin.val h
    simp only [val_add_eq_ite, bidiagonalOffset, h1] at h'
    have := j.isLt
    split_ifs at h' <;> omega
  have hself : ∀ j : Fin (k + 1), c + bidiagonalOffset j ≠ c + bidiagonalOffset j + 1 := by
    intro j h
    have h' := congrArg Fin.val h
    simp only [val_add_eq_ite, bidiagonalOffset, h1] at h'
    have := j.isLt
    split_ifs at h' <;> omega
  set M : Matrix (Fin (k + 1)) (Fin (k + 1)) (ZMod 2) :=
    Matrix.of fun j j' => u j (c + bidiagonalOffset j') with hM
  have hbt : M.BlockTriangular id := by
    intro j j' hlt
    have hlt' : (j' : ℕ) < j := hlt
    simp only [hM, hu, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [if_neg (hne j j' (fun e => by rw [e] at hlt'; exact lt_irrefl _ hlt')),
      if_neg (hlow j j' hlt'), mul_zero, add_zero]
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hbt, Finset.prod_eq_one fun j _ => by
      simp only [hM, hu, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, ↓reduceIte, if_neg (hself j), mul_zero, add_zero]]
    exact one_ne_zero
  have hrows := (linearIndependent_iff_det_ne_zero M).2 hdet
  refine LinearIndependent.of_comp
    (LinearMap.funLeft (ZMod 2) (ZMod 2) fun j' : Fin (k + 1) => c + bidiagonalOffset j') ?_
  convert hrows using 1
  funext j j'
  rfl

/-- **Cyclic bidiagonal rows beside one free row.** If, after one invertible `P` and in the orders
`π`, every row `j ≤ k` is cyclic bidiagonal with coefficients `ε j`, the last of them the coordinate
basis, and the last row is any basis, some placement has independent column normals. -/
theorem exists_columnNormal_of_cyclicBidiagonal {k : ℕ}
    (A : Fin (k + 2) → Fin (k + 3) → Fin (k + 3) → ZMod 2)
    (hA0 : LinearIndependent (ZMod 2) (A (Fin.last (k + 1))))
    (P : Matrix (Fin (k + 3)) (Fin (k + 3)) (ZMod 2)) (hP : P.det ≠ 0)
    (π : Fin (k + 2) → Equiv.Perm (Fin (k + 3)))
    (ε : Fin (k + 1) → Fin (k + 3) → ZMod 2) (hε : ∀ t, ε (Fin.last k) t = 0)
    (hA : ∀ (j : Fin (k + 1)) t,
      P *ᵥ A j.castSucc (π j.castSucc t) = Pi.single t 1 + ε j t • Pi.single (t + 1) 1) :
    ∃ σ : Fin (k + 2) → Equiv.Perm (Fin (k + 3)),
      LinearIndependent (ZMod 2) (columnNormal A σ) := by
  classical
  have h1 := val_one_three k
  set B : Fin (k + 2) → Fin (k + 3) → Fin (k + 3) → ZMod 2 := fun i y => P *ᵥ A i y with hB
  set σ0 : Fin (k + 2) → Equiv.Perm (Fin (k + 3)) := fun i =>
    if h : i = Fin.last (k + 1) then 1
    else (Equiv.addRight (bidiagonalOffset (i.castPred h))).trans (π i) with hσ0
  have hσ : ∀ (j : Fin (k + 1)) c,
      σ0 j.castSucc c = π j.castSucc (c + bidiagonalOffset j) := by
    intro j c
    simp only [hσ0, dif_neg (Fin.castSucc_ne_last j), Fin.castPred_castSucc, Equiv.trans_apply,
      Equiv.coe_addRight]
  have hcol : ∀ (j : Fin (k + 1)) c, B j.castSucc (σ0 j.castSucc c) =
      Pi.single (c + bidiagonalOffset j) 1 +
        ε j (c + bidiagonalOffset j) • Pi.single (c + bidiagonalOffset j + 1) 1 := by
    intro j c
    simp only [hB]
    rw [hσ]
    exact hA j _
  have hker : LinearMap.ker (Matrix.mulVecLin P) = ⊥ :=
    Matrix.ker_mulVecLin_eq_bot_iff.2 fun v hv => Matrix.eq_zero_of_mulVec_eq_zero hP hv
  have hB0 : LinearIndependent (ZMod 2) (B (Fin.last (k + 1))) := by
    have h0 := hA0.map' (Matrix.mulVecLin P) hker
    have e : (⇑(Matrix.mulVecLin P) ∘ A (Fin.last (k + 1))) = B (Fin.last (k + 1)) :=
      funext fun y => by rw [Function.comp_apply, Matrix.mulVecLin_apply]
    rwa [e] at h0
  have hkerB : ∀ c i, i ≠ Fin.last (k + 1) →
      ((1 : Matrix (Fin (k + 3)) (Fin (k + 3)) (ZMod 2)) *ᵥ B i (σ0 i c)) c = 0 ∧
        ((1 : Matrix (Fin (k + 3)) (Fin (k + 3)) (ZMod 2)) *ᵥ B i (σ0 i c)) (c + 1) = 0 := by
    intro c i hi
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    rw [Matrix.one_mulVec, hcol]
    have hc := c.isLt
    have hj := j.isLt
    have hd0 : c ≠ c + bidiagonalOffset j := by
      intro h
      have h' := congrArg Fin.val h
      simp only [val_add_eq_ite, bidiagonalOffset] at h'
      split_ifs at h' <;> omega
    have hd1 : c + 1 ≠ c + bidiagonalOffset j := by
      intro h
      have h' := congrArg Fin.val h
      simp only [val_add_eq_ite, bidiagonalOffset, h1] at h'
      split_ifs at h' <;> omega
    have hd2 : c + 1 ≠ c + bidiagonalOffset j + 1 := fun h => hd0 (add_right_cancel h)
    have ht : ε j (c + bidiagonalOffset j) * (if c = c + bidiagonalOffset j + 1 then 1 else 0) =
        0 := by
      by_cases hjk : j = Fin.last k
      · rw [hjk, hε, zero_mul]
      · have hjk' : (j : ℕ) < k := by
          have : (j : ℕ) ≠ k := fun e => hjk (Fin.ext e)
          omega
        rw [if_neg, mul_zero]
        intro h
        have h' := congrArg Fin.val h
        simp only [val_add_eq_ite, bidiagonalOffset, h1] at h'
        split_ifs at h' <;> omega
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    exact ⟨by rw [if_neg hd0, zero_add, ht], by rw [if_neg hd1, if_neg hd2, mul_zero, add_zero]⟩
  have hindB : ∀ c, LinearIndependent (ZMod 2)
      fun i : {i // i ≠ Fin.last (k + 1)} => B i.1 (σ0 i.1 c) := by
    intro c
    have hu := linearIndependent_cyclicBidiagonal_column
      (fun j => ε j (c + bidiagonalOffset j)) c
    have e : (fun i : {i // i ≠ Fin.last (k + 1)} => B i.1 (σ0 i.1 c)) =
        (fun j : Fin (k + 1) => (Pi.single (c + bidiagonalOffset j) 1 +
          ε j (c + bidiagonalOffset j) • Pi.single (c + bidiagonalOffset j + 1) 1 :
            Fin (k + 3) → ZMod 2)) ∘ fun i => i.1.castPred i.2 := by
      funext i
      obtain ⟨y, hy⟩ := i
      obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hy
      simp only [Function.comp_apply, Fin.castPred_castSucc]
      exact hcol j c
    rw [e]
    exact hu.comp _ fun a b h => Subtype.ext (Fin.castPred_inj.1 h)
  obtain ⟨σ, hσB⟩ := exists_columnNormal_of_chain B (Fin.last (k + 1)) σ0 1
    (by rw [Matrix.det_one]; exact one_ne_zero) hkerB hindB hB0
  exact ⟨σ, linearIndependent_columnNormal_of_mulVec A σ P hP hσB⟩

/-- **The fixed member of the remainder lies in the chain class**: with `Φ = 1` and the complement
row free, the rows `0, 2, 3, 4` of its placement lie in the kernels of the coordinates `c` and
`c + 1` of column `c` (decide site) and are independent in every column. -/
theorem complementTransvectionFrame_chain :
    (∀ (c : Fin 6) (i : Fin 5), i ≠ 1 →
      ((1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) *ᵥ
        complementTransvectionFrame i (complementTransvectionPlacement i c)) c = 0 ∧
      ((1 : Matrix (Fin 6) (Fin 6) (ZMod 2)) *ᵥ
        complementTransvectionFrame i (complementTransvectionPlacement i c)) (c + 1) = 0) ∧
    ∀ c : Fin 6, LinearIndependent (ZMod 2) fun i : {i : Fin 5 // i ≠ 1} =>
      complementTransvectionFrame i.1 (complementTransvectionPlacement i.1 c) := by
  have hdec : ∀ (c : Fin 6) (i : Fin 5), i ≠ 1 →
      complementTransvectionFrame i (complementTransvectionPlacement i c) c = 0 ∧
      complementTransvectionFrame i (complementTransvectionPlacement i c) (c + 1) = 0 := by
    decide
  refine ⟨fun c i hi => ?_, fun c =>
    (complementTransvectionPlacement_column_indep c).comp Subtype.val Subtype.val_injective⟩
  rw [Matrix.one_mulVec]
  exact hdec c i hi

/-- **Every basis in place of the complement row is placed**: the frame with rows `0, 2, 3, 4` of
`complementTransvectionFrame` and any basis as row `1`. -/
theorem complementTransvectionFrame_placed_of_chain (A : Fin 5 → Fin 6 → Fin 6 → ZMod 2)
    (hA : ∀ i, i ≠ 1 → A i = complementTransvectionFrame i)
    (hA1 : LinearIndependent (ZMod 2) (A 1)) :
    ∃ σ : Fin 5 → Equiv.Perm (Fin 6), LinearIndependent (ZMod 2) (columnNormal A σ) := by
  obtain ⟨hk, hi⟩ := complementTransvectionFrame_chain
  refine exists_columnNormal_of_chain A 1 complementTransvectionPlacement 1
    (by rw [Matrix.det_one]; exact one_ne_zero) (fun c i h => ?_) (fun c => ?_) hA1
  · rw [hA i h]
    exact hk c i h
  · have e : (fun i : {i : Fin 5 // i ≠ 1} => A i.1 (complementTransvectionPlacement i.1 c)) =
        fun i => complementTransvectionFrame i.1 (complementTransvectionPlacement i.1 c) :=
      funext fun i => by rw [hA i.1 i.2]
    rw [e]
    exact hi c

end RotaBinary
