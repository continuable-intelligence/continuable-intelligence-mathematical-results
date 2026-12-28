import RotaBinary.HeadOrientation

/-!
# Heads against a basis without a vector with two zeros

The vectors of `𝔽₂⁵` with at most one zero are `J` (all ones) and `J + e_j`; the five vectors
`J + e_j` sum to zero, so a basis without a vector with two zeros is `J` with four of them.
`oneZeroBasis s` has the row `J` at `s` and the row `J + e_j` at every `j ≠ s`. It is a basis
for every `s` (`oneZeroBasis_det`: the coordinate symmetry `oneZeroBasis_submatrix` moves `s`
to `0`) and has no vector with two zeros (`not_hasTwoZeros_oneZeroBasis`).

A head against `oneZeroBasis s` is a condition on the other basis alone. In the orientation
`(oneZeroBasis s, v)` the vector `J + e_(ω 2)` fills column `0`, and the conditions on `v` are
`IsVHead`; `isHead_of_isVHead` takes the second vector `J + e_(ω 1)`, `J`, `J + e_(ω 0)` or
`J + e_(ω 3)` by the pattern of `v b1`, and `headX` is invertible by its kernel: the column
sums (`sum_oneZeroBasis_mul`) are `∑ x + x k` at every coordinate `k ≠ s`. In the orientation
`(v, oneZeroBasis s)` the vectors `J + e_(ω 2)`, `J + e_(ω 3)` fill columns `0, 2`, and the
conditions on `v` are `IsUHead` (`isHead_of_isUHead`). Either gives a design in both orders
(`twoFreeAt_of_isVHead`, `twoFreeAt_of_isUHead`). On the patterns `100`, `011` of `v b1` the
only condition on `s` is `ω 2 ≠ s` (`isVHead_of_core`).

## decide sites

The five elements of `Fin 5` and the two elements of `ZMod 2` (`fin_five_cases`,
`zmod_two_eq_zero_of_ne_one`); inequalities of fixed elements of `Fin 5`; on fixed matrices
only: the product of `oneZeroBasis 0` with its left inverse (`oneZeroBasis_zero_det`), the head
conditions of `forcedV` at `s = 4` (`isVHead_forcedV`), the basis `threeUnitBasis`, its zero
pattern, its two heads and the products with the left inverses.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

theorem fin_five_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  decide

theorem zmod_two_eq_zero_of_ne_one : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by
  decide

/-- The basis with the row `J` (all ones) at `s` and the row `J + e_j` at every `j ≠ s`. -/
def oneZeroBasis (s : Fin 5) : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  Matrix.of fun j k => if j ≠ s ∧ j = k then 0 else 1

theorem oneZeroBasis_apply (s j k : Fin 5) :
    oneZeroBasis s j k = if j ≠ s ∧ j = k then 0 else 1 :=
  rfl

theorem oneZeroBasis_self {s j : Fin 5} (h : j ≠ s) : oneZeroBasis s j j = 0 := by
  rw [oneZeroBasis_apply]
  exact if_pos ⟨h, rfl⟩

theorem oneZeroBasis_of_ne {s j k : Fin 5} (h : j ≠ k) : oneZeroBasis s j k = 1 := by
  rw [oneZeroBasis_apply]
  exact if_neg fun h' => h h'.2

theorem oneZeroBasis_row_self {s k : Fin 5} : oneZeroBasis s s k = 1 := by
  rw [oneZeroBasis_apply]
  exact if_neg fun h' => h'.1 rfl

/-- A bijection of the coordinates, on rows and columns, moves the row `J`. -/
theorem oneZeroBasis_submatrix (s : Fin 5) (σ : Fin 5 ≃ Fin 5) :
    (oneZeroBasis s).submatrix σ σ = oneZeroBasis (σ.symm s) := by
  ext j k
  rw [submatrix_apply, oneZeroBasis_apply, oneZeroBasis_apply]
  exact if_congr (and_congr (not_congr (Equiv.eq_symm_apply σ).symm)
    σ.injective.eq_iff) rfl rfl

/-- `oneZeroBasis 0` has an explicit left inverse. -/
theorem oneZeroBasis_zero_det : (oneZeroBasis 0).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![1, 1, 1, 1, 1; 1, 1, 0, 0, 0; 1, 0, 1, 0, 0;
    1, 0, 0, 1, 0; 1, 0, 0, 0, 1]) (by decide)

/-- **`oneZeroBasis s` is a basis** for every `s`, by the coordinate symmetry from `s = 0`. -/
theorem oneZeroBasis_det (s : Fin 5) : (oneZeroBasis s).det ≠ 0 := by
  have h := oneZeroBasis_submatrix s (Equiv.swap 0 s)
  rw [Equiv.symm_swap, Equiv.swap_apply_right] at h
  rw [← det_submatrix_equiv_self (Equiv.swap 0 s) (oneZeroBasis s), h]
  exact oneZeroBasis_zero_det

theorem oneZeroBasis_eq_zero {s j k : Fin 5} (h : oneZeroBasis s j k = 0) : j ≠ s ∧ j = k := by
  rw [oneZeroBasis_apply] at h
  by_contra hc
  rw [if_neg hc] at h
  exact one_ne_zero h

/-- Every vector of `oneZeroBasis s` has at most one zero. -/
theorem not_hasTwoZeros_oneZeroBasis (s : Fin 5) : ¬ HasTwoZeros (oneZeroBasis s) := by
  rintro ⟨i, k, k', hk, h1, h2⟩
  exact hk ((oneZeroBasis_eq_zero h1).2.symm.trans (oneZeroBasis_eq_zero h2).2)

/-- The column sums of `oneZeroBasis s` against a vector `x`. -/
theorem sum_oneZeroBasis_mul (s k : Fin 5) (x : Fin 5 → ZMod 2) :
    ∑ j, oneZeroBasis s j k * x j = (∑ j, x j) + if k = s then 0 else x k := by
  have e : ∀ j, oneZeroBasis s j k * x j =
      x j + if j = k then (if k = s then 0 else x k) else 0 := by
    intro j
    rw [oneZeroBasis_apply]
    by_cases hj : j = k
    · by_cases hs : k = s
      · have c : ¬ (j ≠ s ∧ j = k) := fun h => h.1 (hj.trans hs)
        rw [if_pos hj, if_pos hs, if_neg c, one_mul, add_zero]
      · have c : j ≠ s ∧ j = k := ⟨fun h => hs (hj.symm.trans h), hj⟩
        rw [if_pos hj, if_neg hs, if_pos c, zero_mul, hj, CharTwo.add_self_eq_zero]
    · have c : ¬ (j ≠ s ∧ j = k) := fun h => hj h.2
      rw [if_neg hj, if_neg c, one_mul, add_zero]
  rw [Fintype.sum_congr _ _ e, Finset.sum_add_distrib, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ k)]

theorem sum_oneZeroBasis_mul_of_ne {s k : Fin 5} (x : Fin 5 → ZMod 2) (h : k ≠ s) :
    ∑ j, oneZeroBasis s j k * x j = (∑ j, x j) + x k := by
  rw [sum_oneZeroBasis_mul, if_neg h]

theorem sum_oneZeroBasis_mul_self {s : Fin 5} (x : Fin 5 → ZMod 2) :
    ∑ j, oneZeroBasis s j s * x j = ∑ j, x j := by
  rw [sum_oneZeroBasis_mul, if_pos rfl, add_zero]

theorem sum_perm_five (ω : Equiv.Perm (Fin 5)) (x : Fin 5 → ZMod 2) :
    ∑ j, x j = x (ω 0) + x (ω 1) + x (ω 2) + x (ω 3) + x (ω 4) := by
  rw [← Equiv.sum_comp ω x, Fin.sum_univ_five]

theorem eq_zero_of_perm {ω : Equiv.Perm (Fin 5)} {x : Fin 5 → ZMod 2} (h0 : x (ω 0) = 0)
    (h1 : x (ω 1) = 0) (h2 : x (ω 2) = 0) (h3 : x (ω 3) = 0) (h4 : x (ω 4) = 0) : x = 0 := by
  have h : ∀ i, x (ω i) = 0 := fun i => by
    rcases fin_five_cases i with rfl | rfl | rfl | rfl | rfl <;> assumption
  funext j
  simpa using h (ω.symm j)

/-- `headX` is invertible when its kernel is zero, read row by row. -/
theorem headX_det_of_kernel {u : Matrix (Fin 5) (Fin 5) (ZMod 2)} {ω : Equiv.Perm (Fin 5)}
    {a0 a1 : Fin 5}
    (h : ∀ x : Fin 5 → ZMod 2, x a0 = 0 → x a1 = 0 → ∑ j, u j (ω 3) * x j = 0 →
      ∑ j, u j (ω 4) * x j = 0 → ∑ j, u j (ω 0) * x j = 0 → x = 0) :
    (headX u ω a0 a1).det ≠ 0 := by
  intro hd
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have c : ∀ i, ∑ j, headX u ω a0 a1 i j * x j = 0 := fun i => congrFun hx i
  refine hx0 (h x ?_ ?_ ?_ ?_ ?_)
  · simpa [headX] using c 0
  · simpa [headX] using c 1
  · simpa [headX] using c 2
  · simpa [headX] using c 3
  · simpa [headX] using c 4

/-- `headY` is invertible when its kernel is zero, read row by row. -/
theorem headY_det_of_kernel {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} {ω : Equiv.Perm (Fin 5)}
    {b0 b1 b2 : Fin 5}
    (h : ∀ x : Fin 5 → ZMod 2, x b0 = 0 → x b1 = 0 → x b2 = 0 → ∑ j, v j (ω 3) * x j = 0 →
      ∑ j, v j (ω 4) * x j = 0 → x = 0) :
    (headY v ω b0 b1 b2).det ≠ 0 := by
  intro hd
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  have c : ∀ i, ∑ j, headY v ω b0 b1 b2 i j * x j = 0 := fun i => congrFun hx i
  refine hx0 (h x ?_ ?_ ?_ ?_ ?_)
  · simpa [headY] using c 0
  · simpa [headY] using c 1
  · simpa [headY] using c 2
  · simpa [headY] using c 3
  · simpa [headY] using c 4

theorem perm_index_of_ne {ω : Equiv.Perm (Fin 5)} {i : Fin 5} (h1 : ω 1 ≠ ω i)
    (h2 : ω 2 ≠ ω i) : i = 0 ∨ i = 3 ∨ i = 4 := by
  have a : i ≠ 1 := fun h => h1 (congrArg ω h.symm)
  have b : i ≠ 2 := fun h => h2 (congrArg ω h.symm)
  rcases fin_five_cases i with h | h | h | h | h
  exacts [Or.inl h, absurd h a, absurd h b, Or.inr (Or.inl h), Or.inr (Or.inr h)]

/-- The second vector `J` (row `s`) against `J + e_(ω 2)`: `headX` is invertible when
`s ∉ {ω 1, ω 2}`. -/
theorem headX_oneZeroBasis_det_row {s : Fin 5} {ω : Equiv.Perm (Fin 5)} (h1 : ω 1 ≠ s)
    (h2 : ω 2 ≠ s) : (headX (oneZeroBasis s) ω (ω 2) s).det ≠ 0 := by
  obtain ⟨i, rfl⟩ := ω.surjective s
  rcases perm_index_of_ne h1 h2 with rfl | rfl | rfl
  · refine headX_det_of_kernel fun x hx2 hxs e3 e4 e0 => ?_
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (3 : Fin 5) ≠ 0)),
      sum_perm_five ω x] at e3
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (4 : Fin 5) ≠ 0)),
      sum_perm_five ω x] at e4
    rw [sum_oneZeroBasis_mul_self, sum_perm_five ω x] at e0
    have y3 : x (ω 3) = 0 := by linear_combination e3 - e0
    have y4 : x (ω 4) = 0 := by linear_combination e4 - e0
    have y1 : x (ω 1) = 0 := by linear_combination e0 - hxs - hx2 - y3 - y4
    exact eq_zero_of_perm hxs y1 hx2 y3 y4
  · refine headX_det_of_kernel fun x hx2 hxs e3 e4 e0 => ?_
    rw [sum_oneZeroBasis_mul_self, sum_perm_five ω x] at e3
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (4 : Fin 5) ≠ 3)),
      sum_perm_five ω x] at e4
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (0 : Fin 5) ≠ 3)),
      sum_perm_five ω x] at e0
    have y0 : x (ω 0) = 0 := by linear_combination e0 - e3
    have y4 : x (ω 4) = 0 := by linear_combination e4 - e3
    have y1 : x (ω 1) = 0 := by linear_combination e3 - y0 - hx2 - hxs - y4
    exact eq_zero_of_perm y0 y1 hx2 hxs y4
  · refine headX_det_of_kernel fun x hx2 hxs e3 e4 e0 => ?_
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (3 : Fin 5) ≠ 4)),
      sum_perm_five ω x] at e3
    rw [sum_oneZeroBasis_mul_self, sum_perm_five ω x] at e4
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (0 : Fin 5) ≠ 4)),
      sum_perm_five ω x] at e0
    have y0 : x (ω 0) = 0 := by linear_combination e0 - e4
    have y3 : x (ω 3) = 0 := by linear_combination e3 - e4
    have y1 : x (ω 1) = 0 := by linear_combination e4 - y0 - hx2 - y3 - hxs
    exact eq_zero_of_perm y0 y1 hx2 y3 hxs

/-- The second vector `J + e_(ω 1)` against `J + e_(ω 2)`: `headX` is invertible when
`s ∉ {ω 1, ω 2}`. -/
theorem headX_oneZeroBasis_det_one {s : Fin 5} {ω : Equiv.Perm (Fin 5)} (h1 : ω 1 ≠ s)
    (h2 : ω 2 ≠ s) : (headX (oneZeroBasis s) ω (ω 2) (ω 1)).det ≠ 0 := by
  obtain ⟨i, rfl⟩ := ω.surjective s
  rcases perm_index_of_ne h1 h2 with rfl | rfl | rfl
  · refine headX_det_of_kernel fun x hx2 hx1 e3 e4 e0 => ?_
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (3 : Fin 5) ≠ 0)),
      sum_perm_five ω x] at e3
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (4 : Fin 5) ≠ 0)),
      sum_perm_five ω x] at e4
    rw [sum_oneZeroBasis_mul_self, sum_perm_five ω x] at e0
    have y3 : x (ω 3) = 0 := by linear_combination e3 - e0
    have y4 : x (ω 4) = 0 := by linear_combination e4 - e0
    have y0 : x (ω 0) = 0 := by linear_combination e0 - hx1 - hx2 - y3 - y4
    exact eq_zero_of_perm y0 hx1 hx2 y3 y4
  · refine headX_det_of_kernel fun x hx2 hx1 e3 e4 e0 => ?_
    rw [sum_oneZeroBasis_mul_self, sum_perm_five ω x] at e3
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (4 : Fin 5) ≠ 3)),
      sum_perm_five ω x] at e4
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (0 : Fin 5) ≠ 3)),
      sum_perm_five ω x] at e0
    have y0 : x (ω 0) = 0 := by linear_combination e0 - e3
    have y4 : x (ω 4) = 0 := by linear_combination e4 - e3
    have y3 : x (ω 3) = 0 := by linear_combination e3 - y0 - hx1 - hx2 - y4
    exact eq_zero_of_perm y0 hx1 hx2 y3 y4
  · refine headX_det_of_kernel fun x hx2 hx1 e3 e4 e0 => ?_
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (3 : Fin 5) ≠ 4)),
      sum_perm_five ω x] at e3
    rw [sum_oneZeroBasis_mul_self, sum_perm_five ω x] at e4
    rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (0 : Fin 5) ≠ 4)),
      sum_perm_five ω x] at e0
    have y0 : x (ω 0) = 0 := by linear_combination e0 - e4
    have y3 : x (ω 3) = 0 := by linear_combination e3 - e4
    have y4 : x (ω 4) = 0 := by linear_combination e4 - y0 - hx1 - hx2 - y3
    exact eq_zero_of_perm y0 hx1 hx2 y3 y4

/-- The second vector `J + e_(ω 0)` against `J + e_(ω 2)` when `J` sits at `ω 1`. -/
theorem headX_oneZeroBasis_det_zero (ω : Equiv.Perm (Fin 5)) :
    (headX (oneZeroBasis (ω 1)) ω (ω 2) (ω 0)).det ≠ 0 := by
  refine headX_det_of_kernel fun x hx2 hx0 e3 e4 e0 => ?_
  rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (3 : Fin 5) ≠ 1)),
    sum_perm_five ω x] at e3
  rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (4 : Fin 5) ≠ 1)),
    sum_perm_five ω x] at e4
  rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (0 : Fin 5) ≠ 1)),
    sum_perm_five ω x] at e0
  have hS : x (ω 0) + x (ω 1) + x (ω 2) + x (ω 3) + x (ω 4) = 0 := by
    linear_combination e0 - hx0
  have y3 : x (ω 3) = 0 := by linear_combination e3 - hS
  have y4 : x (ω 4) = 0 := by linear_combination e4 - hS
  have y1 : x (ω 1) = 0 := by linear_combination hS - hx0 - hx2 - y3 - y4
  exact eq_zero_of_perm hx0 y1 hx2 y3 y4

/-- The second vector `J + e_(ω 3)` against `J + e_(ω 2)` when `J` sits at `ω 1`. -/
theorem headX_oneZeroBasis_det_three (ω : Equiv.Perm (Fin 5)) :
    (headX (oneZeroBasis (ω 1)) ω (ω 2) (ω 3)).det ≠ 0 := by
  refine headX_det_of_kernel fun x hx2 hx3 e3 e4 e0 => ?_
  rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (3 : Fin 5) ≠ 1)),
    sum_perm_five ω x] at e3
  rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (4 : Fin 5) ≠ 1)),
    sum_perm_five ω x] at e4
  rw [sum_oneZeroBasis_mul_of_ne x (ω.injective.ne (by decide : (0 : Fin 5) ≠ 1)),
    sum_perm_five ω x] at e0
  have hS : x (ω 0) + x (ω 1) + x (ω 2) + x (ω 3) + x (ω 4) = 0 := by
    linear_combination e3 - hx3
  have y0 : x (ω 0) = 0 := by linear_combination e0 - hS
  have y4 : x (ω 4) = 0 := by linear_combination e4 - hS
  have y1 : x (ω 1) = 0 := by linear_combination hS - y0 - hx2 - hx3 - y4
  exact eq_zero_of_perm y0 y1 hx2 hx3 y4

/-- `headY` of `oneZeroBasis s` with the vectors `J + e_(ω 2)`, `J + e_(ω 3)` and a third
vector of row `ω 0` or `ω 1` is invertible when `s ∉ {ω 3, ω 4}`. -/
theorem headY_oneZeroBasis_det {s b1 : Fin 5} {ω : Equiv.Perm (Fin 5)} (h3 : ω 3 ≠ s)
    (h4 : ω 4 ≠ s) (hb : b1 = ω 0 ∨ b1 = ω 1) :
    (headY (oneZeroBasis s) ω (ω 2) b1 (ω 3)).det ≠ 0 := by
  refine headY_det_of_kernel fun x hx2 hxb hx3 e3 e4 => ?_
  rw [sum_oneZeroBasis_mul_of_ne x h3, sum_perm_five ω x] at e3
  rw [sum_oneZeroBasis_mul_of_ne x h4, sum_perm_five ω x] at e4
  have hS : x (ω 0) + x (ω 1) + x (ω 2) + x (ω 3) + x (ω 4) = 0 := by
    linear_combination e3 - hx3
  have y4 : x (ω 4) = 0 := by linear_combination e4 - hS
  rcases hb with rfl | rfl
  · have y1 : x (ω 1) = 0 := by linear_combination hS - hxb - hx2 - hx3 - y4
    exact eq_zero_of_perm hxb y1 hx2 hx3 y4
  · have y0 : x (ω 0) = 0 := by linear_combination hS - hxb - hx2 - hx3 - y4
    exact eq_zero_of_perm y0 hxb hx2 hx3 y4

/-- The conditions on `v` of a head against `oneZeroBasis s` in the orientation
`(oneZeroBasis s, v)`: `ω 2 ≠ s`; `v b0` vanishes at `ω 2` and at exactly one of `ω 0, ω 1`;
`v b1` on `ω 1, ω 2, ω 3` is `100`, `011` or `111` when `ω 1 ≠ s`, and `100`, `011` or `010`
when `ω 1 = s`; `v b2` is `1, 0` on `ω 2, ω 3`; `headY` is invertible (the two other vectors of
`v` independent on `ω 3, ω 4`). -/
def IsVHead (s : Fin 5) (v : Matrix (Fin 5) (Fin 5) (ZMod 2)) (ω : Equiv.Perm (Fin 5))
    (b0 b1 b2 : Fin 5) : Prop :=
  ω 2 ≠ s ∧ v b0 (ω 2) = 0 ∧ v b0 (ω 0) + v b0 (ω 1) = 1 ∧
    (ω 1 ≠ s → v b1 (ω 2) = v b1 (ω 3) ∧ (v b1 (ω 1) = 1 ∨ v b1 (ω 2) = 1)) ∧
    (ω 1 = s → (v b1 (ω 2) = v b1 (ω 3) ∧ v b1 (ω 1) + v b1 (ω 2) = 1) ∨
      (v b1 (ω 1) = 0 ∧ v b1 (ω 2) = 1 ∧ v b1 (ω 3) = 0)) ∧
    v b2 (ω 2) = 1 ∧ v b2 (ω 3) = 0 ∧ (headY v ω b0 b1 b2).det ≠ 0

/-- **The `u`-side of a head against `oneZeroBasis s` in closed form.** The conditions on `v`
give a head with `J + e_(ω 2)` in column `0`; the second vector is `J + e_(ω 1)` or `J` when
`ω 1 ≠ s`, and `J + e_(ω 0)` or `J + e_(ω 3)` when `ω 1 = s`. -/
theorem isHead_of_isVHead {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω : Equiv.Perm (Fin 5)} {b0 b1 b2 : Fin 5} (h : IsVHead s v ω b0 b1 b2) :
    ∃ a1, IsHead (oneZeroBasis s) v ω (ω 2) a1 b0 b1 b2 := by
  obtain ⟨h2, hy0, hy01, hV, hV', hy2, hy2', hY⟩ := h
  have n01 : ω 0 ≠ ω 1 := ω.injective.ne (by decide)
  have n02 : ω 0 ≠ ω 2 := ω.injective.ne (by decide)
  have n03 : ω 0 ≠ ω 3 := ω.injective.ne (by decide)
  have n12 : ω 1 ≠ ω 2 := ω.injective.ne (by decide)
  have n13 : ω 1 ≠ ω 3 := ω.injective.ne (by decide)
  have n20 : ω 2 ≠ ω 0 := ω.injective.ne (by decide)
  have n21 : ω 2 ≠ ω 1 := ω.injective.ne (by decide)
  have n31 : ω 3 ≠ ω 1 := ω.injective.ne (by decide)
  have n32 : ω 3 ≠ ω 2 := ω.injective.ne (by decide)
  have h0 : oneZeroBasis s (ω 2) (ω 0) * v b0 (ω 1) +
      oneZeroBasis s (ω 2) (ω 1) * v b0 (ω 0) = 1 := by
    rw [oneZeroBasis_of_ne n20, oneZeroBasis_of_ne n21, one_mul, one_mul, add_comm]
    exact hy01
  by_cases h1 : ω 1 = s
  · subst h1
    rcases hV' rfl with ⟨he, hs1⟩ | ⟨c1, c2, c3⟩
    · refine ⟨ω 0, oneZeroBasis_self h2, hy0, h0, ?_, ?_, hy2, hy2',
        headX_oneZeroBasis_det_zero ω, hY⟩
      · rw [oneZeroBasis_of_ne n01, oneZeroBasis_of_ne n02, one_mul, one_mul, add_comm]
        exact hs1
      · rw [oneZeroBasis_of_ne n02, oneZeroBasis_of_ne n03, one_mul, one_mul, he]
        exact CharTwo.add_self_eq_zero _
    · refine ⟨ω 3, oneZeroBasis_self h2, hy0, h0, ?_, ?_, hy2, hy2',
        headX_oneZeroBasis_det_three ω, hY⟩
      · rw [oneZeroBasis_of_ne n31, oneZeroBasis_of_ne n32, c1, c2]
        decide
      · rw [oneZeroBasis_of_ne n32, oneZeroBasis_self n31, c2, c3]
        decide
  · obtain ⟨he, hor⟩ := hV h1
    by_cases hb : v b1 (ω 1) = 1
    · refine ⟨ω 1, oneZeroBasis_self h2, hy0, h0, ?_, ?_, hy2, hy2',
        headX_oneZeroBasis_det_one h1 h2, hY⟩
      · rw [oneZeroBasis_self h1, oneZeroBasis_of_ne n12, hb, zero_mul, zero_add, one_mul]
      · rw [oneZeroBasis_of_ne n12, oneZeroBasis_of_ne n13, one_mul, one_mul, he]
        exact CharTwo.add_self_eq_zero _
    · have hb0 : v b1 (ω 1) = 0 := zmod_two_eq_zero_of_ne_one _ hb
      have hb2 : v b1 (ω 2) = 1 := hor.resolve_left hb
      refine ⟨s, oneZeroBasis_self h2, hy0, h0, ?_, ?_, hy2, hy2',
        headX_oneZeroBasis_det_row h1 h2, hY⟩
      · rw [oneZeroBasis_row_self, oneZeroBasis_row_self, hb2, hb0]
        decide
      · rw [oneZeroBasis_row_self, oneZeroBasis_row_self, one_mul, one_mul, he]
        exact CharTwo.add_self_eq_zero _

/-- **The conditions on `v` give a design** with `oneZeroBasis s`, in both orders. -/
theorem twoFreeAt_of_isVHead {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω : Equiv.Perm (Fin 5)} {b0 b1 b2 : Fin 5} (h : IsVHead s v ω b0 b1 b2) :
    TwoFreeAt (oneZeroBasis s) v ∧ TwoFreeAt v (oneZeroBasis s) := by
  obtain ⟨a1, ha⟩ := isHead_of_isVHead h
  have h' : TwoFreeAt (oneZeroBasis s) v := twoFreeAt_of_isHead_or (Or.inl ha)
  exact ⟨h', twoFreeAt_swap h'⟩

/-- On the patterns `100`, `011` of `v b1` the only condition on `s` is `ω 2 ≠ s`. -/
theorem isVHead_of_core {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω : Equiv.Perm (Fin 5)} {b0 b1 b2 : Fin 5} (h2 : ω 2 ≠ s) (hy0 : v b0 (ω 2) = 0)
    (hy01 : v b0 (ω 0) + v b0 (ω 1) = 1) (he : v b1 (ω 2) = v b1 (ω 3))
    (hs1 : v b1 (ω 1) + v b1 (ω 2) = 1) (hy2 : v b2 (ω 2) = 1) (hy2' : v b2 (ω 3) = 0)
    (hY : (headY v ω b0 b1 b2).det ≠ 0) : IsVHead s v ω b0 b1 b2 := by
  refine ⟨h2, hy0, hy01, fun _ => ⟨he, ?_⟩, fun _ => Or.inl ⟨he, hs1⟩, hy2, hy2', hY⟩
  by_cases hb : v b1 (ω 1) = 1
  · exact Or.inl hb
  · rw [zmod_two_eq_zero_of_ne_one _ hb, zero_add] at hs1
    exact Or.inr hs1

/-- The conditions on `v` of a head against `oneZeroBasis s` in the orientation
`(v, oneZeroBasis s)`: `s` is `ω 0` or `ω 1`; `v a0` vanishes at `ω 2` and at exactly one of
`ω 0, ω 1`; `v a1` on `ω 1, ω 2, ω 3` is `100` or `011`, or `111` when `s = ω 0`; `headX` of
`v` is invertible. -/
def IsUHead (s : Fin 5) (v : Matrix (Fin 5) (Fin 5) (ZMod 2)) (ω : Equiv.Perm (Fin 5))
    (a0 a1 : Fin 5) : Prop :=
  (s = ω 0 ∨ s = ω 1) ∧ v a0 (ω 2) = 0 ∧ v a0 (ω 0) + v a0 (ω 1) = 1 ∧
    ((v a1 (ω 2) = v a1 (ω 3) ∧ v a1 (ω 1) + v a1 (ω 2) = 1) ∨
      (s = ω 0 ∧ v a1 (ω 1) = 1 ∧ v a1 (ω 2) = 1 ∧ v a1 (ω 3) = 1)) ∧
    (headX v ω a0 a1).det ≠ 0

/-- **The other orientation in closed form.** The conditions on `v` give a head of
`(v, oneZeroBasis s)` with `J + e_(ω 2)`, then `J` or `J + e_(ω 1)`, then `J + e_(ω 3)` on
the side of `oneZeroBasis s`. -/
theorem isHead_of_isUHead {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω : Equiv.Perm (Fin 5)} {a0 a1 : Fin 5} (h : IsUHead s v ω a0 a1) :
    ∃ b1, IsHead v (oneZeroBasis s) ω a0 a1 (ω 2) b1 (ω 3) := by
  obtain ⟨hs, hx0, hx01, hx1, hX⟩ := h
  have n12 : ω 1 ≠ ω 2 := ω.injective.ne (by decide)
  have n13 : ω 1 ≠ ω 3 := ω.injective.ne (by decide)
  have n20 : ω 2 ≠ ω 0 := ω.injective.ne (by decide)
  have n21 : ω 2 ≠ ω 1 := ω.injective.ne (by decide)
  have n32 : ω 3 ≠ ω 2 := ω.injective.ne (by decide)
  have n2 : ω 2 ≠ s := by
    rcases hs with rfl | rfl
    · exact n20
    · exact n21
  have n3 : ω 3 ≠ s := by
    rcases hs with rfl | rfl
    · exact ω.injective.ne (by decide)
    · exact ω.injective.ne (by decide)
  have n4 : ω 4 ≠ s := by
    rcases hs with rfl | rfl
    · exact ω.injective.ne (by decide)
    · exact ω.injective.ne (by decide)
  have h0 : v a0 (ω 0) * oneZeroBasis s (ω 2) (ω 1) +
      v a0 (ω 1) * oneZeroBasis s (ω 2) (ω 0) = 1 := by
    rw [oneZeroBasis_of_ne n21, oneZeroBasis_of_ne n20, mul_one, mul_one]
    exact hx01
  rcases hx1 with ⟨he, hs1⟩ | ⟨hs0, c1, c2, c3⟩
  · refine ⟨s, hx0, oneZeroBasis_self n2, h0, ?_, ?_, oneZeroBasis_of_ne n32,
      oneZeroBasis_self n3, hX, headY_oneZeroBasis_det n3 n4 hs⟩
    · rw [oneZeroBasis_row_self, oneZeroBasis_row_self, mul_one, mul_one]
      exact hs1
    · rw [oneZeroBasis_row_self, oneZeroBasis_row_self, mul_one, mul_one, he]
      exact CharTwo.add_self_eq_zero _
  · have n1 : ω 1 ≠ s := by
      rw [hs0]
      exact ω.injective.ne (by decide)
    refine ⟨ω 1, hx0, oneZeroBasis_self n2, h0, ?_, ?_, oneZeroBasis_of_ne n32,
      oneZeroBasis_self n3, hX, headY_oneZeroBasis_det n3 n4 (Or.inr rfl)⟩
    · rw [oneZeroBasis_of_ne n12, oneZeroBasis_self n1, c1, c2]
      decide
    · rw [oneZeroBasis_of_ne n13, oneZeroBasis_of_ne n12, c2, c3]
      decide

/-- **The other orientation gives a design** with `oneZeroBasis s`, in both orders. -/
theorem twoFreeAt_of_isUHead {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω : Equiv.Perm (Fin 5)} {a0 a1 : Fin 5} (h : IsUHead s v ω a0 a1) :
    TwoFreeAt (oneZeroBasis s) v ∧ TwoFreeAt v (oneZeroBasis s) := by
  obtain ⟨b1, hb⟩ := isHead_of_isUHead h
  have h' : TwoFreeAt (oneZeroBasis s) v := twoFreeAt_of_isHead_or (Or.inr hb)
  exact ⟨h', twoFreeAt_swap h'⟩

/-- The conditions hold on `forcedV` against `oneZeroBasis 4`. -/
theorem isVHead_forcedV : IsVHead 4 forcedV (Equiv.addRight 4) 4 3 1 :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, forced_headY⟩

theorem twoFreeAt_oneZeroBasis_forcedV : TwoFreeAt (oneZeroBasis 4) forcedV :=
  (twoFreeAt_of_isVHead isVHead_forcedV).1

/-- The basis `J + e₁ + e₂, e₂ + e₃ + e₄, e₁, e₃, e₄` of `𝔽₂⁵`, as rows. -/
def threeUnitBasis : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 0, 0, 1, 1; 0, 0, 1, 1, 1; 0, 1, 0, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

theorem threeUnitBasis_det : threeUnitBasis.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![1, 0, 0, 1, 1; 0, 0, 1, 0, 0; 0, 1, 0, 1, 1;
    0, 0, 0, 1, 0; 0, 0, 0, 0, 1]) (by decide)

theorem hasTwoZeros_threeUnitBasis : HasTwoZeros threeUnitBasis :=
  ⟨0, 1, 2, by decide, by decide, by decide⟩

theorem threeUnitBasis_headY_left :
    (headY threeUnitBasis (Equiv.swap (0 : Fin 5) 4 * Equiv.swap 4 3 * Equiv.swap 3 1)
      4 0 1).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0;
    0, 1, 1, 0, 1; 1, 0, 0, 0, 0]) (by decide)

theorem threeUnitBasis_headY_right :
    (headY threeUnitBasis (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 4 * Equiv.swap 4 3)
      4 1 0).det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![0, 0, 1, 0, 0; 0, 1, 0, 0, 0; 0, 0, 0, 1, 0;
    0, 1, 1, 0, 1; 1, 0, 0, 0, 0]) (by decide)

/-- **Every `s` has a head of `threeUnitBasis`**, with `e₄` in column `0`: at the coordinate
order `4, 0, 2, 1, 3` for `s ≠ 2` and at `2, 4, 0, 1, 3` for `s = 2`. -/
theorem exists_isVHead_threeUnitBasis (s : Fin 5) :
    ∃ (ω : Equiv.Perm (Fin 5)) (b0 b1 b2 : Fin 5), IsVHead s threeUnitBasis ω b0 b1 b2 := by
  by_cases hs : s = 2
  · subst hs
    exact ⟨Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 4 * Equiv.swap 4 3, 4, 1, 0,
      isVHead_of_core (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) threeUnitBasis_headY_right⟩
  · have h2 : (Equiv.swap (0 : Fin 5) 4 * Equiv.swap 4 3 * Equiv.swap 3 1 : Equiv.Perm (Fin 5))
        2 ≠ s := by
      intro h
      apply hs
      rw [← h]
      decide
    exact ⟨Equiv.swap (0 : Fin 5) 4 * Equiv.swap 4 3 * Equiv.swap 3 1, 4, 0, 1,
      isVHead_of_core h2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) threeUnitBasis_headY_left⟩

theorem twoFreeAt_oneZeroBasis_threeUnitBasis (s : Fin 5) :
    TwoFreeAt (oneZeroBasis s) threeUnitBasis := by
  obtain ⟨ω, b0, b1, b2, h⟩ := exists_isVHead_threeUnitBasis s
  exact (twoFreeAt_of_isVHead h).1

end RotaBinary
