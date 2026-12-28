import RotaBinary.OneZeroClass

/-!
# Heads read from minors of the basis

`headY v ω b0 b1 b2` has three indicator rows. When `b0, b1, b2` are the first three values of
a bijection `ρ` of the rows, its kernel is the kernel of the `2 × 2` block of the rows
`ρ 3, ρ 4` of `v` on the coordinates `ω 3, ω 4`, so a minor equal to one makes it invertible
(`det_headY_ne_zero_of_minor`). In the same way `headX v ω (ρ 0) (ρ 1)` is invertible when the
`3 × 3` block of the rows `ρ 2, ρ 3, ρ 4` on `ω 3, ω 4, ω 0` has zero kernel
(`det_headX_ne_zero_of_kernel`).

The coordinate `s` enters `IsVHead s` only through `ω 1` and `ω 2`: when `s` is `ω 0`, `ω 3`
or `ω 4`, the conditions are `v (ρ 0)` vanishing at `ω 2` with sum one on `ω 0, ω 1`;
`v (ρ 1)` equal to `100`, `011` or `111` on `ω 1, ω 2, ω 3`; `v (ρ 2)` equal to `1, 0` on
`ω 2, ω 3`; and the minor of `ρ 3, ρ 4` on `ω 3, ω 4` equal to one (`isVHead_of_free`). With
`ω 0 = s` the same rows with the block of `ρ 2, ρ 3, ρ 4` on `ω 3, ω 4, s` of zero kernel give
a U-head (`isUHead_of_seed`). The basis `pivotObstructionBasis` has a head at `s = 0` through
`J + e₀ + e₁` (`hasVOrUHead_pivotObstructionBasis`).

## decide sites

The arithmetic of `ZMod 2` (`two_eq_zero_zmod`), inequalities between values of a bijection
at fixed points of `Fin 5`; on the fixed basis `pivotObstructionBasis` only: its entries, the two
fixed bijections `pivotObstructionOrder`, `pivotObstructionRows`, its zero pattern and the
product with its left inverse.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

theorem two_eq_zero_zmod : (2 : ZMod 2) = 0 := by
  decide

/-- A column sum of `v` read along a bijection of the rows. -/
theorem sum_rows_perm (ρ : Equiv.Perm (Fin 5)) (v : Matrix (Fin 5) (Fin 5) (ZMod 2)) (k : Fin 5)
    (x : Fin 5 → ZMod 2) :
    ∑ j, v j k * x j = v (ρ 0) k * x (ρ 0) + v (ρ 1) k * x (ρ 1) + v (ρ 2) k * x (ρ 2) +
      v (ρ 3) k * x (ρ 3) + v (ρ 4) k * x (ρ 4) := by
  rw [← Equiv.sum_comp ρ (fun j => v j k * x j), Fin.sum_univ_five]

/-- A `2 × 2` system over `ZMod 2` with determinant one has only the zero solution. -/
theorem eq_zero_of_minor {a b c d x y : ZMod 2} (h : a * d + b * c = 1)
    (e1 : a * x + c * y = 0) (e2 : b * x + d * y = 0) : x = 0 ∧ y = 0 := by
  have h2 := two_eq_zero_zmod
  constructor
  · linear_combination d * e1 + c * e2 - x * h - c * d * y * h2
  · linear_combination a * e2 + b * e1 - y * h - a * b * x * h2

/-- **`headY` through a minor.** The indicator rows of `ρ 0, ρ 1, ρ 2` and a minor one of the
rows `ρ 3, ρ 4` on `ω 3, ω 4` make `headY` invertible. -/
theorem det_headY_ne_zero_of_minor {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω ρ : Equiv.Perm (Fin 5)}
    (h : v (ρ 3) (ω 3) * v (ρ 4) (ω 4) + v (ρ 3) (ω 4) * v (ρ 4) (ω 3) = 1) :
    (headY v ω (ρ 0) (ρ 1) (ρ 2)).det ≠ 0 := by
  refine headY_det_of_kernel fun x h0 h1 h2 e3 e4 => ?_
  rw [sum_rows_perm ρ v (ω 3) x, h0, h1, h2] at e3
  rw [sum_rows_perm ρ v (ω 4) x, h0, h1, h2] at e4
  simp only [mul_zero, zero_add] at e3 e4
  obtain ⟨y3, y4⟩ := eq_zero_of_minor h e3 e4
  exact eq_zero_of_perm h0 h1 h2 y3 y4

/-- **`headX` through a block.** The indicator rows of `ρ 0, ρ 1` and a block of the rows
`ρ 2, ρ 3, ρ 4` on `ω 3, ω 4, ω 0` with zero kernel make `headX` invertible. -/
theorem det_headX_ne_zero_of_kernel {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω ρ : Equiv.Perm (Fin 5)}
    (h : ∀ x2 x3 x4 : ZMod 2,
      v (ρ 2) (ω 3) * x2 + v (ρ 3) (ω 3) * x3 + v (ρ 4) (ω 3) * x4 = 0 →
      v (ρ 2) (ω 4) * x2 + v (ρ 3) (ω 4) * x3 + v (ρ 4) (ω 4) * x4 = 0 →
      v (ρ 2) (ω 0) * x2 + v (ρ 3) (ω 0) * x3 + v (ρ 4) (ω 0) * x4 = 0 →
      x2 = 0 ∧ x3 = 0 ∧ x4 = 0) :
    (headX v ω (ρ 0) (ρ 1)).det ≠ 0 := by
  refine headX_det_of_kernel fun x h0 h1 e3 e4 e0 => ?_
  rw [sum_rows_perm ρ v (ω 3) x, h0, h1] at e3
  rw [sum_rows_perm ρ v (ω 4) x, h0, h1] at e4
  rw [sum_rows_perm ρ v (ω 0) x, h0, h1] at e0
  simp only [mul_zero, zero_add] at e3 e4 e0
  obtain ⟨y2, y3, y4⟩ := h (x (ρ 2)) (x (ρ 3)) (x (ρ 4)) e3 e4 e0
  exact eq_zero_of_perm h0 h1 y2 y3 y4

/-- **A V-head with `s` outside `ω 1, ω 2`.** No condition on `s` remains. -/
theorem isVHead_of_free {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω ρ : Equiv.Perm (Fin 5)} (h1 : ω 1 ≠ s) (h2 : ω 2 ≠ s) (hw2 : v (ρ 0) (ω 2) = 0)
    (hw : v (ρ 0) (ω 0) + v (ρ 0) (ω 1) = 1) (hb : v (ρ 1) (ω 2) = v (ρ 1) (ω 3))
    (hb' : v (ρ 1) (ω 1) = 1 ∨ v (ρ 1) (ω 2) = 1) (hc2 : v (ρ 2) (ω 2) = 1)
    (hc3 : v (ρ 2) (ω 3) = 0)
    (hm : v (ρ 3) (ω 3) * v (ρ 4) (ω 4) + v (ρ 3) (ω 4) * v (ρ 4) (ω 3) = 1) :
    IsVHead s v ω (ρ 0) (ρ 1) (ρ 2) :=
  ⟨h2, hw2, hw, fun _ => ⟨hb, hb'⟩, fun h => absurd h h1, hc2, hc3,
    det_headY_ne_zero_of_minor hm⟩

/-- **A V-head with `s` as its first coordinate.** -/
theorem isVHead_of_seed {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω ρ : Equiv.Perm (Fin 5)} (hs : ω 0 = s) (hw2 : v (ρ 0) (ω 2) = 0)
    (hw : v (ρ 0) s + v (ρ 0) (ω 1) = 1) (hb : v (ρ 1) (ω 2) = v (ρ 1) (ω 3))
    (hb' : v (ρ 1) (ω 1) = 1 ∨ v (ρ 1) (ω 2) = 1) (hc2 : v (ρ 2) (ω 2) = 1)
    (hc3 : v (ρ 2) (ω 3) = 0)
    (hm : v (ρ 3) (ω 3) * v (ρ 4) (ω 4) + v (ρ 3) (ω 4) * v (ρ 4) (ω 3) = 1) :
    IsVHead s v ω (ρ 0) (ρ 1) (ρ 2) := by
  subst hs
  exact isVHead_of_free (ω.injective.ne (by decide)) (ω.injective.ne (by decide)) hw2 hw hb hb'
    hc2 hc3 hm

/-- **A U-head with `s` as its first coordinate.** The pattern `111` of `v (ρ 1)` is admitted
because `s = ω 0`. -/
theorem isUHead_of_seed {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω ρ : Equiv.Perm (Fin 5)} (hs : ω 0 = s) (hw2 : v (ρ 0) (ω 2) = 0)
    (hw : v (ρ 0) s + v (ρ 0) (ω 1) = 1) (hb : v (ρ 1) (ω 2) = v (ρ 1) (ω 3))
    (hb' : v (ρ 1) (ω 1) = 1 ∨ v (ρ 1) (ω 2) = 1)
    (hX : ∀ x2 x3 x4 : ZMod 2,
      v (ρ 2) (ω 3) * x2 + v (ρ 3) (ω 3) * x3 + v (ρ 4) (ω 3) * x4 = 0 →
      v (ρ 2) (ω 4) * x2 + v (ρ 3) (ω 4) * x3 + v (ρ 4) (ω 4) * x4 = 0 →
      v (ρ 2) (ω 0) * x2 + v (ρ 3) (ω 0) * x3 + v (ρ 4) (ω 0) * x4 = 0 →
      x2 = 0 ∧ x3 = 0 ∧ x4 = 0) :
    IsUHead s v ω (ρ 0) (ρ 1) := by
  subst hs
  refine ⟨Or.inl rfl, hw2, hw, ?_, det_headX_ne_zero_of_kernel hX⟩
  by_cases h1 : v (ρ 1) (ω 1) = 1 <;> by_cases h2 : v (ρ 1) (ω 2) = 1
  · exact Or.inr ⟨rfl, h1, h2, hb.symm.trans h2⟩
  · rw [zmod_two_eq_zero_of_ne_one _ h2] at hb ⊢
    exact Or.inl ⟨hb, by rw [h1]; decide⟩
  · rw [zmod_two_eq_zero_of_ne_one _ h1]
    exact Or.inl ⟨hb, by rw [h2]; decide⟩
  · exact absurd hb' (by rintro (h | h) <;> contradiction)

/-- A seed with `s` as the first coordinate gives a head of `v` at `s`. -/
theorem hasVOrUHead_of_seed {s : Fin 5} {v : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    {ω ρ : Equiv.Perm (Fin 5)} (hs : ω 0 = s) (hw2 : v (ρ 0) (ω 2) = 0)
    (hw : v (ρ 0) s + v (ρ 0) (ω 1) = 1) (hb : v (ρ 1) (ω 2) = v (ρ 1) (ω 3))
    (hb' : v (ρ 1) (ω 1) = 1 ∨ v (ρ 1) (ω 2) = 1)
    (h : (v (ρ 2) (ω 2) = 1 ∧ v (ρ 2) (ω 3) = 0 ∧
        v (ρ 3) (ω 3) * v (ρ 4) (ω 4) + v (ρ 3) (ω 4) * v (ρ 4) (ω 3) = 1) ∨
      ∀ x2 x3 x4 : ZMod 2,
        v (ρ 2) (ω 3) * x2 + v (ρ 3) (ω 3) * x3 + v (ρ 4) (ω 3) * x4 = 0 →
        v (ρ 2) (ω 4) * x2 + v (ρ 3) (ω 4) * x3 + v (ρ 4) (ω 4) * x4 = 0 →
        v (ρ 2) (ω 0) * x2 + v (ρ 3) (ω 0) * x3 + v (ρ 4) (ω 0) * x4 = 0 →
        x2 = 0 ∧ x3 = 0 ∧ x4 = 0) :
    HasVOrUHead s v := by
  rcases h with ⟨hc2, hc3, hm⟩ | hX
  · exact Or.inl ⟨ω, ρ 0, ρ 1, ρ 2, isVHead_of_seed hs hw2 hw hb hb' hc2 hc3 hm⟩
  · exact Or.inr ⟨ω, ρ 0, ρ 1, isUHead_of_seed hs hw2 hw hb hb' hX⟩

/-- The basis `J + e₁ + e₂, J + e₀, J + e₀ + e₄, J + e₀ + e₂, J + e₀ + e₁` of `𝔽₂⁵`, as rows;
its column `0` is the indicator of the first row. -/
def pivotObstructionBasis : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 0, 0, 1, 1; 0, 1, 1, 1, 1; 0, 1, 1, 1, 0; 0, 1, 0, 1, 1; 0, 0, 1, 1, 1]

theorem pivotObstructionBasis_det : pivotObstructionBasis.det ≠ 0 :=
  Matrix.det_ne_zero_of_left_inverse (B := !![1, 1, 0, 1, 1; 0, 1, 0, 0, 1; 0, 1, 0, 1, 0;
    0, 0, 1, 1, 1; 0, 1, 1, 0, 0]) (by decide)

theorem hasTwoZeros_pivotObstructionBasis : HasTwoZeros pivotObstructionBasis :=
  ⟨0, 1, 2, by decide, by decide, by decide⟩

/-- The coordinates `0, 3, 1, 4, 2` of the head of `pivotObstructionBasis`. -/
def pivotObstructionOrder : Equiv.Perm (Fin 5) :=
  ⟨![0, 3, 1, 4, 2], ![0, 2, 4, 1, 3], fun i => by fin_cases i <;> rfl,
    fun i => by fin_cases i <;> rfl⟩

/-- The rows `4, 3, 2, 0, 1` of the head of `pivotObstructionBasis`. -/
def pivotObstructionRows : Equiv.Perm (Fin 5) :=
  ⟨![4, 3, 2, 0, 1], ![3, 4, 2, 1, 0], fun i => by fin_cases i <;> rfl,
    fun i => by fin_cases i <;> rfl⟩

/-- **The head of `pivotObstructionBasis` at `s = 0`**, through `J + e₀ + e₁` (row `4`). -/
theorem isVHead_pivotObstructionBasis :
    IsVHead 0 pivotObstructionBasis pivotObstructionOrder (pivotObstructionRows 0)
      (pivotObstructionRows 1) (pivotObstructionRows 2) :=
  isVHead_of_seed (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
    (by decide) (by decide) (by decide)

theorem hasVOrUHead_pivotObstructionBasis : HasVOrUHead 0 pivotObstructionBasis :=
  Or.inl ⟨_, _, _, _, isVHead_pivotObstructionBasis⟩

end RotaBinary
