import RotaBinary.PivotRow

/-!
# Fixed bases whose pivot row has weight four, three or one off `0`

For an invertible `v` over `𝔽₂` a row `w` with `v w 0 = 1` whose removal leaves the other rows
independent off the coordinate `0` exists by `exists_row_independent_off_zero`. A left inverse
`B` of `v` with `B 0 w = 1` gives this property directly
(`row_independent_off_zero_of_left_inverse`), since `B 0` is the expansion of `e₀` in the rows.

Three fixed bases, each with such a row `0` and a head at `s = 0`:

* `jPairBasis` with rows `J, J + e₀, e₁, e₂, e₃`; its row `0` is `J`. The head has `J` and
  `J + e₀` as the last two rows, whose minor on `ω 3 = 4, ω 4 = 0` is one.
* `jMinusFourBasis` with rows `J + e₄, e₁, e₂, e₃, e₄`; its row `0` has weight three off `0`
  and is the second row of the head, `111` on `ω 1, ω 2, ω 3 = 1, 2, 3`.
* `unitPairBasis` with rows `e₀ + e₄, e₁, e₂, e₃, e₁ + e₄`; its row `0` has weight one off
  `0`, the rows `e₁, e₂, e₃` vanish on the three pairs of `{1, 2, 3}` and no row other than row
  `0` vanishes on `{1, 2, 3}`. Row `0` is the second row of the head, `100` on `4, 2, 3`.

## decide sites

The entries of the three fixed bases and of their fixed left inverses, the products of each with
its left inverse, the fixed bijections of the three heads, and constants of `Fin 5`.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- **A left inverse with a one at `(0, w)` makes `w` a pivot row.** -/
theorem row_independent_off_zero_of_left_inverse {v B : Matrix (Fin 5) (Fin 5) (ZMod 2)}
    (h : B * v = 1) {w : Fin 5} (hw : B 0 w = 1) :
    ∀ x : Fin 5 → ZMod 2, x w = 0 → (∀ k, k ≠ 0 → (x ᵥ* v) k = 0) → x = 0 := by
  intro x hxw hx
  have hx' : x = (x ᵥ* v) ᵥ* B := by
    rw [vecMul_vecMul, mul_eq_one_comm.mp h, vecMul_one]
  have hc : (x ᵥ* v) 0 = 0 := by
    have e : x w = ∑ j, (x ᵥ* v) j * B j w := congrFun hx' w
    rw [Fin.sum_univ_five, hx 1 (by decide), hx 2 (by decide), hx 3 (by decide),
      hx 4 (by decide), hw, hxw] at e
    linear_combination -e
  have hz : x ᵥ* v = 0 := by
    funext k
    by_cases hk : k = 0
    · rw [hk, hc, Pi.zero_apply]
    · rw [hx k hk, Pi.zero_apply]
  calc x = (x ᵥ* v) ᵥ* B := hx'
    _ = 0 ᵥ* B := by rw [hz]
    _ = 0 := zero_vecMul B

/-- The basis `J, J + e₀, e₁, e₂, e₃` of `𝔽₂⁵`, as rows. -/
def jPairBasis : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 1, 1, 1, 1; 0, 1, 1, 1, 1; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0]

/-- A left inverse of `jPairBasis`: `e₀ = J + (J + e₀)`, `e₄ = (J + e₀) + e₁ + e₂ + e₃`. -/
def jPairBasisInv : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 0, 1, 1, 1, 1]

theorem jPairBasisInv_mul : jPairBasisInv * jPairBasis = 1 := by
  decide

theorem jPairBasis_det : jPairBasis.det ≠ 0 :=
  det_ne_zero_of_left_inverse jPairBasisInv_mul

theorem hasTwoZeros_jPairBasis : HasTwoZeros jPairBasis :=
  ⟨2, 0, 2, by decide, by decide, by decide⟩

/-- Row `0` of `jPairBasis` is `J`, row `1` is `J + e₀`, and row `0` is a pivot row. -/
theorem jPairBasis_pivot : (∀ k, jPairBasis 0 k = 1) ∧
    (jPairBasis 1 0 = 0 ∧ ∀ k, k ≠ 0 → jPairBasis 1 k = 1) ∧
    ∀ x : Fin 5 → ZMod 2, x 0 = 0 → (∀ k, k ≠ 0 → (x ᵥ* jPairBasis) k = 0) → x = 0 :=
  ⟨by decide, by decide, row_independent_off_zero_of_left_inverse jPairBasisInv_mul (by decide)⟩

/-- The coordinates `1, 2, 3, 4, 0` of the head of `jPairBasis`. -/
def jPairOrder : Equiv.Perm (Fin 5) :=
  ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], fun i => by fin_cases i <;> rfl,
    fun i => by fin_cases i <;> rfl⟩

/-- The rows `2, 3, 4, 0, 1` of the head of `jPairBasis`. -/
def jPairRows : Equiv.Perm (Fin 5) :=
  ⟨![2, 3, 4, 0, 1], ![3, 4, 0, 1, 2], fun i => by fin_cases i <;> rfl,
    fun i => by fin_cases i <;> rfl⟩

theorem isVHead_jPairBasis :
    IsVHead 0 jPairBasis jPairOrder (jPairRows 0) (jPairRows 1) (jPairRows 2) :=
  isVHead_of_free (by decide) (by decide) (by decide) (by decide) (by decide)
    (Or.inl (by decide)) (by decide) (by decide) (by decide)

theorem hasVOrUHead_jPairBasis : HasVOrUHead 0 jPairBasis :=
  Or.inl ⟨_, _, _, _, isVHead_jPairBasis⟩

/-- The basis `J + e₄, e₁, e₂, e₃, e₄` of `𝔽₂⁵`, as rows; it is its own inverse. -/
def jMinusFourBasis : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 1, 1, 1, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1]

theorem jMinusFourBasis_mul_self : jMinusFourBasis * jMinusFourBasis = 1 := by
  decide

theorem jMinusFourBasis_det : jMinusFourBasis.det ≠ 0 :=
  det_ne_zero_of_left_inverse jMinusFourBasis_mul_self

theorem hasTwoZeros_jMinusFourBasis : HasTwoZeros jMinusFourBasis :=
  ⟨1, 0, 2, by decide, by decide, by decide⟩

/-- Row `0` of `jMinusFourBasis` is `J + e₄` and is a pivot row. -/
theorem jMinusFourBasis_pivot : (jMinusFourBasis 0 4 = 0 ∧ ∀ k, k ≠ 4 → jMinusFourBasis 0 k = 1) ∧
    ∀ x : Fin 5 → ZMod 2, x 0 = 0 → (∀ k, k ≠ 0 → (x ᵥ* jMinusFourBasis) k = 0) → x = 0 :=
  ⟨by decide, row_independent_off_zero_of_left_inverse jMinusFourBasis_mul_self (by decide)⟩

/-- The coordinates `0, 1, 2, 3, 4` of the head of `jMinusFourBasis`. -/
def jMinusFourOrder : Equiv.Perm (Fin 5) :=
  ⟨![0, 1, 2, 3, 4], ![0, 1, 2, 3, 4], fun i => by fin_cases i <;> rfl,
    fun i => by fin_cases i <;> rfl⟩

/-- The rows `1, 0, 2, 3, 4` of the head of `jMinusFourBasis`. -/
def jMinusFourRows : Equiv.Perm (Fin 5) :=
  ⟨![1, 0, 2, 3, 4], ![1, 0, 2, 3, 4], fun i => by fin_cases i <;> rfl,
    fun i => by fin_cases i <;> rfl⟩

theorem isVHead_jMinusFourBasis :
    IsVHead 0 jMinusFourBasis jMinusFourOrder (jMinusFourRows 0) (jMinusFourRows 1)
      (jMinusFourRows 2) :=
  isVHead_of_seed (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
    (by decide) (by decide) (by decide)

theorem hasVOrUHead_jMinusFourBasis : HasVOrUHead 0 jMinusFourBasis :=
  Or.inl ⟨_, _, _, _, isVHead_jMinusFourBasis⟩

/-- The basis `e₀ + e₄, e₁, e₂, e₃, e₁ + e₄` of `𝔽₂⁵`, as rows. -/
def unitPairBasis : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 0, 0, 0, 1; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 1, 0, 0, 1]

/-- A left inverse of `unitPairBasis`: `e₀ = (e₀ + e₄) + e₁ + (e₁ + e₄)`, `e₄ = e₁ + (e₁ + e₄)`. -/
def unitPairBasisInv : Matrix (Fin 5) (Fin 5) (ZMod 2) :=
  !![1, 1, 0, 0, 1; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 1, 0, 0, 1]

theorem unitPairBasisInv_mul : unitPairBasisInv * unitPairBasis = 1 := by
  decide

theorem unitPairBasis_det : unitPairBasis.det ≠ 0 :=
  det_ne_zero_of_left_inverse unitPairBasisInv_mul

theorem hasTwoZeros_unitPairBasis : HasTwoZeros unitPairBasis :=
  ⟨1, 0, 2, by decide, by decide, by decide⟩

/-- Row `0` of `unitPairBasis` is `e₀ + e₄` and is a pivot row; the rows `3, 2, 1` vanish on
`{1, 2}`, `{1, 3}`, `{2, 3}`, and no row other than row `0` vanishes on `{1, 2, 3}`. -/
theorem unitPairBasis_pivot :
    (unitPairBasis 0 0 = 1 ∧ unitPairBasis 0 4 = 1 ∧ unitPairBasis 0 1 = 0 ∧
      unitPairBasis 0 2 = 0 ∧ unitPairBasis 0 3 = 0) ∧
    (unitPairBasis 3 1 = 0 ∧ unitPairBasis 3 2 = 0 ∧ unitPairBasis 2 1 = 0 ∧
      unitPairBasis 2 3 = 0 ∧ unitPairBasis 1 2 = 0 ∧ unitPairBasis 1 3 = 0) ∧
    (∀ i, i ≠ 0 → unitPairBasis i 1 = 1 ∨ unitPairBasis i 2 = 1 ∨ unitPairBasis i 3 = 1) ∧
    ∀ x : Fin 5 → ZMod 2, x 0 = 0 → (∀ k, k ≠ 0 → (x ᵥ* unitPairBasis) k = 0) → x = 0 :=
  ⟨by decide, by decide, by decide,
    row_independent_off_zero_of_left_inverse unitPairBasisInv_mul (by decide)⟩

/-- The coordinates `0, 4, 2, 3, 1` of the head of `unitPairBasis`. -/
def unitPairOrder : Equiv.Perm (Fin 5) :=
  ⟨![0, 4, 2, 3, 1], ![0, 4, 2, 3, 1], fun i => by fin_cases i <;> rfl,
    fun i => by fin_cases i <;> rfl⟩

/-- The rows `4, 0, 2, 1, 3` of the head of `unitPairBasis`. -/
def unitPairRows : Equiv.Perm (Fin 5) :=
  ⟨![4, 0, 2, 1, 3], ![1, 3, 2, 4, 0], fun i => by fin_cases i <;> rfl,
    fun i => by fin_cases i <;> rfl⟩

theorem isVHead_unitPairBasis :
    IsVHead 0 unitPairBasis unitPairOrder (unitPairRows 0) (unitPairRows 1) (unitPairRows 2) :=
  isVHead_of_seed (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))
    (by decide) (by decide) (by decide)

theorem hasVOrUHead_unitPairBasis : HasVOrUHead 0 unitPairBasis :=
  Or.inl ⟨_, _, _, _, isVHead_unitPairBasis⟩

end RotaBinary
