import RotaBinary.HeadSeed

/-!
# A row with value one at `0` whose removal keeps the rest independent off `0`

For an invertible `v` over `𝔽₂` the vector `α = e₀ ᵥ* v⁻¹` satisfies `α ᵥ* v = e₀`
(`exists_vecMul_eq_single_zero`). Since `(α ᵥ* v) 0 = 1`, some row `w` has `α w = 1` and
`v w 0 = 1`. For such a row the four other rows are independent on the coordinates other than
`0`: a combination `x` with `x w = 0` that vanishes off `0` is `0` or `e₀`, and `e₀` has the
unique expansion `α`, against `α w = 1` (`exists_row_independent_off_zero`). A head at `s = 0`
is sought through this row: with `ω 0 = 0`, the conditions of `isVHead_of_free` on the four
other rows read inside `𝔽₂⁴`, where these rows are a basis.

## decide sites

The two elements of `ZMod 2` and the products of two of them.
-/

set_option autoImplicit false

namespace RotaBinary

open Matrix

/-- The coordinate vector `e₀` is a combination of the rows of an invertible `v`. -/
theorem exists_vecMul_eq_single_zero {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} (hv : v.det ≠ 0) :
    ∃ α : Fin 5 → ZMod 2, α ᵥ* v = Pi.single 0 1 := by
  have hu : IsUnit v.det := isUnit_iff_ne_zero.mpr hv
  exact ⟨Pi.single 0 1 ᵥ* v⁻¹, by rw [vecMul_vecMul, nonsing_inv_mul v hu, vecMul_one]⟩

theorem mul_ne_zero_zmod_two {a b : ZMod 2} (h : a * b ≠ 0) : a = 1 ∧ b = 1 := by
  revert a b
  decide

theorem eq_zero_or_eq_one_zmod_two (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c
  decide

/-- **A row with value one at `0` whose removal keeps the other rows independent off `0`.** -/
theorem exists_row_independent_off_zero {v : Matrix (Fin 5) (Fin 5) (ZMod 2)} (hv : v.det ≠ 0) :
    ∃ w : Fin 5, v w 0 = 1 ∧
      ∀ x : Fin 5 → ZMod 2, x w = 0 → (∀ k, k ≠ 0 → (x ᵥ* v) k = 0) → x = 0 := by
  obtain ⟨α, hα⟩ := exists_vecMul_eq_single_zero hv
  have h0 : ∑ j, α j * v j 0 ≠ 0 := by
    have e := congrFun hα 0
    rw [Pi.single_eq_same] at e
    simp only [vecMul, dotProduct] at e
    rw [e]
    exact one_ne_zero
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨hαw, hvw⟩ := mul_ne_zero_zmod_two hw
  refine ⟨w, hvw, fun x hxw hx => ?_⟩
  have hinj : ∀ y : Fin 5 → ZMod 2, y ᵥ* v = 0 → y = 0 := by
    intro y hy
    by_contra hne
    exact hv (exists_vecMul_eq_zero_iff.mp ⟨y, hne, hy⟩)
  rcases eq_zero_or_eq_one_zmod_two ((x ᵥ* v) 0) with hc | hc
  · refine hinj x (funext fun k => ?_)
    by_cases hk : k = 0
    · rw [hk, hc, Pi.zero_apply]
    · rw [hx k hk, Pi.zero_apply]
  · have hxα : x ᵥ* v = α ᵥ* v := by
      rw [hα]
      funext k
      by_cases hk : k = 0
      · rw [hk, hc, Pi.single_eq_same]
      · rw [hx k hk, Pi.single_eq_of_ne hk]
    have hsub : x - α = 0 := hinj _ (by rw [sub_vecMul, hxα, sub_self])
    have hxa : x = α := sub_eq_zero.mp hsub
    rw [hxa] at hxw
    rw [hxw] at hαw
    exact absurd hαw zero_ne_one

end RotaBinary
