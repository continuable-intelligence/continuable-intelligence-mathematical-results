import FoguelHankel.Order

set_option autoImplicit false

/-!
# The main theorem
-/

namespace FoguelHankel

theorem main : Statement := by
  refine ⟨fun H _ _ _ C hC L α hL hα => upper hC hL hα, fun D _ _ _ K c hc => ⟨hc.isRow,
    fun L α hL hα R hR κ hκ => lower hc hL hα hR hκ⟩, exists_car,
    fun m D _ _ _ K c hc hK L hL => ?_⟩
  have hsupp : ∀ α : ℕ → ℂ, (∀ k, k ∉ K → α k = 0) → ∀ k, 2 ^ m ≤ k → α k = 0 :=
    fun α hα k hk => hα k fun h => by
      have := Finset.mem_range.1 (hK h)
      omega
  have hfit : ∀ α : ℕ → ℂ, (∀ k, 2 ^ m ≤ k → α k = 0) → Fits L α := fun α hα k hk => by
    refine hα k (not_lt.1 fun hlt => hk (lt_of_le_of_lt ?_ hL))
    exact_mod_cast (by omega : k + 1 ≤ 2 ^ m)
  refine ⟨fun α hα ht R hR => ?_, fun hdK => ⟨dyadic m,
    fun k hk => dyadic_notMem fun h => hk (hdK h), tailLe_dyadic m, ?_⟩⟩
  · have hα' := hsupp α hα
    have h := (upper hc.isRow (hfit α hα') (summable_of_support hα')).2 R hR
    exact h.mono (constant_le (energy_nonneg α) (energy_le_of_tail hα' ht))
  · obtain ⟨⟨R, hR, -⟩, -⟩ := upper (L := L) hc.isRow (hfit _ (dyadic_support m))
      (summable_of_support (dyadic_support m))
    refine ⟨R, hR, fun κ hκ => ?_⟩
    have h := lower hc (hfit _ (dyadic_support m)) (fun k hk => dyadic_notMem fun h => hk (hdK h))
      hR hκ
    rw [energy_dyadic, Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num),
      show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h
    linarith

end FoguelHankel
