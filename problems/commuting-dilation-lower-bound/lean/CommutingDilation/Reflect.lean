import CommutingDilation.HarperWitness

set_option autoImplicit false

/-!
# Supersolutions symmetric under `j ↦ -j`
-/

namespace CommutingDilation

theorem cos_mod (p k r : ℕ) (hr : 0 < r) :
    Real.cos (2 * Real.pi * (((p * k % r : ℕ) : ℝ) / r)) =
      Real.cos (2 * Real.pi * ((p * k : ℕ) / r)) := by
  have h : ((p * k : ℕ) : ℝ) = r * ((p * k / r : ℕ) : ℝ) + ((p * k % r : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (p * k) r).symm
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [h, show 2 * Real.pi * ((r * ((p * k / r : ℕ) : ℝ) + ((p * k % r : ℕ) : ℝ)) / r) =
    2 * Real.pi * (((p * k % r : ℕ) : ℝ) / r) + ((p * k / r : ℕ) : ℝ) * (2 * Real.pi) by
      field_simp
      ring, Real.cos_add_nat_mul_two_pi]

theorem cos_reflect (p k r : ℕ) (hr : 0 < r) (hk : k ≤ r) :
    Real.cos (2 * Real.pi * ((p * (r - k) : ℕ) / r)) =
      Real.cos (2 * Real.pi * ((p * k : ℕ) / r)) := by
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← Real.cos_nat_mul_two_pi_sub (2 * Real.pi * ((p * k : ℕ) / r)) p]
  congr 1
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hk]
  field_simp

/-- A sequence on `0, …, h` with the reflecting boundary conditions gives a supersolution on
`ℤ / (2 h + 1)`. -/
theorem harperSupersolution_of_half (h p : ℕ) (hh : 0 < h) (a u : ℕ → ℝ) (t : ℝ)
    (hpos : ∀ m ≤ h, 0 < a m)
    (hu : ∀ m ≤ h, 2 * Real.cos (2 * Real.pi * ((p * m : ℕ) / ((2 * h + 1 : ℕ) : ℝ))) ≤ u m)
    (h0 : a 1 + a 1 + u 0 * a 0 ≤ t * a 0) (hlast : a (h + 1) = a h)
    (hstep : ∀ m, m < h → a m + a (m + 2) + u (m + 1) * a (m + 1) ≤ t * a (m + 1)) :
    HarperSupersolution (2 * h + 1) (p : ZMod (2 * h + 1))
      (fun j => a (min j.val (2 * h + 1 - j.val))) t := by
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  refine ⟨fun j => hpos _ (by omega), fun j => ?_⟩
  set k := j.val with hk
  have hkr : k < 2 * h + 1 := ZMod.val_lt j
  have hj : j = (k : ZMod (2 * h + 1)) := (ZMod.natCast_zmod_val j).symm
  have hcos : Real.cos (2 * Real.pi * (((p : ZMod (2 * h + 1)) * j).val / ((2 * h + 1 : ℕ) : ℝ))) =
      Real.cos (2 * Real.pi * ((p * min k (2 * h + 1 - k) : ℕ) / ((2 * h + 1 : ℕ) : ℝ))) := by
    rw [hj, ← Nat.cast_mul, ZMod.val_natCast, cos_mod _ _ _ (by omega)]
    rcases le_total k (2 * h + 1 - k) with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, cos_reflect _ _ _ (by omega) hkr.le]
  have hval : ∀ n : ℕ, n < 2 * h + 1 → ((n : ZMod (2 * h + 1))).val = n := fun n hn =>
    ZMod.val_natCast_of_lt hn
  have hpred : (j - 1).val = if k = 0 then 2 * h else k - 1 := by
    split_ifs with h1
    · have : j - 1 = ((2 * h : ℕ) : ZMod (2 * h + 1)) := by
        rw [hj, h1, sub_eq_iff_eq_add]
        have e : (((2 * h + 1 : ℕ)) : ZMod (2 * h + 1)) = 0 := ZMod.natCast_self _
        push_cast at e ⊢
        exact e.symm
      rw [this, hval _ (by omega)]
    · have : j - 1 = ((k - 1 : ℕ) : ZMod (2 * h + 1)) := by
        rw [hj, Nat.cast_sub (by omega)]
        simp
      rw [this, hval _ (by omega)]
  have hsucc : (j + 1).val = if k = 2 * h then 0 else k + 1 := by
    split_ifs with h1
    · have : j + 1 = ((0 : ℕ) : ZMod (2 * h + 1)) := by
        rw [hj, h1]
        have e : (((2 * h + 1 : ℕ)) : ZMod (2 * h + 1)) = 0 := ZMod.natCast_self _
        push_cast at e ⊢
        exact e
      rw [this, hval _ (by omega)]
    · have : j + 1 = ((k + 1 : ℕ) : ZMod (2 * h + 1)) := by
        rw [hj]
        push_cast
        ring
      rw [this, hval _ (by omega)]
  change a (min (j - 1).val (2 * h + 1 - (j - 1).val)) +
    a (min (j + 1).val (2 * h + 1 - (j + 1).val)) + _ * a (min k (2 * h + 1 - k)) ≤
    t * a (min k (2 * h + 1 - k))
  rw [hcos, hpred, hsucc]
  have key : ∀ m ≤ h, ∀ x y : ℝ, x + y + u m * a m ≤ t * a m →
      x + y + 2 * Real.cos (2 * Real.pi * ((p * m : ℕ) / ((2 * h + 1 : ℕ) : ℝ))) * a m ≤
        t * a m := fun m hm x y hxy => by
    have := mul_le_mul_of_nonneg_right (hu m hm) (hpos m hm).le
    linarith
  refine key _ (by omega) _ _ ?_
  rcases Nat.eq_zero_or_pos k with hk0 | hk0
  · rw [hk0, if_pos rfl, if_neg (by omega)]
    have e1 : min (2 * h) (2 * h + 1 - 2 * h) = 1 := by omega
    have e2 : min (0 + 1) (2 * h + 1 - (0 + 1)) = 1 := by omega
    have e3 : min 0 (2 * h + 1 - 0) = 0 := by omega
    rw [e1, e2, e3]
    exact h0
  rcases Nat.lt_or_ge h k with hlt | hge
  · -- the reflected half
    rw [if_neg (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, 2 * h + 1 - k = m + 1 := ⟨2 * h - k, by omega⟩
    have hs := hstep m (by omega)
    have e3 : min k (2 * h + 1 - k) = m + 1 := by omega
    have e2 : a (min (if k = 2 * h then 0 else k + 1)
        (2 * h + 1 - if k = 2 * h then 0 else k + 1)) = a m := by
      congr 1
      split_ifs <;> omega
    have e1 : a (min (k - 1) (2 * h + 1 - (k - 1))) = a (m + 2) := by
      rcases Nat.lt_or_ge (m + 1) h with h2 | h2
      · congr 1
        omega
      · have hmh : m + 1 = h := by omega
        rw [show min (k - 1) (2 * h + 1 - (k - 1)) = h by omega, show m + 2 = h + 1 by omega,
          hlast]
    rw [e1, e2, e3]
    linarith
  · rw [if_neg (by omega), if_neg (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [hm]
    have hs := hstep m (by omega)
    have e3 : min (m + 1) (2 * h + 1 - (m + 1)) = m + 1 := by omega
    have e1 : min (m + 1 - 1) (2 * h + 1 - (m + 1 - 1)) = m := by omega
    have e2 : a (min (m + 1 + 1) (2 * h + 1 - (m + 1 + 1))) = a (m + 2) := by
      rcases Nat.lt_or_ge (m + 1) h with h2 | h2
      · congr 1
        omega
      · rw [show min (m + 1 + 1) (2 * h + 1 - (m + 1 + 1)) = h by omega,
          show m + 2 = h + 1 by omega, hlast]
    rw [e1, e2, e3]
    exact hs

end CommutingDilation
