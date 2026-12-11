import CommutingDilation.HarperWitness
import CommutingDilation.Symbol

set_option autoImplicit false

/-!
# The pair of `12 × 12` matrices at the angle `5 / 12` and the main theorem
-/

namespace CommutingDilation

/-- The certificate: a positive vector on `ℤ / 12`, symmetric under `j ↦ -j`. -/
def cert : ℕ → ℕ
  | 0 => 100000000
  | 1 => 29730979
  | 2 => 28636148
  | 3 => 15932784
  | 4 => 12703365
  | 5 => 29730979
  | 6 => 12941650
  | 7 => 29730979
  | 8 => 12703365
  | 9 => 15932784
  | 10 => 28636148
  | 11 => 29730979
  | _ => 1

theorem two_cos_twelfth (k : ℕ) (x : ℝ) (h : Real.cos (Real.pi * (k / 6)) = x) :
    2 * Real.cos (2 * Real.pi * ((k : ℕ) / (12 : ℕ))) = 2 * x := by
  rw [← h]
  congr 2
  push_cast
  ring

/-- The values `2 cos (2 π k / 12)`. -/
noncomputable def cosVal : ℕ → ℝ
  | 0 => 2
  | 1 => √3
  | 2 => 1
  | 3 => 0
  | 4 => -1
  | 5 => -√3
  | 6 => -2
  | 7 => -√3
  | 8 => -1
  | 9 => 0
  | 10 => 1
  | 11 => √3
  | _ => 0

theorem cosVal_eq (k : ℕ) (hk : k < 12) :
    2 * Real.cos (2 * Real.pi * ((k : ℕ) / (12 : ℕ))) = cosVal k := by
  have e : ∀ y : ℝ, 2 * Real.pi * (y / (12 : ℕ)) = y * (Real.pi / 6) := fun y => by
    push_cast
    ring
  have c1 := Real.cos_pi_div_six
  have c2 := Real.cos_pi_div_three
  have c3 := Real.cos_pi_div_two
  have refl : ∀ y : ℝ, Real.cos ((12 - y) * (Real.pi / 6)) = Real.cos (y * (Real.pi / 6)) := by
    intro y
    rw [show (12 - y) * (Real.pi / 6) = 2 * Real.pi - y * (Real.pi / 6) by ring,
      Real.cos_two_pi_sub]
  have half : ∀ y : ℝ, Real.cos ((6 - y) * (Real.pi / 6)) = -Real.cos (y * (Real.pi / 6)) := by
    intro y
    rw [show (6 - y) * (Real.pi / 6) = Real.pi - y * (Real.pi / 6) by ring, Real.cos_pi_sub]
  have v0 : 2 * Real.cos (0 * (Real.pi / 6)) = 2 := by rw [zero_mul, Real.cos_zero, mul_one]
  have v1 : 2 * Real.cos (1 * (Real.pi / 6)) = √3 := by rw [one_mul, c1]; ring
  have v2 : 2 * Real.cos (2 * (Real.pi / 6)) = 1 := by
    rw [show 2 * (Real.pi / 6) = Real.pi / 3 by ring, c2]; norm_num
  have v3 : 2 * Real.cos (3 * (Real.pi / 6)) = 0 := by
    rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, c3, mul_zero]
  have h4 := half 2
  have h5 := half 1
  have h6 := half 0
  norm_num only at h4 h5 h6
  have r7 := refl 5
  have r8 := refl 4
  have r9 := refl 3
  have r10 := refl 2
  have r11 := refl 1
  norm_num only at r7 r8 r9 r10 r11
  rw [e]
  interval_cases k <;> simp only [cosVal] <;> push_cast
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

theorem harper_step (j a b k m : ℕ) (hk : k < 12)
    (h : (cert a : ℝ) + cert b + cosVal k * cert j ≤ 2.59462 * cert j) (hm : m = k) :
    (cert a : ℝ) + cert b + 2 * Real.cos (2 * Real.pi * ((m : ℕ) / (12 : ℕ))) * cert j ≤
      2.59462 * cert j := by
  subst hm
  rw [cosVal_eq m hk]
  exact h

/-- The zero-phase Harper matrix at the angle `5 / 12`: the largest eigenvalue is at most
`2.59462`. -/
theorem harper_twelve :
    HarperSupersolution 12 5 (fun j => (cert j.val : ℝ)) 2.59462 := by
  have s1 : (1.73205080756887729 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have s2 : √3 ≤ (1.73205080756887730 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have : ∀ k : ℕ, 0 < cert k := by
      intro k
      unfold cert
      split <;> norm_num
    change (0 : ℝ) < (cert j.val : ℝ)
    exact Nat.cast_pos.2 (this _)
  · fin_cases j
    · exact harper_step 0 11 1 0 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 1 0 2 5 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 2 1 3 10 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 3 2 4 3 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 4 3 5 8 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 5 4 6 1 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 6 5 7 6 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 7 6 8 11 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 8 7 9 4 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 9 8 10 9 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 10 9 11 2 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl
    · exact harper_step 11 10 0 7 _ (by norm_num)
        (by simp only [cert, cosVal]; push_cast; linarith) rfl

theorem harper_twelve_witness : HasWitness 2 (4 / 2.59462) :=
  (harper_twelve.hasWitness (p := (5 : ZMod 12))
    ((ZMod.isUnit_iff_coprime 5 12).2 (by norm_num))).2

/-- The main theorem. -/
theorem main : Statement := by
  have hpos : (0 : ℝ) < 4 / 2.59462 := by norm_num
  have even : ∀ k : ℕ, √k * (4 / 2.59462) ≤ universalConstant (2 * k) := fun k =>
    harper_twelve_witness.even_le hpos k
  have two : 4 / 2.59462 ≤ universalConstant 2 := by simpa using even 1
  refine ⟨witness_le_dilationConstant, ?_, ⟨two, lt_of_lt_of_le (by norm_num) two⟩, even,
    fun k => harper_twelve_witness.odd_le hpos k, ?_⟩
  · intro r _ p w t hp h
    obtain ⟨ht, hW⟩ := h.hasWitness hp
    exact ⟨fun k => hW.even_le (by positivity) k, fun k => hW.odd_le (by positivity) k⟩
  · intro d hd hev
    obtain ⟨k, rfl⟩ := hev.two_dvd
    refine lt_of_lt_of_le ?_ (even k)
    have hk : 0 < √(k : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k))
    have h2 : √2 ≤ (1.41422 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h3 : 1.09 * √2 < (4 / 2.59462 : ℝ) :=
      (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans_lt (by norm_num)
    rw [Nat.cast_mul, Real.sqrt_mul (by norm_num), Nat.cast_ofNat]
    calc 1.09 * (√2 * √(k : ℝ)) = √(k : ℝ) * (1.09 * √2) := by ring
      _ < √(k : ℝ) * (4 / 2.59462) := mul_lt_mul_of_pos_left h3 hk

end CommutingDilation
