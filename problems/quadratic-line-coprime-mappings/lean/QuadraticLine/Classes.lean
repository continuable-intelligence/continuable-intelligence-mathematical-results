import Mathlib

/-!
# A residue class of inert primes
-/

set_option autoImplicit false

namespace QuadraticLine

open NumberTheorySymbols

/-- There is an odd prime modulo which a given nonsquare integer is not a square. -/
theorem exists_nonresidue_prime {D : ℤ} (hD : ¬ IsSquare D) :
    ∃ P : ℕ, P.Prime ∧ 4 * D.natAbs < P ∧ ¬ IsSquare ((D : ℤ) : ZMod P) := by
  have hD0 : D ≠ 0 := by
    rintro rfl
    exact hD ⟨0, by ring⟩
  obtain ⟨c, s, hsc, hsq⟩ := Nat.sq_mul_squarefree D.natAbs
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at hsc
    exact hD0 (Int.natAbs_eq_zero.1 hsc.symm)
  have hc0 : c ≠ 0 := hsq.ne_zero
  have hDeq : D = D.sign * c * (s : ℤ) ^ 2 := by
    have h1 : D.sign * (D.natAbs : ℤ) = D := Int.sign_mul_natAbs D
    rw [← hsc] at h1
    push_cast at h1
    linear_combination -h1
  -- it is enough to treat the squarefree part
  have hreduce : ∀ P : ℕ, P.Prime → 4 * D.natAbs < P →
      ¬ IsSquare ((D.sign * c : ℤ) : ZMod P) → ¬ IsSquare ((D : ℤ) : ZMod P) := by
    intro P hP hlt hns hsquare
    have : Fact P.Prime := ⟨hP⟩
    have hsP : ((s : ℕ) : ZMod P) ≠ 0 := by
      intro h
      have h1 := (ZMod.natCast_eq_zero_iff s P).1 h
      have h2 : s ∣ D.natAbs := by
        rw [← hsc, sq, mul_assoc]
        exact Dvd.intro _ rfl
      have h3 := Nat.le_of_dvd (Int.natAbs_pos.2 hD0) (h1.trans h2)
      omega
    obtain ⟨y, hy⟩ := hsquare
    apply hns
    refine ⟨y / (s : ZMod P), ?_⟩
    rw [div_mul_div_comm, ← hy, eq_div_iff (mul_ne_zero hsP hsP)]
    conv_rhs => rw [hDeq]
    push_cast
    ring
  by_cases hodd : ∃ l : ℕ, l.Prime ∧ l ≠ 2 ∧ l ∣ c
  · obtain ⟨l, hl, hl2, c', rfl⟩ := hodd
    have : Fact l.Prime := ⟨hl⟩
    have hc'0 : c' ≠ 0 := by
      rintro rfl
      simp at hc0
    have hcop : Nat.Coprime l c' := Nat.coprime_of_squarefree_mul hsq
    have hcop8 : Nat.Coprime (8 * c') l := by
      refine Nat.Coprime.mul_left ?_ hcop.symm
      have h2l : Nat.Coprime 2 l := (Nat.coprime_primes Nat.prime_two hl).2 (Ne.symm hl2)
      have : Nat.Coprime (2 ^ 3) l := Nat.Coprime.pow_left 3 h2l
      simpa using this
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod l) (by
      rw [ZMod.ringChar_zmod_n]
      exact hl2)
    obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop8 1 a.val
    have hxl : Nat.Coprime x l := by
      rw [Nat.coprime_comm, hl.coprime_iff_not_dvd]
      intro hdvd
      apply ha
      have h0 : a.val ≡ 0 [MOD l] := hx2.symm.trans ((Nat.modEq_zero_iff_dvd).2 hdvd)
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h0
      rw [ZMod.natCast_zmod_val, Nat.cast_zero] at h1
      rw [h1]
      exact IsSquare.zero
    have hx8 : Nat.Coprime x (8 * c') := by
      have := hx1.gcd_eq
      rw [Nat.gcd_one_left] at this
      exact this
    obtain ⟨P, hPgt, hP, hPx⟩ := Nat.forall_exists_prime_gt_and_modEq (4 * D.natAbs)
      (q := 8 * c' * l) (a := x)
      (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) hc'0) hl.ne_zero)
      (Nat.Coprime.mul_right hx8 hxl)
    have : Fact P.Prime := ⟨hP⟩
    refine ⟨P, hP, hPgt, hreduce P hP hPgt ?_⟩
    have hP8 : P ≡ 1 [MOD 8 * c'] := (hPx.of_mul_right l).trans hx1
    have hPl : P ≡ a.val [MOD l] := (hPx.of_mul_left (8 * c')).trans hx2
    have hP4c : P % (4 * c') = 1 := by
      have h1 : P ≡ 1 [MOD 4 * c'] := hP8.of_dvd ⟨2, by ring⟩
      rw [Nat.ModEq] at h1
      rw [h1]
      exact Nat.mod_eq_of_lt (by omega)
    have hP4 : P % 4 = 1 := by
      have h1 : P ≡ 1 [MOD 4] := hP8.of_dvd ⟨2 * c', by ring⟩
      exact h1
    have hPodd : Odd P := Nat.odd_iff.2 (by omega)
    have hlodd : Odd l := hl.odd_of_ne_two hl2
    rw [← ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    have e : (D.sign * ((l * c' : ℕ) : ℤ)) = (l : ℤ) * (D.sign * c') := by
      push_cast
      ring
    have hsign : (D.sign * (c' : ℤ)).natAbs = c' := by
      rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero hD0, one_mul, Int.natAbs_natCast]
    have e1 : J(D.sign * (c' : ℤ) | P) = 1 := by
      rw [jacobiSym.mod_right _ hPodd, hsign, hP4c, jacobiSym.one_right]
    have e2 : J((l : ℤ) | P) = -1 := by
      rw [← jacobiSym.quadratic_reciprocity_one_mod_four hP4 hlodd,
        ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
      have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).2 hPl
      rw [ZMod.natCast_zmod_val] at h1
      rw [Int.cast_natCast, h1]
      exact ha
    rw [e, jacobiSym.mul_left, e1, e2]
    norm_num
  · push Not at hodd
    have hpow : c = 2 ^ c.primeFactorsList.length :=
      Nat.eq_prime_pow_of_unique_prime_dvd hc0 fun {d} hd hdc => by
        by_contra h
        exact hodd d hd h hdc
    have hc12 : c = 1 ∨ c = 2 := by
      rcases Nat.lt_or_ge c.primeFactorsList.length 2 with h | h
      · generalize c.primeFactorsList.length = m at hpow h
        interval_cases m
        · exact Or.inl (by simpa using hpow)
        · exact Or.inr (by simpa using hpow)
      · exfalso
        have h4 : 2 * 2 ∣ c := by
          rw [hpow]
          exact pow_dvd_pow 2 h
        have := Nat.isUnit_iff.1 (hsq 2 h4)
        omega
    have hsign : D.sign = 1 ∨ D.sign = -1 := by
      rcases lt_or_gt_of_ne hD0 with h | h
      · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
      · exact Or.inl (Int.sign_eq_one_of_pos h)
    rcases hc12 with rfl | rfl
    · obtain ⟨P, hPgt, hP, hPx⟩ := Nat.forall_exists_prime_gt_and_modEq (4 * D.natAbs)
        (q := 4) (a := 3) (by norm_num) (by norm_num)
      have : Fact P.Prime := ⟨hP⟩
      refine ⟨P, hP, hPgt, hreduce P hP hPgt ?_⟩
      rcases hsign with h | h
      · exfalso
        rw [h] at hDeq
        exact hD ⟨s, by rw [hDeq]; push_cast; ring⟩
      · rw [h]
        have e : (((-1 : ℤ) * ((1 : ℕ) : ℤ) : ℤ) : ZMod P) = -1 := by push_cast; ring
        rw [e, ZMod.exists_sq_eq_neg_one_iff]
        have : P % 4 = 3 := hPx
        omega
    · obtain ⟨P, hPgt, hP, hPx⟩ := Nat.forall_exists_prime_gt_and_modEq (4 * D.natAbs)
        (q := 8) (a := 5) (by norm_num) (by norm_num)
      have : Fact P.Prime := ⟨hP⟩
      refine ⟨P, hP, hPgt, hreduce P hP hPgt ?_⟩
      have hP5 : P % 8 = 5 := hPx
      have hP2 : P ≠ 2 := by
        rintro rfl
        norm_num at hP5
      rcases hsign with h | h
      · rw [h]
        have e : (((1 : ℤ) * ((2 : ℕ) : ℤ) : ℤ) : ZMod P) = 2 := by push_cast; ring
        rw [e, ZMod.exists_sq_eq_two_iff hP2]
        omega
      · rw [h]
        have e : (((-1 : ℤ) * ((2 : ℕ) : ℤ) : ℤ) : ZMod P) = -2 := by push_cast; ring
        rw [e, ZMod.exists_sq_eq_neg_two_iff hP2]
        omega

/-- All primes of some residue class are inert. -/
theorem exists_class {D : ℤ} (hD : ¬ IsSquare D) : ∃ q r : ℕ, 0 < q ∧ Nat.Coprime r q ∧
    ∀ p : ℕ, p.Prime → p ≡ r [MOD q] → ¬ IsSquare ((D : ℤ) : ZMod p) := by
  obtain ⟨P, hP, hlt, hns⟩ := exists_nonresidue_prime hD
  have hD0 : 0 < D.natAbs := by
    refine Int.natAbs_pos.2 ?_
    rintro rfl
    exact hD ⟨0, by ring⟩
  have hP2 : P ≠ 2 := by omega
  have : Fact P.Prime := ⟨hP⟩
  refine ⟨4 * D.natAbs, P, by omega, ?_, fun p hp hpP => ?_⟩
  · exact (hP.coprime_iff_not_dvd).2 fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega
  have : Fact p.Prime := ⟨hp⟩
  have hPodd : Odd P := hP.odd_of_ne_two hP2
  have hpodd : Odd p := by
    have h1 : p ≡ P [MOD 2] := hpP.of_dvd ⟨2 * D.natAbs, by ring⟩
    have h2 := Nat.odd_iff.1 hPodd
    rw [Nat.ModEq] at h1
    exact Nat.odd_iff.2 (by omega)
  rw [← ZMod.nonsquare_iff_jacobiSym_eq_neg_one] at hns ⊢
  rw [jacobiSym.mod_right _ hpodd, show p % (4 * D.natAbs) = P % (4 * D.natAbs) from hpP,
    ← jacobiSym.mod_right _ hPodd]
  exact hns

end QuadraticLine
