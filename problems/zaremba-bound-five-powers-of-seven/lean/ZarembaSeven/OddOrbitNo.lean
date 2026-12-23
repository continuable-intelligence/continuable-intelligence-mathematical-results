import ZarembaSeven.Statement

set_option autoImplicit false

namespace ZarembaSeven

/-! Obstruction of the orbit law on the classical folds (Hughes, Lemma 3(2), last paragraph of
its proof, as a kernel law). It refutes the form "one `F7` orbit carries infinitely many odd
exponents" only; not `OddTower`, not (O), not the question.

A classical `z`-fold `F_z(w)` of a word of `q` has the denominator `z q ^ 2` and the letter
`z - 1`; with letters at most five, `1 ≤ z ≤ 6`. The class `F7`: chains
`Q (t + 1) = z_t Q t ^ 2` of such folds through powers of seven.

* `oddOrb_classical_even`: `1 ≤ z ≤ 6` and `z q ^ 2 = 7 ^ n` force `z = 1` and `n` even.
* `oddOrb_chain_exp`: along an `F7` chain of powers `Q t = 7 ^ c t` the exponent is
  `c t = 2 ^ t c 0` (the odd part of the exponent is the invariant of the class).
* `oddOrb_chain_odd`: such a chain carries an odd exponent only at its seed `t = 0`; so the
  orbit law in the form "one `F7` orbit carries infinitely many odd exponents" is refuted.
* `oddOrb_chain_witness`: the hypotheses of the chain are satisfiable (`z = 1`,
  `Q t = 7 ^ (2 ^ t)`), so the refutation is not vacuous.

Decide sites: none (no `decide`, `native_decide`, `interval_cases` or `fin_cases`). -/

/-- A classical fold with letters at most five (`1 ≤ z ≤ 6`) landing on a power of seven
is the doubling: `z = 1` and the exponent is even. -/
theorem oddOrb_classical_even {z q n : ℕ} (hz1 : 1 ≤ z) (hz6 : z ≤ 6)
    (h : z * q ^ 2 = 7 ^ n) : z = 1 ∧ Even n := by
  have p7 : Nat.Prime 7 := by norm_num
  have hz : z ∣ 7 ^ n := ⟨q ^ 2, h.symm⟩
  obtain ⟨m, -, rfl⟩ := (Nat.dvd_prime_pow p7).1 hz
  have hm : m = 0 := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · exact hm
    · have : 7 ^ 1 ≤ 7 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      omega
  subst hm
  refine ⟨by simp, ?_⟩
  have hq2 : q ^ 2 = 7 ^ n := by simpa using h
  have hq : q ∣ 7 ^ n := ⟨q, by rw [← hq2, sq]⟩
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow p7).1 hq
  rw [← pow_mul] at hq2
  have e : k * 2 = n := Nat.pow_right_injective (by norm_num : 2 ≤ 7) hq2
  exact ⟨k, by omega⟩

/-- Along a chain of classical folds with letters at most five through powers of seven,
`Q (t + 1) = z_t Q t ^ 2`, `Q t = 7 ^ c t`, the exponent doubles: `c t = 2 ^ t c 0`. -/
theorem oddOrb_chain_exp (Q z c : ℕ → ℕ) (hz : ∀ t, 1 ≤ z t ∧ z t ≤ 6)
    (hQ : ∀ t, Q (t + 1) = z t * Q t ^ 2) (hc : ∀ t, Q t = 7 ^ c t) :
    ∀ t, c t = 2 ^ t * c 0 := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have h : z t * (7 ^ c t) ^ 2 = 7 ^ c (t + 1) := by rw [← hc, ← hc, hQ]
    obtain ⟨h1, -⟩ := oddOrb_classical_even (hz t).1 (hz t).2 h
    rw [h1, one_mul, ← pow_mul] at h
    have e : c t * 2 = c (t + 1) := Nat.pow_right_injective (by norm_num : 2 ≤ 7) h
    rw [← e, ih, pow_succ]
    ring

/-- Such a chain carries an odd exponent only at its seed. -/
theorem oddOrb_chain_odd (Q z c : ℕ → ℕ) (hz : ∀ t, 1 ≤ z t ∧ z t ≤ 6)
    (hQ : ∀ t, Q (t + 1) = z t * Q t ^ 2) (hc : ∀ t, Q t = 7 ^ c t) (t : ℕ)
    (ht : Odd (c t)) : t = 0 := by
  rcases Nat.eq_zero_or_pos t with h0 | hpos
  · exact h0
  · exfalso
    rw [oddOrb_chain_exp Q z c hz hQ hc t] at ht
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [pow_succ, mul_comm (2 ^ s) 2, mul_assoc] at ht
    exact (Nat.not_odd_iff_even.2 (even_two_mul _)) ht

/-- The hypotheses of `oddOrb_chain_exp` are satisfiable: `z = 1`, `Q t = 7 ^ (2 ^ t)`. -/
theorem oddOrb_chain_witness :
    ∃ Q z c : ℕ → ℕ, (∀ t, 1 ≤ z t ∧ z t ≤ 6) ∧ (∀ t, Q (t + 1) = z t * Q t ^ 2) ∧
      (∀ t, Q t = 7 ^ c t) := by
  refine ⟨fun t => 7 ^ (2 ^ t), fun _ => 1, fun t => 2 ^ t, fun _ => ⟨le_refl 1, by norm_num⟩,
    fun t => ?_, fun _ => rfl⟩
  change 7 ^ (2 ^ (t + 1)) = 1 * (7 ^ (2 ^ t)) ^ 2
  rw [one_mul, ← pow_mul, pow_succ]

end ZarembaSeven
