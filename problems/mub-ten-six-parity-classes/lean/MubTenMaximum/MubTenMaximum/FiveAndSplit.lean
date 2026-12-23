import MubTenMaximum.RamifiedParity

set_option autoImplicit false

/-!
# The place 5 for `ℚ(√-2)` and the split place above 2

* `no_int_norm_negTwo` (descent at an odd prime `p` where `-2` is not a square):
  `x² + 2 y² = p u n²` with `p ∤ u` has no solution with `n > 0`.
* `no_pair_sqrtNegTwo_of_prime`: for `d = p u` as above no two matrices with every entry of
  `√d H` in `ℚ(√-2)` are mutually unbiased; `no_pair_sqrtNegTwo_ten` is `d = 10 = 5 · 2`
  (`-2 ≡ 3` is not a square modulo `5`, the Hilbert symbol `(10, -2)_5 = -1`). With
  `U10_sqrtNegTwo` the class `ℚ(√-2)` gives at `d = 10` not even a pair.
* The split place: for a residue map `ψ : R → F` to a field and its conjugate `ψ ∘ star` (the
  reduction at the prime `P̄` when `star` exchanges `P` and `P̄` above `2`):
  `split_one_vanishes` (an element of norm `c`, `ψ c = 0`, has `ψ X = 0` or `ψ (star X) = 0`),
  `split_not_both` (not both when `ker ψ ∩ ker (ψ ∘ star) = 2 R` and `4 ∤ c`), `split_support`
  (the residue matrices of a cross Gram `X` and of `Xᴴ` have complementary supports),
  `split_chain` (the residues of two consecutive cross Grams multiply to zero), `split_rank`
  (`rank ψ(E) + rank ψ(Eᴴ) ≤ n`). These are the transfer of `parity_no_three` to the pair
  `(ψ, ψ ∘ star)` at first order; they are necessary conditions on every family in the class.

No `decide`.
-/

namespace MubTenMaximum

open Matrix

/-! ### The place 5 -/

/-- Descent at an odd prime `p` where `-2` is not a square modulo `p`. -/
theorem no_int_norm_negTwo {p u : ℕ} [hp : Fact p.Prime]
    (hp8 : ¬ IsSquare ((-2 : ℤ) : ZMod p)) (hu : ¬ (p : ℤ) ∣ u) :
    ∀ N : ℕ, 0 < N → ∀ X Y : ℤ, X ^ 2 + 2 * Y ^ 2 ≠ p * u * (N : ℤ) ^ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN X Y h
    have hmod : (X : ZMod p) ^ 2 + 2 * (Y : ZMod p) ^ 2 = 0 := by
      have h' := congrArg (Int.cast : ℤ → ZMod p) h
      have hp' : ((p : ℤ) : ZMod p) = 0 := by simp
      simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hp', zero_mul] at h'
      exact h'
    have hY : (Y : ZMod p) = 0 := by
      by_contra hY
      apply hp8
      refine ⟨(X : ZMod p) / Y, ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hY hY)]
      push_cast
      linear_combination -hmod
    have hX : (X : ZMod p) = 0 := by
      rw [hY] at hmod
      simpa using hmod
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hX hY
    obtain ⟨X', rfl⟩ := hX
    obtain ⟨Y', rfl⟩ := hY
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have h1 : (p : ℤ) * (X' ^ 2 + 2 * Y' ^ 2) = u * (N : ℤ) ^ 2 := by
      apply mul_left_cancel₀ hp0
      linear_combination h
    have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have hpN : (p : ℤ) ∣ (N : ℤ) := by
      rcases hprime.dvd_or_dvd ⟨_, h1.symm⟩ with h2 | h2
      · exact absurd h2 hu
      · exact hprime.dvd_of_dvd_pow h2
    obtain ⟨N', rfl⟩ := Int.natCast_dvd_natCast.mp hpN
    have hN' : 0 < N' := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hN
    have hlt : N' < p * N' := by
      have := hp.out.two_le
      nlinarith
    refine ih N' hlt hN' X' Y' ?_
    apply mul_left_cancel₀ hp0
    push_cast at h1
    linear_combination h1

/-- `-2` is not a square modulo `5`. -/
theorem not_isSquare_neg_two_five : ¬ IsSquare ((-2 : ℤ) : ZMod 5) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  push_cast
  rw [ZMod.exists_sq_eq_neg_two_iff (by norm_num)]
  norm_num

/-- The pair law of `ℚ(√-2)` at a prime `p ∥ d` where `-2` is not a square. -/
theorem no_pair_sqrtNegTwo_of_prime {p u : ℕ} [hp : Fact p.Prime]
    (hp8 : ¬ IsSquare ((-2 : ℤ) : ZMod p)) (hu : ¬ (p : ℤ) ∣ u)
    (H₁ H₂ : Matrix (Fin (p * u)) (Fin (p * u)) ℂ) (q₁ : EmbEntries r2_mul_self H₁)
    (q₂ : EmbEntries r2_mul_self H₂) : ¬ Unbiased H₁ H₂ := by
  intro hb
  have hu0 : 0 < u := Nat.pos_of_ne_zero fun h0 => hu (by simp [h0])
  have hd : 0 < p * u := Nat.mul_pos hp.out.pos hu0
  obtain ⟨Q₁, hQ₁, E₁, hE₁⟩ := common_denominator_emb r2_mul_self q₁
  obtain ⟨Q₂, hQ₂, E₂, hE₂⟩ := common_denominator_emb r2_mul_self q₂
  have hn := cross_norm_emb r2_mul_self conj_r2 hd hE₁ hE₂ hb ⟨0, hd⟩ ⟨0, hd⟩
  rw [norm_negTwo] at hn
  refine no_int_norm_negTwo hp8 hu (Q₁ * Q₂) (Nat.mul_pos hQ₁ hQ₂)
    ((E₁ᴴ * E₂) ⟨0, hd⟩ ⟨0, hd⟩).re ((E₁ᴴ * E₂) ⟨0, hd⟩ ⟨0, hd⟩).im ?_
  push_cast at hn ⊢
  linear_combination hn

/-- `d = 10`: no two matrices with every entry of `√10 H` in `ℚ(√-2)` are mutually unbiased. -/
theorem no_pair_sqrtNegTwo_ten (H₁ H₂ : Matrix (Fin 10) (Fin 10) ℂ)
    (q₁ : EmbEntries r2_mul_self H₁) (q₂ : EmbEntries r2_mul_self H₂) : ¬ Unbiased H₁ H₂ := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact no_pair_sqrtNegTwo_of_prime (p := 5) (u := 2) not_isSquare_neg_two_five (by norm_num)
    H₁ H₂ q₁ q₂

/-! ### The split place above 2: the law on the pair `(ψ, ψ ∘ star)` -/

/-- An element of norm `c` with `ψ c = 0` has a vanishing residue at `ψ` or at `ψ ∘ star`. -/
theorem split_one_vanishes {R F : Type*} [CommRing R] [StarRing R] [Field F] (ψ : R →+* F)
    {c X : R} (hc : ψ c = 0) (hX : X * star X = c) : ψ X = 0 ∨ ψ (star X) = 0 := by
  have h := congrArg ψ hX
  rw [map_mul, hc] at h
  exact mul_eq_zero.1 h

/-- Not both residues vanish when the joint kernel is `2 R` and `c` is not divisible by `4`. -/
theorem split_not_both {R F : Type*} [CommRing R] [StarRing R] [Field F] (ψ : R →+* F)
    (hker : ∀ r : R, ψ r = 0 → ψ (star r) = 0 → ∃ s, r = 2 * s)
    {c X : R} (hc4 : ∀ s : R, c ≠ 4 * s) (hX : X * star X = c) :
    ¬ (ψ X = 0 ∧ ψ (star X) = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨s, rfl⟩ := hker X h1 h2
  apply hc4 (s * star s)
  rw [← hX, star_mul, star_ofNat]
  ring

/-- Complementary supports: the residue matrices of a cross Gram `X` (entries of norm `c`) and of
`Xᴴ`, read transposed, never vanish together and never both survive. -/
theorem split_support {R F : Type*} [CommRing R] [StarRing R] [Field F] (ψ : R →+* F)
    (hker : ∀ r : R, ψ r = 0 → ψ (star r) = 0 → ∃ s, r = 2 * s)
    {c : R} (hc : ψ c = 0) (hc4 : ∀ s : R, c ≠ 4 * s) {n : ℕ} (X : Matrix (Fin n) (Fin n) R)
    (hX : ∀ a b, X a b * star (X a b) = c) (a b : Fin n) :
    (X.map ψ a b = 0 ∨ Xᴴ.map ψ b a = 0) ∧ ¬ (X.map ψ a b = 0 ∧ Xᴴ.map ψ b a = 0) := by
  simp only [Matrix.map_apply, Matrix.conjTranspose_apply]
  exact ⟨split_one_vanishes ψ hc (hX a b), split_not_both ψ hker hc4 (hX a b)⟩

/-- The residues of two consecutive cross Grams multiply to zero. -/
theorem split_chain {R F : Type*} [CommRing R] [StarRing R] [Field F] (ψ : R →+* F) {n : ℕ}
    (Ex Ey Ez : Matrix (Fin n) (Fin n) R) (c : R) (hc : ψ c = 0)
    (hy : Ey * Eyᴴ = c • (1 : Matrix (Fin n) (Fin n) R)) :
    (Exᴴ * Ey).map ψ * (Eyᴴ * Ez).map ψ = 0 := by
  rw [← Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Exᴴ, hy, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul]
  ext i j
  simp [hc]

/-- The residue rank law at the split place: `rank ψ(E) + rank ψ(Eᴴ) ≤ n`. -/
theorem split_rank {R F : Type*} [CommRing R] [StarRing R] [Field F] (ψ : R →+* F) {n : ℕ}
    (E : Matrix (Fin n) (Fin n) R) (c : R) (hc : ψ c = 0)
    (hy : E * Eᴴ = c • (1 : Matrix (Fin n) (Fin n) R)) :
    (E.map ψ).rank + (Eᴴ.map ψ).rank ≤ n := by
  have h : E.map ψ * Eᴴ.map ψ = 0 := by
    rw [← Matrix.map_mul, hy]
    ext i j
    simp [hc]
  simpa using Matrix.rank_add_rank_le_card_of_mul_eq_zero h

end MubTenMaximum
