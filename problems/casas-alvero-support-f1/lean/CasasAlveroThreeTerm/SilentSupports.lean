import CasasAlveroThreeTerm.CoverGap

set_option autoImplicit false

/-!
# The silent supports `F1`, `F2` excluded: a reduction of `Statement`

`coverAt_family₁_iff` (`CoverGap.lean`) shows that on `F1(q) = (2q, 2, q, 2q - 1)`, `q` odd,
`CoverAt` holds iff some prime `p ∣ q` has `C(2q, q) ≢ 1 (mod p)`; `coverAt_family₂_iff` is the
same law on the mirror support `F2(q) = (2q, q, 2q - 2, 2q - 1)`. The odd `q ≥ 3` where every
prime of `q` divides `C(2q, q) - 1` form the silent set (`SilentF`; `5831 = 7³ · 17` is in it,
`silentF_5831`). `BinomialCover'` is `CoverAt` on every tuple except the silent `F1` and `F2`
supports, and `statement_of_binomialCover'` reduces `Statement` to `BinomialCover'` together with
the unsolvability of the normal form on the silent supports (`NoNormalFormF₁`, `NoNormalFormF₂`).
These three propositions are the subject of the implication, not premises of a main theorem.
-/

namespace CasasAlveroThreeTerm

/-- The silent set of `F1` and `F2`: odd `q ≥ 3` such that every prime of `q` divides
`C(2q, q) - 1`. -/
def SilentF (q : ℕ) : Prop :=
  Odd q ∧ 3 ≤ q ∧ ∀ p : ℕ, p.Prime → p ∣ q → (p : ℤ) ∣ ((2 * q).choose q : ℤ) - 1

/-- **NF_F1**: the normal form of the support `F1(q)` has no solution at silent `q`. -/
def NoNormalFormF₁ : Prop :=
  ∀ q : ℕ, SilentF q → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    ¬ NormalForm K (2 * q) 2 q (2 * q - 1)

/-- **NF_F2**: the normal form of the support `F2(q)` has no solution at silent `q`. -/
def NoNormalFormF₂ : Prop :=
  ∀ q : ℕ, SilentF q → ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
    ¬ NormalForm K (2 * q) q (2 * q - 2) (2 * q - 1)

/-- **BinomialCover′**: `CoverAt` at every tuple of the stratum except the silent supports
`F1(q)`, `F2(q)`. -/
def BinomialCover' : Prop :=
  ∀ d m₁ m₂ m₃ : ℕ, 2 ≤ m₁ → m₁ < m₂ → m₂ < m₃ → m₃ ≤ d - 1 →
    (¬ ∃ q : ℕ, SilentF q ∧ d = 2 * q ∧ m₁ = 2 ∧ m₂ = q ∧ m₃ = 2 * q - 1) →
    (¬ ∃ q : ℕ, SilentF q ∧ d = 2 * q ∧ m₁ = q ∧ m₂ = 2 * q - 2 ∧ m₃ = 2 * q - 1) →
    CoverAt d m₁ m₂ m₃

/-- **Reduction with the silent supports excluded.** -/
theorem statement_of_binomialCover' (hB : BinomialCover') (h₁ : NoNormalFormF₁)
    (h₂ : NoNormalFormF₂) : Statement := by
  intro K _ _ _ d m₁ m₂ m₃ a b c hm1 h12 h23 h3 ha hb hc hCA
  have hN := normalForm_of_hasCA hm1 h12 h23 h3 ha hb hc hCA
  by_cases hF₁ : ∃ q : ℕ, SilentF q ∧ d = 2 * q ∧ m₁ = 2 ∧ m₂ = q ∧ m₃ = 2 * q - 1
  · obtain ⟨q, hq, rfl, rfl, rfl, rfl⟩ := hF₁
    exact h₁ _ hq K hN
  by_cases hF₂ : ∃ q : ℕ, SilentF q ∧ d = 2 * q ∧ m₁ = q ∧ m₂ = 2 * q - 2 ∧ m₃ = 2 * q - 1
  · obtain ⟨q, hq, rfl, rfl, rfl, rfl⟩ := hF₂
    exact h₂ _ hq K hN
  exact not_hasCA_of_coverAt hm1 h12 h23 h3 ha hb hc (hB d m₁ m₂ m₃ hm1 h12 h23 h3 hF₁ hF₂) hCA

/-- `BinomialCover` gives `BinomialCover'`. -/
theorem binomialCover'_of_binomialCover (h : BinomialCover) : BinomialCover' :=
  fun d m₁ m₂ m₃ h1 h12 h23 h3 _ _ => h d m₁ m₂ m₃ h1 h12 h23 h3

/-- The silent set is not empty: `5831 = 7³ · 17`. -/
theorem silentF_5831 : SilentF 5831 := by
  refine ⟨by decide, by norm_num, fun p hp hpq => ?_⟩
  rw [show 2 * 5831 = 11662 by norm_num]
  have hfac : (5831 : ℕ) = 7 ^ 3 * 17 := by norm_num
  rw [hfac] at hpq
  rcases (Nat.Prime.dvd_mul hp).1 hpq with h7 | h17
  · have h7' : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 (hp.dvd_of_dvd_pow h7)
    subst h7'
    exact int_dvd_sub_one_of_modEq choose_11662_modEq_seven
  · have h17' : p = 17 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h17
    subst h17'
    exact int_dvd_sub_one_of_modEq choose_11662_modEq_seventeen

/-- `2 · C(q, 2) = q (q - 1)`. -/
lemma two_mul_choose_two (q : ℕ) : 2 * q.choose 2 = q * (q - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd]

/-- **The family `F2`, residue form** (mirror of `coverAt_family₁_iff`). For odd `q ≥ 3`,
`CoverAt (2q) q (2q - 2) (2q - 1)` holds iff some prime `p ∣ q` has `p ∤ C(2q, q) - 1`. -/
theorem coverAt_family₂_iff {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q) :
    CoverAt (2 * q) q (2 * q - 2) (2 * q - 1) ↔
      ∃ p : ℕ, p.Prime ∧ p ∣ q ∧ ¬ (p : ℤ) ∣ ((2 * q).choose q : ℤ) - 1 := by
  have e₁ : ((2 * q).choose (2 * q - q) : ℤ) = ((2 * q).choose q : ℤ) := by
    rw [show 2 * q - q = q by omega]
  have e₂ : ((2 * q).choose (2 * q - (2 * q - 2)) : ℤ) = (q : ℤ) * ((2 * q - 1 : ℕ) : ℤ) := by
    rw [show 2 * q - (2 * q - 2) = 2 by omega, choose_two_mul_two]
    push_cast
    ring
  have e₃ : ((2 * q).choose (2 * q - (2 * q - 1)) : ℤ) = 2 * (q : ℤ) := by
    rw [show 2 * q - (2 * q - 1) = 1 by omega, Nat.choose_one_right]
    push_cast
    ring
  have e₂₃ : ((2 * q - (2 * q - 2)).choose (2 * q - (2 * q - 1)) : ℤ) = 2 := by
    rw [show 2 * q - (2 * q - 2) = 2 by omega, show 2 * q - (2 * q - 1) = 1 by omega]
    rfl
  have e₁₂ : ((2 * q - q).choose (2 * q - (2 * q - 2)) : ℤ) = (q.choose 2 : ℤ) := by
    rw [show 2 * q - q = q by omega, show 2 * q - (2 * q - 2) = 2 by omega]
  have hsub : ((2 * q - 1 : ℕ) : ℤ) = 2 * (q : ℤ) - 1 := by
    have : 1 ≤ 2 * q := by omega
    push_cast [this]
    ring
  have hq2 : ¬ (2 : ℤ) ∣ (q : ℤ) := by
    obtain ⟨r, rfl⟩ := hodd
    rintro ⟨s, hs⟩
    push_cast at hs
    omega
  constructor
  · intro h
    by_contra hno
    push Not at hno
    have hcop : IsCoprime ((2 * q).choose q : ℤ) (q : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]
      refine Nat.coprime_of_dvd fun p hp h1 h2 => ?_
      have h4 := dvd_sub (Int.natCast_dvd_natCast.2 h1) (hno p hp h2)
      rw [sub_sub_cancel] at h4
      exact hp.not_dvd_one (by exact_mod_cast h4)
    rcases h with ⟨g, hg1, hg2, hg3⟩ | ⟨p, hp, h2, -, h3, -, hc⟩ | ⟨p, hp, -, h3, h23, hc⟩
    · rw [e₁] at hg1
      rw [e₂] at hg2
      rw [e₃] at hg3
      have := (hcop.of_isCoprime_of_dvd_left hg1).dvd_of_dvd_mul_left hg2
      rw [hsub] at this
      exact hg3 (by simpa using this)
    · rw [e₂] at h2
      rw [e₃] at h3
      rw [e₁] at hc
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
      rcases hpZ.dvd_or_dvd h3 with h | h
      · have hp2 : p = 2 :=
          (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h)
        subst hp2
        rcases hpZ.dvd_or_dvd h2 with h' | h'
        · exact hq2 h'
        · rw [hsub] at h'
          obtain ⟨s, hs⟩ := h'
          omega
      · exact hc (hno p hp (by exact_mod_cast h))
    · rw [e₂₃] at h23
      have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h23)
      subst hp2
      rw [e₂] at hc
      apply hc
      obtain ⟨r, rfl⟩ := hodd
      rw [hsub]
      exact ⟨4 * (r : ℤ) ^ 2 + 3 * r, by push_cast; ring⟩
  · rintro ⟨p, hp, hpq, hc⟩
    have hpq' : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.2 hpq
    have hp2 : ¬ (p : ℤ) ∣ 2 := by
      intro h
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (by exact_mod_cast h)
      subst this
      exact hq2 hpq'
    have hpc : (p : ℤ) ∣ (q.choose 2 : ℤ) := by
      have hpZ : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
      have : (p : ℤ) ∣ 2 * (q.choose 2 : ℤ) := by
        have h' : (2 * q.choose 2 : ℕ) = q * (q - 1) := two_mul_choose_two q
        have : (2 * (q.choose 2 : ℤ)) = ((q * (q - 1) : ℕ) : ℤ) := by exact_mod_cast h'
        rw [this]
        push_cast
        exact Int.natCast_dvd_natCast.2 (dvd_mul_of_dvd_left hpq _)
      exact (hpZ.dvd_or_dvd this).resolve_left hp2
    refine Or.inr (Or.inl ⟨p, hp, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [e₂]
      exact dvd_mul_of_dvd_left hpq' _
    · rw [e₁₂]
      exact dvd_mul_of_dvd_left hpc _
    · rw [e₃]
      exact dvd_mul_of_dvd_right hpq' _
    · rw [show 2 * q - q = q by omega, show 2 * q - (2 * q - 1) = 1 by omega,
        Nat.choose_one_right]
      exact dvd_mul_of_dvd_left hpq' _
    · rwa [e₁]

end CasasAlveroThreeTerm
